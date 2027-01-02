"""Tests for scripts/check_scoreboard.py."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import check_scoreboard as cs

HEADER = ("| Property and unit | Extracted | LocallyCertified | "
          "ConditionallyMachineVerified | ClosedForProperty |")
SEPARATOR = "| --- | ---: | ---: | ---: | ---: |"


def table(*rows):
    return "\n".join([HEADER, SEPARATOR, *rows]) + "\n"


class ParseNumber(unittest.TestCase):
    def test_plain_and_comma_numbers(self):
        self.assertEqual(cs.parse_number("16,979"), 16979)
        self.assertEqual(cs.parse_number("0"), 0)
        self.assertEqual(cs.parse_number(" 414 "), 414)

    def test_linked_cell_uses_leading_number(self):
        self.assertEqual(cs.parse_number("[32 guarded](ssa-counter-return.md)"), 32)

    def test_rejects_non_numbers(self):
        for bad in ("n/a", "-1", "1.5", "", "1,23x"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                cs.parse_number(bad)


class CheckRows(unittest.TestCase):
    def test_good_rows_parse(self):
        rows, errors = cs.check_rows(table(
            "| [Preemption balance](../x.toml), functions | 16,979 | 3,402 | 3,402 | [32 guarded](y.md) |",
            "| Equal counts | 5 | 5 | 5 | 5 |",
            "| Zeros | 0 | 0 | 0 | 0 |",
        ))
        self.assertEqual(errors, [])
        self.assertEqual(len(rows), 3)
        self.assertEqual(rows[0]["ClosedForProperty"], 32)

    def test_each_monotonic_boundary(self):
        for row in (
            "| Bad | 1 | 2 | 2 | 2 |",   # Extracted < LocallyCertified
            "| Bad | 5 | 4 | 5 | 0 |",   # LocallyCertified < Conditionally...
            "| Bad | 5 | 4 | 3 | 4 |",   # Conditionally... < ClosedForProperty
        ):
            with self.subTest(row=row):
                _, errors = cs.check_rows(table(row))
                self.assertEqual(len(errors), 1)
                self.assertIn("monotonicity violated", errors[0])

    def test_unparseable_cell_is_an_error(self):
        _, errors = cs.check_rows(table("| Bad | many | 1 | 1 | 1 |"))
        self.assertEqual(len(errors), 1)

    def test_wrong_arity_is_an_error(self):
        _, errors = cs.check_rows(table("| Bad | 1 | 1 | 1 |"))
        self.assertEqual(len(errors), 1)

    def test_non_metric_tables_ignored(self):
        text = ("| Replay path | Closed ranges |\n| --- | ---: |\n"
                "| Straight line | 1,114 |\n\n"
                "| Scope | C units | Functions |\n| --- | ---: | ---: |\n| mm | 58 | 1,680 |\n")
        rows, errors = cs.check_rows(text)
        self.assertEqual((rows, errors), ([], []))

    def test_header_without_separator_is_an_error(self):
        _, errors = cs.check_rows(HEADER + "\n| Row | 1 | 1 | 1 | 1 |\n")
        self.assertTrue(any("separator" in e for e in errors))

    def test_real_scoreboard_has_no_row_errors(self):
        text = (ROOT / "docs" / "whole-kernel-scoreboard.md").read_text(encoding="utf-8")
        rows, errors = cs.check_rows(text)
        self.assertEqual(errors, [])
        self.assertGreaterEqual(len(rows), 26)  # main table plus subsystem tables


class Slug(unittest.TestCase):
    def test_github_slug(self):
        self.assertEqual(cs.github_slug("Write exclusion through direct callees"),
                         "write-exclusion-through-direct-callees")
        self.assertEqual(cs.github_slug("Casts, addresses, allocations and shifts"),
                         "casts-addresses-allocations-and-shifts")
        self.assertEqual(cs.github_slug("x86-64 Ranges!"), "x86-64-ranges")


class CheckLinks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "other.md").write_text(
            "# Other\n\n## Alpha Section\n\n## Alpha Section\n", encoding="utf-8")

    def write(self, text):
        path = self.root / "scoreboard.md"
        path.write_text(text, encoding="utf-8")
        return path

    def test_valid_local_and_anchor_links(self):
        path = self.write(
            "# Scoreboard\n\n[other](other.md) [anchor](#scoreboard) "
            "[section](other.md#alpha-section) [second](other.md#alpha-section-1) "
            "[external](https://example.invalid/x) [encoded](my%20file.md)\n")
        (self.root / "my file.md").write_text("# Encoded\n", encoding="utf-8")
        links, errors = cs.check_links(path)
        self.assertEqual(errors, [])
        self.assertEqual(links, 5)  # external URL not counted

    def test_missing_file(self):
        _, errors = cs.check_links(self.write("[gone](nope.md)\n"))
        self.assertEqual(len(errors), 1)
        self.assertIn("broken link", errors[0])

    def test_missing_anchor(self):
        _, errors = cs.check_links(self.write("[x](#no-such-heading)\n"))
        self.assertEqual(len(errors), 1)
        self.assertIn("broken anchor", errors[0])
        _, errors = cs.check_links(self.write("[x](other.md#no-such-heading)\n"))
        self.assertEqual(len(errors), 1)

    def test_anchor_in_non_markdown_file_skipped(self):
        (self.root / "data.toml").write_text("x = 1\n", encoding="utf-8")
        _, errors = cs.check_links(self.write("[x](data.toml#anything)\n"))
        self.assertEqual(errors, [])

    def test_links_inside_code_fences_ignored(self):
        _, errors = cs.check_links(self.write("```\n[broken](nope.md)\n```\n"))
        self.assertEqual(errors, [])


class FindShas(unittest.TestCase):
    def test_only_abbreviated_local_ids(self):
        text = ("uses `abc1234` and `deadbeef99`, again `abc1234`;\n"
                "digest `" + "a" * 64 + "`; upstream `" + "b" * 40 + "`; "
                "bare abc1234 and `ABC1234`.\n")
        self.assertEqual(cs.find_shas(text), ["abc1234", "deadbeef99"])


class CheckGit(unittest.TestCase):
    def make_repo(self):
        repo = self.root / "repo"
        repo.mkdir()
        subprocess.run(["git", "init", "-q", str(repo)], check=True)
        (repo / "f.txt").write_text("hi\n", encoding="utf-8")
        subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
        subprocess.run(["git", "-C", str(repo), "-c", "user.name=t",
                        "-c", "user.email=t@example.invalid",
                        "commit", "-qm", "init"], check=True)
        return repo, subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                                    check=True, capture_output=True, text=True).stdout.strip()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_existing_and_missing(self):
        repo, head = self.make_repo()
        self.assertEqual(cs.check_git(repo / "docs.md", [head[:8]]), ("ok", []))
        status, errors = cs.check_git(repo / "docs.md", ["0000000"])
        self.assertEqual(status, "failed")
        self.assertEqual(len(errors), 1)

    def test_outside_repo_is_skipped(self):
        self.assertEqual(cs.check_git(self.root / "docs.md", ["abc1234"]),
                         ("skipped", []))

    def test_shallow_clone_is_skipped(self):
        repo, head = self.make_repo()
        shallow = self.root / "shallow"
        # file:// forces a real shallow clone (local clones ignore --depth).
        subprocess.run(["git", "clone", "-q", "--depth", "1",
                        "file://" + str(repo), str(shallow)], check=True)
        self.assertEqual(cs.check_git(shallow / "docs.md", [head[:8]]),
                         ("skipped", []))

    def test_no_shas_is_ok(self):
        self.assertEqual(cs.check_git(self.root / "docs.md", []), ("ok", []))


class FindEdges(unittest.TestCase):
    def test_only_arrow_notation_creates_edges(self):
        text = ("`c6ff1a34` → `d116b91b` and `aaaa111` -> `bbbb222`;\n"
                "building on `c6ff1a34`, superseding `bbbb222`, later fix "
                "`aaaa111`.\n"
                "`aaaa111` → `bbbb222` again.\n")
        self.assertEqual(cs.find_edges(text),
                         [("c6ff1a34", "d116b91b"), ("aaaa111", "bbbb222")])

    def test_edges_inside_fences_ignored(self):
        self.assertEqual(
            cs.find_edges("```\n`aaaa111` → `bbbb222`\n```\n"), [])
    def test_edges_inside_html_comments_ignored(self):
        self.assertEqual(
            cs.find_edges("<!--\n`aaaa111` → `bbbb222`\n-->\n"
                          "`cccc333` → `dddd444`\n"),
            [("cccc333", "dddd444")])
        self.assertEqual(
            cs.find_edges("<!-- `aaaa111` → `bbbb222` -->\n"), [])

    def test_visible_edge_after_inline_comment_same_line(self):
        text = ("<!-- note --> `aaaa111` → `bbbb222` "
                "<!-- `cccc333` → `dddd444` -->\n")
        self.assertEqual(cs.find_edges(text), [("aaaa111", "bbbb222")])

    def test_comment_reopening_after_close_same_line(self):
        text = ("<!-- a --> `aaaa111` → `bbbb222` <!-- `cccc333` → "
                "`dddd444` --> `eeee555` → `ffff666`\n")
        self.assertEqual(cs.find_edges(text),
                         [("aaaa111", "bbbb222"), ("eeee555", "ffff666")])

    def test_unclosed_html_comment_hides_remainder(self):
        self.assertEqual(
            cs.find_edges("`aaaa111` → `bbbb222`\n<!--\n`cccc333` → `dddd444`\n"),
            [("aaaa111", "bbbb222")])

    def test_inline_comment_close_keeps_visible_line_numbers(self):
        # The visible edge after a multi-line comment keeps its own
        # line number in the prose scan, so error reports stay accurate.
        lines = list(cs.prose_lines("<!--\nhidden\n--> `aaaa111` → `bbbb222`\n"))
        self.assertEqual(lines[2], (3, " `aaaa111` → `bbbb222`"))

    def test_comment_only_sha_not_a_citation(self):
        text = "<!-- `aaaa111` -->\nVisible `bbbb222`.\n"
        self.assertEqual(cs.find_shas(text), ["bbbb222"])

    def test_fence_marker_inside_html_comment_is_not_a_fence(self):
        # A ``` line inside a comment must not hide following prose.
        text = ("<!--\n```\n`aaaa111` → `bbbb222`\n-->\n"
                "`cccc333` → `dddd444`\n")
        self.assertEqual(cs.find_edges(text), [("cccc333", "dddd444")])

    def test_shorter_delimiter_inside_longer_backtick_fence(self):
        # A literal ``` line inside a ```` example must not end the fence:
        # the edge after the example is prose, the one inside is not.
        text = ("````\n```\n`aaaa111` → `bbbb222`\n```\n````\n"
                "`cccc333` → `dddd444`\n")
        self.assertEqual(cs.find_edges(text), [("cccc333", "dddd444")])

    def test_shorter_closer_does_not_close_fence(self):
        text = ("````\n`aaaa111` → `bbbb222`\n```\n`cccc333` → `dddd444`\n"
                "````\n`eeee555` → `ffff666`\n")
        self.assertEqual(cs.find_edges(text), [("eeee555", "ffff666")])

    def test_tilde_fenced_example_ignored(self):
        self.assertEqual(
            cs.find_edges("~~~\n`aaaa111` → `bbbb222`\n~~~\n"
                          "`cccc333` → `dddd444`\n"),
            [("cccc333", "dddd444")])

    def test_tilde_fence_needs_matching_char_and_length(self):
        text = ("~~~~\n```\n`aaaa111` → `bbbb222`\n~~~\n"
                "`cccc333` → `dddd444`\n~~~~\n`eeee555` → `ffff666`\n")
        self.assertEqual(cs.find_edges(text), [("eeee555", "ffff666")])

    def test_opener_with_info_string(self):
        self.assertEqual(
            cs.find_edges("```python\n`aaaa111` → `bbbb222`\n```\n"
                          "`cccc333` → `dddd444`\n"),
            [("cccc333", "dddd444")])

    def test_closer_with_info_string_does_not_close(self):
        # A closing delimiter may not carry an info string, for either
        # fence character; the fence runs until a bare closer.
        text = ("~~~rust\n`aaaa111` → `bbbb222`\n~~~ rust\n"
                "`cccc333` → `dddd444`\n~~~\n`eeee555` → `ffff666`\n")
        self.assertEqual(cs.find_edges(text), [("eeee555", "ffff666")])
        text = ("```python\n`aaaa111` → `bbbb222`\n``` python\n"
                "`cccc333` → `dddd444`\n```\n`eeee555` → `ffff666`\n")
        self.assertEqual(cs.find_edges(text), [("eeee555", "ffff666")])

    def test_unclosed_fence_hides_remainder(self):
        self.assertEqual(
            cs.find_edges("`aaaa111` → `bbbb222`\n```\n`cccc333` → `dddd444`\n"),
            [("aaaa111", "bbbb222")])


class ProvenanceEdges(CheckGit):
    """Explicit `prereq` → `producer` edges must be strict ancestry."""

    def make_two_commits(self):
        repo, first = self.make_repo()
        (repo / "f.txt").write_text("v2\n", encoding="utf-8")
        subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
        subprocess.run(["git", "-C", str(repo), "-c", "user.name=t",
                        "-c", "user.email=t@example.invalid",
                        "commit", "-qm", "second"], check=True)
        second = subprocess.run(
            ["git", "-C", str(repo), "rev-parse", "HEAD"], check=True,
            capture_output=True, text=True).stdout.strip()
        return repo, first, second

    def check(self, repo, first, second, edge):
        path = repo / "scoreboard.md"
        path.write_text("# T\n\n" + edge + "\n", encoding="utf-8")
        return cs.check_scoreboard(
            path, check_git_flag=True, require_git_ok=True)

    def test_prerequisite_ancestor_passes(self):
        repo, first, second = self.make_two_commits()
        report = self.check(repo, first, second,
                            f"`{first[:8]}` → `{second[:8]}`")
        self.assertTrue(report["ok"], report["errors"])
        self.assertEqual(report["git"]["status"], "ok")

    def test_later_fix_as_prerequisite_fails_naming_both(self):
        repo, first, second = self.make_two_commits()
        report = self.check(repo, first, second,
                            f"`{second[:8]}` → `{first[:8]}`")
        self.assertFalse(report["ok"])
        self.assertEqual(report["git"]["status"], "failed")
        self.assertTrue(
            any(f"`{second[:8]}`" in e and f"`{first[:8]}`" in e
                and "strict ancestor" in e for e in report["errors"]),
            report["errors"])

    def test_self_edge_fails(self):
        repo, first, _ = self.make_two_commits()
        report = self.check(repo, first, first,
                            f"`{first[:8]}` → `{first[:8]}`")
        self.assertFalse(report["ok"])
        self.assertTrue(any("strict ancestor" in e for e in report["errors"]),
                        report["errors"])

    def test_self_edge_with_different_abbreviations_fails_naming_both(self):
        repo, first, _ = self.make_two_commits()
        report = self.check(repo, first, first,
                            f"`{first[:7]}` → `{first[:8]}`")
        self.assertFalse(report["ok"])
        self.assertEqual(report["git"]["status"], "failed")
        self.assertTrue(
            any(f"`{first[:7]}`" in e and f"`{first[:8]}`" in e
                and "strict ancestor" in e for e in report["errors"]),
            report["errors"])

    def test_forward_edge_with_different_abbreviation_lengths_passes(self):
        repo, first, second = self.make_two_commits()
        report = self.check(repo, first, second,
                            f"`{first[:7]}` → `{second[:8]}`")
        self.assertTrue(report["ok"], report["errors"])
        self.assertEqual(report["git"]["status"], "ok")

    def test_hidden_reversed_edge_in_html_comment_passes(self):
        # `acd4551c` → `d970dd5b` style: a reversed edge hidden in a
        # comment is not a published claim, so the ancestry check must
        # not see it. The same edge in visible prose must fail.
        repo, first, second = self.make_two_commits()
        hidden = ("<!--\n"
                  f"`{second[:8]}` → `{first[:8]}`\n"
                  "-->\n")
        report = self.check(repo, first, second, hidden)
        self.assertTrue(report["ok"], report["errors"])
        self.assertEqual(report["git"]["status"], "ok")

    def test_visible_reversed_edge_still_fails_after_comment_handling(self):
        repo, first, second = self.make_two_commits()
        edge = ("<!-- harmless -->\n"
                f"`{second[:8]}` → `{first[:8]}`\n")
        report = self.check(repo, first, second, edge)
        self.assertFalse(report["ok"])
        self.assertEqual(report["git"]["status"], "failed")
        self.assertTrue(
            any(f"`{second[:8]}`" in e and f"`{first[:8]}`" in e
                and "strict ancestor" in e for e in report["errors"]),
            report["errors"])

    def test_prose_building_on_creates_no_edge(self):
        repo, first, second = self.make_two_commits()
        report = self.check(repo, first, second,
                            f"`{second[:8]}` (later fix) building on "
                            f"`{first[:8]}`.")
        self.assertTrue(report["ok"], report["errors"])

    def test_edge_to_missing_commit_fails_on_existence_only(self):
        repo, first, _ = self.make_two_commits()
        report = self.check(repo, first, first,
                            f"`0000000` → `{first[:8]}`")
        self.assertFalse(report["ok"])
        self.assertTrue(any("commit not in git history: 0000000" in e
                            for e in report["errors"]), report["errors"])
        self.assertFalse(any("strict ancestor" in e
                             for e in report["errors"]), report["errors"])


class FenceBoundaries(ProvenanceEdges):
    """An invalid ancestry edge after a fenced example must still fail."""

    def test_bad_edge_after_backtick_example_fails(self):
        repo, first, second = self.make_two_commits()
        # The valid edge lives inside the ```` example; the invalid
        # (later → earlier) edge is real prose after it.
        edge = ("````\n```\n" f"`{first[:8]}` → `{second[:8]}`\n```\n````\n"
                f"`{second[:8]}` → `{first[:8]}`\n")
        report = self.check(repo, first, second, edge)
        self.assertFalse(report["ok"])
        self.assertTrue(
            any(f"`{second[:8]}`" in e and f"`{first[:8]}`" in e
                and "strict ancestor" in e for e in report["errors"]),
            report["errors"])

    def test_bad_edge_after_tilde_example_fails(self):
        repo, first, second = self.make_two_commits()
        edge = ("~~~\n" f"`{first[:8]}` → `{second[:8]}`\n~~~\n"
                f"`{second[:8]}` → `{first[:8]}`\n")
        report = self.check(repo, first, second, edge)
        self.assertFalse(report["ok"])
        self.assertTrue(
            any("strict ancestor" in e for e in report["errors"]),
            report["errors"])

    def test_valid_edge_after_backtick_example_passes(self):
        repo, first, second = self.make_two_commits()
        edge = ("````\n```\n" f"`{second[:8]}` → `{first[:8]}`\n```\n````\n"
                f"`{first[:8]}` → `{second[:8]}`\n")
        report = self.check(repo, first, second, edge)
        self.assertTrue(report["ok"], report["errors"])


class RequireGitOk(CheckGit):
    """--require-git-ok: a skipped or failed git check must not pass."""

    def test_ok_on_full_history(self):
        repo, head = self.make_repo()
        path = repo / "scoreboard.md"
        path.write_text("# T\n\nCited `" + head[:8] + "`.\n", encoding="utf-8")
        report = cs.check_scoreboard(path, check_git_flag=True, require_git_ok=True)
        self.assertTrue(report["ok"], report["errors"])
        self.assertEqual(report["git"]["status"], "ok")

    def test_missing_id_fails(self):
        repo, _ = self.make_repo()
        path = repo / "scoreboard.md"
        path.write_text("# T\n\nCited `0000000`.\n", encoding="utf-8")
        report = cs.check_scoreboard(path, check_git_flag=True, require_git_ok=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("git" in e for e in report["errors"]), report["errors"])

    def test_shallow_clone_fails(self):
        repo, head = self.make_repo()
        shallow = self.root / "shallow"
        subprocess.run(["git", "clone", "-q", "--depth", "1",
                        "file://" + str(repo), str(shallow)], check=True)
        path = shallow / "scoreboard.md"
        path.write_text("# T\n\nCited `" + head[:8] + "`.\n", encoding="utf-8")
        report = cs.check_scoreboard(path, check_git_flag=True, require_git_ok=True)
        self.assertFalse(report["ok"])
        self.assertEqual(report["git"]["status"], "skipped")

    def test_outside_repo_fails(self):
        path = self.root / "scoreboard.md"
        path.write_text("# T\n\nCited `abc1234`.\n", encoding="utf-8")
        report = cs.check_scoreboard(path, check_git_flag=True, require_git_ok=True)
        self.assertFalse(report["ok"])

    def test_require_implies_check_git_in_main(self):
        repo, head = self.make_repo()
        inside = repo / "scoreboard.md"
        inside.write_text("# T\n\nCited `" + head[:8] + "`.\n", encoding="utf-8")
        self.assertEqual(cs.main([str(inside), "--require-git-ok"]), 0)
        outside = self.root / "scoreboard.md"
        outside.write_text("# T\n\nCited `abc1234`.\n", encoding="utf-8")
        self.assertEqual(cs.main([str(outside), "--require-git-ok"]), 1)


class LoopBoundSeries(unittest.TestCase):
    """Comparable and expanded loop-bound totals must stay on their series."""

    ANCHOR = ("| Inductive SSA loop bounds | `65fcca87` (PR #1489) | "
              "871 / 5,011 combined comparable; 1,219 expanded |\n")
    SECTION = "#### Inductive SSA loop bounds (`--loop-visits 0`)\n"

    def check(self, body):
        return cs.check_loop_bound_series(self.ANCHOR + self.SECTION + body)

    def test_correct_series_passes(self):
        self.assertEqual(self.check(
            "**871 (17.38%)** comparable combined and "
            "**1,219 (24.33%)** expanded combined.\n"), [])

    def test_expanded_total_labeled_comparable_fails(self):
        errors = self.check("**1,219 (24.33%)** comparable combined.\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("series mixup", errors[0])
        self.assertIn("1,219", errors[0])

    def test_comparable_total_labeled_expanded_fails(self):
        errors = self.check("**871 (17.38%)** expanded combined.\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("series mixup", errors[0])

    def test_label_first_mixup_fails(self):
        errors = self.check("The comparable 1,219 functions.\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("series mixup", errors[0])

    def test_wrapped_number_and_label_fails(self):
        errors = self.check("**1,219\ncomparable** combined.\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("series mixup", errors[0])

    def test_mixup_in_fenced_code_is_not_prose(self):
        self.assertEqual(self.check("```\n**1,219** comparable\n```\n"), [])

    def test_mixup_outside_section_is_not_checked(self):
        text = self.ANCHOR + "Intro: **1,219** comparable.\n" + self.SECTION
        self.assertEqual(cs.check_loop_bound_series(text), [])

    def test_unanchored_fixture_passes(self):
        self.assertEqual(
            cs.check_loop_bound_series("**1,219** comparable.\n"), [])

    def test_wrapped_anchor_still_anchors(self):
        text = ("| Inductive SSA loop bounds | `65fcca87` (PR #1489) |\n"
                "871 / 5,011 combined comparable;\n1,219 expanded |\n"
                + self.SECTION + "**1,219** comparable.\n")
        self.assertEqual(len(cs.check_loop_bound_series(text)), 1)

    def test_real_scoreboard_passes(self):
        text = (ROOT / "docs" / "whole-kernel-scoreboard.md").read_text(
            encoding="utf-8")
        self.assertEqual(cs.check_loop_bound_series(text), [])


class LoopBoundAnchor(unittest.TestCase):
    """Canonical ledgers require exactly one loop-bound provenance anchor."""

    ANCHOR = LoopBoundSeries.ANCHOR

    def test_missing_anchor_fails(self):
        errors = cs.check_loop_bound_anchor("# T\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("exactly one", errors[0])

    def test_single_anchor_passes(self):
        self.assertEqual(cs.check_loop_bound_anchor(self.ANCHOR), [])

    def test_duplicate_anchor_fails(self):
        errors = cs.check_loop_bound_anchor(self.ANCHOR + self.ANCHOR)
        self.assertEqual(len(errors), 1)
        self.assertIn("exactly one", errors[0])

    def test_real_scoreboard_has_one_anchor(self):
        text = (ROOT / "docs" / "whole-kernel-scoreboard.md").read_text(
            encoding="utf-8")
        self.assertEqual(cs.check_loop_bound_anchor(text), [])


class CalleeSweepProducers(unittest.TestCase):
    """The callee-sweep sections must cite the metric row's producer."""

    TABLE = table(
        "| [Write exclusion with callee execution](#write-exclusion-through-direct-callees), SSA functions with direct calls `16ac775f` | 16,979 | 241 | 241 | 241 |",
        "| [Step bound with callee execution](#step-bounds-through-direct-callees), SSA functions with direct calls `637ce749` | 16,979 | 201 | 201 | 201 |")

    def make(self, write_sha="16ac775f", write_count="241",
             step_sha="637ce749", step_count="201", extra=""):
        return self.TABLE + (
            "\n### Write exclusion through direct callees\n\n"
            "On `3a2c62e9` with the same IR snapshot, 49 further functions "
            "with direct calls are `ConditionallyMachineVerified` under that "
            "premise.\n\n"
            f"On `{write_sha}` with the IR snapshot below, {write_count} "
            "functions with direct calls\nare closed, 180 of them through a "
            "callee in another unit.\n\n"
            "### Step bounds through direct callees\n\n"
            f"On `{step_sha}` with the minimal build IR, {step_count} "
            "functions with direct calls\nare closed, 157 of them through a "
            "callee in another unit.\n" + extra)

    def test_agreeing_sections_pass(self):
        self.assertEqual(cs.check_callee_sweep_producers(self.make()), [])

    def test_section_with_other_valid_commit_fails(self):
        errors = cs.check_callee_sweep_producers(
            self.make(write_sha="beeee83a"))
        self.assertEqual(len(errors), 1)
        self.assertIn("beeee83a", errors[0])
        self.assertIn("16ac775f", errors[0])

    def test_step_bound_section_with_other_commit_fails(self):
        errors = cs.check_callee_sweep_producers(
            self.make(step_sha="23835f86"))
        self.assertEqual(len(errors), 1)
        self.assertIn("23835f86", errors[0])
        self.assertIn("637ce749", errors[0])

    def test_stale_count_fails(self):
        errors = cs.check_callee_sweep_producers(self.make(step_count="200"))
        self.assertEqual(len(errors), 1)
        self.assertIn("200", errors[0])
        self.assertIn("201", errors[0])

    def test_missing_producer_statement_fails(self):
        text = self.TABLE + "\n### Write exclusion through direct callees\n\nNo count.\n"
        errors = cs.check_callee_sweep_producers(text)
        self.assertEqual(len(errors), 1)
        self.assertIn("exactly one producer statement", errors[0])

    def test_template_run_citation_is_not_a_producer(self):
        # The conditional template run (49 functions, different sha)
        # must neither satisfy nor contradict the producer check.
        errors = cs.check_callee_sweep_producers(
            self.make(write_sha="beeee83a", write_count="49"))
        self.assertEqual(len(errors), 2)

    def test_fixture_without_sections_passes(self):
        self.assertEqual(
            cs.check_callee_sweep_producers(self.TABLE), [])

    def test_bang_heading_still_checked(self):
        text = self.make(write_sha="beeee83a").replace(
            "### Write exclusion through direct callees",
            "### Write exclusion through direct callees!")
        errors = cs.check_callee_sweep_producers(text)
        self.assertEqual(len(errors), 1)
        self.assertIn("beeee83a", errors[0])

    def test_backtick_parenthetical_bypass_fails(self):
        text = self.make().replace(
            "On `16ac775f` with the IR snapshot below, 241 functions",
            "On `16ac775f` (actually `beeee83a`) with the IR snapshot "
            "below, 241 functions")
        errors = cs.check_callee_sweep_producers(text)
        self.assertEqual(len(errors), 1)
        self.assertIn("exactly one producer statement", errors[0])
        # Canonical entry point must exercise the same rejection.
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "scoreboard.md"
            p.write_text(text, encoding="utf-8")
            report = cs.check_scoreboard(p)
            self.assertTrue(any("exactly one producer statement" in e
                                for e in report["errors"]))

    def test_same_commit_different_abbreviation_passes_with_git(self):
        # 7- and 8-char spellings of HEAD resolve to one identity.
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT,
                              capture_output=True, text=True, check=True).stdout.strip()
        text = self.make(write_sha=head[:7]).replace(
            "`16ac775f` | 16,979 | 241", f"`{head[:8]}` | 16,979 | 241")
        self.assertEqual(
            cs.check_callee_sweep_producers(
                text, path=ROOT / "docs" / "whole-kernel-scoreboard.md"), [])
    def test_disagreement_names_both_source_lines(self):
        errors = cs.check_callee_sweep_producers(self.make(write_sha="beeee83a"))
        self.assertEqual(len(errors), 1)
        self.assertIn("line 3", errors[0])   # metric row
        self.assertIn("line 10", errors[0])  # section statement
    def test_second_citation_before_count_binds_to_second(self):
        text = self.make().replace(
            "On `16ac775f` with the IR snapshot below, 241 functions",
            "On `16ac775f` (#1038) the harness was updated, while on "
            "`beeee83a` with the IR snapshot below, 241 functions")
        errors = cs.check_callee_sweep_producers(text)
        self.assertEqual(len(errors), 1)
        self.assertIn("beeee83a", errors[0])

    def test_ledger_requires_sections_and_unique_pairs(self):
        self.assertTrue(cs.check_callee_sweep_producers(
            self.TABLE, require_ledger=True))
        dup = self.TABLE + self.TABLE.splitlines()[2] + "\n"
        self.assertTrue(cs.check_callee_sweep_producers(
            dup, require_ledger=True))
        dup_heading = self.make() + "\n### Write exclusion through direct callees\n\nNo count.\n"
        self.assertTrue(any("matches 2 headings" in e for e in
                            cs.check_callee_sweep_producers(dup_heading)))
        self.assertTrue(cs.check_callee_sweep_producers(
            dup, require_ledger=True))

    def test_fixture_exemption_is_explicit(self):
        self.assertEqual(cs.check_callee_sweep_producers(self.TABLE), [])
        self.assertTrue(cs.check_callee_sweep_producers(
            self.TABLE, require_ledger=True))

    def test_real_scoreboard_passes(self):
        text = (ROOT / "docs" / "whole-kernel-scoreboard.md").read_text(
            encoding="utf-8")
        self.assertEqual(cs.check_callee_sweep_producers(text), [])


class SubsystemConsistency(unittest.TestCase):
    """SUBSYSTEM_REPORT.md must mark superseded totals against the ledger."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "docs").mkdir()
        (self.root / "usecases" / "linux").mkdir(parents=True)
        self.path = self.root / "docs" / "whole-kernel-scoreboard.md"
        self.report = self.root / "usecases" / "linux" / "SUBSYSTEM_REPORT.md"
        self.path.write_text(
            "# T\n\n"
            + table("| Canonical sequential effects, inline assembly sites "
                    "| 22,069 | 21,851 | 17,722 | 15,174 |\n"), encoding="utf-8")

    def check(self, report_text):
        self.report.write_text(report_text, encoding="utf-8")
        return cs.check_subsystem_consistency(self.path)

    def test_unmarked_superseded_totals_fail(self):
        errors = self.check("**Total** | 22,069 | 334 | 15,818 | 10,732 |\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("superseded", errors[0])

    def test_missing_historical_priv_asm_count_fails(self):
        errors = self.check("10,732 closed, superseded by 218 / 15,174.\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("334", errors[0])

    def test_unrelated_superseded_wording_fails(self):
        errors = self.check(
            "334 PrivAsmTCB, 10,732 closed. An old note was superseded.\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("current 218", errors[0])

    def test_wrong_current_totals_fail(self):
        errors = self.check(
            "334 PrivAsmTCB, 10,732 closed, superseded by 219 / 15,173.\n")
        self.assertEqual(len(errors), 1)
        self.assertIn("current 218", errors[0])

    def test_correct_notice_passes(self):
        self.assertEqual(self.check(
            "334 PrivAsmTCB, 10,732 closed, superseded by 218 remaining "
            "PrivAsmTCB and 15,174 closed.\n"), [])

    def test_retired_totals_and_missing_report_pass(self):
        self.assertEqual(self.check("Current: 218 PrivAsmTCB, 15,174 closed.\n"), [])
        self.report.unlink()
        self.assertEqual(cs.check_subsystem_consistency(self.path), [])

    def test_non_canonical_layout_is_exempt(self):
        plain = self.root / "scoreboard.md"
        plain.write_text(self.path.read_text(encoding="utf-8"), encoding="utf-8")
        self.report.write_text("334 PrivAsmTCB, 10,732 closed.\n", encoding="utf-8")
        self.assertEqual(cs.check_subsystem_consistency(plain), [])

    # -- Machine-tier Current cross-check (#1735): the fixture ledger's
    # canonical row is 22,069 | 21,851 | 17,722 | 15,174.

    CURRENT_TABLE = (
        "| Measure | Earlier report | After #1430 | Current |\n"
        "| --- | ---: | ---: | ---: |\n"
        "| LocallyCertified | 21,735 | 21,769 | 21,851 |\n"
        "| ConditionallyMachineVerified | 15,818 | 15,818 | {current} |\n"
        "| ClosedForProperty | 10,732 | 12,427 | 15,174 |\n")

    NOTICE = ("334 PrivAsmTCB, 10,732 closed, superseded by 218 remaining "
              "PrivAsmTCB and 15,174 closed.\n")

    def test_matching_current_machine_tier_passes(self):
        self.assertEqual(
            self.check(self.CURRENT_TABLE.format(current="17,722") + self.NOTICE),
            [])

    def test_stale_current_machine_tier_fails(self):
        errors = self.check(self.CURRENT_TABLE.format(current="14,000") + self.NOTICE)
        self.assertEqual(len(errors), 1)
        self.assertIn("line 4", errors[0])
        self.assertIn("17,722", errors[0])

    def test_historical_columns_do_not_matter(self):
        # A historical column holding the ledger's value (or any stale
        # total) is fine; only Current is cross-checked.
        self.assertEqual(
            self.check(self.CURRENT_TABLE.format(current="17,722") + self.NOTICE),
            [])

    def test_current_table_without_machine_row_fails(self):
        errors = self.check(
            "| Measure | Current |\n| --- | ---: |\n| ClosedForProperty | 12,427 |\n"
            + self.NOTICE)
        self.assertEqual(len(errors), 1)
        self.assertIn("ConditionallyMachineVerified", errors[0])

    def test_duplicate_machine_rows_fail(self):
        errors = self.check(
            "| Measure | Current |\n| --- | ---: |\n"
            "| ConditionallyMachineVerified | 15,818 |\n"
            "| ConditionallyMachineVerified | 15,818 |\n" + self.NOTICE)
        self.assertEqual(len(errors), 1)
        self.assertIn("ambiguous", errors[0])

    def test_unparseable_current_machine_tier_fails(self):
        errors = self.check(self.CURRENT_TABLE.format(current="many") + self.NOTICE)
        self.assertEqual(len(errors), 1)
        self.assertIn("line 4", errors[0])

    def test_no_current_table_skips_cross_check(self):
        self.assertEqual(self.check(self.NOTICE), [])

    def test_tracked_current_machine_tier_matches(self):
        # Real report: newest (This replay) 17,722 against the ledger row.
        self.assertEqual(
            cs.check_subsystem_consistency(
                ROOT / "docs" / "whole-kernel-scoreboard.md"), [])

    def test_this_replay_supersedes_current(self):
        # A fresher `This replay` column wins over the older `Current`
        # one: the ledger row carries the replay value, not `Current`.
        table = (
            "| Measure | Current | This replay |\n"
            "| --- | ---: | ---: |\n"
            "| LocallyCertified | 21,820 | 21,851 |\n"
            "| ConditionallyMachineVerified | 17,086 | 17,722 |\n"
            "| ClosedForProperty | 14,278 | 15,174 |\n")
        self.assertEqual(self.check(table + self.NOTICE), [])

    def test_tracked_report_is_marked(self):
        self.assertEqual(
            cs.check_subsystem_consistency(
                ROOT / "docs" / "whole-kernel-scoreboard.md"), [])


class ConsolidationAudit(unittest.TestCase):
    """The #1015 table must match a measurement at the pinned revision.

    Builds a real repo holding the baseline tree and a pinned tree
    (solver/ only), plus a second commit that changes solver lines
    after the pin. The fixture table is derived from
    check_consolidation_loc.compare on those two trees, so a correct
    table passes while main advances; tampering with a count, a
    signed delta, a percentage, or the eDieSeL annotation, or
    dropping/duplicating a scope, fails naming the row and field.
    """

    BASE_ROWS = [
        ("Direct `EndToEnd/*.lean`", "59 → 18", "14,576 → 14,538", "−38", "0.260703%"),
        ("Recursive `Linked*.lean`", "35 → 22", "8,157 → 10,355", "+2,198", "−26.946181%"),
        ("Linked with ISA bridge and Python", "42 → 29", "9,929 → 12,420", "+2,491", "−25.088126%"),
        ("Original eight with hosts, Lean", "11 → 8", "2,709 → 2,942", "+233", "−8.600960%"),
        ("Original eight with hosts and Python", "12 → 9", "3,365 → 3,589", "+224", "−6.656761%"),
        ("Solver Lean", "417 → 277", "94,199 → 89,362", "−4,837", "5.134874%"),
        ("Vendored eDieSeL", "122 → 0", "23,548 → 0", "−23,548", "100% externalized"),
        ("Solver Lean excluding eDieSeL", "295 → 277", "70,651 → 89,362", "+18,711", "−26.483702%"),
    ]

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "repo"
        self.root.mkdir()
        self.git("init", "-q")
        self.base = self.commit({"solver/Solver/EndToEnd/LinkedBlock.lean": "x\n" * 10,
                                 "solver/Solver/Flow/SSA.lean": "y\n" * 5,
                                 "solver/Solver/ThirdParty/EDSL/Word.lean": "z\n" * 7,
                                 "solver/Solver/ThirdParty/EDSL.lean": "w\n" * 3,
                                 "solver/isa/Linked.lean": "q\n" * 2})
        # Pin: EDSL externalised, one file moved into a host.
        self.pin = self.commit({"solver/Solver/EndToEnd/LinkedBlock.lean": None,
                                "solver/Solver/Certificate/LinkedBlock.lean": "x\n" * 12,
                                "solver/Solver/Flow/SSA.lean": "y\n" * 4,
                                "solver/Solver/ThirdParty/EDSL/Word.lean": None,
                                "solver/Solver/ThirdParty/EDSL.lean": None})
        (self.root / "docs").mkdir()
        (self.root / "usecases" / "linux").mkdir(parents=True)
        self.path = self.root / "docs" / "whole-kernel-scoreboard.md"

    def git(self, *args):
        return subprocess.run(["git", "-C", str(self.root), *args],
                              check=True, capture_output=True, text=True)

    def commit(self, files):
        for name, content in files.items():
            target = self.root / name
            if content is None:
                target.unlink(missing_ok=True)
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(content, encoding="utf-8")
        self.git("add", "-A")
        self.git("-c", "user.name=t", "-c", "user.email=t@example.invalid",
                 "commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD").stdout.strip()

    def table(self, pin, rows=None):
        rows = self.BASE_ROWS if rows is None else rows
        lines = [f"| Scope at `{pin[:8]}` | Files | Physical lines | Delta | Reduction |",
                 "| --- | ---: | ---: | ---: | ---: |"]
        lines += [f"| {label} | {files} | {loc} | {delta} | {red} |"
                  for label, files, loc, delta, red in rows]
        return "\n".join(lines) + "\n"

    def write(self, pin, rows=None, declaration_pin=None, subtotal="measured"):
        decl = (declaration_pin or pin)[:8]
        if subtotal == "measured":
            subtotal = self.measured_subtotal(pin)
        text = ("# T\n\n"
            f"This scoreboard is consolidated at `{decl}`.\n\n"
            + table("| Row | 10 | 5 | 5 | 1 |\n")
            + f"\nThis refresh consolidates `origin/main` at revision `{decl}`.\n\n"
            + "| Consolidated area | Commit | Headline result |\n"
            + "| --- | --- | --- |\n"
            + f"| Current `origin/main` HEAD | `{decl}` (PR #1) | S |\n\n"
            + self.table(pin, rows))
        if subtotal is not None:
            text += (f"The audit follows {subtotal[0]} relocated sources "
                     f"({subtotal[1]:,} lines) into hosts now containing "
                     f"{subtotal[2]:,} lines.\n")
        self.path.write_text(text, encoding="utf-8")
        return self.path

    def measured_subtotal(self, pin):
        """The (count, source lines, head host lines) triple measured
        from the fixture baseline to `pin`, via the audit's own
        relocation records."""
        sys.path.insert(0, str(ROOT / "scripts"))
        import check_consolidation_loc as audit_mod
        moves = audit_mod.audit(self.base, pin, root=str(self.root))["relocated"]
        return (len(moves),
                sum(m["source_loc"] for m in moves.values()),
                sum(m["host_loc"][1] for m in moves.values()))

    def audit(self, pin=None, rows=None, declaration_pin=None, subtotal="measured"):
        self.write(pin or self.pin, rows, declaration_pin, subtotal)
        return cs.check_consolidation_audit(self.path, pin=(pin or self.pin)[:8],
                                       base=self.base[:8])

    def measured_rows(self, pin=None):
        """Table rows derived from the fixture's actual measurement
        (baseline -> pin), so only the subtotal under test can fail."""
        sys.path.insert(0, str(ROOT / "scripts"))
        import check_consolidation_loc as audit_mod
        measured = audit_mod.audit(self.base, pin or self.pin,
                                   root=str(self.root))
        labels = {label: (key, has_red) for label, key, has_red in cs.AUDIT_SCOPES}
        rows = []
        for label, _files, _loc, _delta, _red in self.BASE_ROWS:
            key, has_red = labels[label.replace("`", "")]
            m = measured[key]
            rows.append((label, f"{m['files'][0]} → {m['files'][1]}",
                         f"{m['loc'][0]:,} → {m['loc'][1]:,}",
                         f"{m['delta']:+d}".replace("-", "−"),
                         (f"{m['reduction_pct']:.6f}%".replace("-", "−")
                          if has_red else "100% externalized")))
        return rows

    def test_measured_table_passes_and_survives_main_advancing(self):
        # Build the table from the fixture's actual measurement
        # (baseline -> pin): the check must accept what the
        # measurement says, and keep accepting it after a later
        # commit changes solver lines past the pin.
        sys.path.insert(0, str(ROOT / "scripts"))
        import check_consolidation_loc as audit_mod
        measured = audit_mod.audit(self.base, self.pin, root=str(self.root))
        labels = {label: (key, has_red) for label, key, has_red in cs.AUDIT_SCOPES}
        rows = []
        for label, _files, _loc, _delta, _red in self.BASE_ROWS:
            key, has_red = labels[label.replace("`", "")]
            m = measured[key]
            rows.append((label, f"{m['files'][0]} → {m['files'][1]}",
                         f"{m['loc'][0]:,} → {m['loc'][1]:,}",
                         f"{m['delta']:+d}".replace("-", "−"),
                         (f"{m['reduction_pct']:.6f}%".replace("-", "−")
                          if has_red else "100% externalized")))
        self.assertEqual(self.audit(rows=rows), [])
        self.commit({"solver/Solver/Flow/SSA.lean": "y\n" * 99})
        self.assertEqual(self.audit(rows=rows), [])

    def test_tracked_table_passes_at_pin(self):
        # Derive the pin from the doc's own consolidation declarations
        # so this stays true when the ledger is refreshed to a new
        # origin/main revision.
        path = ROOT / "docs" / "whole-kernel-scoreboard.md"
        text = path.read_text(encoding="utf-8")
        declarations = cs.find_consolidation_declarations(text)
        self.assertTrue(declarations)
        pins = {sha for _form, sha, _lineno in declarations}
        self.assertEqual(len(pins), 1, declarations)
        self.assertEqual(cs.check_consolidation_audit(
            path, text, declarations[0][1]), [])

    def test_stale_count_fails_naming_row_and_field(self):
        rows = [r if r[0] != "Solver Lean" else
                ("Solver Lean", r[1], "94,199 → 89,352", r[3], r[4])
                for r in self.BASE_ROWS]
        # Measured on the fixture trees this differs too; the
        # diagnostic must name the row and the Physical lines field.
        errors = self.audit(rows=rows)
        self.assertTrue(any("Solver Lean" in e and "Physical lines" in e
                            for e in errors), errors)

    def test_stale_delta_and_percentage_fail(self):
        for idx, bad in ((3, "−4,847"), (4, "5.134875%")):
            rows = [r if r[0] != "Solver Lean" else
                    tuple(bad if i == idx else v for i, v in enumerate(r))
                    for r in self.BASE_ROWS]
            errors = self.audit(rows=rows)
            field = "Delta" if idx == 3 else "Reduction"
            self.assertTrue(any("Solver Lean" in e and field in e
                                for e in errors), (idx, errors))

    def test_missing_and_duplicate_scope_fail(self):
        errors = self.audit(rows=[r for r in self.BASE_ROWS
                                  if r[0] != "Solver Lean excluding eDieSeL"])
        self.assertTrue(any("missing" in e and "Solver Lean excluding eDieSeL" in e
                            for e in errors), errors)
        errors = self.audit(rows=self.BASE_ROWS + [self.BASE_ROWS[5]])
        self.assertTrue(any("exactly once" in e and "Solver Lean" in e
                            for e in errors), errors)

    def test_unrecognized_ninth_scope_fails_naming_label_and_line(self):
        # A syntactically valid extra row (the issue's example)
        # must not bypass measurement: the table holds exactly
        # the AUDIT_SCOPES labels, once each.
        rows = self.BASE_ROWS + [
            ("New shared checker savings", "22 → 1",
             "11,059 → 2,000", "−9,059", "81.915182%")]
        errors = self.audit(rows=rows)
        self.assertTrue(any("unrecognized" in e
                            and "New shared checker savings" in e
                            and "line " in e for e in errors), errors)
        self.assertTrue(any("exactly" in e for e in errors), errors)

    def test_unrecognized_scope_rejected_end_to_end(self):
        # The same ninth row through check_scoreboard(...,
        # require_ledger=True) on a canonical-layout fixture.
        # Reuse the consolidation fixture: its write() layout is
        # docs/ beside usecases/linux/, and check_scoreboard
        # measures the audit table through check_consolidation_audit.
        rows = self.BASE_ROWS + [
            ("New shared checker savings", "22 → 1",
             "11,059 → 2,000", "−9,059", "81.915182%")]
        self.write(self.pin, rows=rows)
        report = cs.check_scoreboard(self.path, require_ledger=True)
        self.assertFalse(report["ok"], report)
        self.assertTrue(any("unrecognized" in e
                            and "New shared checker savings" in e
                            for e in report["errors"]), report["errors"])

    def test_edsl_annotation_must_be_kept(self):
        rows = [r if r[0] != "Vendored eDieSeL" else
                ("Vendored eDieSeL", r[1], r[2], r[3], "100%")
                for r in self.BASE_ROWS]
        errors = self.audit(rows=rows)
        self.assertTrue(any("Vendored eDieSeL" in e and "100% externalized" in e
                            for e in errors), errors)

    def test_table_pin_must_match_declaration(self):
        self.write(self.pin, declaration_pin=self.base)
        errors = cs.check_consolidation_audit(self.path, pin=self.base[:8],
                                              base=self.base[:8])
        self.assertTrue(any("measured at" in e and "consolidation revision" in e
                            for e in errors), errors)

    def test_relocation_subtotal_passes_and_survives_main_advancing(self):
        # The fixture moves one 10-line source into a 12-line host;
        # the subtotal (1 / 10 / 12) must be accepted from the pin,
        # and stay accepted after a later commit grows the host.
        self.assertEqual(self.measured_subtotal(self.pin), (1, 10, 12))
        self.assertEqual(self.audit(rows=self.measured_rows()), [])
        self.commit({"solver/Solver/Certificate/LinkedBlock.lean": "x\n" * 99})
        self.assertEqual(self.audit(rows=self.measured_rows()), [])

    def test_stale_relocation_subtotal_fails_naming_field(self):
        # All eight table rows still match the measurement; only the
        # prose subtotal is stale, and each wrong field must fail
        # naming that field and the expected value.
        for bad, field, want in (((2, 10, 12), "relocated sources", "1"),
                                 ((1, 11, 12), "source lines", "10"),
                                 ((1, 10, 11), "host lines", "12")):
            with self.subTest(bad=bad):
                errors = self.audit(rows=self.measured_rows(), subtotal=bad)
                self.assertTrue(any("relocation subtotal" in e and field in e
                                    and f": {want}" in e for e in errors),
                                (bad, errors))

    def test_missing_relocation_subtotal_fails(self):
        errors = self.audit(rows=self.measured_rows(), subtotal=None)
        self.assertTrue(any("missing the relocation subtotal" in e
                            for e in errors), errors)

    def test_absent_table_fails(self):
        self.write(self.pin)
        self.path.write_text(self.path.read_text(encoding="utf-8")
                             .split("| Scope at")[0], encoding="utf-8")
        errors = cs.check_consolidation_audit(self.path, pin=self.pin[:8])
        self.assertTrue(any("no #1015 audit table" in e for e in errors), errors)


class RequireLedgerCanonical(unittest.TestCase):
    """End-to-end require_ledger on a canonical-layout fixture tree."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "docs").mkdir()
        (self.root / "usecases" / "linux").mkdir(parents=True)
        self.path = self.root / "docs" / "whole-kernel-scoreboard.md"
        self.report = self.root / "usecases" / "linux" / "SUBSYSTEM_REPORT.md"
        self.report.write_text(
            "334 PrivAsmTCB, 10,732 closed, superseded by 300 remaining "
            "PrivAsmTCB and 12,427 closed.\n", encoding="utf-8")

    def write_ledger(self, body):
        self.path.write_text(
            "# T\n\n"
            "This scoreboard is consolidated at `abc1234`.\n\n"
            + table("| Canonical sequential effects, inline assembly sites "
                    "| 22,069 | 21,769 | 15,818 | 12,427 |\n")
            + "\nThis refresh consolidates `origin/main` at revision "
              "`abc1234`.\n\n"
            "| Consolidated area | Commit | Headline result |\n"
            "| --- | --- | --- |\n"
            "| Current `origin/main` HEAD | `abc1234` (PR #1) | S |\n"
            + "\nCited `abc1234`.\n" + body, encoding="utf-8")
        return self.path

    def test_complete_canonical_ledger_passes(self):
        report = cs.check_scoreboard(self.write_ledger(
            LoopBoundSeries.ANCHOR), require_ledger=True)
        self.assertTrue(report["ok"], report["errors"])

    def test_missing_anchor_fails_end_to_end(self):
        report = cs.check_scoreboard(self.write_ledger(""), require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("exactly one" in e for e in report["errors"]),
                        report["errors"])

    def test_missing_supersession_notice_fails_end_to_end(self):
        self.report.write_text("334 PrivAsmTCB, 10,732 closed.\n", encoding="utf-8")
        report = cs.check_scoreboard(self.write_ledger(
            LoopBoundSeries.ANCHOR), require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("superseded" in e for e in report["errors"]),
                        report["errors"])

    def test_series_mixup_fails_end_to_end(self):
        report = cs.check_scoreboard(self.write_ledger(
            LoopBoundSeries.ANCHOR + LoopBoundSeries.SECTION
            + "**1,219** comparable combined.\n"), require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("series mixup" in e for e in report["errors"]),
                        report["errors"])

    def test_tracked_canonical_ledger_passes(self):
        report = cs.check_scoreboard(
            ROOT / "docs" / "whole-kernel-scoreboard.md", require_ledger=True)
        self.assertTrue(report["ok"], report["errors"])


class RequireLedger(unittest.TestCase):
    """--require-ledger: a canonical ledger needs rows and citations."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "scoreboard.md"

    def write(self, text):
        self.path.write_text(text, encoding="utf-8")
        return self.path

    def test_citation_only_fails_on_rows(self):
        report = cs.check_scoreboard(
            self.write("# T\n\nCited `abc1234`.\n"), require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("no metric rows" in e for e in report["errors"]),
                        report["errors"])
        self.assertFalse(any("no local commit citations" in e
                             for e in report["errors"]), report["errors"])

    def test_table_without_citations_fails_on_citations(self):
        report = cs.check_scoreboard(
            self.write("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n")),
            require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("no local commit citations" in e
                            for e in report["errors"]), report["errors"])
        self.assertFalse(any("no metric rows" in e for e in report["errors"]),
                         report["errors"])

    def test_empty_ledger_fails_on_both(self):
        report = cs.check_scoreboard(self.write("# T\n"), require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("no metric rows" in e for e in report["errors"]),
                        report["errors"])
        self.assertTrue(any("no local commit citations" in e
                            for e in report["errors"]), report["errors"])

    def test_complete_ledger_passes(self):
        report = cs.check_scoreboard(
            self.write("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n")
                       + "\nCited `abc1234`.\n"), require_ledger=True)
        self.assertTrue(report["ok"], report["errors"])

    def test_tracked_scoreboard_is_complete_ledger(self):
        report = cs.check_scoreboard(
            ROOT / "docs" / "whole-kernel-scoreboard.md", require_ledger=True)
        self.assertTrue(report["ok"], report["errors"])

    def test_main_exit_codes(self):
        self.assertEqual(cs.main(
            [str(self.write("# T\n\nCited `abc1234`.\n")), "--require-ledger"]), 1)
        self.assertEqual(cs.main(
            [str(self.write("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n")
                            + "\nCited `abc1234`.\n")), "--require-ledger"]), 0)


class ConsolidationRevision(unittest.TestCase):
    """The three consolidation declarations must name one commit.

    Builds a canonical-layout fixture inside a real repo so each
    declaration resolves (or not) against actual history; the
    two-commit repo makes a stale opening distinguishable from a
    current one. The metric table, loop-bound anchor, and
    supersession notice are all valid, so only the consolidation
    check can fail.
    """

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        subprocess.run(["git", "init", "-q", str(self.repo)], check=True)
        (self.repo / "f.txt").write_text("hi\n", encoding="utf-8")
        subprocess.run(["git", "-C", str(self.repo), "add", "."], check=True)
        subprocess.run(["git", "-C", str(self.repo), "-c", "user.name=t",
                        "-c", "user.email=t@example.invalid",
                        "commit", "-qm", "init"], check=True)
        self.first = subprocess.run(
            ["git", "-C", str(self.repo), "rev-parse", "HEAD"], check=True,
            capture_output=True, text=True).stdout.strip()
        (self.repo / "docs").mkdir()
        (self.repo / "usecases" / "linux").mkdir(parents=True)
        self.path = self.repo / "docs" / "whole-kernel-scoreboard.md"
        (self.repo / "usecases" / "linux" / "SUBSYSTEM_REPORT.md").write_text(
            "334 PrivAsmTCB, 10,732 closed, superseded by 300 remaining "
            "PrivAsmTCB and 12,427 closed.\n", encoding="utf-8")

    def make_second(self):
        (self.repo / "f.txt").write_text("v2\n", encoding="utf-8")
        subprocess.run(["git", "-C", str(self.repo), "add", "."], check=True)
        subprocess.run(["git", "-C", str(self.repo), "-c", "user.name=t",
                        "-c", "user.email=t@example.invalid",
                        "commit", "-qm", "second"], check=True)
        return subprocess.run(
            ["git", "-C", str(self.repo), "rev-parse", "HEAD"], check=True,
            capture_output=True, text=True).stdout.strip()

    def anchor(self):
        # The loop-bound anchor must cite a commit in this fixture
        # repo, or --require-git-ok fails for an unrelated reason.
        return ("| Inductive SSA loop bounds | `" + self.first[:8] +
                "` (PR #1) | 871 / 5,011 combined comparable; "
                "1,219 expanded |\n")

    def write(self, opening, refresh, row):
        self.path.write_text(
            "# Whole-kernel scoreboard\n\n"
            f"This scoreboard is consolidated at `{opening}` (PR #1, "
            "the current `origin/main` HEAD).\n\n"
            + table("| Canonical sequential effects, inline assembly sites "
                    "| 22,069 | 21,769 | 15,818 | 12,427 |\n")
            + "\n### Provenance refresh\n\n"
            f"This refresh consolidates `origin/main` at revision `{refresh}` "
            "(PR #1) as the provenance index.\n\n"
            "| Consolidated area | Commit | Headline result |\n"
            "| --- | --- | --- |\n"
            f"| Current `origin/main` HEAD (no count changed) | `{row}` "
            "(PR #1) | Snapshot |\n"
            + self.anchor(), encoding="utf-8")
        return self.path

    def check(self, opening, refresh, row):
        return cs.check_scoreboard(
            self.write(opening, refresh, row),
            check_git_flag=True, require_git_ok=True, require_ledger=True)

    def test_all_declarations_agree_passes(self):
        report = self.check(self.first[:8], self.first[:8], self.first[:8])
        self.assertTrue(report["ok"], report["errors"])

    def test_agreement_survives_main_advancing(self):
        # A snapshot at the first commit stays consistent after a
        # second commit lands on main: the check compares the
        # declarations to each other, never to HEAD.
        second = self.make_second()
        report = self.check(self.first[:8], self.first[:8], self.first[:8])
        self.assertTrue(report["ok"], report["errors"])
        self.assertNotEqual(second, self.first)

    def test_stale_opening_fails_naming_both(self):
        second = self.make_second()
        report = self.check(self.first[:8], second[:8], second[:8])
        self.assertFalse(report["ok"])
        self.assertTrue(any("contradictory consolidation revisions" in e
                            and f"`{self.first[:8]}`" in e
                            and f"`{second[:8]}`" in e for e in report["errors"]),
                        report["errors"])

    def test_stale_provenance_row_fails(self):
        second = self.make_second()
        report = self.check(second[:8], second[:8], self.first[:8])
        self.assertFalse(report["ok"])
        self.assertTrue(any("contradictory consolidation revisions" in e
                            and "Current `origin/main` HEAD row" in e
                            for e in report["errors"]), report["errors"])

    def test_different_abbreviation_lengths_agree(self):
        report = self.check(self.first[:7], self.first[:8], self.first[:12])
        self.assertTrue(report["ok"], report["errors"])

    def test_unknown_declaration_fails(self):
        report = self.check("0000000", self.first[:8], self.first[:8])
        self.assertFalse(report["ok"])
        self.assertTrue(any("does not resolve" in e and "`0000000`" in e
                            for e in report["errors"]), report["errors"])

    def test_missing_declaration_fails(self):
        # No provenance-refresh paragraph: only opening + row.
        self.path.write_text(
            "# T\n\n"
            f"This scoreboard is consolidated at `{self.first[:8]}`.\n\n"
            "| Consolidated area | Commit | Headline result |\n"
            "| --- | --- | --- |\n"
            f"| Current `origin/main` HEAD | `{self.first[:8]}` (PR #1) | S |\n",
            encoding="utf-8")
        report = cs.check_scoreboard(self.path, require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("missing consolidation provenance refresh"
                            in e for e in report["errors"]), report["errors"])

    def test_duplicate_declaration_fails(self):
        self.write(self.first[:8], self.first[:8], self.first[:8])
        with self.path.open("a", encoding="utf-8") as handle:
            handle.write(f"\nAlso consolidated at `{self.first[:8]}`.\n")
        report = cs.check_scoreboard(self.path, require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("ambiguous consolidation opening" in e
                            for e in report["errors"]), report["errors"])

    def test_declaration_in_fence_or_comment_does_not_count(self):
        second = self.make_second()
        self.write(self.first[:8], self.first[:8], self.first[:8])
        with self.path.open("a", encoding="utf-8") as handle:
            handle.write(f"\n```\nconsolidated at `{second[:8]}`\n```\n"
                         f"<!-- consolidated at `{second[:8]}` -->\n")
        report = cs.check_scoreboard(self.path, require_ledger=True)
        self.assertTrue(report["ok"], report["errors"])

    def test_find_declarations_reports_forms_and_lines(self):
        text = ("# T\n\nThis scoreboard is consolidated at `aaaa111`.\n\n"
                "This refresh consolidates `origin/main` at revision "
                "`bbbb222`.\n\n"
                "| Current `origin/main` HEAD (x) | `cccc333` (PR #1) | S |\n")
        self.assertEqual(cs.find_consolidation_declarations(text), [
            ("opening", "aaaa111", 3),
            ("provenance refresh", "bbbb222", 5),
            ("Current `origin/main` HEAD row", "cccc333", 7),
        ])

    def test_non_canonical_layout_is_exempt(self):
        plain = self.root / "scoreboard.md"
        plain.write_text("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n")
                         + "\nCited `abc1234`.\n", encoding="utf-8")
        report = cs.check_scoreboard(plain, require_ledger=True)
        self.assertTrue(report["ok"], report["errors"])
        self.assertFalse(any("consolidation" in e
                             for e in report["errors"]), report["errors"])

    def test_tracked_ledger_passes(self):
        report = cs.check_scoreboard(
            ROOT / "docs" / "whole-kernel-scoreboard.md",
            check_git_flag=True, require_git_ok=True, require_ledger=True)
        self.assertTrue(report["ok"], report["errors"])


class CheckScoreboard(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "scoreboard.md"

    def test_good_fixture(self):
        self.path.write_text("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n")
                             + "\n[ok](#t)\n", encoding="utf-8")
        report = cs.check_scoreboard(self.path)
        self.assertTrue(report["ok"])
        self.assertEqual((report["rows"], report["links"]), (1, 1))
        self.assertFalse(report["git"]["checked"])

    def test_bad_fixture_reports_every_problem(self):
        self.path.write_text("# T\n\n" + table("| Row | 1 | 2 | 1 | 1 |\n")
                             + "\n[broken](nope.md)\n", encoding="utf-8")
        report = cs.check_scoreboard(self.path)
        self.assertFalse(report["ok"])
        self.assertEqual(len(report["errors"]), 2)

    def test_missing_file(self):
        report = cs.check_scoreboard(self.path.parent / "absent.md")
        self.assertFalse(report["ok"])

    def test_main_json_and_exit_codes(self):
        self.path.write_text("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n"),
                             encoding="utf-8")
        self.assertEqual(cs.main([str(self.path), "--json"]), 0)
        self.path.write_text("# T\n\n" + table("| Row | 1 | 2 | 1 | 1 |\n"),
                             encoding="utf-8")
        self.assertEqual(cs.main([str(self.path), "--json"]), 1)


if __name__ == "__main__":
    unittest.main()
