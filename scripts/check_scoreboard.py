#!/usr/bin/env python3
"""Validate `docs/whole-kernel-scoreboard.md` for consistency.

Checks, in one pass:

* every relative markdown link resolves to an existing file, and a
  `#anchor` resolves to a heading in that file (GitHub slug rules);
* every table whose header is
  ``Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty``
  parses as integers and satisfies
  ``Extracted >= LocallyCertified >= ConditionallyMachineVerified >= ClosedForProperty >= 0``;
* with ``--check-git``, every abbreviated commit id (7-12 lowercase hex
  characters in backticks) exists in the repository's git history.

64-hex values are SHA-256 digests and 40-hex values are full upstream
ids; both are provenance metadata only and are never resolved locally.
Without ``--check-git`` git is not consulted at all, so the check is
safe on shallow clones and outside a checkout. ``--require-git-ok``
implies ``--check-git`` and fails whenever the git status is not
``ok`` (for example, skipped on a shallow clone), so CI can require
verifiable history instead of accepting a skipped check.
* ``--require-ledger`` additionally requires the canonical ledger to
  contain at least one parsed metric row and at least one recognized
  local commit citation, with a distinct diagnostic for each missing
  part, so an empty, citation-only, or table-only file cannot pass.
* The inductive SSA loop-bound counts are kept on two separate series:
  the comparable series (internal-body plus caller-only) and the
  expanded series (all inductive receipts). A sentence that attaches
  the expanded total to the word ``comparable`` (or the comparable
  total to ``expanded``) is a series mixup and fails. When the
  canonical ledger is checked, the companion
  ``usecases/linux/SUBSYSTEM_REPORT.md`` must mark its superseded
  inline-assembly totals (334 ``PrivAsmTCB`` / 10,732 closed) as
  superseded by the ledger's current ``PrivAsmTCB`` / closed counts;
  a silent mismatch fails.

Usage: python3 scripts/check_scoreboard.py [--json] [--check-git] [--require-git-ok] [--require-ledger] [path]
Exit status is 0 when the scoreboard is consistent, 1 otherwise.
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_PATH = ROOT / "docs" / "whole-kernel-scoreboard.md"
METRICS = ("Extracted", "LocallyCertified",
           "ConditionallyMachineVerified", "ClosedForProperty")

LINK_RE = re.compile(r"\[[^\]]*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
HEADING_RE = re.compile(r"^(#{1,6})\s+(.*?)\s*#*\s*$")
FENCE_RE = re.compile(r"^\s*```")
# Abbreviated local commit ids only. 64-hex digests and 40-hex upstream
# ids are deliberately excluded (see module docstring).
SHA_RE = re.compile(r"`([0-9a-f]{7,12})`")
# Loop-bound series guard. The canonical pair is anchored by the
# provenance table row: `| Inductive SSA loop bounds | ... | <comparable>
# / <denominator> combined comparable; <expanded> expanded |`. The
# comparable total is internal-body plus caller-only ("direct")
# receipts; the expanded total adds returning receipts. Prose that
# labels the anchored expanded total "comparable" (or the comparable
# total "expanded") swaps the series while keeping every number
# plausible, so the guard keys on the anchored pair, not on either
# value alone.
PROVENANCE_PAIR_RE = re.compile(
    r"Inductive SSA loop bounds.*?(\d[\d,]*)\s*/\s*\d[\d,]*\s+combined comparable;\s*(\d[\d,]*)\s+expanded",
    re.IGNORECASE)
# A number immediately followed by the series label, with an optional
# percentage in between: "871 (17.38%)" comparable / "1,219 expanded".
SERIES_LABEL_RE = re.compile(
    r"(\d[\d,]*)\s*(?:\([\d.]+%\))?\s*\*?\*?\s*(comparable|expanded)\b",
    re.IGNORECASE)
NUMBER_RE = re.compile(r"^\d[\d,]*$")


def prose_lines(text):
    """Yield (lineno, line) outside fenced code blocks."""
    in_fence = False
    for lineno, line in enumerate(text.splitlines(), 1):
        if FENCE_RE.match(line):
            in_fence = not in_fence
            continue
        if not in_fence:
            yield lineno, line


def github_slug(heading):
    """GitHub-style anchor slug for a heading."""
    slug = re.sub(r"[^\w\s-]", "", heading.strip().lower())
    return re.sub(r"\s+", "-", slug)


def heading_slugs(path):
    """Set of anchor slugs for the headings in a markdown file."""
    try:
        text = Path(path).read_text(encoding="utf-8")
    except OSError:
        return set()
    slugs, seen = set(), {}
    for _, line in prose_lines(text):
        m = HEADING_RE.match(line)
        if not m:
            continue
        base = github_slug(m.group(2))
        if base in seen:
            seen[base] += 1
            slugs.add(f"{base}-{seen[base]}")
        else:
            seen[base] = 0
            slugs.add(base)
    return slugs


def parse_number(cell):
    """Parse a metric cell: a plain integer, or `[32 guarded](...)` style."""
    cell = cell.strip()
    link = re.match(r"\[([^\]]*)\]\([^)]*\)", cell)
    if link:
        cell = link.group(1).strip()
    token = cell.split()[0] if cell.split() else ""
    if not NUMBER_RE.match(token):
        raise ValueError(f"not a non-negative integer: {cell!r}")
    return int(token.replace(",", ""))


def _cells(row):
    return [c.strip() for c in row.strip().strip("|").split("|")]


def check_rows(text):
    """Check every four-metric table in the scoreboard text.

    Returns (rows, errors) where rows is a list of dicts with the
    table, line, label and the four parsed counts.
    """
    lines = list(prose_lines(text))
    rows, errors = [], []
    i = 0
    while i < len(lines):
        lineno, line = lines[i]
        if line.startswith("|") and len(_cells(line)) == 5 \
                and [c.strip() for c in _cells(line)[1:]] == list(METRICS):
            # Header found; the next line must be a separator row.
            if i + 1 >= len(lines) or "---" not in lines[i + 1][1]:
                errors.append(f"line {lineno}: metric table header without separator row")
                i += 1
                continue
            j = i + 2
            while j < len(lines) and lines[j][1].startswith("|"):
                rno, rline = lines[j]
                cells = _cells(rline)
                if len(cells) != 5:
                    errors.append(f"line {rno}: expected 5 cells, got {len(cells)}")
                else:
                    try:
                        values = [parse_number(c) for c in cells[1:]]
                    except ValueError as exc:
                        errors.append(f"line {rno}: {exc}")
                    else:
                        if not values[0] >= values[1] >= values[2] >= values[3] >= 0:
                            errors.append(
                                f"line {rno}: monotonicity violated: "
                                + " >= ".join(f"{name}={v}" for name, v in zip(METRICS, values)))
                        rows.append({"line": rno, "label": cells[0],
                                     **dict(zip(METRICS, values))})
                j += 1
            i = j
        else:
            i += 1
    return rows, errors


def check_links(path):
    """Check relative inline links in a markdown file.

    Returns (links, errors); links counts checked relative links.
    External URLs, mailto links and empty targets are ignored.
    """
    path = Path(path)
    text = path.read_text(encoding="utf-8")
    base_dir = path.parent
    slug_cache = {}
    links, errors = 0, []
    for lineno, line in prose_lines(text):
        for m in LINK_RE.finditer(line):
            target = unquote(m.group(1))
            if not target or "://" in target or target.startswith("mailto:"):
                continue
            if target.startswith("#"):
                dest, anchor = path, target[1:]
            else:
                file_part, _, anchor = target.partition("#")
                dest = (base_dir / file_part).resolve() \
                    if file_part else path
            links += 1
            if not dest.is_file():
                errors.append(f"line {lineno}: broken link: {m.group(1)} "
                              f"(no such file: {dest})")
                continue
            if anchor and dest.suffix == ".md":
                if dest not in slug_cache:
                    slug_cache[dest] = heading_slugs(dest)
                if anchor not in slug_cache[dest]:
                    errors.append(f"line {lineno}: broken anchor: {m.group(1)} "
                                  f"(no heading {anchor!r} in {dest.name})")
    return links, errors


def find_shas(text):
    """Abbreviated commit ids cited in backticks, in first-seen order."""
    return list(dict.fromkeys(SHA_RE.findall(text)))


def check_git(path, shas):
    """Verify abbreviated SHAs against git history.

    Returns (status, errors) with status one of "ok", "skipped" or
    "failed". Skipped (never an error) when git is unavailable, the
    file is not in a repository, or the clone is shallow.
    """
    if not shas:
        return "ok", []
    def run(*args):
        return subprocess.run(["git", "-C", str(path.parent), *args],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True)
    try:
        probe = run("rev-parse", "--git-dir")
    except OSError:
        return "skipped", []
    if probe.returncode != 0:
        return "skipped", []
    shallow = run("rev-parse", "--is-shallow-repository")
    if shallow.returncode == 0 and shallow.stdout.strip() == "true":
        return "skipped", []
    missing = []
    for sha in shas:
        if run("cat-file", "-e", f"{sha}^{{commit}}").returncode != 0:
            missing.append(sha)
    if missing:
        return "failed", [f"commit not in git history: {sha}" for sha in missing]
    return "ok", []


def check_loop_bound_series(text):
    """Reject a comparable/expanded series mixup in loop-bound prose.

    The provenance table anchors the current pair (for example
    ``871 / 5,011 combined comparable; 1,219 expanded``). Every other
    prose mention of one of those two totals must carry its own
    series' label: labeling the expanded total ``comparable`` -- or
    the comparable total ``expanded`` -- swaps the series while
    keeping every individual number plausible. Without an anchored
    pair (a fixture with no provenance row) there is nothing to
    contradict, so the check passes.
    """
    anchor = PROVENANCE_PAIR_RE.search(text)
    if not anchor:
        return []
    comparable_total, expanded_total = (
        anchor.group(1).replace(",", ""), anchor.group(2).replace(",", ""))
    if comparable_total == expanded_total:
        return []
    errors = []
    for lineno, line in prose_lines(text):
        for match in SERIES_LABEL_RE.finditer(line):
            value, label = match.group(1).replace(",", ""), match.group(2).lower()
            if value == expanded_total and label == "comparable":
                errors.append(
                    f"line {lineno}: loop-bound series mixup: expanded total "
                    f"{match.group(1)} labeled comparable (comparable total "
                    f"is {anchor.group(1)})")
            elif value == comparable_total and label == "expanded":
                errors.append(
                    f"line {lineno}: loop-bound series mixup: comparable total "
                    f"{match.group(1)} labeled expanded (expanded total "
                    f"is {anchor.group(2)})")
    return errors


def check_subsystem_consistency(path):
    """Check SUBSYSTEM_REPORT.md against the ledger's current totals.

    The companion report is a historical baseline: its 334
    ``PrivAsmTCB`` / 10,732 closed totals are superseded by the
    ledger's current inventory (300 remaining ``PrivAsmTCB`` sites,
    12,427 closed). The report may keep the old numbers, but it must
    say so -- a silent presentation of the superseded totals as
    current is the staleness this check rejects.
    """
    path = Path(path)
    report_path = path.parent.parent / "usecases" / "linux" / "SUBSYSTEM_REPORT.md"
    try:
        report = report_path.read_text(encoding="utf-8")
    except OSError:
        return []  # no companion report in this tree; nothing to reconcile
    if "10,732" not in report:
        return []  # old totals already retired; nothing stale to mark
    if "superseded" in report.lower():
        return []
    return [f"{report_path}: presents superseded inline-assembly totals "
            "(334 PrivAsmTCB / 10,732 closed) without marking them "
            "superseded by the ledger's current totals"]


def check_scoreboard(path, check_git_flag=False, require_git_ok=False,
                     require_ledger=False):
    """Run all checks; return a JSON-serialisable report dict.

    With ``require_git_ok``, a git status other than ``ok`` (such as
    ``skipped`` on a shallow clone) is itself an error. With
    ``require_ledger``, at least one parsed metric row and at least
    one recognized local commit citation are required.
    """
    path = Path(path)
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        return {"path": str(path), "ok": False, "rows": 0, "links": 0,
                "errors": [f"cannot read {path}: {exc}"], "warnings": [],
                "git": {"checked": False, "status": "skipped", "shas": []}}
    rows, row_errors = check_rows(text)
    links, link_errors = check_links(path)
    errors = row_errors + link_errors + check_loop_bound_series(text)
    if require_ledger:
        errors += check_subsystem_consistency(path)
    git = {"checked": check_git_flag, "status": "skipped",
           "shas": find_shas(text)}
    if check_git_flag:
        git["status"], git_errors = check_git(path, git["shas"])
        errors += git_errors
    if require_git_ok and git["status"] != "ok":
        errors.append(f"git check status is {git['status']!r}, expected 'ok' "
                      "(full history required)")
    if require_ledger:
        if not rows:
            errors.append("no metric rows found: canonical ledger requires "
                          "at least one parsed metric table row")
        if not git["shas"]:
            errors.append("no local commit citations found: canonical ledger "
                          "requires at least one abbreviated commit id in backticks")
    return {"path": str(path), "ok": not errors, "rows": len(rows),
            "links": links, "errors": errors, "warnings": [],
            "git": git}


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Check whole-kernel scoreboard links and coverage monotonicity.")
    parser.add_argument("path", nargs="?", default=str(DEFAULT_PATH),
                        help="scoreboard markdown file (default: %(default)s)")
    parser.add_argument("--json", action="store_true",
                        help="emit the report as JSON only")
    parser.add_argument("--check-git", action="store_true",
                        help="also verify abbreviated commit ids in git history "
                             "(skipped on shallow clones / outside a repo)")
    parser.add_argument("--require-git-ok", action="store_true",
                        help="implies --check-git and fail unless the git "
                             "status is 'ok' (a shallow/offline skip fails)")
    parser.add_argument("--require-ledger", action="store_true",
                        help="require at least one parsed metric row and one "
                             "recognized local commit citation")
    args = parser.parse_args(argv)

    report = check_scoreboard(args.path,
                              check_git_flag=args.check_git or args.require_git_ok,
                              require_git_ok=args.require_git_ok,
                              require_ledger=args.require_ledger)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        for error in report["errors"]:
            print(f"check_scoreboard: {error}", file=sys.stderr)
        git = report["git"]
        git_note = f", git: {git['status']} ({len(git['shas'])} ids)" \
            if git["checked"] else ""
        verdict = "PASSED" if report["ok"] else "FAILED"
        print(f"check_scoreboard {verdict}: {report['rows']} metric rows, "
              f"{report['links']} relative links checked{git_note} "
              f"({report['path']})")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
