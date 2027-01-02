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
  characters in backticks) exists in the repository's git history, and
  every explicit provenance edge `` `prerequisite` → `producer` `` (the
  only ordering notation the ledger recognizes) names a prerequisite
  that is a strict ancestor of its producer. Ordinary prose such as
  "building on" or "supersedes" creates no edge, and a later fix cited
  after a producer is not required to precede it.

64-hex values are SHA-256 digests and 40-hex values are full upstream
ids; both are provenance metadata only and are never resolved locally.
Without ``--check-git`` git is not consulted at all, so the check is
safe on shallow clones and outside a checkout. ``--require-git-ok``
implies ``--check-git`` and fails whenever the git status is not
``ok`` (for example, skipped on a shallow clone), so CI can require
verifiable history instead of accepting a skipped check.
``--require-ledger`` additionally requires the canonical ledger to
contain at least one parsed metric row and at least one recognized
local commit citation, with a distinct diagnostic for each missing
part, so an empty, citation-only, or table-only file cannot pass.
For a canonical ledger (one located at ``docs/whole-kernel-scoreboard.md``
in a tree with ``usecases/linux/SUBSYSTEM_REPORT.md``), it also
requires exactly one recognized inductive SSA loop-bound provenance
anchor, validates the companion report's supersession notice
against the ledger's current inline-assembly totals, requires the
three consolidation declarations (opening, Provenance refresh, and
the ``Current `origin/main` HEAD`` provenance row) to resolve to the
same commit, cross-checks the report's
``ConditionallyMachineVerified`` ``Current`` value against the
ledger's canonical sequential-effects row, and validates the #1015
source-line audit table against a fresh measurement from the
baseline `ddef730c` to the agreed consolidation revision (not the
moving HEAD): all eight scopes exactly once, with matching file
counts, physical lines, signed deltas and reduction percentages, the
vendored eDieSeL row keeping its `100% externalized` annotation, and
the prose relocation subtotal (relocated-source count, source lines
and head host lines) matching the relocation records measured from
the same baseline to the same pin.
A non-canonical layout is
a fixture: the anchor, supersession, companion-report, and
consolidation checks do not apply to it, and that exemption is
stated in the diagnostic-free path
rather than silently disabling the checks.

The loop-bound counts live on two separate series: the comparable
series (internal-body plus caller-only receipts) and the expanded
series (all inductive receipts). A sentence attaching the expanded
total to the word ``comparable`` (or the comparable total to
``expanded``) is a series mixup and fails. Anchors and series labels
are parsed from prose outside fenced code only; the supported forms
are a number immediately followed by the label (with an optional
``(NN.NN%)`` between), a label immediately followed by the number,
and a number and label split across a line break. The series check
is scoped to the ``Inductive SSA loop bounds`` section.

The two callee-sweep rows (write exclusion and step bounds with callee
execution) are also cross-checked against their detailed sections: each
section's ``On `<sha>`, <count> functions with direct calls`` statement
must name the same producer and the same closed count as its metric
row, so a section citing a different (but resolvable) commit or a
stale count fails. Other ``On `<sha>``` citations in those sections
(e.g. the distinct conditional template run) are not producers and
are left alone.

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
# Fenced code blocks (CommonMark): a run of 3+ backticks or tildes, up to
# 3 leading spaces, optionally followed by an info string. A closer must
# use the same character and a run at least as long as the opener, and
# (for backticks) carry no info string.
FENCE_OPEN_RE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
# Abbreviated local commit ids only. 64-hex digests and 40-hex upstream
# ids are deliberately excluded (see module docstring).
SHA_RE = re.compile(r"`([0-9a-f]{7,12})`")
# Explicit provenance edges only: `prerequisite` → `producer`. The arrow
# (unicode or ASCII) is the sole ordering notation; prose never creates
# an edge. An edge inside a fenced code block is documentation, not a
# claim, so edge scanning uses prose_lines().
EDGE_RE = re.compile(r"`([0-9a-f]{7,12})`\s*(?:→|->)\s*`([0-9a-f]{7,12})`")
NUMBER_RE = re.compile(r"^\d[\d,]*$")
# Inductive SSA loop-bound provenance anchor, in the provenance table:
# ``| Inductive SSA loop bounds | <sha> (PR #N) | <comparable> /
# <denominator> combined comparable; <expanded> expanded |``. The
# canonical ledger must carry exactly one such row; fixtures are
# exempt (see check_loop_bound_series). Matching is on the joined
# prose stream, so a row wrapped across lines still anchors.
LOOP_ANCHOR_RE = re.compile(
    r"Inductive SSA loop bounds.*?(\d[\d,]*)\s*/\s*(\d[\d,]*)\s+combined"
    r"\s+comparable;\s*(\d[\d,]*)\s+expanded", re.IGNORECASE | re.DOTALL)
# Series labels in prose, number-first or label-first, with an
# optional percentage between number and label. The trailing
# ``\b`` keeps "comparable" from matching "comparably"; the
# label-first form requires the number to follow directly.
SERIES_NUMBER_FIRST_RE = re.compile(
    r"(\d[\d,]*)\s*(?:\([\d.]+%\))?\s*\*?\*?\s*(comparable|expanded)\b",
    re.IGNORECASE)
SERIES_LABEL_FIRST_RE = re.compile(
    r"\b(comparable|expanded)\s+(?:total\s+)?(\d[\d,]*)\b", re.IGNORECASE)
# Inline-assembly inventory row in the main metric table: the
# remaining PrivAsmTCB count is Extracted minus LocallyCertified,
# and the closed count is ClosedForProperty.
INLINE_ASM_LABEL = "Canonical sequential effects"
HISTORICAL_PRIV_ASM_TCB = 334
HISTORICAL_INLINE_ASM_CLOSED = "10,732"
# The one consolidation revision, published three ways: the opening
# "consolidated at `X`", the Provenance refresh "consolidates
# `origin/main` at revision `X`", and the provenance table's
# "Current `origin/main` HEAD" row (commit cell). The current doc
# keeps all three at the same commit; a check that only resolves
# each id in history accepts a ledger whose declarations disagree.
# The row form captures the label and the next backticked id on the
# same table row.
CONSOLIDATION_OPENING_RE = re.compile(r"consolidated at `([0-9a-f]{7,12})`",
                                      re.IGNORECASE)
CONSOLIDATION_REFRESH_RE = re.compile(
    r"consolidates\s+`origin/main`\s+at revision `([0-9a-f]{7,12})`",
    re.IGNORECASE)
CONSOLIDATION_ROW_RE = re.compile(
    r"Current `origin/main` HEAD[^\n|]*\|\s*`([0-9a-f]{7,12})`")
# The #1015 audit table: one row per measured scope. Row labels are
# matched after normalising backticked path fragments, so a label
# wrapped in a link or a backtick does not hide a scope. The eighth
# scope (vendored eDieSeL) carries the annotation `100% externalized`
# in place of a reduction percentage.
AUDIT_HEADER_RE = re.compile(
    r"^\|\s*Scope at `([0-9a-f]{7,12})`\s*\|\s*Files\s*\|\s*Physical lines"
    r"\s*\|\s*Delta\s*\|\s*Reduction\s*\|$")
AUDIT_DELTA_RE = re.compile(r"^(?:([+−-])|(\+))?(\d[\d,]*)$")
# (label, key in check_consolidation_loc.compare, has_reduction)
AUDIT_SCOPES = (
    ("Direct EndToEnd/*.lean", "end_to_end", True),
    ("Recursive Linked*.lean", "linked_lean", True),
    ("Linked with ISA bridge and Python", "linked_with_python", True),
    ("Original eight with hosts, Lean", "original_eight_lean_with_hosts", True),
    ("Original eight with hosts and Python", "original_eight_with_hosts", True),
    ("Solver Lean", "solver_lean", True),
    ("Vendored eDieSeL", "edsl", False),
    ("Solver Lean excluding eDieSeL", "solver_ex_edsl", True),
)
AUDIT_BASE_RE = "ddef730c"
# Prose subtotal under the #1015 audit table: the audit follows N
# relocated sources (S lines) into hosts now containing H lines.
# Validated against the `relocations` records measured from the same
# baseline to the agreed consolidation revision.
RELOCATION_SUBTOTAL_RE = re.compile(
    r"follows\s+(\d[\d,]*)\s+relocated\s+sources\s*\((\d[\d,]*)\s+lines\)"
    r"\s+into\s+hosts\s+now\s+containing\s+(\d[\d,]*)\s+lines",
    re.IGNORECASE)


def _fence_run(line):
    """(char, length) if `line` is a fence delimiter, else None.

    The info string is stripped; for a backtick fence it must be
    space-free in the delimiter itself (a closing backtick fence may
    not carry one -- enforced by the caller).
    """
    match = FENCE_OPEN_RE.match(line)
    if not match:
        return None
    info = match.group(2).strip()
    if match.group(1)[0] == "`" and "`" in info:
        return None  # a backtick info string may not contain backticks
    return match.group(1)[0], len(match.group(1)), info


def _strip_html_comments(line, in_comment):
    """Strip HTML comment text from one line; return (visible, still_inside).

    Comments may open and close on the same line, span lines, and
    re-open after a close on the same line. A `<!--` inside a comment
    is just comment text (HTML comments do not nest). An unterminated
    comment swallows the rest of the line and every following line
    until a `-->` appears.
    """
    out = []
    i = 0
    while i < len(line):
        if in_comment:
            end = line.find("-->", i)
            if end == -1:
                return "".join(out), True
            i = end + 3
            in_comment = False
        else:
            start = line.find("<!--", i)
            if start == -1:
                out.append(line[i:])
                break
            out.append(line[i:start])
            i = start + 4
            in_comment = True
    return "".join(out), in_comment


def prose_lines(text):
    """Yield (lineno, line) outside fenced code blocks and HTML comments.

    Lines fully inside an HTML comment are dropped; a line carrying
    visible text next to an inline comment yields only the visible
    part, keeping its original line number. A line that becomes empty
    after stripping is still yielded (as ``""``) so downstream
    line-based state stays aligned.
    """
    fence = None  # (char, length) of the opening delimiter
    in_comment = False
    for lineno, line in enumerate(text.splitlines(), 1):
        if fence is None:
            # Strip comments first: a fence marker inside a comment is
            # comment text, not a fence delimiter.
            visible, in_comment = _strip_html_comments(line, in_comment)
            run = _fence_run(visible)
            if run is not None:
                fence = run[:2]
                continue
            yield lineno, visible
            continue
        # Inside a fence: only a matching closer ends it. The raw line
        # is tested, never comment-stripped: a closer-looking line
        # inside a comment nested in a fence is still fence content.
        run = _fence_run(line)
        if run is not None and run[0] == fence[0] and run[1] >= fence[1] \
                and not run[2]:
            fence = None
        # Fence lines and contents are never prose.
        continue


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
    """Abbreviated commit ids cited in backticks, in first-seen order.

    Fenced examples and HTML comments are not prose, so ids appearing
    only there are not published citations.
    """
    return list(dict.fromkeys(
        SHA_RE.findall("\n".join(line for _lineno, line in prose_lines(text)))))


def find_edges(text):
    """Explicit provenance edges ``(prerequisite, producer)`` in the prose.

    Only the `` `prerequisite` → `producer` `` notation declares an edge;
    prose such as "building on" or "supersedes" is deliberately ignored.
    Duplicate edges are reported once, in first-seen order.
    """
    edges = []
    for _lineno, line in prose_lines(text):
        for match in EDGE_RE.finditer(line):
            edge = (match.group(1), match.group(2))
            if edge not in edges:
                edges.append(edge)
    return edges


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
    # Explicit provenance edges: each prerequisite must be a strict
    # ancestor of its producer in full history. Existence alone is not
    # enough -- a later fix cited as a prerequisite would otherwise pass.
    # Unknown endpoints are already reported above; skip them here.
    known = set(shas) - set(missing)
    try:
        text = path.read_text(encoding="utf-8")
    except OSError:
        return "ok", []  # existence-only callers may pass a bare path
    # Resolve each abbreviation to its full commit id once: distinct
    # spellings of one commit (e.g. 7- vs 8-character prefixes) are the
    # same identity, and git treats a commit as its own ancestor, so
    # the strict-ancestor test below must compare identities first.
    resolved = {}
    for sha in known:
        full = run("rev-parse", f"{sha}^{{commit}}")
        if full.returncode == 0 and full.stdout.strip():
            resolved[sha] = full.stdout.strip()
    bad = []
    for prerequisite, producer in find_edges(text):
        if prerequisite not in known or producer not in known:
            continue
        if prerequisite in resolved and producer in resolved:
            if resolved[prerequisite] == resolved[producer]:
                bad.append((prerequisite, producer))
                continue
            ancestor = run("merge-base", "--is-ancestor",
                           resolved[prerequisite], resolved[producer])
        else:
            if prerequisite == producer:
                bad.append((prerequisite, producer))
                continue
            ancestor = run("merge-base", "--is-ancestor", prerequisite, producer)
        if ancestor.returncode != 0:
            bad.append((prerequisite, producer))
    if bad:
        return "failed", [
            f"provenance edge: `{prereq}` is not a strict ancestor of "
            f"`{producer}` (claimed as a prerequisite)" for prereq, producer in bad]
    return "ok", []


def _prose_text(text):
    """Prose outside fenced code, joined with newlines (anchors may wrap)."""
    return "\n".join(line for _lineno, line in prose_lines(text))


def find_loop_anchor(text):
    """The (comparable, denominator, expanded) pair from the anchor, or None.

    Returns ``(match, (comparable, expanded))`` with the two totals as
    strings, or ``None`` when no recognized anchor is present. A
    fixture without a provenance table has no anchor to contradict,
    so callers outside canonical-ledger mode treat that as passing.
    """
    match = LOOP_ANCHOR_RE.search(_prose_text(text))
    if not match:
        return None
    return match, (match.group(1), match.group(3))


def _series_mentions(prose):
    """Yield ``(number, label, lineno)`` for every series-labelled number.

    Number-first and label-first forms are both recognized, and a
    number and label split across a line break still counts: the
    joined prose stream is scanned with ``\\s+`` between tokens, and
    the line number is the line on which the match starts.
    """
    lines = prose.splitlines()
    offsets, pos = [], 0
    for line in lines:
        offsets.append(pos)
        pos += len(line) + 1
    mentions = []
    for pattern, number_first in (
            (SERIES_NUMBER_FIRST_RE, True), (SERIES_LABEL_FIRST_RE, False)):
        for match in pattern.finditer(prose):
            if number_first:
                number, label = match.group(1), match.group(2)
            else:
                label, number = match.group(1), match.group(2)
            lineno = next(
                (i + 1 for i, start in enumerate(offsets)
                 if start <= match.start() < (offsets[i + 1] if i + 1 < len(offsets) else len(prose))),
                1)
            mentions.append((number, label.lower(), lineno))
    return mentions


def check_loop_bound_series(text):
    """Reject a comparable/expanded series mixup in loop-bound prose.

    The provenance table anchors the current pair (for example
    ``871 / 5,011 combined comparable; 1,219 expanded``). Every other
    prose mention of one of those two totals must carry its own
    series' label: labeling the expanded total ``comparable`` -- or
    the comparable total ``expanded`` -- swaps the series while
    keeping every individual number plausible. The check is scoped
    to the ``Inductive SSA loop bounds`` section, and fenced code is
    not prose. Without an anchored pair there is nothing to
    contradict, so the check passes (canonical ledgers require the
    anchor separately, in :func:`check_loop_bound_anchor`).
    """
    anchor = find_loop_anchor(text)
    if not anchor:
        return []
    _match, (comparable_total, expanded_total) = anchor
    if comparable_total.replace(",", "") == expanded_total.replace(",", ""):
        return []
    lines = list(prose_lines(text))
    start = next(
        (i for i, (_n, line) in enumerate(lines)
         if line.lstrip().startswith("#### Inductive SSA loop bounds")), None)
    if start is None:
        return []
    section = "\n".join(line for _n, line in lines[start:])
    errors = []
    for number, label, lineno in _series_mentions(section):
        if number.replace(",", "") == expanded_total.replace(",", "") \
                and label == "comparable":
            errors.append(
                f"line {lineno}: loop-bound series mixup: expanded total "
                f"{number} labeled comparable (comparable total "
                f"is {comparable_total})")
        elif number.replace(",", "") == comparable_total.replace(",", "") \
                and label == "expanded":
            errors.append(
                f"line {lineno}: loop-bound series mixup: comparable total "
                f"{number} labeled expanded (expanded total "
                f"is {expanded_total})")
    return errors


def check_loop_bound_anchor(text):
    """Canonical ledgers require exactly one loop-bound provenance anchor.

    A missing anchor previously passed silently, which let a ledger
    lose its loop-bound provenance without failing. Duplicates are
    ambiguous about which pair is current, so they fail too.
    """
    matches = list(LOOP_ANCHOR_RE.finditer(_prose_text(text)))
    if not matches:
        return ["no Inductive SSA loop bounds provenance anchor: canonical "
                "ledger requires exactly one `| Inductive SSA loop bounds | "
                "... | <comparable> / <denominator> combined comparable; "
                "<expanded> expanded |` row"]
    if len(matches) > 1:
        return [f"{len(matches)} Inductive SSA loop bounds provenance "
                "anchors: canonical ledger requires exactly one"]
    return []


# Callee-sweep producer agreement. The metric table names the commit
# that produced each callee-sweep result; the detailed sections restate
# the same producer and closed count ("On `<sha>`, <count> functions
# with direct calls"). The two must agree: resolving both ids in git
# history does not show they identify the same sweep. A section's other
# `On `<sha>`...` citations (the conditional template run, etc.) do
# not state "<count> functions with direct calls" and are not treated
# as producer statements.
CALLEE_SWEEP_PRODUCERS = (
    "Write exclusion with callee execution",
    "Step bound with callee execution",
)
# The count must belong to the citation that opens the clause: no
# second backticked citation may intervene between the producer sha
# and the count, so "On `X` ... while on `Y` ... <count> functions
# with direct calls are closed" binds the count to `Y`, not `X`.
CALLEE_SWEEP_STATEMENT_RE = re.compile(
    r"On `([0-9a-f]{7,12})`(?:\s*\(#\d+\))?[^.\n`]*?"
    r"(\d[\d,]*)\s+functions with direct calls\s+are closed", re.IGNORECASE)


def _section_by_anchor(lines, anchor):
    """Prose lines of the unique heading whose GitHub slug is `anchor`.

    Resolves by anchor, not literal heading text, so a heading edit
    that preserves the slug (e.g. adding `!`) does not orphan the
    section. Returns (section, duplicates): section is None when the
    anchor is absent, and duplicates counts extra headings with the
    same slug.
    """
    matches = []
    for i, (_n, line) in enumerate(lines):
        m = HEADING_RE.match(line)
        if m and github_slug(m.group(2)) == anchor:
            matches.append(i)
    if not matches:
        return None, 0
    start = matches[0]
    level = len(HEADING_RE.match(lines[start][1]).group(1))
    end = len(lines)
    for j in range(start + 1, len(lines)):
        m = HEADING_RE.match(lines[j][1])
        if m and len(m.group(1)) <= level:
            end = j
            break
    return lines[start:end], len(matches) - 1


def check_callee_sweep_producers(text, require_ledger=False, path=None):
    """Each callee-sweep section must cite its row's producer and count.

    Sections are resolved from the metric rows' own `#anchor` links,
    so both the row and its section must be present and unique when
    `require_ledger` is set. Without it (small fixtures) a text with
    no callee-sweep row and no matching section carries no claim and
    passes; the exemption is only that absence case. The producer
    statement is the one ending ``are closed``; the conditional
    template run states ``49 further functions with direct calls are
    `ConditionallyMachineVerified` `` and is a separate population.
    A section restating a different commit (however resolvable) or a
    different closed count than the metric table contradicts the
    ledger. A present section without exactly one producer statement
    fails, as does a duplicate row or duplicate anchor.
    """
    lines = list(prose_lines(text))
    rows, _row_errors = check_rows(text)
    # A ledger carrying any callee-sweep row or section must carry
    # both pairs; a text with no callee-sweep content at all is a
    # small fixture and stays exempt even under require_ledger.
    has_callee_content = any(label in row["label"]
                             for label in CALLEE_SWEEP_PRODUCERS
                             for row in rows) or any(
        HEADING_RE.match(line) and github_slug(HEADING_RE.match(line).group(2))
        in {"write-exclusion-through-direct-callees",
            "step-bounds-through-direct-callees"}
        for _n, line in lines)
    errors = []
    for label in CALLEE_SWEEP_PRODUCERS:
        matches = [row for row in rows if label in row["label"]]
        if not matches:
            if require_ledger and has_callee_content:
                errors.append(
                    f"no metric row for {label!r}: canonical ledger "
                    "requires exactly one")
            continue
        if len(matches) != 1:
            errors.append(
                f"expected exactly one metric row for {label!r}, "
                f"found {len(matches)}")
            continue
        row = matches[0]
        row_shas = SHA_RE.findall(row["label"])
        if len(row_shas) != 1:
            errors.append(
                f"metric row for {label!r} has {len(row_shas)} producer "
                "citations, expected one")
            continue
        anchors = []
        for m in LINK_RE.finditer(row["label"]):
            target = m.group(1)
            if target.startswith("#") and target[1:]:
                anchors.append(unquote(target[1:]))
        if len(anchors) != 1:
            errors.append(
                f"metric row for {label!r} has {len(anchors)} section "
                "anchors, expected one")
            continue
        anchor = anchors[0]
        section, duplicates = _section_by_anchor(lines, anchor)
        if section is None:
            if require_ledger:
                errors.append(
                    f"no section for anchor #{anchor} of metric row "
                    f"{label!r}: canonical ledger requires exactly one")
            continue
        if duplicates:
            errors.append(
                f"anchor #{anchor} for {label!r} matches "
                f"{duplicates + 1} headings, expected one")
            continue
        joined = " ".join(line.strip() for _n, line in section)
        statements = list(CALLEE_SWEEP_STATEMENT_RE.finditer(joined))
        if len(statements) != 1:
            errors.append(
                f"#{anchor}: expected exactly one producer statement "
                f"(`On `<sha>`, <count> functions with direct calls are closed`), "
                f"found {len(statements)}")
            continue
        sha, count = statements[0].group(1), statements[0].group(2)
        stmt_lineno = next(
            (n for n, line in section if f"On `{sha}`" in line), section[0][0])
        # Different abbreviations of one commit are the same producer;
        # compare resolved identities when a file path gives git a repo
        # to consult, and fall back to spelling otherwise.
        same = sha == row_shas[0]
        if not same and path is not None:
            resolved_a = _resolve_commit(path, sha)
            resolved_b = _resolve_commit(path, row_shas[0])
            if resolved_a is not None and resolved_b is not None:
                same = resolved_a == resolved_b
        if not same:
            errors.append(
                f"line {stmt_lineno}: section cites producer `{sha}` but "
                f"line {row['line']}: metric row cites `{row_shas[0]}` "
                f"for {label}")
        if int(count.replace(",", "")) != row["ClosedForProperty"]:
            errors.append(
                f"line {stmt_lineno}: section states {count} functions with "
                f"direct calls but line {row['line']}: metric row closes "
                f"{row['ClosedForProperty']:,} for {label}")
    return errors


def _inline_asm_current(text):
    """(remaining PrivAsmTCB, closed, machine tier) from the canonical row.

    Remaining = Extracted - LocallyCertified; closed = ClosedForProperty;
    machine tier = ConditionallyMachineVerified. Returns None when the
    row is absent or unparseable.
    """
    rows, _errors = check_rows(text)
    for row in rows:
        if INLINE_ASM_LABEL in row["label"]:
            return (str(row["Extracted"] - row["LocallyCertified"]),
                    f'{row["ClosedForProperty"]:,}',
                    row["ConditionallyMachineVerified"])
    return None


def _report_current_machine_tier(report):
    """Newest ``ConditionallyMachineVerified`` value from the companion report.

    Returns ``(value, lineno)`` when a table with a ``Current`` column
    (or, when the report publishes a fresher replay, a ``This replay``
    column) carries a ``ConditionallyMachineVerified`` row, ``None``
    when the report uses no such table (the cross-check does not
    apply), or a line-specific diagnostic string when the table
    format is present but the row is missing, ambiguous, or
    unparseable. Only the newest column is read: historical columns
    legitimately hold superseded totals. A ``This replay`` column
    supersedes the ``Current`` column when both are present.
    """
    lines = list(prose_lines(report))
    for i, (lineno, line) in enumerate(lines):
        if not line.startswith("|"):
            continue
        header = _cells(line)
        if "Current" not in header and "This replay" not in header:
            continue
        if i + 1 >= len(lines) or "---" not in lines[i + 1][1]:
            return (f"line {lineno}: table with a `Current` column has no "
                    "separator row")
        current_idx = header.index("This replay") \
            if "This replay" in header else header.index("Current")
        matches = []
        j = i + 2
        while j < len(lines) and lines[j][1].startswith("|"):
            cells = _cells(lines[j][1])
            if len(cells) == len(header) and \
                    cells[0].strip() == "ConditionallyMachineVerified":
                matches.append((lines[j][0], cells))
            j += 1
        if not matches:
            return (f"line {lineno}: table with a `Current` column has no "
                    "`ConditionallyMachineVerified` row")
        if len(matches) > 1:
            return (f"line {lineno}: {len(matches)} "
                    "`ConditionallyMachineVerified` rows in the `Current` "
                    "table: ambiguous current machine tier")
        rno, cells = matches[0]
        try:
            return (parse_number(cells[current_idx]), rno)
        except ValueError as exc:
            return f"line {rno}: {exc}"
    return None


def find_consolidation_declarations(text):
    """``(form, sha, lineno)`` for each consolidation declaration in prose.

    The three forms are the opening citation, the Provenance refresh
    paragraph, and the ``Current `origin/main` HEAD`` provenance row.
    Fenced examples and HTML comments are not prose, so a declaration
    quoted there does not count.
    """
    declarations = []
    for lineno, line in prose_lines(text):
        for pattern, form in (
                (CONSOLIDATION_OPENING_RE, "opening"),
                (CONSOLIDATION_REFRESH_RE, "provenance refresh"),
                (CONSOLIDATION_ROW_RE, "Current `origin/main` HEAD row")):
            for match in pattern.finditer(line):
                declarations.append((form, match.group(1), lineno))
    return declarations


def _resolve_commit(path, sha):
    """Full commit id for `sha` in the file's repo, or None when absent.

    Returns None when git cannot consult history at all (not a repo,
    shallow clone, or a failed probe), matching :func:`check_git`'s
    skip semantics: the resolution comparison is then deferred to
    the git check, which reports the skip under --require-git-ok.
    An id absent from a consultable history is unresolvable.
    """
    parent = str(Path(path).parent)

    def run(*args):
        return subprocess.run(["git", "-C", parent, *args],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True)

    try:
        probe = run("rev-parse", "--git-dir")
    except OSError:
        return None
    if probe.returncode != 0:
        return None
    shallow = run("rev-parse", "--is-shallow-repository")
    if shallow.returncode == 0 and shallow.stdout.strip() == "true":
        return None
    run = run("rev-parse", f"{sha}^{{commit}}")
    return run.stdout.strip() if run.returncode == 0 and run.stdout.strip() else None


def _history_consultable(path):
    """True when git can resolve commits for the file's repository."""
    return _resolve_commit(path, "HEAD") is not None


def check_consolidation_revision(path, text=None):
    """All consolidation declarations must name one and the same commit.

    ``--require-ledger`` for a canonical layout: exactly one opening
    declaration, one provenance-refresh declaration, and one
    ``Current `origin/main` HEAD`` row, all resolving to the same
    full commit. A missing, duplicated, or contradictory declaration
    fails with a diagnostic naming the form and line. A valid
    snapshot keeps passing after `main` advances: the check compares
    declarations to each other, never to HEAD, so an old snapshot
    stays consistent (and is refreshed by the next provenance
    refresh, which moves all three together). A declaration that
    does not resolve to a commit in history is ambiguous and fails.
    """
    if text is None:
        try:
            text = Path(path).read_text(encoding="utf-8")
        except OSError as exc:
            return [f"cannot read {path}: {exc}"]
    declarations = find_consolidation_declarations(text)
    by_form = {}
    for form, sha, lineno in declarations:
        by_form.setdefault(form, []).append((sha, lineno))
    errors = []
    for form in ("opening", "provenance refresh",
                 "Current `origin/main` HEAD row"):
        found = by_form.get(form, [])
        if not found:
            errors.append(f"missing consolidation {form} declaration: "
                          "canonical ledger requires exactly one")
        elif len(found) > 1:
            lines = ", ".join(str(lineno) for _sha, lineno in found)
            errors.append(f"ambiguous consolidation {form} declaration: "
                          f"{len(found)} found at lines {lines}, "
                          "canonical ledger requires exactly one")
    if errors:
        return errors
    resolved = {}
    unresolvable = []
    for form, sha, lineno in declarations:
        full = _resolve_commit(path, sha)
        if full is None:
            unresolvable.append((form, sha, lineno))
        else:
            resolved[form] = full
    if unresolvable and _history_consultable(path):
        # A consultable history means an unresolvable declaration
        # names no commit: ambiguous, and fails here. When history
        # cannot be consulted at all, defer to check_git, which
        # reports the skip (failing only under --require-git-ok).
        for form, sha, lineno in unresolvable:
            errors.append(f"line {lineno}: consolidation {form} "
                          f"declaration `{sha}` does not resolve to a "
                          "commit in git history")
    if len(set(resolved.values())) > 1:
        detail = "; ".join(f"{form} `{sha}` at line {lineno}"
                           for form, sha, lineno in declarations)
        errors.append(f"contradictory consolidation revisions: {detail} "
                      "do not resolve to the same commit")
    return errors


def _audit_scope_label(cell):
    """Normalise an audit row label for scope matching."""
    label = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", cell)
    label = label.replace("`", "")
    return re.sub(r"\s+", " ", label).strip()


def _audit_pair(cell, what, lineno):
    """Parse an `a → b` cell; returns (a, b) or a diagnostic string."""
    parts = cell.split("→")
    if len(parts) != 2:
        return f"line {lineno}: audit {what} cell {cell!r} is not `a → b`"
    try:
        return (parse_number(parts[0]), parse_number(parts[1]))
    except ValueError as exc:
        return f"line {lineno}: audit {what} cell {cell!r}: {exc}"


def _parse_relocation_subtotal(text):
    """Return ``(lineno, count, source_loc, host_loc)`` for the prose
    relocation subtotal, or None when it is absent.

    The subtotal sits immediately below the #1015 audit table and
    may wrap across lines, so it is matched on the prose stream
    joined with newlines (``\\s+`` spans the wrap). An absent
    subtotal returns None; a present one is parsed from prose
    outside fenced code only, so a quoted example cannot hide a
    stale figure. The reported line is the prose line carrying
    ``follows``.
    """
    lines = list(prose_lines(text))
    match = RELOCATION_SUBTOTAL_RE.search("\n".join(line for _no, line in lines))
    if not match:
        return None
    lineno = next(no for no, line in lines
                  if re.search(r"follows\s+\d", line, re.IGNORECASE))
    return lineno, *(int(g.replace(",", "")) for g in match.groups())


def _parse_audit_table(text):
    """Parse the #1015 audit table, or return None if it is absent.

    Returns (pin, [(lineno, label, files, lines, delta, reduction)]) where
    a row value is a parsed number or a diagnostic string. An absent
    table returns None; a table whose header is present but whose rows
    are missing or unparseable still returns its parsed rows so the
    caller can report each problem. The eDieSeL row's reduction is the
    raw cell text (its `100% externalized` annotation).
    """
    lines = list(prose_lines(text))
    for i, (lineno, line) in enumerate(lines):
        header = AUDIT_HEADER_RE.match(line)
        if not header:
            continue
        if i + 1 >= len(lines) or "---" not in lines[i + 1][1]:
            return (header.group(1), [(
                lineno, "header", "missing separator row",
                None, None, None)])
        rows = []
        j = i + 2
        while j < len(lines) and lines[j][1].startswith("|"):
            rno, rline = lines[j]
            cells = _cells(rline)
            if len(cells) != 5:
                rows.append((rno, _audit_scope_label(cells[0]) if cells else "",
                             f"line {rno}: audit row has {len(cells)} cells, "
                             "expected 5", None, None, None))
                j += 1
                continue
            files = _audit_pair(cells[1], "Files", rno)
            lines_pair = _audit_pair(cells[2], "Physical lines", rno)
            match = AUDIT_DELTA_RE.match(cells[3].strip())
            if not match:
                delta = f"line {rno}: audit Delta cell {cells[3]!r} is not a signed integer"
            else:
                value = int(match.group(3).replace(",", ""))
                delta = -value if match.group(1) in ("−", "-") else value
            if _audit_scope_label(cells[0]) == "Vendored eDieSeL":
                reduction = cells[4].strip()
            else:
                try:
                    reduction = float(cells[4].strip().rstrip("%")
                                      .replace("−", "-"))
                except ValueError:
                    reduction = (f"line {rno}: audit Reduction cell "
                                 f"{cells[4]!r} is not a percentage")
            rows.append((rno, _audit_scope_label(cells[0]),
                         files, lines_pair, delta, reduction))
            j += 1
        return header.group(1), rows
    return None


def check_consolidation_audit(path, text=None, pin=None, base=None):
    """Validate the #1015 source-line table against the pinned snapshot.

    The table is measured from committed blobs at the ledger's
    declared consolidation revision (the three agreed declarations),
    never from the moving checkout HEAD, so a correct snapshot keeps
    passing after `main` advances. Every one of the eight scopes
    must appear exactly once, with the measured file counts, physical
    lines, signed delta and reduction percentage (the eDieSeL row
    must keep its `100% externalized` annotation and its measured
    100% reduction). A stale count, a signed delta or percentage that
    no longer follows from the measured endpoints, or a missing or
    duplicated scope fails, naming the row and field. The prose
    relocation subtotal below the table must likewise match the
    relocation records measured from the same baseline to the same
    pin: relocated-source count, source physical lines and head host
    physical lines. The check is independent of whether the 25%
    deletion target is met.
    """
    if text is None:
        try:
            text = Path(path).read_text(encoding="utf-8")
        except OSError as exc:
            return [f"cannot read {path}: {exc}"]
    declarations = find_consolidation_declarations(text)
    if pin is None:
        if len({sha for _form, sha, _lineno in declarations}) != 1:
            return []  # disputed pin: check_consolidation_revision reports it
        pin = declarations[0][1]
    parsed = _parse_audit_table(text)
    if parsed is None:
        return [f"{path}: no #1015 audit table (header `| Scope at `<sha>` "
                "| Files | Physical lines | Delta | Reduction |`): the "
                "canonical ledger must publish the audit table"]
    table_pin, rows = parsed
    if table_pin != pin:
        return [f"{path}: #1015 audit table is measured at `{table_pin}` "
                f"but the consolidation revision is `{pin}`"]
    recognized = {label for label, _key, _has_reduction in AUDIT_SCOPES}
    by_label = {}
    for row in rows:
        by_label.setdefault(row[1], []).append(row)
    errors = []
    for label, key, has_reduction in AUDIT_SCOPES:
        found = by_label.get(label, [])
        if not found:
            errors.append(f"{path}: #1015 audit table is missing the "
                          f"{label!r} scope")
        elif len(found) > 1:
            lines = ", ".join(str(r[0]) for r in found)
            errors.append(f"{path}: #1015 audit table has {len(found)} "
                          f"{label!r} rows (lines {lines}): each scope "
                          "must appear exactly once")
    for row in rows:
        # The missing-separator pseudo-row is reported by the
        # parse-error loop below, not as an unrecognized scope.
        if row[1] != "header" and row[1] not in recognized:
            errors.append(f"{path} line {row[0]}: #1015 audit table has "
                          f"unrecognized scope {row[1]!r}: the table must "
                          "contain exactly the scopes declared in "
                          "AUDIT_SCOPES, once each")
    if errors:
        return errors
    for _rno, _label, files, lines_pair, delta, reduction in rows:
        if isinstance(files, str) or isinstance(lines_pair, str) \
                or isinstance(delta, str) or (isinstance(reduction, str)
                                              and reduction.startswith("line ")):
            errors.append(files if isinstance(files, str) else
                          lines_pair if isinstance(lines_pair, str) else
                          delta if isinstance(delta, str) else reduction)
    if errors:
        return errors
    root = str(Path(path).resolve().parent.parent)
    try:
        import check_consolidation_loc as audit_mod
    except ImportError:
        if str(Path(__file__).resolve().parent) not in sys.path:
            sys.path.insert(0, str(Path(__file__).resolve().parent))
        try:
            import check_consolidation_loc as audit_mod
        except ImportError:
            return [f"{path}: scripts/check_consolidation_loc.py is not "
                    "importable; cannot validate the #1015 audit table"]
    try:
        measured = audit_mod.audit(base or AUDIT_BASE_RE, pin, root=root)
    except subprocess.CalledProcessError as exc:
        if _history_consultable(path):
            return [f"{path}: cannot measure the #1015 audit table from "
                    f"`{base or AUDIT_BASE_RE}` to `{pin}` "
                    f"(git {exc.cmd!r} exited {exc.returncode})"]
        return []  # unconsultable history: deferred to check_git
    for label, key, has_reduction in AUDIT_SCOPES:
        row = by_label[label][0]
        want = measured[key]
        for field, got, expected in (
                ("Files", row[2], tuple(want["files"])),
                ("Physical lines", row[3], tuple(want["loc"]))):
            if got != expected:
                errors.append(f"{path} line {row[0]}: #1015 audit row "
                              f"{label!r} {field} {got} contradicts the "
                              f"measurement at `{pin}`: {list(expected)}")
        if row[4] != want["delta"]:
            errors.append(f"{path} line {row[0]}: #1015 audit row "
                          f"{label!r} Delta {row[4]} contradicts the "
                          f"measurement at `{pin}`: {want['delta']} "
                          f"(endpoints {want['loc'][0]} → {want['loc'][1]})")
        if has_reduction:
            if row[5] != want["reduction_pct"]:
                errors.append(f"{path} line {row[0]}: #1015 audit row "
                              f"{label!r} Reduction {row[5]}% contradicts "
                              f"the measurement at `{pin}`: "
                              f"{want['reduction_pct']}%")
        elif row[5] != "100% externalized" or want["reduction_pct"] != 100.0:
            errors.append(f"{path} line {row[0]}: #1015 audit row "
                          f"{label!r} must keep the `100% externalized` "
                          "annotation and the measured 100% reduction, "
                          f"got {row[5]!r} / measured "
                          f"{want['reduction_pct']}%")
    subtotal = _parse_relocation_subtotal(text)
    if subtotal is None:
        errors.append(f"{path}: #1015 audit prose is missing the "
                      "relocation subtotal (`follows N relocated sources "
                      "(S lines) into hosts now containing H lines`): "
                      "the canonical ledger must publish it")
    else:
        lineno, count, source_loc, host_loc = subtotal
        moves = measured.get("relocated", {})
        expected = (len(moves),
                    sum(m["source_loc"] for m in moves.values()),
                    sum(m["host_loc"][1] for m in moves.values()))
        for what, got, want_value in (("relocated sources", count,
                                       expected[0]),
                                      ("source lines", source_loc,
                                       expected[1]),
                                      ("host lines", host_loc, expected[2])):
            if got != want_value:
                errors.append(f"{path} line {lineno}: #1015 relocation "
                              f"subtotal {what} {got:,} contradicts the "
                              f"measurement at `{pin}`: {want_value:,}")
    return errors


def check_subsystem_consistency(path):
    """Check SUBSYSTEM_REPORT.md against the ledger.

    The report's ``ConditionallyMachineVerified`` ``Current`` value,
    when the report carries a ``Current``-column table, must match
    the ledger's canonical sequential-effects machine tier.
    Separately, the companion report is a historical baseline: its 334
    ``PrivAsmTCB`` / 10,732 closed totals are superseded by the
    ledger's current inline-assembly row. When the report still
    presents the historical totals, its prose must (a) name the
    historical 334 / 10,732 pair, (b) mark it ``superseded``, and
    (c) cite the ledger-derived current remaining/closed values, so
    a wrong total, an unrelated use of ``superseded``, or a missing
    notice fails. A report that already retired the historical
    totals has nothing stale to mark. Canonical mode is detected
    by layout: ``<root>/docs/whole-kernel-scoreboard.md`` beside
    ``<root>/usecases/linux/SUBSYSTEM_REPORT.md``; a fixture in any
    other layout is exempt from this check.
    """
    path = Path(path)
    report_path = path.parent.parent / "usecases" / "linux" / "SUBSYSTEM_REPORT.md"
    if path.parent.name != "docs" or not report_path.is_file():
        return []  # non-canonical layout (fixture) or no companion report
    try:
        text = path.read_text(encoding="utf-8")
        report = report_path.read_text(encoding="utf-8")
    except OSError:
        return [f"{report_path}: unreadable canonical companion report"]
    current = _inline_asm_current(text)
    if current is None:
        return [f"{path}: no parseable `{INLINE_ASM_LABEL}` row to derive "
                "current inline-assembly totals from"]
    remaining, closed, machine_tier = current
    errors = []
    tier = _report_current_machine_tier(report)
    if isinstance(tier, str):
        errors.append(f"{report_path}: {tier}")
    elif tier is not None and tier[0] != machine_tier:
        errors.append(
            f"{report_path} line {tier[1]}: `ConditionallyMachineVerified` "
            f"Current value {tier[0]:,} contradicts the ledger's "
            f"`{INLINE_ASM_LABEL}` row machine tier {machine_tier:,}")
    if HISTORICAL_INLINE_ASM_CLOSED not in report:
        return errors  # historical totals already retired
    prose = _prose_text(report)
    if str(HISTORICAL_PRIV_ASM_TCB) not in prose:
        errors.append(f"{report_path}: presents the historical {HISTORICAL_INLINE_ASM_CLOSED} "
                      "closed total without naming the historical "
                      f"{HISTORICAL_PRIV_ASM_TCB} PrivAsmTCB count")
    if "superseded" not in prose.lower():
        errors.append(f"{report_path}: presents superseded inline-assembly totals "
                      f"({HISTORICAL_PRIV_ASM_TCB} PrivAsmTCB / "
                      f"{HISTORICAL_INLINE_ASM_CLOSED} closed) without marking "
                      "them superseded")
    elif remaining not in prose or closed not in prose:
        errors.append(f"{report_path}: supersession notice must cite the "
                      f"ledger's current {remaining} remaining PrivAsmTCB "
                      f"and {closed} closed (derived from the "
                      f"`{INLINE_ASM_LABEL}` row), not a stale or invented total")
    return errors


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
    _canonical = (Path(path).parent.name == "docs"
                  and (Path(path).parent.parent / "usecases" / "linux").is_dir())
    errors = (row_errors + link_errors + check_loop_bound_series(text)
              + check_callee_sweep_producers(
                  text, require_ledger=require_ledger and _canonical, path=path))
    if require_ledger:
        errors += check_subsystem_consistency(path)
        # Canonical-only requirements (anchor, consolidation revision)
        # apply only to the canonical layout (docs/ beside
        # usecases/linux/), the same layout gate
        # check_subsystem_consistency uses. A fixture in any other
        # layout is exempt, explicitly.
        if Path(path).parent.name == "docs" \
                and (Path(path).parent.parent / "usecases" / "linux").is_dir():
            errors += check_loop_bound_anchor(text)
            errors += check_consolidation_revision(path, text)
            # The #1015 audit table is measured against the agreed
            # consolidation revision (not the moving HEAD), so an old
            # snapshot keeps passing after `main` advances. It is
            # validated only where the table is published (a `Scope
            # at` header); a canonical fixture without one keeps
            # testing the declaration checks alone.
            declarations = find_consolidation_declarations(text)
            if len({sha for _form, sha, _lineno in declarations}) == 1 \
                    and _parse_audit_table(text) is not None:
                errors += check_consolidation_audit(path, text,
                                                    declarations[0][1])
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
