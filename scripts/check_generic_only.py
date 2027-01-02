#!/usr/bin/env python3
"""Enforce DECISIONS.md architectural boundaries in CI."""

from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ERRORS = []

for req in [
    "STORY.md",
    "DESIGN.md",
    "DECISIONS.md",
    "extractor/Extractor/CLI.lean",
    "extractor/llvm/extract.py",
    "solver/Solver/Core.lean",
    "solver/Solver/CLI.lean",
    "solver/flow/solve.py",
    "solver/isa/discharge.py",
]:
    if not (ROOT / req).exists():
        ERRORS.append(f"missing required architecture file: {req}")

if (ROOT / "tools").exists():
    ERRORS.append("legacy tools/ directory is prohibited; place extraction under extractor/ and solving under solver/")

for folder in ("usecases", "patches"):
    target_dir = ROOT / folder
    if target_dir.exists():
        for lean_file in sorted(target_dir.rglob("*.lean")):
            ERRORS.append(f"prohibited hand-written Lean file under {folder}/: {lean_file.relative_to(ROOT)}")

for top in ("Klean", "extractor", "solver", "EnvSpec"):
    base = ROOT / top
    if not base.exists():
        continue
    for lean_file in sorted(base.rglob("*.lean")):
        if lean_file.name.endswith(("Src.lean", "Prog.lean", "Names.lean")):
            ERRORS.append(f"prohibited checked-in generated AST module: {lean_file.relative_to(ROOT)}")

# Exactly one submodule is allowed: the opt-in, shallow, pinned LLVM fork
# at toolchain/llvm-project (DECISIONS.md, ADR-016). It is never fetched by
# default (`update = none`), so normal worktrees and CI do not clone the
# LLVM history. Every other .gitmodules entry, and any drift in the
# pinned entry, is prohibited.
_LLVM_SUBMODULE_PIN = "cd708029e0b2869e80abe31ddb175f7c35361f90"
_LLVM_SUBMODULE_FIELDS = {
    "path": "toolchain/llvm-project",
    "url": "https://github.com/eunomia-bpf/llvm-project.git",
    "branch": "leancc-llvm-19",
    "shallow": "true",
    "update": "none",
}
if (ROOT / ".gitmodules").exists():
    _gitmodules = (ROOT / ".gitmodules").read_text(encoding="utf-8")
    _sections = {}
    _current = None
    for _line in _gitmodules.splitlines():
        _line = _line.strip()
        if _line.startswith('[submodule "') and _line.endswith('"]'):
            _current = _line[len('[submodule "'):-2]
            _sections.setdefault(_current, {})
        elif _current is not None and " = " in _line:
            _key, _value = _line.split(" = ", 1)
            _sections[_current][_key.strip()] = _value.strip()
    if set(_sections) != {"toolchain/llvm-project"}:
        ERRORS.append(
            ".gitmodules must contain exactly one submodule, "
            f'"toolchain/llvm-project"; found: {sorted(_sections)}')
    elif _sections["toolchain/llvm-project"] != _LLVM_SUBMODULE_FIELDS:
        ERRORS.append(
            ".gitmodules entry for toolchain/llvm-project must pin the LLVM "
            "fork exactly (path, url, branch, shallow = true, update = none)")
    _gitlink = subprocess.run(
        ["git", "-C", str(ROOT), "ls-files", "--stage",
         "toolchain/llvm-project"],
        capture_output=True, text=True)
    _staged = _gitlink.stdout.splitlines() if _gitlink.returncode == 0 else []
    if len(_staged) != 1 or _staged[0].split()[:2] != [
            "160000", _LLVM_SUBMODULE_PIN]:
        ERRORS.append(
            "toolchain/llvm-project must be staged as a 160000 gitlink "
            f"pinned to {_LLVM_SUBMODULE_PIN}")
else:
    ERRORS.append(
        "missing .gitmodules: the pinned LLVM fork submodule "
        "(DECISIONS.md, ADR-016) is required")
manifest = ROOT / "lake-manifest.json"
if manifest.exists() and '"type": "path"' in manifest.read_text(encoding="utf-8"):
    ERRORS.append('lake-manifest.json must not contain "type": "path" entries')

# `axiom`/`opaque` are declarations: they may follow declaration modifiers
# (`private`, `protected`, `noncomputable`, `irreducible`, `macro`...) and
# attribute lists (`@[simp]`, possibly spanning lines, before or after a
# modifier), so no line-start-anchored pattern can see every spelling.
# `bad_kw` keeps the single-line constructs; `find_decl_keywords` walks
# the comment/string-stripped lines (see `lean_code_lines`) consuming
# only prefixes and reports the keyword's physical line. The same text
# inside a comment or string literal never reaches either detector.
# `@[extern` is an attribute, not a keyword: `@` has no word boundary
# before it at line start or after indentation, so it needs its own
# attribute-token boundary (not preceded by an identifier character).
bad_kw = re.compile(
    r'\b(sorry|admit|native_decide|bv_decide|partial\s+def|unsafe\s+def|'
    r'unsafe\s+theorem|implemented_by)\b'
    r'|(?<![A-Za-z0-9_\'?])@\[extern\b')

# Declaration prefixes that may precede `axiom`/`opaque` (Lean 4.35.0
# accepts e.g. `private axiom`, `noncomputable opaque`, `@[simp] axiom`,
# `@[simp] private axiom`).
_DECL_MODIFIERS = frozenset({
    "private", "protected", "noncomputable", "irreducible", "macro",
    "nonrec", "abbrev", "public", "scoped", "local", "export",
})


def _consume_attr_list(code, i):
    """Index just past the balanced `[...]` of an attribute list starting
    at `i` (where `code[i] == '@'`), or None if it does not close here.
    Nesting is honored (attribute arguments may contain brackets); a
    string literal in the list is already blanked by `lean_code_lines`.
    """
    if i + 1 >= len(code) or code[i + 1] != "[":
        return None
    depth = 0
    for j in range(i + 1, len(code)):
        if code[j] == "[":
            depth += 1
        elif code[j] == "]":
            depth -= 1
            if depth == 0:
                return j + 1
    return None


def find_decl_keywords(lines):
    """Yield `(lineno, keyword)` for each `axiom`/`opaque` declaration.

    Only declaration prefixes are consumed at the start of a command:
    attribute lists, `export` chains, and declaration modifiers in any
    order. A keyword in any other position (a term, a longer identifier
    such as `axiomX`/`myaxiom`, or after a declaration such as `def`)
    is not a declaration and is not reported. An attribute list that
    does not close on its line defers the prefix check to the next line,
    and the keyword is reported at the line where it physically appears.
    """
    pending_attr = False
    for lineno, code in lean_code_lines(lines):
        i = 0
        if pending_attr:
            # Continue the attribute list from the previous line: skip
            # only until the closing `]`, then fall through to the
            # prefix loop on the remainder of this line.
            depth = 1  # the opening `[` is on the previous line
            start = None
            for j, ch in enumerate(code):
                if ch == "[":
                    if start is None:
                        start = j
                    depth += 1
                elif ch == "]":
                    depth -= 1
                    if depth == 0:
                        start = None
                        i = j + 1
                        break
            if start is not None or i == 0:
                continue
            pending_attr = False
        while True:
            while i < len(code) and code[i].isspace():
                i += 1
            if i >= len(code):
                break
            if code[i] == "@" and not pending_attr:
                end = _consume_attr_list(code, i)
                if end is None:
                    # The list runs past this line; only a prefix may
                    # precede it, so nothing else on this line can be a
                    # declaration keyword.
                    pending_attr = True
                    break
                i = end
                continue
            match = re.match(r"[A-Za-z_][A-Za-z0-9_]*", code[i:])
            if match is None:
                break
            word = match.group()
            if word in ("axiom", "opaque"):
                yield lineno, word
                break
            if word in _DECL_MODIFIERS:
                i += match.end()
                continue
            break


# A closed Lean 4 char literal: one non-quote/non-backslash character, a
# simple escape, a hex escape, or a unicode escape.  Used only when the
# opening quote is not part of an identifier, so prime identifiers such
# as `h'` or `x'` are never mistaken for a char literal.
CHAR_LIT_RE = re.compile(
    r"'(?:[^'\\\n]|\\.|\\x[0-9a-fA-F]{2}|\\u[0-9a-fA-F]{4})'"
)


def _is_ident_char(ch):
    return ch.isalnum() or ch in "_'?"


def lean_code_lines(lines, *, keep_strings=False):
    """Yield `(lineno, code)` for Lean source outside comments and strings.

    Block comments nest in Lean 4, and comment delimiters inside string
    literals or line comments must not change the comment state.  Only the
    code fragments of a line are returned, so a forbidden construct is
    reported exactly where it appears in real code.  By default string
    literals are blanked to `""`; with `keep_strings` they are returned
    verbatim, for checks where a name inside a string is still a reference.
    """
    depth = 0
    for lineno, line in enumerate(lines, 1):
        code_parts = []
        i = 0
        while i < len(line):
            if depth > 0:
                if line.startswith("/-", i):
                    depth += 1
                    i += 2
                elif line.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif line.startswith("/-", i):
                depth = 1
                i += 2
            elif line.startswith("--", i):
                break
            elif (line[i] == "'" and (i == 0 or not _is_ident_char(line[i - 1]))
                    and (m := CHAR_LIT_RE.match(line, i)) is not None):
                # Consume a genuine char literal (e.g. `'"'`, `'\\''`) so a
                # quote or escape inside it is never treated as a string
                # opener.  A prime ending an identifier (`h'`, `x'`) does
                # not match here and falls through as an ordinary char.
                if keep_strings:
                    code_parts.append(m.group())
                else:
                    code_parts.append("''")
                i = m.end()
            elif line[i] == '"':
                if keep_strings:
                    code_parts.append(line[i])
                i += 1
                while i < len(line):
                    if line[i] == "\\" and i + 1 < len(line):
                        if keep_strings:
                            code_parts.append(line[i:i + 2])
                        i += 2
                    elif line[i] == '"':
                        if keep_strings:
                            code_parts.append(line[i])
                        i += 1
                        break
                    else:
                        if keep_strings:
                            code_parts.append(line[i])
                        i += 1
                if not keep_strings:
                    code_parts.append('""')
            else:
                code_parts.append(line[i])
                i += 1
        if depth == 0 or code_parts:
            yield lineno, "".join(code_parts)


# Lower layers may never import Solver.EndToEnd: zero exceptions.
# One-way layering (DESIGN.md): Core, Machine, and Isa never import
# Solver.Llvm or Extractor; Llvm never imports Solver.Isa, X86, or Arm.
LOWER = {"Core", "Machine", "Llvm", "Isa", "Resource", "Binary", "CallGraph", "Certificate"}
_NO_LLM_OR_EXTRACTOR = {"Core", "Machine", "Isa"}


def _forbidden_import(top, target):
    """Return a description of the violated layering rule, or None."""
    segs = target.split(".")
    if top in _NO_LLM_OR_EXTRACTOR:
        if segs[:2] == ["Solver", "Llvm"]:
            return "Solver.Llvm import from Core/Machine/Isa"
        if segs[0] == "Extractor" or segs[:2] == ["Solver", "Extractor"]:
            return "Extractor import from Core/Machine/Isa"
    if top == "Llvm":
        if segs[:2] == ["Solver", "Isa"]:
            return "Solver.Isa import from Llvm"
        if segs[0] in ("X86", "Arm"):
            return f"{segs[0]} import from Llvm"
    return None


def check_layer(module, code):
    top = module.replace("/", ".").split(".")[0]
    for match in re.finditer(r"\bimport\s+(?:all\s+)?([A-Za-z_][\w.]*)", code):
        target = match.group(1)
        if top in LOWER and target.split(".")[:2] == ["Solver", "EndToEnd"]:
            yield f"solver/Solver/{module}.lean: forbidden upward import {match[0]}"
            continue
        rule = _forbidden_import(top, target)
        if rule is not None:
            yield f"solver/Solver/{module}.lean: forbidden import {target} ({rule})"


for top in ("extractor", "solver", "EnvSpec", "Klean"):
    base = ROOT / top
    if not base.exists():
        continue
    for lean_file in sorted(base.rglob("*.lean")):
        rel = lean_file.relative_to(ROOT).as_posix()
        if rel.endswith("AxiomSelftest.lean"):
            continue
        source_lines = lean_file.read_text(encoding="utf-8").splitlines()
        lines = list(lean_code_lines(source_lines))
        if rel.startswith("solver/Solver/"):
            module = rel.removeprefix("solver/Solver/").removesuffix(".lean")
            if module.split("/")[0] in LOWER:
                ERRORS.extend(check_layer(module, "\n".join(code for _, code in lines)))
        for lineno, code in lines:
            if bad_kw.search(code):
                ERRORS.append(f"forbidden Lean construct in {rel}:{lineno}: {source_lines[lineno - 1].strip()}")
        for lineno, keyword in find_decl_keywords(source_lines):
            ERRORS.append(f"forbidden Lean construct in {rel}:{lineno}: {source_lines[lineno - 1].strip()}")


kernel_hardcode = re.compile(
    r'\b(task_struct|mm_struct|vm_area_struct|_raw_spin_lock|raw_spin_lock|'
    r'spin_lock_irqsave|copy_from_user|_copy_from_user|copy_to_user|rcu_read_lock|'
    r'preempt_disable|preempt_count|__preempt_count|vmlinux|busybox|serial8250|uart8250|'
    r'ksys_write|__x64_sys_write|sys_write|applet_main|echo_main|printk|_printk|'
    r'pvscsi|e1000|8139cp|0x3f[89a-f]|0x2f[89a-f]|0xffffffff8[0-9a-f]{7})\b|hello\s+world',
    re.IGNORECASE,
)
for top in ("extractor", "solver", "EnvSpec"):
    base = ROOT / top
    if not base.exists():
        continue
    for src_file in sorted(base.rglob("*")):
        if src_file.suffix not in (".lean", ".py", ".rs"):
            continue
        rel = src_file.relative_to(ROOT).as_posix()
        source_lines = src_file.read_text(encoding="utf-8", errors="ignore").splitlines()
        if src_file.suffix == ".lean":
            # Keep string contents visible: a kernel name in a string
            # literal is still a target-specific reference in the source.
            for lineno, code in lean_code_lines(source_lines, keep_strings=True):
                if kernel_hardcode.search(code):
                    ERRORS.append(f"prohibited kernel-specific hardcoding in {rel}:{lineno}: {source_lines[lineno - 1].strip()}")
        else:
            comment = "#" if src_file.suffix == ".py" else "//"
            for lineno, line in enumerate(source_lines, 1):
                if kernel_hardcode.search(line.split(comment, 1)[0]):
                    ERRORS.append(f"prohibited kernel-specific hardcoding in {rel}:{lineno}: {line.strip()}")


for banned in ("usecases/linux/packs/pvscsi.toml", "usecases/linux/scripts/driver.py"):
    if (ROOT / banned).exists():
        ERRORS.append(f"prohibited single-driver hack artifact: {banned}")

# Zero-regex policy (DECISIONS.md, ADR-014): regular expressions must not
# parse LLVM IR, C, ELF, assembly, DWARF, or Lean source under extractor/ or
# solver/. Use upstream parsers instead: the libLLVM C++ API, pyelftools,
# capstone, and structured JSON/AST inputs. The baseline below is the exact
# per-file count of re.* call sites in the 27 pre-existing legacy files;
# new files may not import `re` at all, and legacy files may only move
# toward zero. Any increase is a hard failure.
_REGEX_CALL_RE = re.compile(
    r"\bre\.(?:compile|match|search|findall|finditer|sub|split|fullmatch)\b")
_REGEX_IMPORT_RE = re.compile(
    r"^\s*(?:import\s+re\b|from\s+re\s+import\b)", re.MULTILINE)
# Baseline: exact `re.*` call-site counts measured on origin/main.
_REGEX_BASELINE = {
    "extractor/llvm/extract.py": 188,
    "extractor/llvm/verify_bridge.py": 2,
    "solver/Solver/CallGraph/replay.py": 7,
    "solver/flow/barrier.py": 2,
    "solver/flow/buffer.py": 4,
    "solver/flow/call_closure.py": 9,
    "solver/flow/cross_layer_unbounded.py": 7,
    "solver/flow/forward.py": 5,
    "solver/flow/indirect_targets.py": 17,
    "solver/flow/initialize.py": 3,
    "solver/flow/linked_counter.py": 7,
    "solver/flow/module_cert.py": 14,
    "solver/flow/object_frame.py": 9,
    "solver/flow/protocol.py": 2,
    "solver/flow/reduced_product.py": 5,
    "solver/flow/resource_tx.py": 20,
    "solver/flow/scc_summary.py": 16,
    "solver/flow/summary.py": 9,
    "solver/isa/cutpoint_tv.py": 5,
    "solver/isa/discharge.py": 99,
    "solver/isa/elf_projection.py": 1,
    "solver/isa/linked.py": 2,
    "solver/isa/linked_array.py": 2,
    "solver/isa/templates.py": 35,
    "solver/isa/tv.py": 19,
    "solver/isa/user_copy.py": 1,
    "solver/llvm/equiv.py": 5,
}


def check_no_new_regex():
    """Fail on any `import re` in a new extractor/ or solver/ Python file,
    and on any legacy file whose re.* call-site count exceeds its baseline.
    """
    for top in ("extractor", "solver"):
        base = ROOT / top
        if not base.exists():
            continue
        for py_file in sorted(base.rglob("*.py")):
            rel = py_file.relative_to(ROOT).as_posix()
            text = py_file.read_text(encoding="utf-8", errors="ignore")
            if rel not in _REGEX_BASELINE and _REGEX_IMPORT_RE.search(text):
                ERRORS.append(
                    f"prohibited regular-expression import in new file {rel}: "
                    "regular-expression parsing of LLVM IR, C, ELF, assembly, "
                    "or DWARF is prohibited; use upstream parsers "
                    "(libLLVM C++ API, pyelftools, capstone, structured "
                    "JSON/ASTs) instead")
            if rel in _REGEX_BASELINE:
                count = len(_REGEX_CALL_RE.findall(text))
                if count > _REGEX_BASELINE[rel]:
                    ERRORS.append(
                        f"regular-expression ratchet violation in {rel}: "
                        f"{count} re.* call sites exceed the recorded baseline "
                        f"of {_REGEX_BASELINE[rel]}; regular-expression "
                        "parsing of LLVM IR, C, ELF, assembly, or DWARF is "
                        "prohibited; use upstream parsers (libLLVM C++ API, "
                        "pyelftools, capstone, structured JSON/ASTs) and "
                        "ratchet legacy files down to 0")



# Imported dependency proof-policy closure (issue #1301).  `edsl` is a Lake
# package now, not repository source, so the scan above would miss forbidden
# constructs in transitive EDSL imports.  Resolve the pinned checkout from
# lake-manifest.json, walk the EDSL.* import closure from the repository
# entry points, and run the same comment-aware proof-policy scan over every
# imported module.  Unimported upstream files (tests, corpus, fixtures)
# are deliberately out of scope.
_EDSL_PACKAGE = "edsl"
_EDSL_SEED_ROOTS = ("solver", "extractor", "EnvSpec", "Klean", ".klean")
_IMPORT_RE = re.compile(r"\bimport\s+(?:all\s+)?([A-Za-z_][\w.]*)")


def _edsl_package_record(manifest):
    for pkg in manifest.get("packages", []):
        if pkg.get("name") == _EDSL_PACKAGE:
            return pkg
    return None


def _git_head(repo):
    """Return the checked-out commit of `repo`, or None if it has no .git."""
    if not (repo / ".git").exists():
        return None
    try:
        out = subprocess.run(
            ["git", "-C", str(repo), "rev-parse", "HEAD"],
            capture_output=True, text=True, check=True)
        return out.stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def _imported_modules(lines):
    code = "\n".join(c for _, c in lean_code_lines(lines))
    return [m.group(1) for m in _IMPORT_RE.finditer(code)]


def edsl_closure_errors(root=ROOT):
    """Scan the pinned `edsl` EDSL.* import closure for proof-policy violations."""
    errors = []
    manifest_path = root / "lake-manifest.json"
    if not manifest_path.exists():
        return [f"missing lake-manifest.json at {manifest_path}"]
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        return [f"unreadable lake-manifest.json: {exc}"]
    record = _edsl_package_record(manifest)
    if record is None:
        return ["lake-manifest.json has no edsl package pin"]
    packages_dir = root / manifest.get("packagesDir", ".lake/packages")
    package_dir = packages_dir / _EDSL_PACKAGE
    if not package_dir.is_dir():
        return [f"missing EDSL source directory {package_dir}"]
    pinned = record.get("rev")
    head = _git_head(package_dir)
    if pinned and head is not None and head != pinned:
        errors.append(
            f"edsl pin mismatch: lake-manifest.json pins {pinned}, "
            f"checkout is at {head}")

    seeds = set()
    for top in _EDSL_SEED_ROOTS:
        base = root / top
        if not base.exists():
            continue
        for lean_file in sorted(base.rglob("*.lean")):
            seeds.update(m for m in _imported_modules(
                lean_file.read_text(encoding="utf-8").splitlines())
                if m.startswith("EDSL"))
    visited = set()
    stack = sorted(seeds)
    while stack:
        module = stack.pop()
        if module in visited:
            continue
        visited.add(module)
        source = package_dir / (module.replace(".", "/") + ".lean")
        if not source.is_file():
            rel = source.relative_to(package_dir).as_posix()
            errors.append(f"missing EDSL source for import {module}: {rel}")
            continue
        source_lines = source.read_text(encoding="utf-8").splitlines()
        rel = source.relative_to(package_dir).as_posix()
        for lineno, code in lean_code_lines(source_lines):
            if bad_kw.search(code):
                errors.append(
                    f"forbidden Lean construct in EDSL closure {rel}:{lineno}: "
                    f"{source_lines[lineno - 1].strip()}")
        for lineno, keyword in find_decl_keywords(source_lines):
            errors.append(
                f"forbidden Lean construct in EDSL closure {rel}:{lineno}: "
                f"{source_lines[lineno - 1].strip()}")
        stack.extend(m for m in _imported_modules(source_lines)
                     if m.startswith("EDSL") and m not in visited)
    return errors


ERRORS.extend(edsl_closure_errors())

check_no_new_regex()

if ERRORS:
    print("check_generic_only FAILED:", file=sys.stderr)
    for err in ERRORS:
        print(f"  - {err}", file=sys.stderr)
    sys.exit(1)

print("check_generic_only PASSED (extractor/ & solver/ split verified, zero hand-written usecase Lean, zero AST dumps)")
