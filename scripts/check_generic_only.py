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

if (ROOT / ".gitmodules").exists():
    ERRORS.append(".gitmodules is prohibited (no external kernel submodule)")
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


def forbidden_constructs(rel, source_lines):
    """Report proof-policy violations outside comments and strings."""
    found = [lineno for lineno, code in lean_code_lines(source_lines) if bad_kw.search(code)]
    found += [lineno for lineno, _ in find_decl_keywords(source_lines)]
    return [f"forbidden Lean construct in {rel}:{lineno}: {source_lines[lineno - 1].strip()}"
            for lineno in found]


def _header_imports(paths):
    """Module names each file imports, as read by Lean's own header parser."""
    done = subprocess.run(["lean", "--deps-json", *map(str, paths)], cwd=ROOT,
                          capture_output=True, text=True)
    if done.returncode:
        raise ValueError(f"lean --deps-json failed: {done.stderr.strip() or done.stdout.strip()}")
    for path, entry in zip(paths, json.loads(done.stdout)["imports"], strict=True):
        if entry["errors"]:
            raise ValueError(f"cannot read the imports of {path}: {'; '.join(entry['errors'])}")
        yield path, [item["module"] for item in entry["result"]["imports"]]


def edsl_closure_errors(root):
    """Apply the proof policy to every EDSL module the solver or the axiom
    bundle imports, directly or transitively, at the revision Lake locked.
    Needs the resolved packages, so it runs after Lake has fetched them.
    """
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    pins = [package["rev"] for package in manifest["packages"] if package["name"] == "edsl"]
    if len(pins) != 1:
        return ["lake-manifest.json must lock exactly one edsl package"]
    checkout = root / manifest.get("packagesDir", ".lake/packages") / "edsl"
    if not (checkout / ".git").exists():
        return [f"missing edsl checkout: {checkout.relative_to(root)}"]
    head = subprocess.run(["git", "-C", str(checkout), "rev-parse", "HEAD"],
                          capture_output=True, text=True, check=True).stdout.strip()
    if head != pins[0]:
        return [f"edsl checkout is at {head}, lake-manifest.json locks {pins[0]}"]
    errors, seen = [], set()
    pending = sorted((root / "solver").rglob("*.lean")) + [root / ".klean" / "AxiomCheck.lean"]
    while pending:
        found = []
        for importer, modules in _header_imports(pending):
            for module in modules:
                if module.split(".")[0] != "EDSL" or module in seen:
                    continue
                seen.add(module)
                path = checkout.joinpath(*module.split(".")).with_suffix(".lean")
                if not path.is_file():
                    errors.append(f"missing edsl source for {module}, imported by "
                                  f"{importer.relative_to(root).as_posix()}")
                    continue
                found.append(path)
                errors += forbidden_constructs(
                    f"edsl/{path.relative_to(checkout).as_posix()}",
                    path.read_text(encoding="utf-8").splitlines())
        pending = found
    return errors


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
        ERRORS.extend(forbidden_constructs(rel, source_lines))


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


check_no_new_regex()

if __name__ == "__main__" and "--edsl-closure" in sys.argv[1:]:
    ERRORS.extend(edsl_closure_errors(ROOT))

if ERRORS:
    print("check_generic_only FAILED:", file=sys.stderr)
    for err in ERRORS:
        print(f"  - {err}", file=sys.stderr)
    sys.exit(1)

print("check_generic_only PASSED (extractor/ & solver/ split verified, zero hand-written usecase Lean, zero AST dumps)")
