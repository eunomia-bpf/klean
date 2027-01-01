#!/usr/bin/env python3
"""Enforce DECISIONS.md architectural boundaries in CI."""

from pathlib import Path
import re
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

bad_kw = re.compile(r'\b(sorry|admit|native_decide|bv_decide|partial\s+def|unsafe\s+def|unsafe\s+theorem|implemented_by|@\[extern)\b|^\s*(axiom|opaque)\b')


def lean_code_lines(lines):
    """Yield `(lineno, code)` for Lean source outside comments and strings.

    Block comments nest in Lean 4, and comment delimiters inside string
    literals or line comments must not change the comment state.  Only the
    code fragments of a line are returned, with strings blanked, so a
    forbidden construct is reported exactly where it appears in real code.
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
            elif line[i] == '"':
                i += 1
                while i < len(line):
                    if line[i] == "\\":
                        i += 2
                    elif line[i] == '"':
                        i += 1
                        break
                    else:
                        i += 1
                code_parts.append('""')
            else:
                code_parts.append(line[i])
                i += 1
        if depth == 0 or code_parts:
            yield lineno, "".join(code_parts)


for top in ("extractor", "solver", "EnvSpec", "Klean"):
    base = ROOT / top
    if not base.exists():
        continue
    for lean_file in sorted(base.rglob("*.lean")):
        rel = lean_file.relative_to(ROOT).as_posix()
        if rel.endswith("AxiomSelftest.lean"):
            continue
        source_lines = lean_file.read_text(encoding="utf-8").splitlines()
        for lineno, code in lean_code_lines(source_lines):
            if bad_kw.search(code):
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
            # Keep string contents visible here: a kernel name in a string
            # literal is still a target-specific reference in the source.
            depth = 0
            for lineno, line in enumerate(source_lines, 1):
                # Strip only the comment portion, preserving nesting depth
                # across lines and ignoring delimiters in strings.
                code = []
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
                    elif line[i] == '"':
                        code.append(line[i])
                        i += 1
                        while i < len(line):
                            code.append(line[i])
                            if line[i] == "\\" and i + 1 < len(line):
                                code.append(line[i + 1])
                                i += 2
                            elif line[i] == '"':
                                i += 1
                                break
                            else:
                                i += 1
                    else:
                        code.append(line[i])
                        i += 1
                if kernel_hardcode.search("".join(code)):
                    ERRORS.append(f"prohibited kernel-specific hardcoding in {rel}:{lineno}: {line.strip()}")
        else:
            comment = "#" if src_file.suffix == ".py" else "//"
            for lineno, line in enumerate(source_lines, 1):
                if kernel_hardcode.search(line.split(comment, 1)[0]):
                    ERRORS.append(f"prohibited kernel-specific hardcoding in {rel}:{lineno}: {line.strip()}")


for banned in ("usecases/linux/packs/pvscsi.toml", "usecases/linux/scripts/driver.py"):
    if (ROOT / banned).exists():
        ERRORS.append(f"prohibited single-driver hack artifact: {banned}")

if ERRORS:
    print("check_generic_only FAILED:", file=sys.stderr)
    for err in ERRORS:
        print(f"  - {err}", file=sys.stderr)
    sys.exit(1)

print("check_generic_only PASSED (extractor/ & solver/ split verified, zero hand-written usecase Lean, zero AST dumps)")
