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
for top in ("extractor", "solver", "EnvSpec", "Klean"):
    base = ROOT / top
    if not base.exists():
        continue
    for lean_file in sorted(base.rglob("*.lean")):
        rel = lean_file.relative_to(ROOT).as_posix()
        if rel.endswith("AxiomSelftest.lean"):
            continue
        in_block = False
        for lineno, line in enumerate(lean_file.read_text(encoding="utf-8").splitlines(), 1):
            if "/-" in line and "-/" not in line:
                in_block = True
                continue
            if "-/" in line:
                in_block = False
                continue
            if in_block:
                continue
            code = line.split("--", 1)[0]
            code_no_str = re.sub(r'"(?:\\.|[^"\\])*"', '""', code)
            if bad_kw.search(code_no_str):
                ERRORS.append(f"forbidden Lean construct in {rel}:{lineno}: {line.strip()}")


kernel_hardcode = re.compile(
    r'\b(task_struct|mm_struct|vm_area_struct|_raw_spin_lock|raw_spin_lock|'
    r'spin_lock_irqsave|copy_from_user|_copy_from_user|copy_to_user|rcu_read_lock|'
    r'preempt_disable|preempt_count|__preempt_count|vmlinux|busybox|serial8250|uart8250|'
    r'ksys_write|__x64_sys_write|sys_write|applet_main|echo_main|printk|_printk|'
    r'pvscsi|e1000|8139cp|0x3f[89a-f]|0x2f[89a-f]|0xffffffff8[0-9a-f]{7})\b|hello\s+world',
    re.IGNORECASE,
)
# EnvSpec/ is covered too: target-specific names belong in declarative
# manifests (e.g. EnvSpec/*.toml), never in Lean source. The kernel_hardcode
# scan below therefore also covers EnvSpec/.lean (toml manifests are data,
# not code, and are exempt).
for top in ("extractor", "solver", "EnvSpec"):
    base = ROOT / top
    if not base.exists():
        continue
    for src_file in sorted(base.rglob("*")):
        if src_file.suffix not in (".lean", ".py", ".rs"):
            continue
        rel = src_file.relative_to(ROOT).as_posix()
        in_block = False
        for lineno, line in enumerate(src_file.read_text(encoding="utf-8", errors="ignore").splitlines(), 1):
            if src_file.suffix == ".lean":
                if "/-" in line and "-/" not in line:
                    in_block = True
                    continue
                if "-/" in line:
                    in_block = False
                    continue
                if in_block:
                    continue
                code = line.split("--", 1)[0]
            elif src_file.suffix == ".py":
                code = line.split("#", 1)[0]
            else:
                code = line.split("//", 1)[0]
            if kernel_hardcode.search(code):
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
