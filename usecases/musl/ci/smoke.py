#!/usr/bin/env python3
"""Run the whole pipeline on a freestanding C fixture without fetching musl."""
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[2]))
from usecases.musl.scripts.sweep import rows, run


def main():
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp).resolve()
        work = build / "run"
        src = HERE / "fixture.c"
        args = ["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-O2", "-g",
                "-fno-discard-value-names", "-c", str(src), "-o", "fixture.o"]
        (build / "compile_commands.json").write_text(json.dumps([
            dict(directory=str(build), file=str(src), arguments=args)]))
        pack = build / "fixture.toml"
        pack.write_text('''ssa = ["read_only", "step_bounds", "defined_stores", "access_order"]
[buffers.read_byte]
"arg:0" = [1, 1, 0]
[buffers.clear_byte]
"arg:0" = [1, 0, 1]
''')
        result = run(build, work, build / "lock", pack)
        assert result["functions"] == 6
        statuses = {row["name"]: row["status"] for row in rows(work / "graph.jsonl")}
        assert statuses["paired"] == "candidate"
        assert statuses["missing_release"] == "exit-conflict"
        assert result["flow"]["active"]["functions"] == 1
        assert result["flow"]["tiers"]["ClosedForProperty"] == 0
        assert result["bounds"]["tiers"]["LocallyCertified"] == 2
        assert result["ssa"]["read_only"]["tiers"]["ClosedForProperty"] == 1
        assert result["ssa"]["defined_stores"]["tiers"]["ClosedForProperty"] == 1
        asm = result["assembly"]
        assert asm["sites"] == asm["MissingBinaryBinding"] == 2
        assert asm["contracts"]["syscall"].total() == 1
        assert not asm["contracts"]["syscall"]["interface_mismatch"]
        assert asm["tiers"]["LocallyCertified"] >= 1
        assert asm["tiers"]["ClosedForProperty"] == 0
        print("musl smoke passed")


if __name__ == "__main__":
    main()
