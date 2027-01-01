#!/usr/bin/env python3
"""Exercise the LLVM and ELF paths without a target archive or system libc."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from sweep import digest, extract, flow, linked, run, selectors


def check(build):
    src = HERE / "fixture.c"
    image = build / "fixture"
    args = ["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-O2", "-g",
            "-fno-discard-value-names", "-c", str(src), "-o", "fixture.o"]
    run(*args, cwd=build)
    run("clang", "-target", "x86_64-linux-gnu", "-nostdlib", "-no-pie", "-Wl,-e,dispatch",
        build / "fixture.o", "-o", image)
    entry = dict(directory=str(build), file=str(src), arguments=args, output="fixture.o")
    (build / "compile_commands.json").write_text(json.dumps([entry]))
    inventory = extract(build, build)
    assert inventory["functions"] == 4 and inventory["inline_asm"] == 1
    # These replays share only the immutable IR snapshot and executable.
    with ThreadPoolExecutor(2) as pool:
        graph_job = pool.submit(flow, build, inventory["functions"])
        selector_job = pool.submit(selectors, build, build)
        result = linked(build, image, build)
        graph, selection = graph_job.result(), selector_job.result()
    site, = graph["indirect_sites"]
    assert site["caller"] == "dispatch" and set(site["targets"]) == {"send_byte", "skip_byte"}
    assert graph["scc"]["read_only"]["after"]["ClosedForProperty"] > 0
    assert graph["scc"]["step_bound"]["after"]["ClosedForProperty"] > 0
    assert selection["cutpoints"]["StepBound"]["ClosedForProperty"] > 0
    assert selection["reduced_product"]["tiers"]["ClosedForProperty"] > 0
    assert result["sha256"] == digest(image)
    assert result["boundary"]["syscall"]["ClosedForProperty"] == 1
    assert result["LinkedBinaryClosed"] > 0
    print("BusyBox dispatch smoke passed")


if __name__ == "__main__":
    run(sys.executable, HERE / "test_runtime.py")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
