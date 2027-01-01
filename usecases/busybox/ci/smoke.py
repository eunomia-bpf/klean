#!/usr/bin/env python3
"""Exercise the LLVM and ELF paths without a target archive or system libc."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from sweep import digest, extract, flow, linked, linked_array, match_dispatch, replay_imports, run, selectors
from pointers import load_map, locate


def check_imports(build):
    provider = build / "handlers.so"
    client = build / "caller"
    cc = ["clang", "-target", "x86_64-linux-gnu", "-nostdlib", "-x", "assembler", "-"]
    # Exercise weak binding and a zero-sized assembly symbol as well as a
    # sized definition. The caller references one through each relocation form.
    run(*cc, "-shared", "-o", provider, text=True, input="""
        .text
        .weak first
        .type first,@function
    first: ret
        .size first, .-first
        .globl second
        .type second,@function
    second: ret
    """)
    run(*cc, "-x", "none", "-no-pie", "-Wl,-e,start", provider, "-o", client,
        text=True, input="""
        .globl start
    start: call first@PLT
        jmp *second@GOTPCREL(%rip)
    """)
    result = replay_imports(client, provider, build, ["first", "second"])
    assert result["tiers"]["ClosedForProperty"] == 2
    a, b = result["entries"]
    assert {r["name"]: (r["kind"], r["size"]) for r in (a, b)} == {
        "first": (7, 1), "second": (6, 0)}
    # Check rejection by the kernel on the very same files and symbol rows.
    loads, _ = load_map(provider.read_bytes(), provider)
    seg, _, _ = locate(loads, a["pc"], 1)
    code = (build / "imports.proof").read_text()
    for change in ["name := row0.name.dropLast", "kind := row1.kind",
                   "source := row1.source", "site := row1.site", "pc := row1.pc",
                   "size := row0.size + 1", "target := row1.target, pc := row1.pc, size := row1.size"]:
        code += (f"example : matchesEntry Client.binary Provider.binary Provider.seg{seg} "
                 f"{{ row0 with {change} }} = false := by decide +kernel\n")
    run("lake", "env", "lean", "-DwarningAsError=true", "--stdin", input=code, text=True)


def check(build):
    check_imports(build)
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
        # The release sweep additionally pairs every eligible SSA and ELF entry.
        linked_job = pool.submit(linked, image, build)
        table_job = pool.submit(linked_array.replay, image, build / "ir", "commands")
        graph = flow(build, inventory["functions"])
        selection = selectors(build, build)
        table = match_dispatch(table_job.result(), graph)
        result = linked_job.result()
    assert table["sha256"] == digest(image)
    assert [t["name"] for t in table["destinations"]] == ["send_byte", "skip_byte"]
    assert table["tiers"]["ClosedForProperty"] == 2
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
