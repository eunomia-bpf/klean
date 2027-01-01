#!/usr/bin/env python3
"""Run the whole pipeline on a freestanding C fixture without fetching musl."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[2]))
from usecases.musl.scripts.build import database
from usecases.musl.scripts.sweep import rows, run, summarize_linked


def check_build_paths(root):
    build = root / "build"
    (build / "obj").mkdir(parents=True)
    (root / "src").mkdir()
    (root / "src/unit.c").touch()
    (build / "make.log").write_text("clang -o lib/libc.so obj/unit.lo\n")
    fragment = build / "obj/unit.lo.json"
    entry = dict(directory=str(build), file="../src/unit.c", output="obj/unit.lo")
    fragment.write_text(json.dumps(entry) + ",\n")
    assert database(build) == [entry]
    for change in (dict(directory=str(root / "old")), dict(file="make.log")):
        fragment.write_text(json.dumps(entry | change) + ",\n")
        try:
            database(build)
        except ValueError as err:
            assert "outside the pinned build" in str(err)
        else:
            raise AssertionError("accepted mismatched compilation paths")


def check_linked(root):
    src = root / "leaf.s"
    src.write_text("""
.text
.globl read_slot, alias_slot
.type read_slot,@function
.type alias_slot,@function
read_slot:
alias_slot:
    mov 8(%rdi), %rax
    ret
.size read_slot, .-read_slot

.type scan,@function
scan:
    test %esi, %esi
    je .Ldone
.Lnext:
    movzbl (%rdi), %eax
    inc %rdi
    dec %esi
    jne .Lnext
.Ldone:
    ret
.size scan, .-scan
.type tail_scan,@function
tail_scan:
    jmp scan
.size tail_scan, .-tail_scan
.type call_scan,@function
call_scan:
    push %rbx
    call scan
    pop %rbx
    ret
.size call_scan, .-call_scan

.type outer_scan,@function
outer_scan:
    sub $24, %rsp
    mov %rsi, 8(%rsp)
    call call_scan
    add $24, %rsp
    ret
.size outer_scan, .-outer_scan
.type bad_branch,@function
bad_branch:
    test %eax, %eax
    je .Lwrite
    ret
.Lwrite:
    mov %eax, (%rdi)
    ret
.size bad_branch, .-bad_branch
.type bad_return,@function
bad_return:
    call .Lclobber
    ret
.Lclobber:
    mov %rdi, %rsp
    ret
.size bad_return, .-bad_return
.type bad_continuation,@function
bad_continuation:
    call scan
    mov %eax, (%rdi)
    ret
.size bad_continuation, .-bad_continuation
.type unknown_target,@function
unknown_target:
    jmp *%rax
.size unknown_target, .-unknown_target
.fill 16,1,0x90
.data
.quad read_slot
""")
    image, report = root / "leaf", root / "linked.json"
    solve = HERE.parents[2] / ".lake/build/bin/klean-solve"
    snapshot = root / "ir"
    snapshot.mkdir()
    source = root / "read.c"
    source.write_text("long read_slot(long *p) { return p[1]; }\n"
                      "__attribute__((noinline)) unsigned scan(unsigned char *p, unsigned n) {\n"
                      "  unsigned x = 0; while (n--) x = *p++; return x; }\n"
                      "__attribute__((noinline)) unsigned call_scan(unsigned char *p, unsigned n) { return scan(p, n); }\n"
                      "unsigned outer_scan(unsigned char *p, unsigned n) { return call_scan(p, n); }\n"
                      "extern unsigned other(unsigned char *, unsigned);\n"
                      "unsigned tail_scan(unsigned char *p, unsigned n) { return other(p, n); }\n")
    emit = ["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-O2",
            "-S", "-emit-llvm", source, "-o", snapshot / "read.ll"]
    subprocess.run(emit, check=True)

    def command(bias):
        return [solve, "asm", "--linked", image, "--load-bias", str(bias),
                "--ssa-dir", snapshot, "--json", report]

    def replay(bias):
        subprocess.run(command(bias), check=True)
        return json.loads(report.read_text())

    for mode, bias in [("-no-pie", 0), ("-shared", 0x400000)]:
        subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", mode,
                        "-Wl,-Bsymbolic,-e,read_slot", src, "-o", image], check=True)
        result = replay(bias)
        assert result["LinkedBinaryClosed"] == 7
        assert summarize_linked(report, root, image, [])["LinkedBinaryClosed"] == 7
        # A first-call proof is independent of the callee and continuation.
        for row in result["entries"]:
            if row["symbols"][0] in {"bad_return", "bad_continuation"}:
                assert row["abi"]["calls"] and not row["abi"]["returns"]
                assert "frame" not in row and "residual" not in row
        assert result["abi"]["with_call"] == 4
        assert result["abi"]["with_return"] == 3
        outer, = [r for r in result["entries"] if "outer_scan" in r["symbols"]]
        assert outer["frame"]["call_depth"] == 2 and outer["frame"]["peak"] == 48
        assert result["frame"]["nested_callers"] == 1 and not outer["frame"]["syscall_cut"]
        assert outer["frame"]["ssa"]["name"] == "outer_scan"
        assert result["frame"]["paired"] == 2
        assert result["frame"]["through_return"]["ClosedForProperty"] == 5
        assert result["bounded_leaves"] == 1 and result["read_only"] == 3
        assert result["stack_graphs"] == 1
        closed = {r["symbols"][0]: r for r in result["entries"] if r.get("residual") == []}
        assert set(closed) == {"alias_slot", "scan", "tail_scan", "call_scan"}
        leaf = closed["alias_slot"]
        tail = closed["tail_scan"]["boundary"]
        assert tail["kind"] == "tail" and tail["value"] == closed["scan"]["runtime_pc"]
        assert "ssa" not in tail  # The emitted call names a different destination.
        assert not closed["scan"]["stack_pushes"]
        assert closed["call_scan"]["stack_pushes"] and "ssa" not in closed["call_scan"]
        assert any(r["nested"] and r["pc"] == closed["scan"]["runtime_pc"]
                   for r in closed["call_scan"]["graph"])
        assert closed["scan"]["ssa"]["theorem"].endswith(".flowPaired")
        assert leaf["runtime_pc"] == leaf["address"] + bias and leaf["rank"] == 2
        assert leaf["symbols"] == ["alias_slot", "read_slot"]
        if not bias:
            assert result["paired_read_only"] == 2 and leaf["ssa"]["unit"] == "read.ll"
            # A second source definition makes name-based attribution ambiguous.
            (snapshot / "other.ll").write_text("define void @read_slot() {\nentry:\n  ret void\n}\n")
        else:
            assert result["paired_read_only"] == 1 and "ssa" not in leaf
        raw = image.read_bytes()
        if bias:
            assert result["relocations"]["relative"] == 1
            # Move the dynamic write into the certified instruction window.
            sections = subprocess.check_output(["readelf", "-WS", image], text=True)
            rela, = [line.split(".rela.dyn ")[1] for line in sections.splitlines()
                     if ".rela.dyn " in line]
            offset = int(rela.split()[2], 16)
            image.write_bytes(raw[:offset] + leaf["address"].to_bytes(8, "little") + raw[offset+8:])
            bad = subprocess.run(command(bias), capture_output=True, text=True)
            assert bad.returncode and "invalid relocation footprint" in bad.stderr + bad.stdout
        body = bytes.fromhex(leaf["text"])
        assert raw.count(body) == 1
        # Reverse the MOV direction, preserving the symbol and extent.
        image.write_bytes(raw.replace(body, body.replace(b"\x8b", b"\x89")))
        assert replay(bias)["LinkedBinaryClosed"] == 6
        spill = bytes.fromhex("4889742408")
        assert raw.count(spill) == 1
        # The last byte now overlaps the incoming return address.
        image.write_bytes(raw.replace(spill, bytes.fromhex("4889742411")))
        assert replay(bias)["LinkedBinaryClosed"] == 6
        # Changing the loop load to a store invalidates all dependent graphs,
        # even when the transfer and caller instructions stay unchanged.
        load = bytes.fromhex("0fb607")
        assert raw.count(load) == 1
        image.write_bytes(raw.replace(load, bytes.fromhex("880790")))
        changed = replay(bias)
        assert changed["tiers"]["ClosedForProperty"] == 1
        # A transfer to the callee entry still holds independently of its body.
        assert changed["LinkedBinaryClosed"] == 6 and changed["boundary"]["tail"]["ClosedForProperty"] == 1
        assert changed["abi"]["with_call"] == 4
        assert changed["frame"]["through_return"]["ClosedForProperty"] == 1

    # Keep all linked bytes intact. A store in the innermost SSA body
    # invalidates both callers' joint memory proofs.
    image.write_bytes(raw)
    source.write_text(source.read_text().replace("unsigned x = 0;", "*p = 1; unsigned x = 0;"))
    subprocess.run(emit, check=True)
    changed = replay(bias)
    assert changed["frame"]["paired"] == 0
    assert changed["frame"]["through_return"]["ClosedForProperty"] == 5


def check_registers(root):
    """The same stack height can mask a corrupted save or a wrong restore."""
    src, image, report = root / "registers.s", root / "registers", root / "abi.json"
    src.write_text("""
.text
.globl routine
.type routine,@function
routine:
    push %rbx
    xor %ebx, %ebx
    sub $8, %rsp
    mov %edi, 4(%rsp)
    test %esi, %esi
    je .Lcall
    add $8, %rsp
    pop %rbx
    ret
.Lcall:
    call .Lcallee
    add $8, %rsp
    pop %rbx
    ret
.Lcallee:
    ret
.size routine, .-routine
.fill 16,1,0x90
""")
    solve = HERE.parents[2] / ".lake/build/bin/klean-solve"

    def replay():
        subprocess.run([solve, "asm", "--linked", image, "--load-bias", str(bias),
                        "--json", report], check=True)
        result = json.loads(report.read_text())
        row, = result["entries"]
        assert row["frame"]["residual"] == []  # Independent stack window property.
        return row.get("abi")

    for mode, bias in [("-no-pie", 0), ("-shared", 0x400000)]:
        subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", mode,
                        "-Wl,-e,routine", src, "-o", image], check=True)
        abi = replay()
        assert abi["peak"] == 24 and len(abi["returns"]) == len(abi["calls"]) == 1
        call, = [n for n in abi["graph"] if n["pc"] in abi["calls"]]
        assert call["saves"] == [[3, 2**64 - 8]] and call["offset"] == 2**64 - 16
        original = report.read_bytes()
        assert replay() == abi and original == report.read_bytes()
        raw = image.read_bytes()
        for old, new in [("5bc3e8", "5dc3e8"), ("897c2404", "897c2405")]:
            assert raw.count(bytes.fromhex(old)) == 1
            image.write_bytes(raw.replace(bytes.fromhex(old), bytes.fromhex(new)))
            assert replay() is None


def check_values(root):
    """A syscall number and a narrow return have separate observations."""
    source = root / "value.c"
    source.write_text("""
long transfer(int x) {
    long result;
    __asm__ volatile ("syscall" : "=a"(result) : "a"(12345L), "D"((long)x)
                      : "rcx", "r11", "memory");
    return result;
}
int answer(void) { return -7; }
extern long destination(long);
long forward(int x) { return destination(x); }
""")
    asm = root / "value.s"
    asm.write_text("""
.text
.globl unfixed, spill, cleared, destination
.hidden destination
.type destination,@function
destination:
    mov %rdi, (%rsi)
    ret
.type unfixed,@function
unfixed:
    mov $4, %eax
    mov %rsi, %rax
    syscall
.type spill,@function
spill:
    mov $3, %eax
    mov %rax, (%rdi)
    syscall
.type cleared,@function
cleared:
    xor %eax, %eax
    syscall
.fill 16,1,0x90
""")
    ir = root / "value-ir"
    ir.mkdir()
    image, report = root / "value", root / "values.json"
    cc = ["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-O2", "-fno-discard-value-names"]
    subprocess.run([*cc, "-S", "-emit-llvm", source, "-o", ir / "value.ll"], check=True)

    def replay(bias):
        subprocess.run([HERE.parents[2] / ".lake/build/bin/klean-solve", "asm", "--linked", image,
                        "--load-bias", str(bias), "--ssa-dir", ir, "--json", report], check=True)
        result = json.loads(report.read_text())
        by_name = {r["symbols"][0]: r for r in result["entries"]}
        assert result["LinkedBinaryClosed"] == 5 and len(by_name) == 7
        assert by_name["unfixed"]["frame"]["syscall_cut"]
        assert "frame" not in by_name["spill"]
        forward = by_name["forward"]["boundary"]
        assert forward["kind"] == "tail" and forward["ssa"]["site"]["callee"] == "destination"
        assert forward["value"] == by_name["destination"]["address"] + bias
        assert result["boundary"]["syscall"]["ClosedForProperty"] == 2
        assert result["boundary"]["ret"]["ClosedForProperty"] == 1
        assert by_name["answer"]["boundary"]["value"] == 2**32 - 7
        assert "ssa" in by_name["answer"]["boundary"]
        assert by_name["cleared"]["boundary"]["value"] == 0
        assert "boundary" not in by_name["unfixed"] and "boundary" not in by_name["spill"]
        return result, by_name["transfer"]["boundary"]

    for mode, bias in [("-no-pie", 0), ("-shared", 0x400000)]:
        subprocess.run([*cc, "-nostdlib", mode, "-Wl,-e,transfer", source, asm, "-o", image], check=True)
        result, entry = replay(bias)
        assert entry["value"] == 12345 and entry["ssa"]["site"]["text"] == "syscall"
        assert result["paired_entries"] == 3
        # A changed immediate still proves the binary property but loses SSA agreement.
        raw = image.read_bytes()
        body = bytes.fromhex("".join(entry["chunks"]))
        assert raw.count(body) == 1 and body.count(b"\x39\x30\x00\x00") == 1
        image.write_bytes(raw.replace(body, body.replace(b"\x39\x30", b"\x38\x30")))
        result, entry = replay(bias)
        assert entry["value"] == 12344 and "ssa" not in entry
        assert result["paired_entries"] == 2


def main():
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp).resolve()
        check_build_paths(build)
        check_linked(build)
        check_registers(build)
        check_values(build)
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
        assert result["functions"] == 10
        assert result["cutpoints"]["StepBound"]["ClosedForProperty"] == 6
        assert result["cutpoints"]["AccessOrder"]["ClosedForProperty"] == 2
        ordered = {r["name"] for r in rows(work / "cutpoints.jsonl") if "AccessOrder" in r["plans"]}
        assert ordered == {"copy_byte", "store_count"}
        statuses = {row["name"]: row["status"] for row in rows(work / "graph.jsonl")}
        assert statuses["paired"] == "candidate"
        assert statuses["missing_release"] == "exit-conflict"
        assert result["flow"]["active"]["functions"] == 1
        assert result["flow"]["tiers"]["ClosedForProperty"] == 0
        assert result["bounds"]["tiers"]["LocallyCertified"] == 2
        assert result["ssa"]["read_only"]["tiers"]["ClosedForProperty"] == 2
        assert result["ssa"]["defined_stores"]["tiers"]["ClosedForProperty"] == 1
        assert result["ssa"]["defined_stores"]["gaps"]["residual softwareContract"] == 1
        assert result["ssa"]["access_order"]["tiers"]["ClosedForProperty"] == 2
        limits = {r["name"]: r["limit"] for r in rows(work / "step-bounds.jsonl")}
        assert limits["read_swapped"] == 3 and limits["store_count"] == 4
        assert "paired" not in limits
        for key, prop in result["ssa"].items():
            stem = key.replace("_", "-")
            gaps = {r["name"]: r["reason"] for r in rows(work / f"{stem}-gaps.jsonl")}
            closed = {r["name"] for r in rows(work / f"{stem}.jsonl") if not r["residual"]}
            assert gaps.keys() == statuses.keys() - closed
            assert sum(prop["gaps"].values()) == len(gaps)
            if key == "read_only":
                assert closed == {"read_byte", "read_swapped"}
            if key == "access_order":
                assert closed == {"copy_byte", "store_count"}
                assert gaps["read_after_write"] == "access order or control flow"
            if key == "defined_stores":
                assert gaps["store_count"] == "call or external effect"
        asm = result["assembly"]
        assert asm["sites"] == asm["MissingBinaryBinding"] == 2
        assert asm["contracts"]["syscall"] == {"x86System": 1}
        syscall, = (edge for row in rows(work / "asm-index.jsonl") for edge in row.get("cfg", [])
                    if edge.get("platform") == "syscall")
        assert syscall["number_operand"] == 0 and syscall["number_certificate"]
        assert syscall["register_binding"] == syscall["handler"] == syscall["return_path"] == "external"
        assert asm["tiers"]["LocallyCertified"] == 2
        assert asm["tiers"]["ConditionallyMachineVerified"] == 1
        assert asm["tiers"]["ClosedForProperty"] == 0
        print("musl smoke passed")


if __name__ == "__main__":
    main()
