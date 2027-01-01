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
from usecases.musl.scripts.sweep import rows, run, summarize_linked, summarize_scc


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
    mov 8(%rdi,%rsi,8), %rax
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
    xor %ebx, %ebx
    call scan
    pop %rbx
    ret
.size call_scan, .-call_scan

.type outer_scan,@function
outer_scan:
    sub $24, %rsp
    movsd (%rdi), %xmm0
    addsd %xmm1, %xmm0
    movups %xmm0, 8(%rsp)
    cvttsd2si %xmm0, %rax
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
    source.write_text("long read_slot(long *p, long i) { return p[i + 1]; }\n"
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
        assert result["LinkedBinaryClosed"] == 5
        assert summarize_linked(report, root, image, [])["LinkedBinaryClosed"] == 5
        outer, = [r for r in result["entries"] if "outer_scan" in r["symbols"]]
        assert outer["frame"]["call_depth"] == 2 and outer["frame"]["peak"] == 48
        assert result["frame"]["nested_callers"] == 1 and not outer["frame"]["syscall_cut"]
        assert outer["frame"]["ssa"]["name"] == "outer_scan"
        assert result["frame"]["paired"] == 2
        assert result["frame"]["through_return"]["ClosedForProperty"] == 5
        assert result["frame"]["callee_saved"]["ClosedForProperty"] == 5
        assert outer["frame"]["callee_saved"]
        assert result["frame"]["simd_graphs"] == 1 and outer["frame"]["has_simd"]
        if not bias:
            original = report.read_bytes()
            assert replay(bias) == result and report.read_bytes() == original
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
        # POP RCX instead of RBX balances the stack but loses the saved
        # value in this function and in its caller.
        assert raw.count(b"\x5b\xc3") == 1
        image.write_bytes(raw.replace(b"\x5b\xc3", b"\x59\xc3"))
        changed = replay(bias)
        assert changed["frame"]["through_return"]["ClosedForProperty"] == 5
        assert changed["frame"]["callee_saved"]["ClosedForProperty"] == 3
        assert {r["symbols"][0] for r in changed["entries"]
                if "frame" in r and not r["frame"]["callee_saved"]} == {"call_scan", "outer_scan"}
        assert summarize_linked(report, root, image, [])["LinkedBinaryClosed"] == 5
        body = bytes.fromhex(leaf["text"])
        assert raw.count(body) == 1
        # Reverse the MOV direction, preserving the symbol and extent.
        image.write_bytes(raw.replace(body, body.replace(b"\x8b", b"\x89")))
        assert replay(bias)["LinkedBinaryClosed"] == 4
        spill = bytes.fromhex("4889742408")
        assert raw.count(spill) == 1
        # The last byte now overlaps the incoming return address.
        image.write_bytes(raw.replace(spill, bytes.fromhex("4889742411")))
        assert replay(bias)["LinkedBinaryClosed"] == 4
        # The high half of a packed spill must miss the saved return word.
        packed = bytes.fromhex("0f11442408")
        assert raw.count(packed) == 1
        image.write_bytes(raw.replace(packed, packed[:-1] + b"\x09"))
        changed = replay(bias)
        assert changed["LinkedBinaryClosed"] == 4 and changed["frame"]["simd_graphs"] == 0
        # Converting to RBX instead of RAX preserves the stack window only.
        convert = bytes.fromhex("f2480f2cc0")
        assert raw.count(convert) == 1
        image.write_bytes(raw.replace(convert, convert[:-1] + b"\xd8"))
        changed = replay(bias)
        assert changed["frame"]["through_return"]["ClosedForProperty"] == 5
        assert changed["frame"]["callee_saved"]["ClosedForProperty"] == 4
        # Changing the loop load to a store invalidates all dependent graphs,
        # even when the transfer and caller instructions stay unchanged.
        load = bytes.fromhex("0fb607")
        assert raw.count(load) == 1
        image.write_bytes(raw.replace(load, bytes.fromhex("880790")))
        changed = replay(bias)
        assert changed["tiers"]["ClosedForProperty"] == 1
        # A transfer to the callee entry still holds independently of its body.
        assert changed["LinkedBinaryClosed"] == 2 and changed["boundary"]["tail"]["ClosedForProperty"] == 1

    # Keep all linked bytes intact. A store in the innermost SSA body
    # invalidates both callers' joint memory proofs.
    image.write_bytes(raw)
    source.write_text(source.read_text().replace("unsigned x = 0;", "*p = 1; unsigned x = 0;"))
    subprocess.run(emit, check=True)
    changed = replay(bias)
    assert changed["frame"]["paired"] == 0
    assert changed["frame"]["through_return"]["ClosedForProperty"] == 5


def check_copies(root):
    """An unsized dispatch jumps ahead to an aliased forward entry."""
    source = root / "copies.s"
    source.write_text("""
.text
.globl choose, stream, alternate
.type choose,@function
choose:
    mov %rdi,%rax
    sub %rsi,%rax
    cmp %rdx,%rax
    jae .Lstream
    mov %rdx,%rcx
    lea -1(%rdi,%rdx),%rdi
    lea -1(%rsi,%rdx),%rsi
    std
    rep movsb
    cld
    lea 1(%rdi),%rax
    ret
.type stream,@function
.type alternate,@function
stream:
alternate:
.Lstream:
    mov %rdi,%rax
    cmp $8,%rdx
    jb .Lwide
    test $7,%edi
    je .Lwide
.Lalign:
    movsb
    dec %rdx
    test $7,%edi
    jne .Lalign
.Lwide:
    mov %rdx,%rcx
    shr $3,%rcx
    rep movsq
    and $7,%edx
    je .Lret
.Lbytes:
    movsb
    dec %edx
    jne .Lbytes
.Lret:
    ret
.size stream, .-stream
.data
.quad choose
""")
    # A same-named scalar definition cannot earn a read-only pair for a copy.
    snapshot = root / "copy-ir"
    snapshot.mkdir()
    (snapshot / "choose.ll").write_text("define i32 @choose() {\nentry:\n  ret i32 1\n}\n")
    image, report = root / "copies", root / "copies.json"
    solve = HERE.parents[2] / ".lake/build/bin/klean-solve"

    def replay(bias):
        subprocess.run([solve, "asm", "--linked", image, "--load-bias", str(bias),
                        "--ssa-dir", snapshot, "--json", report], check=True)
        return json.loads(report.read_text())

    for mode, bias in [("-no-pie", 0), ("-shared", 0x400000)]:
        subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", mode,
                        "-Wl,-Bsymbolic,-e,choose", source, "-o", image], check=True)
        result = replay(bias)
        dispatch, forward = result["entries"]
        assert forward["symbols"] == ["alternate", "stream"]
        assert forward["copy"]["kind"] == "forward"
        assert dispatch["copy"]["kind"] == "move"
        assert dispatch["copy"]["target"] == forward["runtime_pc"] == forward["address"] + bias
        assert result["copy"]["forward"]["ClosedForProperty"] == 1
        assert result["copy"]["move"]["ClosedForProperty"] == 1
        assert result["LinkedBinaryClosed"] == 2 and result["paired_entries"] == 0
        assert summarize_linked(report, root, image, [])["LinkedBinaryClosed"] == 2
        raw = image.read_bytes()
        if bias:
            original = report.read_bytes()
            assert replay(bias) == result and report.read_bytes() == original
            # The summary must not credit a move with an orphaned target.
            dispatch["copy"]["target"] += 1
            report.write_text(json.dumps(result))
            try:
                summarize_linked(report, root, image, [])
            except ValueError as err:
                assert "missing forward copy target" in str(err)
            else:
                raise AssertionError("accepted an unmatched copy target")
        # Moving the JAE one byte into the target loses just the dispatch.
        branch = bytes.fromhex(dispatch["copy"]["chunks"][3])
        assert branch[0] == 0x73 and raw.count(branch) == 1
        image.write_bytes(raw.replace(branch, bytes([0x73, branch[1] + 1])))
        changed = replay(bias)
        assert changed["LinkedBinaryClosed"] == 1
        assert changed["copy"]["move"]["ClosedForProperty"] == 0
        # REP STOSQ has the same width but cannot discharge either copy.
        wide = bytes.fromhex("f348a5")
        assert raw.count(wide) == 1
        image.write_bytes(raw.replace(wide, bytes.fromhex("f348ab")))
        assert replay(bias)["LinkedBinaryClosed"] == 0


def check_continuations(root):
    """Two save entries share a restore, with different record base registers."""
    source = root / "resume.s"
    source.write_text("""
.text
.globl put, alias_put, get, put_again
.type put,@function
.type alias_put,@function
.type get,@function
.type put_again,@function
.macro save_record
    mov %r9,-8(%rsi)
    lea 8(%rsp),%rcx
    mov %rcx,(%rsi)
    mov (%rsp),%rcx
    mov %rcx,8(%rsi)
    xor %eax,%eax
    ret
.endm
put:
alias_put:
    save_record
get:
    xor %eax,%eax
    cmp $1,%edi
    adc %edi,%eax
    mov (%r8),%rsp
    mov -8(%r8),%r9
    jmp *8(%r8)
put_again:
    save_record
.data
.quad put
""")
    image, report = root / "resume", root / "resume.json"
    snapshot = root / "resume-ir"
    snapshot.mkdir()
    (snapshot / "put.ll").write_text("define i32 @put() {\nentry:\n  ret i32 0\n}\n")
    solve = HERE.parents[2] / ".lake/build/bin/klean-solve"

    def replay(bias):
        subprocess.run([solve, "asm", "--linked", image, "--load-bias", str(bias),
                        "--ssa-dir", snapshot, "--json", report], check=True)
        result = json.loads(report.read_text())
        assert summarize_linked(report, root, image, [])["resume"] == result["resume"]
        return result

    for mode, bias in [("-no-pie", 0), ("-shared", 0x400000)]:
        subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", mode,
                        "-Wl,-Bsymbolic,-e,put", source, "-o", image], check=True)
        result = replay(bias)
        first, get, second = result["entries"]
        assert first["symbols"] == ["alias_put", "put"]
        assert result["LinkedBinaryClosed"] == 3 and result["paired_entries"] == 0
        pairs = result["resume"]["pairs"]
        assert pairs["Extracted"] == pairs["ConditionallyMachineVerified"] == 2
        assert pairs["ClosedForProperty"] == 0 and pairs["residual"]
        assert result["resume"]["save"]["ClosedForProperty"] == 2
        assert result["resume"]["restore"]["ClosedForProperty"] == 1
        assert get["resume"]["peers"] == [r["address"] + bias for r in (first, second)]
        assert all(r["resume"]["peers"] == [get["address"] + bias] for r in (first, second))
        first["resume"]["peers"][0] += 1
        report.write_text(json.dumps(result))
        try:
            summarize_linked(report, root, image, [])
        except ValueError as err:
            assert "inconsistent continuation pairs" in str(err)
        else:
            raise AssertionError("accepted a mismatched continuation PC")
        raw = image.read_bytes()
        # A one-byte overlap invalidates only the first record.
        store = bytes.fromhex("4c894ef8")
        assert raw.count(store) == 2
        image.write_bytes(raw.replace(store, bytes.fromhex("4c894ef9"), 1))
        changed = replay(bias)
        assert changed["LinkedBinaryClosed"] == 2
        assert changed["resume"]["pairs"]["ConditionallyMachineVerified"] == 1
        assert "resume" not in changed["entries"][0]
        # A different jump slot still decodes but matches neither save.
        jump = bytes.fromhex("41ff6008")
        assert raw.count(jump) == 1
        image.write_bytes(raw.replace(jump, bytes.fromhex("41ff6009")))
        changed = replay(bias)
        assert changed["LinkedBinaryClosed"] == 0
        assert changed["resume"]["pairs"]["Extracted"] == 2
        assert changed["resume"]["pairs"]["ConditionallyMachineVerified"] == 0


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
long reordered(void) {
    long result;
    __asm__ volatile ("syscall" : "=a"(result) : "D"(24679L), "0"(24680L)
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
        assert result["LinkedBinaryClosed"] == 6 and len(by_name) == 8
        assert by_name["unfixed"]["frame"]["syscall_cut"]
        assert not by_name["unfixed"]["frame"]["callee_saved"]
        assert "frame" not in by_name["spill"]
        forward = by_name["forward"]["boundary"]
        assert forward["kind"] == "tail" and forward["ssa"]["site"]["callee"] == "destination"
        assert forward["value"] == by_name["destination"]["address"] + bias
        assert result["boundary"]["syscall"]["ClosedForProperty"] == 3
        assert result["boundary"]["ret"]["ClosedForProperty"] == 1
        assert by_name["answer"]["boundary"]["value"] == 2**32 - 7
        assert "ssa" in by_name["answer"]["boundary"]
        assert by_name["cleared"]["boundary"]["value"] == 0
        assert "boundary" not in by_name["unfixed"] and "boundary" not in by_name["spill"]
        return result, by_name["transfer"]["boundary"], by_name["reordered"]["boundary"]

    for mode, bias in [("-no-pie", 0), ("-shared", 0x400000)]:
        subprocess.run([*cc, "-nostdlib", mode, "-Wl,-e,transfer", source, asm, "-o", image], check=True)
        result, entry, other = replay(bias)
        assert entry["value"] == 12345 and entry["ssa"]["site"]["text"] == "syscall"
        assert other["value"] == 24680 and other["ssa"]["site"]["operands"] == ["i64 24679", "i64 24680"]
        for slot, obs in enumerate([entry, other]):
            assert obs["ssa"]["number_operand"] == slot
            assert obs["ssa"]["theorem"] == "Solver.Certificate.LinkedValue.pairedNumber"
        assert result["paired_entries"] == 4
        # Both binary observations survive the mutation. Matching the first
        # argument is insufficient when output zero is tied to input one.
        raw = image.read_bytes()
        for obs in [entry, other]:
            body = bytes.fromhex("".join(obs["chunks"]))
            imm = obs["value"].to_bytes(4, "little")
            assert raw.count(body) == 1 and body.count(imm) == 1
            raw = raw.replace(body, body.replace(imm, (obs["value"] - 1).to_bytes(4, "little")))
        image.write_bytes(raw)
        result, entry, other = replay(bias)
        assert entry["value"] == 12344 and "ssa" not in entry
        assert other["value"] == 24679 and "ssa" not in other
        assert result["paired_entries"] == 2


def check_scc(work, result):
    props = result["scc"]["properties"]
    callers = str(HERE / "callers.c")
    for key, expected in {
        "read_only": {"forwarded"},
        "step_bounds": {"forwarded", "read_clear", "clear_read"},
        "defined_stores": {"read_clear", "clear_read"},
        "access_order": {"read_clear"},
    }.items():
        prop = props[key]
        assert prop["tiers"]["Extracted"] == result["functions"]
        assert prop["tiers"]["callers_with_imports"] == len(expected)
        assert {r["name"] for r in prop["scc_only"] if r["unit"] == callers} == expected
        assert prop["both"] + len(prop["local_only"]) == result["ssa"][key]["tiers"]["ClosedForProperty"]
        assert prop["both"] + len(prop["scc_only"]) == prop["tiers"]["ClosedForProperty"]

    graph = json.loads((work / "scc-memory.json").read_text())
    inventory = {(r["unit"], r["name"], r["implementation"]): (r["unit"], r["name"])
                 for r in graph["rows"]}
    support = next(r for r in graph["rows"] if r["name"] == "read_byte")
    root = next(r for r in graph["rows"] if r["name"] == "copy_byte")
    local = {"access_order": {(root["unit"], root["name"]): root["definition_sha256"]}}
    caller = next(r for r in graph["rows"] if r["name"] == "read_clear")
    assert not support["access_order"]["relevant"]
    assert props["access_order"]["tiers"]["supporting_bodies"] == 2
    summarize_scc(graph, inventory, local, ["access_order"])
    # Keep the total number of rows fixed while breaking their identity,
    # replay status or the distinction between roots and supporting bodies.
    for record, field, value in [(support, "implementation", "stale"),
                                 (root, "definition_sha256", "changed"),
                                 (caller["sites"][0], "targets", []),
                                 (graph["stats"], "replayed", False),
                                 (support["access_order"], "relevant", True)]:
        original = record[field]
        record[field] = value
        try:
            summarize_scc(graph, inventory, local, ["access_order"])
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted altered SCC {field}")
        record[field] = original


def main():
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp).resolve()
        check_build_paths(build)
        check_linked(build)
        check_values(build)
        check_copies(build)
        check_continuations(build)
        work = build / "run"
        args = ["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-O2", "-g",
                "-fno-discard-value-names", "-c"]
        (build / "compile_commands.json").write_text(json.dumps([
            dict(directory=str(build), file=str(src), arguments=[*args, str(src), "-o", src.stem + ".o"])
            for src in (HERE / "fixture.c", HERE / "callers.c")]))
        pack = build / "fixture.toml"
        pack.write_text('''ssa = ["read_only", "step_bounds", "defined_stores", "access_order"]
[buffers.read_byte]
"arg:0" = [1, 1, 0]
[buffers.clear_byte]
"arg:0" = [1, 0, 1]
''')
        result = run(build, work, build / "lock", pack)
        assert result["functions"] == 14
        check_scc(work, result)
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
        assert asm["sites"] == asm["MissingBinaryBinding"] == 3
        load, = (row for row in rows(work / "asm-index.jsonl") if row["function"] == "thread_word")
        assert load["category"] == "x86lean" and load["machine_effect"] == load["instruction"] + "Machine"
        assert asm["machine"]["by_instruction"][load["instruction"]] == 1
        assert asm["contracts"]["syscall"] == {"x86System": 1}
        syscall, = (edge for row in rows(work / "asm-index.jsonl") for edge in row.get("cfg", [])
                    if edge.get("platform") == "syscall")
        assert syscall["number_operand"] == 0 and syscall["number_certificate"]
        assert syscall["register_binding"] == syscall["handler"] == syscall["return_path"] == "external"
        assert asm["tiers"]["LocallyCertified"] == 3
        assert asm["tiers"]["ConditionallyMachineVerified"] == 2
        assert asm["tiers"]["ClosedForProperty"] == 0
        print("musl smoke passed")


if __name__ == "__main__":
    main()
