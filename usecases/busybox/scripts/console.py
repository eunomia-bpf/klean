#!/usr/bin/env python3
"""Replay the full echo write and exit request against three existing ELF files."""
import argparse
from collections import deque
import json
import os
from pathlib import Path
import re
import tempfile
import tomllib

from sweep import ROOT, check_echo_trace, digest, linked_array, run
import imports
import pointers
import translated
import user_copy

PACKS = ROOT / "usecases/linux/packs"
WORDS = ["hello", "world"]


def capture(image, libc, work):
    """Keep host evidence separate from the proposed port schedule."""
    path = work / "echo.strace"
    env = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    proc = run("strace", "-i", "-qq", "-a", "0", "-xx", "-s", "64",
               "-e", "trace=write,writev,exit,exit_group", "-o", path, "--",
               libc, image, "echo", *WORDS, env=env, capture_output=True)
    if proc.stderr or proc.stdout != (" ".join(WORDS) + "\n").encode():
        raise ValueError("unexpected echo output")
    calls = work / "echo.calls"
    lines, ips = [], []
    for line in path.read_text().splitlines():
        match = re.fullmatch(r"\[([0-9a-fA-F]+)\]\s+(.+)", line)
        if not match:
            raise ValueError("expected strace instruction pointers")
        ips.append(int(match[1], 16))
        lines.append(match[2])
    calls.write_text("\n".join(lines) + "\n")
    check_echo_trace(calls, proc.stdout)
    return proc.stdout, ips


def fragment(libc, symbol, resume):
    """Propose the consecutive moves immediately preceding the first trap."""
    listing = run("objdump", "-dw", f"--disassemble={symbol}", libc,
                  text=True, capture_output=True).stdout
    cuts = []
    for line in listing.splitlines():
        columns = line.split("\t")
        if len(columns) < 3:
            continue
        pc, raw = int(columns[0].strip().rstrip(":"), 16), bytes.fromhex(columns[1])
        op = columns[2].split()[0]
        if op == "syscall":
            if not cuts or resume < pc + len(raw):
                break
            return dict(pc=cuts[0][0], chunks=[bs for _, bs in cuts] + [list(raw)],
                        bias=resume - pc - len(raw), resume=resume)
        if op == "mov":
            cuts.append((pc, list(raw)))
        else:
            cuts.clear()
    raise ValueError(f"no move sequence ending in a syscall in {symbol}")


def instructions(libc, symbol=None, span=None):
    """Propose instruction boundaries, optionally within a single symbol
    or a half-open address range."""
    options = [] if symbol is None else [f"--disassemble={symbol}"]
    if span is not None:
        options = ["-d", f"--start-address={span[0]}", f"--stop-address={span[1]}"]
    listing = run("objdump", "-dw", *options, libc, text=True, capture_output=True).stdout
    code = {}
    for line in listing.splitlines():
        fields = line.split("\t")
        if len(fields) >= 3 and re.fullmatch(r"\s*[0-9a-f]+:", fields[0]):
            pc = int(fields[0].strip()[:-1], 16)
            code[pc] = bytes.fromhex(fields[1]), fields[2].split()
    return code


def return_edges(code, caller, callee, resume, finish, bias):
    """Propose two installed edges, never infer a RET target from file order."""
    start = resume - bias
    if start not in code:
        raise ValueError("missing resumed instruction")
    # Only consider the exit caller and the exit function itself. An
    # arbitrary reference elsewhere in the library need not be on this path.
    direct = [pc for pc, (_, fields) in caller.items()
              if fields[0] in ("call", "jmp") and len(fields) > 1
              and re.fullmatch("[0-9a-f]+", fields[1]) and int(fields[1], 16) == finish]
    previous = [pc for pc, (raw, fields) in callee.items()
                if pc + len(raw) == finish and fields[0] not in ("call", "ret", "syscall")
                and not fields[0].startswith(("j", "nop"))]
    if not direct and not previous:
        raise ValueError("missing transfer to exit fragment")
    transfer, = direct or previous
    return [(bias + pc, list(code[pc][0])) for pc in (start, transfer)]


def route(code, start, stop, bias):
    """Propose a direct-control path. Lean checks fetch, decoding and effects."""
    pending = deque([start])
    parent = {start: None}
    while pending:
        pc = pending.popleft()
        if pc == stop:
            cuts = []
            while parent[pc] is not None:
                pc = parent[pc]
                cuts.append((bias + pc, list(code[pc][0])))
            return cuts[::-1]
        if pc not in code:
            continue
        raw, fields = code[pc]
        op = fields[0]
        edges = []
        if op.startswith("j") or op == "call":
            if len(fields) > 1 and re.fullmatch("[0-9a-f]+", fields[1]):
                edges.append(int(fields[1], 16))
        if op not in ("jmp", "call", "ret", "syscall"):
            edges.append(pc + len(raw))
        for dst in edges:
            if dst not in parent:
                pending.append(dst)
                parent[dst] = pc
    raise ValueError("no direct route from import to syscall fragment")


def client_path(code, app):
    """Follow descriptor setup through the local wrappers and the write PLT."""
    pop, = [pc for pc, (_, fields) in app.items() if fields[:2] == ["pop", "%rdi"]]
    push, = [pc for pc, (raw, fields) in app.items()
             if fields[0] == "push" and pc + len(raw) == pop]
    plt, = {int(fields[1], 16) for _, fields in code.values()
            if fields[0] == "call" and fields[-1] == "<write@plt>"}
    return route(code, push, plt, 0) + [(plt, list(code[plt][0]))]


def slices(cuts):
    return ", ".join(f"⟨{pc}, {raw}⟩" for pc, raw in cuts)


def handler_layout(raw, loads, entry, size, count):
    """Propose two sites in one executable range and scratch beyond all PT_LOADs."""
    seg = translated.executable(loads, entry, size)
    if seg is None:
        raise ValueError("syscall handler outside executable file bytes")
    off, va, pa, *_ = loads[seg]
    start = off + entry - va
    body = raw[start:start + size]
    ret = bytes.fromhex("48 0f 07")
    if not body.startswith(pointers.LANDING) or body.count(ret) != 1:
        raise ValueError("expected ENDBR64 and one SYSRETQ in the syscall handler")
    scratch = max(base + mem for _, _, base, _, mem, _ in loads)
    if va + scratch - pa + count > 2**64 or scratch + count > 2**64:
        raise ValueError("scratch window wraps")
    return dict(segment=seg, va=va, pa=pa, limit=scratch + count, scratch=scratch,
                entry=entry, leave=entry + body.index(ret))


def handler_frame(code):
    """Propose the entry save and exit restore around the handler body. Lean
    checks the operands, adjacency and which slot reloads each register."""
    rows = sorted(code.items())
    names = [fields[0] for _, (_, fields) in rows]
    if names[:2] != ["endbr64", "swapgs"]:
        raise ValueError("expected a landing instruction and a GS exchange")

    def run_of(start, op):
        end = start
        while end < len(names) and names[end] == op:
            end += 1
        return end

    pushed = run_of(4, "push")
    test = next((i for i in range(pushed, len(names)) if names[i] == "test"), len(names))
    popped = run_of(test + 2, "pop")
    if pushed == 4 or popped == test + 2 or popped + 6 > len(rows):
        raise ValueError("incomplete register save or restore")
    cut = [(pc, list(raw)) for pc, (raw, _) in rows]
    return dict(store=cut[2], load=cut[3], pushes=cut[4:pushed], test=cut[test],
                branch=cut[test + 1], pops=cut[test + 2:popped], tail=cut[popped:popped + 6])


def handler_literal(frame):
    one = lambda cut: f"⟨{cut[0]}, {cut[1]}⟩"
    parts = [one(frame["store"]), one(frame["load"]), f"[{slices(frame['pushes'])}]",
             one(frame["test"]), one(frame["branch"]), f"[{slices(frame['pops'])}]",
             *map(one, frame["tail"])]
    return "⟨" + ", ".join(parts) + "⟩"


def copy_site(kernel, work, count):
    elf = linked_array.Elf(kernel)
    header, loads, _ = translated.layout(elf.data)
    policy = tomllib.loads((PACKS / "user-copy.toml").read_text())["fixup"]
    rows, _ = user_copy.propose(kernel, elf.data, loads, policy)
    symbol = linked_array.symbols(elf, {"_copy_from_user": 2})["_copy_from_user"]
    start, length = symbol["addr"], symbol["size"]
    site, = [row for row in rows if start <= row["pc"] and row["pc"] + 2 <= start + length]
    symbols = run("nm", "-S", "--defined-only", kernel, text=True, capture_output=True).stdout
    handler, = [fields for line in symbols.splitlines()
                if len(fields := line.split()) == 4 and fields[-1] == "entry_SYSCALL_64"]
    layout = handler_layout(elf.data, loads, int(handler[0], 16), int(handler[1], 16), count)
    translated.compile_image(kernel, work, header, loads)
    listing = instructions(kernel, None, (layout["entry"], layout["leave"]))
    layout["handler"] = handler_frame(listing)
    return dict(site, symbol=symbol), layout


def port_config():
    registers = tomllib.loads((PACKS / "serial-ready.toml").read_text())["registers"]
    data, status = registers["data"], registers["status"]
    if any(r["space"] != "pio" or r["width"] != 1 or r["posted"] or r["r2c"] or r["w1c"]
           or not 0 <= r["address"] < 2**16 for r in (data, status)):
        raise ValueError("expected synchronous byte ports")
    mask = status["reset"]
    if not 0 < mask < 256 or data["address"] == status["address"]:
        raise ValueError("invalid port pair or ready value")
    return dict(data=data["address"], status=status["address"], mask=mask)


def certificate(image, libc, ir, payload, output, finish, site, layout, ports):
    elf = linked_array.Elf(image)
    ir_hash, names = linked_array.initializer(ir, "applet_main")
    idx, = [i for i, name in enumerate(names) if name == "echo_main"]
    loads, _ = pointers.load_map(elf.data, image)
    _, targets, _, body = linked_array.array_body(elf, loads, "applet_main", names)
    provider = libc.read_bytes()
    row, = [r for r in imports.proposals(elf.data, provider) if r["name"] == "write"]
    bias = output["bias"]
    if bias != finish["bias"] or bias % 4096:
        raise ValueError("write and exit do not share an aligned load bias")
    code = instructions(libc)
    cuts = route(code, row["pc"], output["pc"], bias)
    edges = return_edges(code, instructions(libc, "exit"), instructions(libc, "_Exit"),
                         output["resume"], finish["pc"], bias)
    ends, path = slices(edges), slices(cuts)
    fields = ("pc", "text", "slot", "record", "kind", "target", "table", "index", "offset")
    coords = ", ".join(str(site[k]) for k in fields)
    client = instructions(image)
    setup = client_path(client, instructions(image, "echo_main"))
    code_seg, = {imports.locate(loads, pc, len(raw))[0] for pc, raw in setup}
    j = site["segment"]
    k = layout["segment"]
    params = ", ".join(str(layout[key]) for key in ("va", "pa", "limit", "scratch", "entry", "leave"))
    # The only proposed installation here is the output relocation.
    proof = "import ElfData\nimport Solver.EndToEnd.LinkedWrite\n" + imports.certificate(
        image, libc, [row])
    proof += f"""
namespace Client
{body}
end Client
open Solver.EndToEnd Solver.EndToEnd.LinkedWrite Solver.Certificate.LinkedArray
def position : Fin Client.destinations.length := ⟨{idx}, by decide +kernel⟩
def copySite : UserCopy.Site := ⟨{coords}⟩
def copyFunction : Symbol := {linked_array.literal(site['symbol'])}
theorem copied : UserCopy.Receipt binary copySite :=
  UserCopy.replay virtParsed physParsed virt{j}Valid virt{j}Mem phys{j}Valid phys{j}Mem
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def mapping : FullWrite.Layout := ⟨{params}⟩
def handler : FullWrite.Handler := {handler_literal(layout["handler"])}
def bias : Nat := {bias}
def wrapperCuts : List Solver.Binary.Slice := [{path}]
def setupCuts : List Solver.Binary.Slice := [{slices(setup)}]
def payloadRegs : Payload := ⟨.rbx, .r15⟩
def returning : ReturnRoute := ⟨{ends}⟩
def sources : Inputs := ⟨.rsi, .rdx, .rcx, .r8⟩
def device : Solver.Machine.PolledOutput.Config :=
  ⟨.pio {ports['data']} {ports['status']}, {ports['mask']}⟩
def arguments : List (List UInt8) := {[list(word.encode()) for word in WORDS]}
def invocation : Invocation :=
  ⟨1, 1, 231, List.intercalate [32] arguments ++ [10], List.replicate {len(payload)} {ports['mask']},
    ⟨{output['pc']}, {output['chunks']}⟩, ⟨{finish['pc']}, {finish['chunks']}⟩⟩

-- A concrete control-flow witness with zero TLS. This checks feasibility
-- separately from the universal argument calculation and host observations.
def platform : Solver.Core.Platform :=
  ⟨.x86_64, .sequential, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
def witness : LinkedBlock.State platform where
  cpus := fun _ =>
    let rs := (X86.Regs.set {{}} .rsp 0x80000).set .rbx 0x40000
    let n := BitVec.ofNat 64 invocation.payload.length
    let got := ({{}} : X86.Cpu).mem.writeSize .q (BitVec.ofNat 64 row0.site)
      (BitVec.ofNat 64 (bias + row0.pc))
    ⟨⟨{{ rip := BitVec.ofNat 64 {setup[0][0]}, regs := rs.set .r15 n, mem := got }},
    .user, fun _ => 0, fun _ => 0, 0, false, []⟩, [], fun _ => none, ()⟩
  memory := fun _ => 0
  memorySys := ()
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

-- One kernel state which meets the remaining handler body obligation, so
-- the premise below is not empty. The body is not executed.
def handlerData : X86.Mem :=
  (({{}} : X86.Cpu).mem.writeSize .q
    ((FullWrite.Handler.operand handler.load).addr {{}} (FullWrite.Handler.after handler.load))
    0x200000).writeSize .q
    ((FullWrite.Handler.operand handler.trampoline).addr {{}}
      (FullWrite.Handler.after handler.trampoline)) 0x300000
def trapped : X86.Cpu := handler.start (witness.cpus 0).arch handlerData 0
def copiedCount : X86.Val := BitVec.ofNat 64 invocation.payload.length
def savedState : X86.Cpu := (UserSegment.run handler.save trapped).getD trapped
def bodyState : X86.Cpu :=
  {{ savedState with
    rip := BitVec.ofNat 64 handler.test.pc
    regs := (savedState.regs.set .rsp
      (handler.top trapped - BitVec.ofNat 64 (8 * handler.words))).set .rax 1
    mem := savedState.mem.writeSize .q
      (handler.top trapped + UserSegment.slot handler.result) copiedCount }}

theorem framed : handler.Checked := by decide +kernel

theorem handlerFeasible :
    handler.Stack trapped ∧ (UserSegment.run handler.save trapped).isSome ∧
    handler.Body trapped savedState bodyState copiedCount ∧
    (UserSegment.run handler.restore bodyState).isSome := by
  refine ⟨?_, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩
  unfold FullWrite.Handler.Stack
  decide +kernel

theorem console :
    ((UserSegment.follow 0 (setupCuts ++ wrapperCuts) witness).map fun s =>
      (LinkedBlock.cpu s 0).rip.toNat) = some (bias + invocation.output.pc) ∧
    invocation.payload = {list(payload)} ∧
    (invocation.output.resume bias).toNat = {output['resume']} ∧
    (invocation.finish.resume bias).toNat = {finish['resume']} ∧
    copyFunction.matches binary true = true ∧
    copyFunction.addr ≤ copySite.pc ∧ copySite.pc + 2 ≤ copyFunction.addr + copyFunction.size ∧
    LinkedWrite.Certificate Client.binary Provider.binary binary Client.image
      Client.arrayObject Client.destinations position [row0] row0 copySite bias sources invocation device
      mapping setupCuts wrapperCuts payloadRegs returning handler := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have checked : Imports Client.binary Provider.binary [row0] := .cons match0 .nil
  refine linked position (preserved Client.indexedLoad checked (by decide +kernel))
    (installed checked (by decide +kernel)) (by simp) match0 copied
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩
    (by decide +kernel) ?_ ?_ (by decide +kernel) (by decide +kernel) physParsed ?_ ?_ ?_ ?_ ?_ ?_
    (by decide +kernel) ?_ Client.ok{code_seg} Client.mem{code_seg} ?_ ?_ ?_ framed ?_
    (FullWrite.Handler.loaded physParsed phys{k}Valid phys{k}Mem (by decide +kernel))
  · intro a
    change (X86.Value.trunc .q (a.isa.regs.get .rsi), X86.Value.trunc .q (a.isa.regs.get .rdx),
      X86.Value.trunc .q (a.isa.regs.get .rcx), X86.Value.trunc .q (a.isa.regs.get .r8)) = sources.read a
    simp [sources, Inputs.read]
  · intro a
    exact ⟨rfl, rfl⟩
  · intro before
    exact (FullWrite.Layout.loaded (l := mapping) virtParsed physParsed
      virt{k}Valid virt{k}Mem phys{k}Valid phys{k}Mem
      (by decide +kernel) (by decide +kernel) (by decide +kernel) before).1
  · unfold FullWrite.Layout.Valid TranslatedBlock.Maps
    decide +kernel
  · unfold installedText installedCuts TranslatedBlock.Maps
    decide +kernel
  · unfold installedText installedCuts TranslatedBlock.Maps
    decide +kernel
  · unfold installedCuts TranslatedBlock.Maps
    decide +kernel
  · intro a fd t
    change a.regs.get .rdi = 1 at fd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · change X86.Value.trunc .q (X86.Value.trunc .q (X86.Value.trunc .d (X86.Value.trunc .d 1))) = _
      rfl
    · change X86.Value.trunc .q (X86.Value.sext .d (X86.Value.trunc .d (a.regs.get .rdi))) = _
      rw [fd]
      rfl
    · change X86.Value.trunc .q (X86.Value.trunc .q (a.regs.get .rsi)) = _
      simp
    · change X86.Value.trunc .q (X86.Value.trunc .q (a.regs.get .rdx)) = _
      simp
  · intro a t
    have same : t.regs =
        (setupCuts.dropLast.foldl UserSegment.project {{ a with rip := 0 }}).regs :=
      UserSegment.project_jmp _ (x := ⟨{setup[-1][0]}, {setup[-1][1]}⟩) ⟨_, _, rfl, rfl⟩
    rw [same]
    have full : ∀ v : X86.Val, X86.Value.trunc .q v = v := fun v => by
      change v &&& BitVec.allOnes 64 = v
      exact BitVec.and_allOnes
    refine ⟨?_, ?_, ?_⟩
    · change X86.Value.trunc .d (X86.Value.trunc .d (X86.Value.trunc .d (X86.Value.trunc .d
        (X86.Value.trunc .d (X86.Value.trunc .d (X86.Value.trunc .d (X86.Value.trunc .d
          ((a.mem.writeSize .q (a.regs.get .rsp - 8) 1).readSize .q
            (a.regs.get .rsp - 8))))))))) = 1
      rw [UserSegment.read_written]
      rfl
    · change X86.Value.trunc .q (X86.Value.trunc .q (X86.Value.trunc .q
        (X86.Value.trunc .q (X86.Value.trunc .q (a.regs.get .rbx))))) = a.regs.get .rbx
      simp only [full]
    · change X86.Value.trunc .q (X86.Value.trunc .q (X86.Value.trunc .q
        (X86.Value.trunc .q (X86.Value.trunc .q (a.regs.get .r15))))) = a.regs.get .r15
      simp only [full]
  · unfold clientCuts TranslatedBlock.Maps
    decide +kernel
  · unfold installedCuts TranslatedBlock.Maps
    decide +kernel
  · refine ⟨by decide +kernel, ⟨_, rfl⟩, ?_⟩
    intro a
    refine ⟨_, rfl, ?_⟩
    first
    | exact ⟨rfl, rfl⟩
    | simp only [X86.step, X86.Cpu.stopped, Option.isSome, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, rfl⟩
  · unfold FullWrite.Handler.Placed TranslatedBlock.Maps
    decide +kernel
run_cmd unless Klean.constantOk (← Lean.getEnv) ``console do throwError "console audit failed"
"""
    return proof, dict(dispatch=targets[idx], slot=idx, ir_sha256=ir_hash, relocation=row,
                       output=output, finish=finish, setup_cuts=setup, wrapper_cuts=cuts,
                       return_edges=edges, handler=layout["handler"],
                       copy_site=site, layout=layout, ports=ports), names


def replay(image, libc, kernel, ir, work):
    inputs = [image, libc, kernel, PACKS / "serial-ready.toml", PACKS / "user-copy.toml"]
    before = {p: p.read_bytes() for p in inputs}
    hashes = {p.name: digest(p) for p in inputs}
    payload, (write_ip, exit_ip) = capture(image, libc, work)
    output = fragment(libc, "__syscall_cp_asm", write_ip)
    finish = fragment(libc, "_Exit", exit_ip)
    site, layout = copy_site(kernel, work, len(payload))
    proof, evidence, entries = certificate(
        image, libc, ir, payload, output, finish, site, layout, port_config())
    path = work / "Console.lean"
    path.write_text(proof)
    translated.check_proof(work, path)
    if (before != {p: p.read_bytes() for p in inputs} or path.read_text() != proof
            or linked_array.initializer(ir, "applet_main")[1] != entries):
        raise ValueError("replay inputs changed")
    report = dict(sha256=hashes, proof_sha256=digest(path), evidence=evidence,
                  host=dict(args=WORDS, stdout=payload.decode(), status=0, resume_ips=[write_ip, exit_ip]),
                  property="Full polled write, caller-visible completion and zero-status exit request",
                  theorem="Solver.EndToEnd.LinkedWrite.linked", unit="invocation",
                  tiers=dict(Extracted=1, LocallyCertified=1, ConditionallyMachineVerified=1,
                             ClosedForProperty=0),
                  client=dict(instructions=len(evidence["setup_cuts"]), descriptor="kernel checked",
                              runtime_path="conditional"),
                  wrapper=dict(instructions=len(evidence["wrapper_cuts"]), witness="zero TLS",
                               forwarding="kernel checked", runtime_path="conditional"),
                  continuation=dict(resume="first instruction checked",
                                    transfer="destination and liveness checked",
                                    middle="conditional", status="conditional"),
                  handler=dict(saved=len(evidence["handler"]["pushes"]),
                               restored=len(evidence["handler"]["pops"]) + 2,
                               registers="kernel checked", body="conditional"),
                  residual=[
                      "Runtime dispatch and installation, application, client and library control "
                      "paths, initial payload and runtime branch choices",
                      "Launch configuration and direct map, virtual/physical data coherence",
                      "Handler body between the register save and restore, and GS exchanges; "
                      "the body premise names an existential frame state and is equivalent "
                      "to assuming the register file at SYSRETQ",
                      "Synchronous port contract, proposed readiness "
                      "schedule and physical delivery",
                      "Intervening caller path, status comparison and process termination"])
    (work / "console.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("image", "libc", "vmlinux", "ir", "work-dir"):
        parser.add_argument("--" + flag, required=True, type=Path)
    args = parser.parse_args()
    root = args.work_dir.resolve()
    if root.is_relative_to(ROOT):
        parser.error("choose a report directory outside the checkout")
    root.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="console-", dir=root))
    print("Report directory", work, flush=True)
    print(json.dumps(replay(args.image.resolve(), args.libc.resolve(), args.vmlinux.resolve(),
                            args.ir.resolve(), work), indent=2))
