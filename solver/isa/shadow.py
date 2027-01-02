"""Audit IF changes and their successors across a linked x86-64 image."""
import argparse
from collections import Counter, deque
import json
import os
from pathlib import Path
from struct import unpack_from
import subprocess
import sys

from linked import ROOT, digest

# Build the balanced Artifact.File as an expression, avoiding a decimal
# rendering of the whole executable. All reads reduce in the kernel.
PRELUDE = r"""
import Solver.Machine.Interrupt.Guard
import Solver.AxiomGate
import Solver.Isa.Jit.Elf
open Solver.Machine.Interrupt
open Lean Solver.Binary.Artifact Solver.Machine.Image Solver.Machine.Interrupt.Shadow

private def tree (file : ByteArray) (start len : Nat) : Expr :=
  if len ≤ 1024 then Id.run do
    let mut bits := 0
    for j in [:len] do
      bits := (bits <<< 8) + file[start + len - 1 - j]!.toNat
    return mkApp (mkConst ``Tree.leaf) (mkRawNatLit bits)
  else
    let n := len / 2
    mkApp3 (mkConst ``Tree.node) (mkRawNatLit n) (tree file start n) (tree file (start+n) (len-n))
termination_by len

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private abbrev Parts := Nat × List UInt8 × List UInt8 × List UInt8

private def unpack (v : Parts) : Guard.Window :=
  ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩

run_cmd do
  let f ← IO.FS.readBinFile (← IO.getEnv "KLEAN_ELF").get!
  let some img := parse f false | throwError "invalid ELF image"
  let mut byBase : Std.HashMap Nat (Array (Nat × Bool × List UInt8)) := {}
  let mut haltsByBase : Std.HashMap Nat (Array Nat) := {}
  for line in ← IO.FS.lines (← IO.getEnv "KLEAN_SPANS").get! do
    let some [pc, n] := (line.splitOn " ").mapM String.toNat?
      | throwError "invalid proposed window"
    unless pc < 2^64 && Solver.Isa.Jit.Elf.backed img (BitVec.ofNat 64 pc) (n+1) do
      IO.println s!"open {pc} executable_window"
      continue
    let some seg := find img pc | throwError "missing segment"
    let some (b :: bs) := window img (fun _ => true) pc (n+1) | throwError "missing bytes"
    if b == 0xfb && bs == [0xf4] then
      let hs := haltsByBase.getD seg.base #[]
      haltsByBase := haltsByBase.insert seg.base (hs.push pc)
      IO.println s!"halting {pc} {(b :: bs).map UInt8.toNat}"
      continue
    unless (b == byte true || b == byte false) && ordinary bs do
      IO.println s!"open {pc} successor"
      continue
    let ws := byBase.getD seg.base #[]
    byBase := byBase.insert seg.base (ws.push (pc, b == byte true, bs))
    IO.println s!"checked {pc} {(b :: bs).map UInt8.toNat}"
  let mut guards : Std.HashMap Nat (Array Parts) := {}
  for line in ← IO.FS.lines (← IO.getEnv "KLEAN_GUARDS").get! do
    let some [pc, n, m, k] := (line.splitOn " ").mapM String.toNat?
      | throwError "invalid guard spans"
    let len := n + m + 1 + k
    unless pc < 2^64 && Solver.Isa.Jit.Elf.backed img (BitVec.ofNat 64 pc) len do
      IO.println s!"miss {pc} executable_window"
      continue
    let some seg := find img pc | throwError "missing guard segment"
    let some raw := window img (fun _ => true) pc len | throwError "missing guard bytes"
    let v : Parts := (pc, raw.take n, (raw.drop n).take m, raw.drop (n + m + 1))
    let w := unpack v
    let some b := Guard.identify w.test | IO.println s!"miss {pc} test"; continue
    unless Solver.Binary.decode w.branch = some (.user (Guard.jump w)) &&
        X86.canonical (BitVec.ofNat 64 (w.stiPC + 1)) do
      IO.println s!"miss {pc} branch"
      continue
    unless raw[n+m]? == some (byte true) && ordinary w.tail do
      IO.println s!"miss {pc} successor"
      continue
    guards := guards.insert seg.base ((guards.getD seg.base #[]).push v)
    IO.println s!"guard {pc} {b.reg.name b.size} {b.index.toNat} {raw.map UInt8.toNat}"
  Lean.Elab.Command.liftCoreM do
    addDecl (.defnDecl {
      name := `binary, levelParams := [], type := mkConst ``File
      value := mkApp2 (mkConst ``File.mk) (mkRawNatLit f.size) (tree f 0 f.size)
      hints := .regular 1, safety := .safe })
    for seg in img.segments do
      if seg.exec then
        let ws := (byBase.getD seg.base #[]).toList
        addDecl (.defnDecl {
          name := Name.mkSimple s!"items{seg.base}", levelParams := []
          type := toTypeExpr (List (Nat × Bool × List UInt8)), value := toExpr ws
          hints := .regular 1, safety := .safe })
        addDecl (.defnDecl {
          name := Name.mkSimple s!"guards{seg.base}", levelParams := []
          type := toTypeExpr (List Parts), value := toExpr (guards.getD seg.base #[]).toList
          hints := .regular 1, safety := .safe })
        addDecl (.defnDecl {
          name := Name.mkSimple s!"halts{seg.base}", levelParams := []
          type := toTypeExpr (List Nat), value := toExpr (haltsByBase.getD seg.base #[]).toList
          hints := .regular 1, safety := .safe })

"""


def certificate(elf):
    # Numeric proposals only. File.parsed rechecks the table via Image.headers.
    data = elf.read_bytes()
    ident, kind, arch, version, entry, off, _, _, _, stride, count = unpack_from("<16sHHI3QI3H", data)
    if (ident[:7] != b"\x7fELF\x02\x01\x01" or arch != 62 or kind != 2 or version != 1
            or stride < 56 or off + count * stride > len(data)):
        raise ValueError("expected linked x86-64 ET_EXEC")
    segments = []
    mappings = {}
    for j in range(count):
        tag, flags, start, base, _, n, size = unpack_from("<II5Q", data, off + j * stride)
        if tag == 1:
            fields = [str(start), str(n), str(base), str(size), str(bool(flags & 2)).lower()]
            segments.append(f"binary.segment {' '.join(fields)} {str(bool(flags & 1)).lower()}")
            if flags & 1 and n:
                mappings[base] = ", ".join(fields)
    if not mappings:
        raise ValueError("no executable segment")
    yield PRELUDE
    yield f"noncomputable def segments : List Segment := [{', '.join(segments)}]"
    yield f"theorem parsed : parse binary.bytes false = some ⟨{entry}, segments⟩ := by"
    yield f"  apply File.parsed (off := {off}) (stride := {stride}) (count := {count})"
    yield "  · decide +kernel"
    yield "  · simp only [headers, header, File.le_eq, File.length] <;> rfl"
    yield "  · simp only [Solver.Machine.Image.check, segments, List.all_cons, List.all_nil,"
    yield "      File.segment_size] <;> decide +kernel"
    for base, fields in mappings.items():
        yield f"noncomputable def text{base} : Mapping := ⟨{fields}⟩"
        yield f"theorem audited{base} : ∀ w ∈ items{base}, Closed binary w.1 w.2.1 w.2.2 := by"
        yield f"  have ok : items{base}.all (fun w => Solver.Machine.Interrupt.Shadow.check"
        yield f"      binary text{base} w.1 w.2.1 w.2.2) = true := by decide +kernel"
        yield "  intro w hw"
        yield f"  apply verified (r := text{base}) parsed (by decide +kernel)"
        yield "    (by decide +kernel) _ (List.all_eq_true.mp ok w hw)"
        yield f"  simp [segments, text{base}, Mapping.segment]"
        yield f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``audited{base} do throwError \"axiom audit failed\""
        yield f"theorem guarded{base} : ∀ v ∈ guards{base}, Guard.Closed binary (unpack v) := by"
        yield f"  have ok : guards{base}.all (fun v => Guard.check binary text{base} (unpack v) &&"
        yield "      (Guard.identify (unpack v).test).isSome) = true := by decide +kernel"
        yield "  intro v hv"
        yield "  obtain ⟨checked, found⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok v hv)"
        yield "  apply Guard.verified parsed (by decide +kernel) (by decide +kernel) _ checked found"
        yield f"  simp [segments, text{base}, Mapping.segment]"
        yield f'run_cmd unless Klean.constantOk (← Lean.getEnv) ``guarded{base} do throwError "guard audit failed"'
        yield f"theorem woken{base} : ∀ pc ∈ halts{base}, HaltClosed binary pc := by"
        yield f"  have ok : halts{base}.all (haltCheck binary text{base}) = true := by decide +kernel"
        yield "  intro pc hpc"
        yield f"  apply halt_verified (r := text{base}) parsed (by decide +kernel)"
        yield "    (by decide +kernel) _ (List.all_eq_true.mp ok pc hpc)"
        yield f"  simp [segments, text{base}, Mapping.segment]"
        yield f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``woken{base} do throwError \"axiom audit failed\""
    yield 'run_cmd IO.println "audited"'


def proposals(elf):
    # Mnemonics only nominate guards. Lean decodes the operands and displacement.
    history = deque(maxlen=2)
    guards = {}
    windows = {}
    previous = None
    with subprocess.Popen(["objdump", "-dwz", "--", elf], stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            fields = line.split(b"\t")
            if len(fields) >= 3 and fields[0].endswith(b":"):
                pc = int(fields[0][:-1], 16)
                raw = bytes.fromhex(fields[1].decode("ascii"))
                if previous is not None and pc == previous + 1:
                    windows[previous] = (windows[previous][0], raw)
                previous = None
                if raw in (b"\xfa", b"\xfb"):
                    if pc in windows:
                        raise ValueError("duplicate IF update address")
                    windows[pc] = (raw, b"")
                    previous = pc
                    if raw == b"\xfb" and len(history) == 2:
                        (start, bt, test), (addr, branch, jump) = history
                        if (start + len(bt) == addr and addr + len(branch) == pc
                                and test.startswith(b"bt ") and b",%" in test
                                and jump.startswith(b"jae ")):
                            guards[start] = (bt, branch, pc)
                history.append((pc, raw, fields[2]))
        if proc.wait():
            raise ValueError("disassembly failed")
    return dict(sorted(windows.items())), {
        start: (bt, branch, *windows[pc]) for start, (bt, branch, pc) in sorted(guards.items())
    }


def replay(elf, work):
    elf, work = elf.resolve(), work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    original = digest(elf)
    initial = elf.read_bytes()
    proof = work / "ShadowReplay.lean"
    proof.write_text("\n".join(certificate(elf)) + "\n")
    windows, guards = proposals(elf)
    guard_spans = work / "guards.txt"
    guard_spans.write_text("".join(f"{pc} {len(bt)} {len(jump)} {len(tail)}\n"
                                  for pc, (bt, jump, _, tail) in guards.items()))
    spans = work / "spans.txt"
    spans.write_text("".join(f"{pc} {len(tail)}\n" for pc, (_, tail) in windows.items()))
    result = subprocess.run(["lake", "env", "lean", "-j2", "-s131072", "-DwarningAsError=true",
                             proof], cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            env=dict(os.environ, KLEAN_ELF=str(elf), KLEAN_SPANS=str(spans),
                                     KLEAN_GUARDS=str(guard_spans)))
    lines = result.stdout.splitlines()
    if (result.returncode or not lines or lines[-1] != "audited"
            or len(lines) != len(windows) + len(guards) + 1):
        print(result.stdout[-4000:], file=sys.stderr)
        raise ValueError("linked certificate or axiom audit failed")
    total = len(windows)
    guard_total, guard_debt, guard_rows = len(guards), Counter(), []
    debt, counts, rows, halts = Counter(), Counter(), [], []
    for line in lines[:-1]:
        label, address, data = line.split(" ", 2)
        pc = int(address)
        if label in ("guard", "miss"):
            parts = guards.pop(pc)
            if label == "miss":
                guard_debt[data] += 1
                continue
            reg, index, data = data.split(" ", 2)
            raw = b"".join(parts)
            if bytes(json.loads(data)) != raw or not parts[-1]:
                raise ValueError("guard bytes disagree with executable")
            guard_rows.append(dict(pc=hex(pc), register=reg, immediate=int(index),
                                   widths=list(map(len, parts)), bytes=raw.hex(), residual=[]))
            continue
        first, tail = windows.pop(pc)
        if label == "open" and data in ("successor", "executable_window"):
            debt[data] += 1
            continue
        if label == "halting" and first + tail == b"\xfb\xf4" == bytes(json.loads(data)):
            halts.append(dict(pc=hex(pc), bytes="fbf4", residual=[]))
            continue
        if label != "checked" or not tail or bytes(json.loads(data)) != first + tail:
            raise ValueError("proposed and checked bytes disagree")
        op = "sti" if first == b"\xfb" else "cli"
        counts[op] += 1
        rows.append(dict(pc=hex(pc), op=op, bytes=(first + tail).hex(), residual=[]))
    if windows or guards or len(rows) + len(halts) + debt.total() != total:
        raise ValueError("incomplete replay")
    if elf.read_bytes() != initial:
        raise ValueError("changed executable")
    receipts = work / "shadow.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    woken = work / "halt-wake.jsonl"
    woken.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in halts))
    guard_file = work / "guards.jsonl"
    guard_file.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in guard_rows))
    n = len(guard_rows)
    report = dict(property="Maskable interrupt admission across IF update and successor",
                  unit="distinct proposed CLI or STI address", elf_sha256=original,
                  receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                  spans_sha256=digest(spans), closed_by_opcode=counts, open_windows=debt,
                  theorem="Solver.Machine.Interrupt.Shadow.verified",
                  tiers=dict(Extracted=total, LocallyCertified=len(rows),
                             ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)),
                  halt_wake=dict(
                      property="STI shadow, retained request and wake-up after HLT",
                      unit="distinct adjacent STI and HLT address",
                      theorem="Solver.Machine.Interrupt.Shadow.halt_verified",
                      receipts_sha256=digest(woken),
                      tiers=dict(Extracted=len(halts), LocallyCertified=len(halts),
                                 ConditionallyMachineVerified=len(halts),
                                 ClosedForProperty=len(halts))))
    report["guards"] = dict(
        property="Register bit controls IF and the interrupt shadow at the common successor",
        unit="distinct proposed register BT address preceding JAE and STI",
        receipts_sha256=digest(guard_file), spans_sha256=digest(guard_spans),
        theorem="Solver.Machine.Interrupt.Guard.verified", open_windows=guard_debt,
        tiers=dict(Extracted=guard_total, LocallyCertified=n,
                   ConditionallyMachineVerified=n, ClosedForProperty=n))
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(replay(args.elf, args.work_dir)))
