"""Audit IF updates and interruptible flag captures across a linked x86-64 image."""
import argparse
from collections import Counter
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
import @MODULE@
import Solver.Certificate.LoadMap
import Solver.AxiomGate
import Solver.Isa.Jit.Elf
open Lean Solver.Binary.Artifact Solver.Machine.Image @MODULE@

private def identify (b : UInt8) (bs : List UInt8) : Option @KEY@ :=
  @IDENTIFY@

set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd do
  let f ← IO.FS.readBinFile (← IO.getEnv "KLEAN_ELF").get!
  let some img := parse f false | throwError "invalid ELF image"
  let mut byBase : Std.HashMap Nat (Array (Nat × @KEY@ × List UInt8)) := {}
  for line in ← IO.FS.lines (← IO.getEnv "KLEAN_SPANS").get! do
    let some [pc, n] := (line.splitOn " ").mapM String.toNat?
      | throwError "invalid proposed window"
    unless pc < 2^64 && Solver.Isa.Jit.Elf.backed img (BitVec.ofNat 64 pc) (n+1) do
      IO.println s!"open {pc} executable_window"
      continue
    let some seg := find img pc | throwError "missing segment"
    let some (b :: bs) := window img (fun _ => true) pc (n+1) | throwError "missing bytes"
    let some key := identify b bs | do
      IO.println s!"open {pc} successor"
      continue
    let ws := byBase.getD seg.base #[]
    byBase := byBase.insert seg.base (ws.push (pc, key, bs))
    IO.println s!"checked {pc} {key} {(b :: bs).map UInt8.toNat}"
  Lean.Elab.Command.liftCoreM do
    addDecl (.defnDecl {
      name := `binary, levelParams := [], type := mkConst ``File
      value := Solver.Certificate.LoadMap.fileExpr f
      hints := .regular 1, safety := .safe })
    for seg in img.segments do
      if seg.exec then
        let ws := (byBase.getD seg.base #[]).toList
        addDecl (.defnDecl {
          name := Name.mkSimple s!"items{seg.base}", levelParams := []
          type := toTypeExpr (List (Nat × @KEY@ × List UInt8)), value := toExpr ws
          hints := .regular 1, safety := .safe })

"""


def certificate(elf, module):
    if module == "Solver.EndToEnd.LinkedFlags":
        key = "Nat"
        identify = "if b == 0x9c then (destination bs).map (fun d => d.index.val) else none"
    else:
        key = "Bool"
        identify = ("if (b == byte true || b == byte false) && ordinary bs "
                    "then some (b == byte true) else none")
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
    yield PRELUDE.replace("@MODULE@", module).replace("@KEY@", key).replace("@IDENTIFY@", identify)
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
        yield f"  have ok : items{base}.all (fun w => {module}.check"
        yield f"      binary text{base} w.1 w.2.1 w.2.2) = true := by decide +kernel"
        yield "  intro w hw"
        yield f"  apply verified (r := text{base}) parsed (by decide +kernel)"
        yield "    (by decide +kernel) _ (List.all_eq_true.mp ok w hw)"
        yield f"  simp [segments, text{base}, Mapping.segment]"
        yield f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``audited{base} do throwError \"axiom audit failed\""
    yield 'run_cmd IO.println "audited"'


def proposals(elf, opcodes):
    # Group by PC across executable sections. The text of the mnemonic is unused.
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
                if raw in opcodes:
                    if pc in windows:
                        raise ValueError("duplicate instruction address")
                    windows[pc] = (raw, b"")
                    previous = pc
        if proc.wait():
            raise ValueError("disassembly failed")
    return dict(sorted(windows.items()))


def replay(elf, work, save=False):
    module = "Solver.EndToEnd.LinkedFlags" if save else "Solver.Machine.Interrupt.Shadow"
    opcodes = (b"\x9c",) if save else (b"\xfa", b"\xfb")
    elf, work = elf.resolve(), work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    original = digest(elf)
    proof = work / ("SaveReplay.lean" if save else "ShadowReplay.lean")
    code = "\n".join(certificate(elf, module)) + "\n"
    proof.write_text(code)
    windows = proposals(elf, opcodes)
    spans = work / "spans.txt"
    spans.write_text("".join(f"{pc} {len(tail)}\n" for pc, (_, tail) in windows.items()))
    result = subprocess.run(["lake", "env", "lean", "-j2", "-s131072", "-DwarningAsError=true",
                             proof], cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            env=dict(os.environ, KLEAN_ELF=str(elf), KLEAN_SPANS=str(spans)))
    lines = result.stdout.splitlines()
    if (result.returncode or not lines or lines[-1] != "audited"
            or len(lines) != len(windows) + 1):
        print(result.stdout[-4000:], file=sys.stderr)
        raise ValueError("linked certificate or axiom audit failed")
    total = len(windows)
    debt, counts, rows = Counter(), Counter(), []
    for line in lines[:-1]:
        label, address, data = line.split(" ", 2)
        pc = int(address)
        first, tail = windows.pop(pc)
        if label == "open" and data in ("successor", "executable_window"):
            debt[data] += 1
            continue
        index, raw = data.split(" ", 1)
        if label != "checked" or not tail or bytes(json.loads(raw)) != first + tail:
            raise ValueError("proposed and checked bytes disagree")
        if save:
            fields = dict(register_index=int(index))
            counts[index] += 1
        else:
            if index != str(first == b"\xfb").lower():
                raise ValueError("IF update disagrees with opcode")
            op = "sti" if index == "true" else "cli"
            fields = dict(op=op)
            counts[op] += 1
        rows.append(dict(pc=hex(pc), **fields, bytes=(first + tail).hex(), residual=[]))
    if (windows or len(rows) + debt.total() != total or digest(elf) != original
            or proof.read_text() != code):
        raise ValueError("incomplete replay or changed executable")
    receipts = work / ("save.jsonl" if save else "shadow.jsonl")
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    report = dict(property=("RFLAGS capture and stack balance across nested interrupt gates"
                            if save else "Maskable interrupt admission across IF update and successor"),
                  unit="distinct proposed PUSHFQ address" if save else "distinct proposed CLI or STI address",
                  elf_sha256=original,
                  receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                  spans_sha256=digest(spans), open_windows=debt,
                  theorem=f"{module}.verified",
                  tiers=dict(Extracted=total, LocallyCertified=len(rows),
                             ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)))
    report["closed_by_register_index" if save else "closed_by_opcode"] = counts
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--save-flags", action="store_true")
    args = parser.parse_args()
    print(json.dumps(replay(args.elf, args.work_dir, args.save_flags)))
