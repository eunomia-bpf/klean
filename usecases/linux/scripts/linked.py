"""Replay complete function extents against an immutable x86-64 executable."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[3]
LEAN = ["lake", "env", "lean", "-j2", "-DwarningAsError=true"]
PRELUDE = """import Solver.EndToEnd.LinkedLeaf
import Solver.AxiomGate
open Solver.EndToEnd.LinkedLeaf Solver.Certificate.Linked Solver.Machine
"""

# Search on the ordinary loader. Only the separate kernel replay receives credit.
SEARCH = PRELUDE + """
def main (args : List String) : IO Unit := do
  let file ← IO.FS.readBinFile args[0]!
  let some img := Image.parse file false | throw (IO.userError "invalid load image")
  for line in (← IO.FS.lines args[1]!) do
    let [a,b] := line.splitOn " " | throw (IO.userError "bad extent")
    let pc := a.toNat!
    let n := b.toNat!
    unless Solver.Isa.Jit.Elf.backed img (BitVec.ofNat 64 pc) n do
      IO.println "unbacked"
      continue
    let some g := Image.find img pc | throw (IO.userError "segment mismatch")
    let start := pc - g.base
    let bs := (g.data.extract start (start+n)).data.toList
    let mut exits : List (Exit × Nat) := []
    if bs.getLast? == some 0xc3 then exits := [(.ret, 1)]
    if n ≥ 2 && bs[n-2]? == some 0xeb then
      exits := (.short bs[n-1]!.toBitVec, 2) :: exits
    if n ≥ 5 && bs[n-5]? == some 0xe9 then
      let d := BitVec.ofNat 32 (Relocation.number (bs.drop (n-4)))
      exits := (.near d, 5) :: exits
    let mut result := if exits.isEmpty then "no-final-transfer" else "unsupported-body"
    for (e,width) in exits do
      let some nodes := lift e n bs | continue
      if !nodes.any (fun x => x.action.dst.isSome) then result := "empty-body"
      else if !(Span.admissible ⟨pc,n,e⟩) then result := "noncanonical-target"
      else result := s!"{pc} {g.base} {nodes.length + 1} {width}"
      break
    IO.println result
"""


def inventory(path):
    result = defaultdict(lambda: defaultdict(set))
    symbols = subprocess.check_output(["readelf", "-sW", path], text=True)
    for line in symbols.splitlines():
        fields = line.split(maxsplit=7)
        if len(fields) == 8 and fields[3] == "FUNC" and fields[6].isdigit():
            pc, size = int(fields[1], 16), int(fields[2], 0)
            result[pc][size].add(fields[7])
    if not result:
        raise ValueError("no defined function symbols")
    return result


def segments(data):
    if data[:7] != b"\x7fELF\x02\x01\x01" or struct.unpack_from("<HH", data, 16) != (2, 62):
        raise ValueError("expected fixed-address x86-64 ELF")
    base, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    result = {}
    for i in range(count):
        kind, flags, off, va, _, size, mem, align = struct.unpack_from(
            "<II6Q", data, base + i * stride)
        if kind == 1 and flags & 1:
            result[va] = i, (off, va, size, mem, flags, align)
    return result


def span(row):
    exit_op = "." + row["exit"]
    if "immediate" in row:
        exit_op += " " + str(row["immediate"])
    return f"⟨{row['pc']}, {row['size']}, {exit_op}⟩"


def replay(path, work, cache):
    data = path.read_bytes()
    digest = sha256(data).hexdigest()
    loads = segments(data)
    symbols = inventory(path)
    entries = [(pc, next(iter(sizes))) for pc, sizes in sorted(symbols.items()) if len(sizes) == 1]
    extents = work / "extents.txt"
    extents.write_text("".join(f"{pc} {n}\n" for pc, n in entries))
    search = work / "Search.lean"
    search.write_text(SEARCH)
    output = subprocess.check_output([*LEAN, "--run", search, path, extents], cwd=ROOT, text=True)
    missed = Counter()
    missed["ambiguous-size"] = len(symbols) - len(entries)
    groups = defaultdict(list)
    for (pc, n), line in zip(entries, output.splitlines(), strict=True):
        if line in ("unbacked", "no-final-transfer", "unsupported-body", "empty-body",
                    "noncanonical-target"):
            missed[line] += 1
            continue
        addr, base, count, width = map(int, line.split())
        idx, (off, _, size, *_) = loads[base]
        if pc != addr or not (base <= pc < pc+n <= base+size):
            raise ValueError("extent mismatch")
        start = off + pc - base
        body = data[start:start+n]
        kind = {1: "ret", 2: "short", 5: "near"}[width]
        row = dict(pc=pc, size=n, offset=start, segment=idx, instructions=count,
                   symbols=sorted(symbols[pc][n]), bytes=body.hex(), exit=kind)
        if width > 1:
            disp = body[1-width:]
            row["immediate"] = int.from_bytes(disp, "little")
            row["target"] = (pc + n + int.from_bytes(disp, "little", signed=True)) % 2**64
        groups[base].append(row)
    code = PRELUDE + "set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n"
    code += f"noncomputable def imageFile : File := linked_file% {json.dumps(str(path))}\n"
    receipts = []
    batches = 0
    for base, rows in sorted(groups.items()):
        idx, header = loads[base]
        fields = ", ".join(map(str, header))
        code += f"def seg{idx} : Segment := ⟨{fields}⟩\n"
        code += (f"theorem hdr{idx} : segment imageFile {idx} = some seg{idx} := "
                 "by decide +kernel\n")
        for part in cache.shards(rows, 32):
            name = f"cert_{batches}"
            spans = ", ".join(span(r) for r in part)
            code += (f"def rows{batches} : List Span := [{spans}]\n"
                     f"theorem {name} : ∀ r ∈ rows{batches}, Verified imageFile {idx} seg{idx} r := "
                     f"batch hdr{idx} (by decide +kernel)\n")
            receipts.extend(dict(r, theorem=name) for r in part)
            batches += 1
    code += cache.AUDIT.format(batches)
    proof = work / "Linked.lean"
    proof.write_text(code)
    subprocess.run([*LEAN, proof], cwd=ROOT, check=True)
    if path.read_bytes() != data or proof.read_text() != code:
        raise ValueError("linked input changed during replay")
    closed = len(receipts)
    if closed + missed.total() != len(symbols):
        raise ValueError("incomplete linked accounting")
    ledger = work / "linked.jsonl"
    ledger.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in receipts))
    return dict(property="read-only transfer", unit="distinct defined STT_FUNC address",
                elf_sha256=digest, proof_sha256=sha256(code.encode()).hexdigest(),
                ledger_sha256=sha256(ledger.read_bytes()).hexdigest(), batches=batches,
                exits=Counter(r["exit"] for r in receipts), missed=missed, residual=[],
                precondition="RET requires a canonical saved return address",
                tiers=dict(Extracted=len(symbols), LocallyCertified=closed,
                           ConditionallyMachineVerified=closed, ClosedForProperty=closed))
