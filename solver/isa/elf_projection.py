"""Propose function entries from ELF symbols. Lean reads the file independently."""
from collections import defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def entries(path):
    data = subprocess.check_output(["readelf", "-WSs", path], text=True, env=dict(os.environ, LC_ALL="C"))
    section = re.search(r"\[\s*(\d+)\]\s+\.text\s+PROGBITS\s+(\w+)\s+\w+\s+(\w+)\s", data)
    if not section:
        raise ValueError("missing .text")
    index, start, size = section.groups()
    first = int(start, 16)
    end = first + int(size, 16)
    symbols = defaultdict(set)
    sizes = defaultdict(set)
    for line in data.splitlines():
        row = line.split()
        if len(row) < 8 or row[3] != "FUNC" or row[6] != index:
            continue
        pc = int(row[1], 16)
        if first <= pc < end:
            symbols[pc].add(row[7])
            if length := int(row[2], 0):
                sizes[pc].add(length)
    addresses = sorted(symbols)
    for pc, limit in zip(addresses, addresses[1:] + [end]):
        # Zero-sized assembly symbols have no declared end. Never cross
        # another function entry, even for overlapping symbol extents.
        yield pc, min({limit - pc, *sizes[pc]}), sorted(symbols[pc])


# File paths and symbol strings do not enter the generated declarations.
# Search only selects which concrete byte lists to send to the kernel.
DRIVER = r"""
import Solver.Certificate.LinkedImage
import Solver.AxiomGate
open Lean Elab Command Solver.Certificate.LinkedImage Solver.Certificate.LinkedLeaf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd do
  let some path ← IO.getEnv "KLEAN_ELF" | throwError "missing file"
  let file ← IO.FS.readBinFile path
  let bias : Nat := BIAS
  let some l := layout file bias | throwError "unsupported ELF layout"
  unless valid l (fun _ => 0) do throwError "invalid relocation footprint"
  IO.println ("slots " ++ toString (l.slots.map Slot.kind))
  let mut count := 0
  for (addr, extent) in (ENTRIES : Array (Nat × Nat)) do
    let pc := addr + bias
    let some (rank, bs) := discover l pc extent | continue
    let name := Name.mkSimple s!"cert_{count}"
    let ident := mkIdent name
    elabCommand (← `(theorem $ident : Solver.Certificate.LinkedImage.Verified
      $(quote addr) $(quote bias) ($(quote (bs.map UInt8.toNat)).map UInt8.ofNat) $(quote rank) :=
      Solver.Certificate.LinkedImage.verified (by decide +kernel)))
    unless Klean.constantOk (← getEnv) name do throwError "certificate audit failed"
    IO.println s!"leaf {addr} {rank} {bs}"
    count := count + 1
  IO.println s!"checked {count}"
"""


def replay(path, bias=0):
    path = path.resolve()
    digest = sha256(path.read_bytes()).hexdigest()
    rows = {pc: dict(address=pc, symbols=names, extent=size)
            for pc, size, names in entries(path)}
    if not rows:
        raise ValueError("no defined .text functions")
    pcs = ", ".join(f"({pc}, {row['extent']})" for pc, row in rows.items())
    source = DRIVER.replace("BIAS", str(bias)).replace("ENTRIES", "#[" + pcs + "]")
    run = subprocess.run(["lake", "env", "lean", "-j2", "--stdin"], input=source, cwd=ROOT,
                         text=True, stdout=subprocess.PIPE, env=dict(os.environ, KLEAN_ELF=str(path)))
    if run.returncode:
        raise ValueError(run.stdout[:3000])
    slots = count = None
    closed = set()
    for line in run.stdout.splitlines():
        tag, _, value = line.partition(" ")
        if tag == "slots":
            slots = json.loads(value)
        elif tag == "leaf":
            addr, rank, data = value.split(" ", 2)
            pc = int(addr)
            window = bytes(json.loads(data))
            if pc in closed or not 0 < len(window) - 14 <= rows[pc]["extent"]:
                raise ValueError("inconsistent leaf receipt")
            rows[pc].update(runtime_pc=pc + bias, rank=int(rank), text=window[:-14].hex(),
                            lookahead=window[-14:].hex(), residual=[])
            closed.add(pc)
        elif tag == "checked":
            count = int(value)
    if count != len(closed) or slots is None or sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError("incomplete replay or changed ELF")
    return dict(sha256=digest, load_bias=bias, property="data memory preservation and step bound through RET",
                theorem="Solver.Certificate.LinkedImage.verified", unit="distinct .text function entry",
                relocations=dict(relative=slots.count(8), glob_dat=slots.count(6), jump_slot=slots.count(7)),
                tiers=dict(Extracted=len(rows), LocallyCertified=count,
                           ConditionallyMachineVerified=count, ClosedForProperty=count),
                LinkedBinaryClosed=count, entries=list(rows.values()))


def pair(report, work, build):
    """Check memory correspondence only for unambiguous symbol matches."""
    from io import StringIO
    import sys
    sys.path.insert(0, str(ROOT / "solver/flow"))
    import cache
    from summary import extract

    addresses = defaultdict(list)
    for row in report["entries"]:
        for symbol in row["symbols"]:
            addresses[symbol].append(row)
    sources = defaultdict(list)
    for unit, path in cache.inputs(work, build):
        for fn in extract.iter_functions(path.read_text()):
            if fn["name"] in addresses:
                sources[fn["name"]].append((unit, fn))

    def candidates():
        for row in report["entries"]:
            matches = [name for name in row["symbols"] if name in sources]
            if row.get("residual") != [] or len(matches) != 1:
                continue
            name, = matches
            if len(addresses[name]) != 1 or len(sources[name]) != 1:
                continue
            (unit, fn), = sources[name]
            stream = StringIO()
            extract.emit_lean_fn(stream, fn)
            definition = stream.getvalue().partition("\ndef asmSites_")[0]
            if any(op in definition for op in ("Instr.store", "Instr.call", "Instr.extram", "Term.callbr")):
                continue
            yield row, unit, name, definition

    count = 0
    for batch in cache.shards(candidates(), 16):
        code = ["import Solver.Certificate.LinkedRead\nopen Klean.Llvm\nset_option maxRecDepth 100000\n"]
        for i, (row, unit, name, definition) in enumerate(batch):
            code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n")
            body = list(bytes.fromhex(row["text"] + row["lookahead"]))
            code.append(f"theorem cert_{i} : Solver.Certificate.LinkedRead.Paired "
                        f"Input{i}.fn_{extract.lean_symbol(name)} {json.dumps(name)} "
                        f"{row['address']} {report['load_bias']} {body} {row['rank']} := "
                        "Solver.Certificate.LinkedRead.paired (by decide +kernel)\n")
        audited = cache.AUDIT_IMPORT + "".join(code) + cache.AUDIT.format(len(batch))
        subprocess.run(["lake", "env", "lean", "-j1", f"-M{cache.MEMORY_MIB}", "--stdin"],
                       cwd=ROOT, text=True, input=audited, check=True, stdout=sys.stderr)
        for row, unit, name, definition in batch:
            row["ssa"] = dict(unit=unit, name=name, sha256=sha256(definition.encode()).hexdigest(),
                              theorem="Solver.Certificate.LinkedRead.paired")
            count += 1
    report["paired_read_only"] = count
