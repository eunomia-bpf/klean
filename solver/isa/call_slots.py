"""Replay RIP-relative calls through file-backed, non-writable ELF64 slots."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

if __package__:
    from . import pointers
else:
    import pointers

ROOT = Path(__file__).resolve().parents[2]


def proposals(elf):
    """Disassembly proposes instruction boundaries and effective addresses only."""
    sites = {}
    with subprocess.Popen(["objdump", "-dw", elf], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            cols = line.split("\t")
            if len(cols) < 3 or not cols[0].endswith(":"):
                continue
            op, _, comment = cols[2].partition("#")
            words = op.split()
            if not (len(words) >= 2 and words[-2] in ("call", "callq")
                    and words[-1].startswith("*") and words[-1].endswith("(%rip)")):
                continue
            pc = int(cols[0][:-1], 16)
            slot = int(comment.split()[0], 16) if comment.strip() else None
            proposal = bytes.fromhex(cols[1]), slot
            if sites.setdefault(pc, proposal) != proposal:
                raise ValueError("conflicting RIP-relative call proposals")
        if proc.wait():
            raise ValueError("call disassembly failed")
    return sites


def replay(elf, work):
    raw = elf.read_bytes()
    if raw[16:20] != b"\x02\x00\x3e\x00":
        raise ValueError("expected x86-64 ET_EXEC")
    loads, header = pointers.load_map(raw, elf)
    _, symbols = pointers.inventory(raw, {})
    entries = defaultdict(list)
    for (pc, size), (table, symbol) in symbols.items():
        entries[pc].append((size, table, symbol))

    sites = proposals(elf)
    groups, missed = defaultdict(list), Counter()
    rows = []
    for pc, (insn, slot) in sorted(sites.items()):
        row = dict(site=hex(pc), bytes=insn.hex(), slot=None if slot is None else hex(slot))
        rows.append(row)
        src = pointers.locate(loads, pc, len(insn))
        data = pointers.locate(loads, slot, 8) if slot is not None else None
        if not src or not src[2] & 1:
            reason = "non_executable_site"
        elif not data:
            reason = "unresolved"
        elif data[2] & 2:
            reason = "mutable"
        else:
            target = int.from_bytes(raw[data[1]:data[1]+8], "little")
            row.update(target=hex(target), slot_offset=data[1])
            if not target or not pointers.locate(loads, target, 1):
                reason = "unresolved"
            elif target not in entries:
                reason = "non_entry"
            else:
                reason = "non_executable_target"
                for size, table, symbol in entries[target]:
                    dst = pointers.locate(loads, target, size)
                    if dst and dst[2] & 1:
                        row.update(size=size, table=table, symbol=symbol)
                        groups[src[0], data[0], dst[0]].append(row)
                        reason = None
                        break
        if reason:
            row["missed"] = reason
            missed[reason] += 1

    lines = ["import Solver.EndToEnd.LinkedCallSlot", "import Solver.AxiomGate",
             "open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd.LinkedCallSlot",
             "noncomputable section", "set_option maxHeartbeats 0",
             "set_option maxRecDepth 8192", *header]
    count = 0
    for (src, data, dst), group in groups.items():
        for j in range(0, len(group), 32):
            batch = group[j:j+32]
            name = f"slots{count}"
            values = ", ".join(
                f"⟨{r['site']}, {list(bytes.fromhex(r['bytes']))}, {r['slot']}, {r['target']}, "
                f"{r['size']}, {r['table']}, {r['symbol']}⟩" for r in batch)
            lines.extend([f"def rows{count} : List Row := [{values}]",
                          f"theorem {name} : ∀ r ∈ rows{count}, Receipt binary image r :=",
                          f"  batch parsed ok{src} mem{src} ok{data} mem{data} ok{dst} mem{dst} "
                          "(by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                          'throwError "call slot audit failed"'])
            for row in batch:
                row.update(theorem=name, residual=[])
            count += len(batch)

    proof = work / "CallSlots.lean"
    code = "\n".join(lines) + "\n"
    proof.write_text(code)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    if proof.read_text() != code or elf.read_bytes() != raw:
        raise ValueError("call slot replay input changed")
    if count + missed.total() != len(sites):
        raise ValueError("incomplete call slot inventory")
    ledger = work / "call-slots.jsonl"
    ledger.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in rows))
    return dict(property="Pre-push read from a non-writable slot selects an executable function entry",
                unit="distinct RIP-relative indirect call address", missed=missed,
                targets=len({r["target"] for r in rows if "theorem" in r}),
                tiers=dict(Extracted=len(sites), LocallyCertified=count,
                           ConditionallyMachineVerified=count, ClosedForProperty=count),
                proof_sha256=sha256(code.encode()).hexdigest(),
                receipts_sha256=sha256(ledger.read_bytes()).hexdigest())
