"""Replay write exclusion and entry-to-call stack frames in linked ELF64 files."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inventory(elf):
    ranges = defaultdict(set)
    symbols = subprocess.check_output(["readelf", "-Ws", elf], text=True)
    for line in symbols.splitlines():
        cols = line.split(maxsplit=7)
        if len(cols) == 8 and cols[3] == "FUNC" and cols[6].isdigit():
            pc, size = int(cols[1], 16), int(cols[2], 0)
            if size:
                ranges[pc, size].add(cols[7])
    if not ranges:
        raise ValueError("no sized function symbols")
    return ranges


def propose(elf, ranges, path):
    # The disassembler proposes widths, never operands or the semantics.
    insns = {}
    with subprocess.Popen(["objdump", "-dw", elf], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            cols = line.split("\t")
            if len(cols) >= 3 and cols[0].endswith(":"):
                insns[int(cols[0][:-1], 16)] = bytes.fromhex(cols[1])
        if proc.wait():
            raise ValueError("disassembly failed")
    proposals = {}
    entries = {}
    with path.open("w") as out:
        for pc, size in sorted(ranges):
            end = pc + size
            addr = pc
            parts = []
            while addr < end and (part := insns.get(addr)):
                parts.append(part)
                addr += len(part)
                if part[0] == 0xe8 and addr <= end and pc not in entries:
                    print("entry", pc, *map(len, parts), file=out)
                    entries[pc] = parts.copy()
                if part[0] in (0xc3, 0xe9, 0xeb):
                    break
            if addr == end and parts[-1][0] in (0xc3, 0xe9, 0xeb):
                print(pc, *map(len, parts), file=out)
                proposals[pc, size] = parts
    return proposals, entries


def replay(elf, work):
    elf, work = elf.resolve(), work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    original = digest(elf)
    ranges = inventory(elf)
    spans = work / "spans.txt"
    proposals, entries = propose(elf, ranges, spans)
    pending = len(ranges) - len(proposals)
    result = subprocess.check_output(["lake", "env", "lean", "--run", "solver/isa/Linked.lean",
                                      elf, spans], cwd=ROOT, text=True)
    frames = []
    names = defaultdict(set)
    for (addr, _), aliases in ranges.items():
        names[addr].update(aliases)
    proposed = len(entries)
    rows = []
    counts = Counter()
    proof = work / "LinkedReplay.lean"
    calls = work / "PrologueReplay.lean"
    with proof.open("w") as out, calls.open("w") as stack:
        print("import Solver.EndToEnd.Prologue\nimport Solver.AxiomGate", file=stack)
        print("open Solver.EndToEnd.Prologue", file=stack)
        print("import Solver.EndToEnd.LinkedBlock\nimport Solver.AxiomGate", file=out)
        print("open Solver.EndToEnd.LinkedBlock", file=out)
        for line in result.splitlines():
            pc, chunks, *summary = json.loads(line)
            parts = list(map(bytes, chunks))
            raw = b"".join(parts)
            if summary:
                depth, target, resume = summary
                if entries.pop(pc) != parts or resume != (pc + len(raw)) % (1 << 64):
                    raise ValueError("call prefix differs from executable load bytes")
                name = f"entry{len(frames)}"
                print(f"theorem {name} : Receipt {pc} {list(raw)} {chunks} "
                      f"{{ depth := {depth}, target := {target}, resume := {resume} }} := "
                      "replay (by decide +kernel) (by decide +kernel)", file=stack)
                print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                      'throwError "axiom audit failed"', file=stack)
                frames.append(dict(pc=hex(pc), symbols=sorted(names[pc]), bytes=raw.hex(),
                                   widths=list(map(len, parts)), depth=depth, target=hex(target),
                                   resume=hex(resume), theorem=name, residual=[]))
                continue
            key = pc, len(raw)
            if proposals.pop(key) != parts:
                raise ValueError("disassembly disagrees with executable load bytes")
            name = f"block{len(rows)}"
            print(f"theorem {name} : Receipt {pc} {list(raw)} {chunks} := "
                  "replay (by decide +kernel) (by decide +kernel)", file=out)
            print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                  'throwError "axiom audit failed"', file=out)
            end = "return" if parts[-1] == b"\xc3" else "direct_jump"
            payload = len(parts) - 1 - int(parts[0] == bytes.fromhex("f30f1efa"))
            counts[end] += 1
            if payload:
                counts[end + "_with_body"] += 1
            rows.append(dict(pc=hex(pc), size=len(raw), symbols=sorted(ranges[key]),
                             widths=list(map(len, parts)), bytes=raw.hex(), exit=end,
                             theorem=name, residual=[]))
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", calls], cwd=ROOT, check=True)
    if digest(elf) != original:
        raise ValueError("ELF changed during replay")
    receipts = work / "linked.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    ledger = work / "prologues.jsonl"
    ledger.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in frames))
    prologues = dict(receipts_sha256=digest(ledger), proof_sha256=digest(calls),
                     property="Stack frame and saved continuation through first direct call",
                     unit="distinct nonempty STT_FUNC entry address",
                     with_stack_setup=sum(row["depth"] > 8 for row in frames),
                     open_entries=dict(no_proposal=len(names) - proposed, rejected=len(entries)),
                     tiers=dict(Extracted=len(names), LocallyCertified=len(frames),
                                ConditionallyMachineVerified=len(frames), ClosedForProperty=len(frames)))
    report = dict(prologues=prologues, elf_sha256=original, receipts_sha256=digest(receipts),
                  proof_sha256=digest(proof),
                  property="Sequential memory preservation through first return or direct jump",
                  unit="distinct nonempty STT_FUNC range", exits=counts,
                  open_ranges=dict(no_complete_proposal=pending, rejected=len(proposals)),
                  tiers=dict(Extracted=len(ranges), LocallyCertified=len(rows),
                             ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)))
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(replay(args.elf, args.work_dir)))
