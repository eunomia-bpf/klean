"""Replay write exclusion on function ranges and locked updates at linked ELF64 addresses."""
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
    locked = {}
    with subprocess.Popen(["objdump", "-dw", elf], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            cols = line.split("\t")
            if len(cols) >= 3 and cols[0].endswith(":"):
                pc = int(cols[0][:-1], 16)
                raw = bytes.fromhex(cols[1])
                if insns.setdefault(pc, raw) != raw:
                    raise ValueError("conflicting instruction spans")
                if raw.startswith(b"\xf0") or "lock" in cols[2].split("#")[0].split():
                    locked[pc] = raw
        if proc.wait():
            raise ValueError("disassembly failed")
    proposals = {}
    with path.open("w") as out:
        for pc, size in sorted(ranges):
            end = pc + size
            addr = pc
            parts = []
            while addr < end and (part := insns.get(addr)):
                parts.append(part)
                addr += len(part)
                if part[0] in (0xc3, 0xe9, 0xeb):
                    break
            if addr == end and parts[-1][0] in (0xc3, 0xe9, 0xeb):
                print(pc, *map(len, parts), file=out)
                proposals[pc, size] = parts
        for pc, raw in sorted(locked.items()):
            print("lock", pc, len(raw), file=out)
    return proposals, locked


def audit(out, name):
    print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
          'throwError "axiom audit failed"', file=out)


def replay(elf, work):
    elf, work = elf.resolve(), work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    original = digest(elf)
    ranges = inventory(elf)
    spans = work / "spans.txt"
    proposals, locked = propose(elf, ranges, spans)
    pending = len(ranges) - len(proposals)
    result = subprocess.check_output(["lake", "env", "lean", "--run", "solver/isa/Linked.lean",
                                      elf, spans], cwd=ROOT, text=True)
    rows = []
    updates = []
    rejected = {}
    counts = Counter()
    proof = work / "LinkedReplay.lean"
    with proof.open("w") as out:
        print("import Solver.EndToEnd.LinkedBlock\nimport Solver.EndToEnd.Locked\nimport Solver.AxiomGate", file=out)
        print("open Solver.EndToEnd.LinkedBlock", file=out)
        for line in result.splitlines():
            if line.startswith("lock "):
                pc, (ok, data) = json.loads(line[5:])
                raw = locked.pop(pc)
                if raw != bytes(data):
                    raise ValueError("locked instruction disagrees with executable load bytes")
                if not ok:
                    rejected[pc] = raw
                    continue
                name = f"locked{pc:x}"
                print(f"theorem {name} : Solver.EndToEnd.Locked.Receipt {pc} {data} := "
                      "Solver.EndToEnd.Locked.replay (by decide +kernel)", file=out)
                audit(out, name)
                updates.append(dict(pc=hex(pc), bytes=raw.hex(), theorem=name, residual=[]))
                continue
            pc, chunks = json.loads(line)
            parts = list(map(bytes, chunks))
            raw = b"".join(parts)
            key = pc, len(raw)
            if proposals.pop(key) != parts:
                raise ValueError("disassembly disagrees with executable load bytes")
            name = f"block{len(rows)}"
            print(f"theorem {name} : Receipt {pc} {list(raw)} {chunks} := "
                  "replay (by decide +kernel) (by decide +kernel)", file=out)
            audit(out, name)
            end = "return" if parts[-1] == b"\xc3" else "direct_jump"
            payload = len(parts) - 1 - int(parts[0] == bytes.fromhex("f30f1efa"))
            counts[end] += 1
            if payload:
                counts[end + "_with_body"] += 1
            rows.append(dict(pc=hex(pc), size=len(raw), symbols=sorted(ranges[key]),
                             widths=list(map(len, parts)), bytes=raw.hex(), exit=end,
                             theorem=name, residual=[]))
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], cwd=ROOT, check=True)
    if digest(elf) != original:
        raise ValueError("ELF changed during replay")
    receipts = work / "linked.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    report = dict(elf_sha256=original, receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                  property="Sequential memory preservation through first return or direct jump",
                  unit="distinct nonempty STT_FUNC range", exits=counts,
                  open_ranges=dict(no_complete_proposal=pending, rejected=len(proposals)),
                  tiers=dict(Extracted=len(ranges), LocallyCertified=len(rows),
                             ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)))
    accepted = work / "locked.jsonl"
    accepted.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in updates))
    with (work / "locked-open.jsonl").open("w") as out:
        for reason, pending_rows in (("no_executable_window", locked), ("unsupported", rejected)):
            for pc, raw in sorted(pending_rows.items()):
                print(json.dumps(dict(pc=hex(pc), bytes=raw.hex(), reason=reason)), file=out)
    n = len(updates)
    report["locked"] = dict(
        property="Sequential locked memory update and preservation outside its writes",
        unit="distinct proposed linked LOCK address", receipts_sha256=digest(accepted),
        open_addresses=dict(no_executable_window=len(locked), unsupported=len(rejected)),
        tiers=dict(Extracted=n + len(locked) + len(rejected), LocallyCertified=n,
                   ConditionallyMachineVerified=n, ClosedForProperty=n))
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(replay(args.elf, args.work_dir)))
