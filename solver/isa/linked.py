"""Replay write exclusion over complete function ranges in linked ELF64 files."""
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
    with path.open("w") as out:
        for pc, size in sorted(ranges):
            end = pc + size
            addr = pc
            parts = []
            branched = False
            while addr < end and (part := insns.get(addr)):
                parts.append(part)
                addr += len(part)
                # A conditional edge may skip an earlier return or jump.
                branched |= (0x70 <= part[0] <= 0x7f or
                             (len(part) >= 2 and part[0] == 0x0f and 0x80 <= part[1] <= 0x8f))
                if not branched and part[0] in (0xc3, 0xe9, 0xeb):
                    break
            if addr == end and parts[-1][0] in (0xc3, 0xe9, 0xeb):
                print(pc, *map(len, parts), file=out)
                proposals[pc, size] = parts
    return proposals


def replay(elf, work):
    elf, work = elf.resolve(), work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    original = digest(elf)
    ranges = inventory(elf)
    spans = work / "spans.txt"
    proposals = propose(elf, ranges, spans)
    pending = len(ranges) - len(proposals)
    result = subprocess.check_output(["lake", "env", "lean", "--run", "solver/isa/Linked.lean",
                                      elf, spans], cwd=ROOT, text=True)
    rows = []
    counts = Counter()
    proof = work / "LinkedReplay.lean"
    with proof.open("w") as out:
        print("import Solver.EndToEnd.LinkedBound\nimport Solver.EndToEnd.LinkedGraph\n"
              "import Solver.AxiomGate", file=out)
        print("open Solver.EndToEnd", file=out)
        for line in result.splitlines():
            pc, (linear, (bounded, chunks)) = json.loads(line)
            parts = list(map(bytes, chunks))
            raw = b"".join(parts)
            key = pc, len(raw)
            if proposals.pop(key) != parts:
                raise ValueError("disassembly disagrees with executable load bytes")
            name = f"block{len(rows)}"
            module = "LinkedBlock" if linear else "LinkedGraph"
            print(f"theorem {name} : {module}.Receipt {pc} {list(raw)} {chunks} := "
                  f"{module}.replay (by decide +kernel) (by decide +kernel)", file=out)
            print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                  'throwError "axiom audit failed"', file=out)
            extra = {}
            if bounded:
                bound = f"{name}_bound"
                proof_term = f"{name}.bounded" if linear else f"{name}.bounded (by decide +kernel)"
                print(f"theorem {bound} : {module}.Bounded {pc} {chunks} := {proof_term}",
                      file=out)
                print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{bound} do "
                      'throwError "axiom audit failed"', file=out)
                extra = dict(bound_theorem=bound, steps=len(parts))
            end = "return" if parts[-1] == b"\xc3" else "direct_jump"
            payload = len(parts) - 1 - int(parts[0] == bytes.fromhex("f30f1efa"))
            if not linear:
                end = "conditional_graph"
            counts[end] += 1
            if payload:
                counts[end + "_with_body"] += 1
            rows.append(dict(pc=hex(pc), size=len(raw), symbols=sorted(ranges[key]),
                             widths=list(map(len, parts)), bytes=raw.hex(), exit=end,
                             theorem=name, residual=[], **extra))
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
    steps = [row["steps"] for row in rows if "steps" in row]
    report["step_bound"] = dict(
        property="At most the recorded instruction count, without interference",
        largest=max(steps, default=0),
        tiers=dict(Extracted=len(ranges), LocallyCertified=len(steps),
                   ConditionallyMachineVerified=len(steps), ClosedForProperty=len(steps)))
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(replay(args.elf, args.work_dir)))
