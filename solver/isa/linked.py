"""Replay write exclusion over complete function ranges in linked ELF64 files."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
import os
import re
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inventory(elf, records=None):
    ranges = defaultdict(set)
    symbols = subprocess.check_output(["readelf", "-SWs", elf], text=True,
                                      env=dict(os.environ, LC_ALL="C"))
    tables = {}
    table = None
    for line in symbols.splitlines():
        if header := re.match(r"\s*\[\s*(\d+)\]\s+(\S+)\s+(?:SYMTAB|DYNSYM)\s", line):
            tables[header[2]] = int(header[1])
        if title := re.match(r"Symbol table '(.+)' contains", line):
            table = tables.get(title[1])
        cols = line.split(maxsplit=7)
        if len(cols) == 8 and cols[3] == "FUNC" and cols[6].isdigit():
            pc, size = int(cols[1], 16), int(cols[2], 0)
            if size:
                ranges[pc, size].add(cols[7])
                if records is not None and table is not None:
                    records[pc, size] = table, int(cols[0].rstrip(":"))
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
            while addr < end and (part := insns.get(addr)):
                parts.append(part)
                addr += len(part)
                if part[0] in (0xc3, 0xe9, 0xeb):
                    break
            if addr == end and parts[-1][0] in (0xc3, 0xe9, 0xeb):
                print(pc, *map(len, parts), file=out)
                proposals[pc, size] = parts
    return proposals


def returns(elf, work, records, proposals, total):
    """Check whole-file origin, successful return and register frames separately."""
    spans = work / "returns.txt"
    candidates = {k: parts for k, parts in proposals.items()
                  if k in records and parts[-1] == b"\xc3"}
    with spans.open("w") as out:
        for k, parts in candidates.items():
            print(*k, *records[k], *map(len, parts[:-1]), file=out)
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "solver/isa/SymbolReplay.lean"],
        env=dict(os.environ, LEANCC_IMAGE=str(elf), LEANCC_SPANS=str(spans)),
        cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout)
    closed = {}
    for line in result.stdout.splitlines():
        if line.startswith("closed "):
            _, pc, size, writes = line.split(maxsplit=3)
            key = int(pc), int(size)
            if key in closed or key not in candidates:
                raise ValueError("unexpected return receipt")
            closed[key] = sorted(set(json.loads(writes)))
    receipts = work / "returns.jsonl"
    body = 0
    with receipts.open("w") as out:
        for k, registers in closed.items():
            parts = candidates[k]
            if len(parts) > 1 + int(parts[0] == bytes.fromhex("f30f1efa")):
                body += 1
            print(json.dumps(dict(pc=hex(k[0]), size=k[1], symbol=records[k],
                                  widths=list(map(len, parts)), may_write_gpr=registers,
                                  residual=[]), sort_keys=True), file=out)
    return dict(property="Read-only return and register frame", with_scalar_body=body,
                receipts_sha256=digest(receipts),
                open_ranges=dict(no_complete_proposal=total-len(candidates),
                                 rejected=len(candidates)-len(closed)),
                tiers=dict(Extracted=total, LocallyCertified=len(closed),
                           ConditionallyMachineVerified=len(closed), ClosedForProperty=len(closed)))


def replay(elf, work):
    elf, work = elf.resolve(), work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    original = digest(elf)
    records = {}
    ranges = inventory(elf, records)
    spans = work / "spans.txt"
    proposals = propose(elf, ranges, spans)
    pending = len(ranges) - len(proposals)
    frame = returns(elf, work, records, proposals, len(ranges))
    result = subprocess.check_output(["lake", "env", "lean", "--run", "solver/isa/Linked.lean",
                                      elf, spans], cwd=ROOT, text=True)
    rows = []
    counts = Counter()
    proof = work / "LinkedReplay.lean"
    with proof.open("w") as out:
        print("import Solver.EndToEnd.LinkedBlock\nimport Solver.AxiomGate", file=out)
        print("open Solver.EndToEnd.LinkedBlock", file=out)
        for line in result.splitlines():
            pc, chunks = json.loads(line)
            parts = list(map(bytes, chunks))
            raw = b"".join(parts)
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
    if digest(elf) != original:
        raise ValueError("ELF changed during replay")
    receipts = work / "linked.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    report = dict(read_only_return=frame, elf_sha256=original,
                  receipts_sha256=digest(receipts), proof_sha256=digest(proof),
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
