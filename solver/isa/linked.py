"""Replay memory, counter and scalar port properties in linked ELF64 files."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

if __package__:
    from . import pointers, translated
else:
    import pointers
    import translated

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
    ports = {}
    with subprocess.Popen(["objdump", "-dw", elf], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            cols = line.split("\t")
            if len(cols) >= 3 and cols[0].endswith(":"):
                addr = int(cols[0][:-1], 16)
                insns[addr] = bytes.fromhex(cols[1])
                words = cols[2].split()
                if words and words[0] in ("in", "out", "inb", "inw", "inl", "outb", "outw", "outl"):
                    ports[addr] = insns[addr]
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
    return proposals, ports


def replay_ports(elf, work, candidates):
    spans = work / "ports.txt"
    spans.write_text("".join(f"{pc} {len(bs)}\n" for pc, bs in sorted(candidates.items())))
    lines = subprocess.check_output(["lake", "env", "lean", "--run", "solver/isa/Ports.lean",
                                     elf, spans], cwd=ROOT, text=True).splitlines()
    if lines and lines[0] != "layout":
        raise ValueError("invalid port replay header")
    pending = set(candidates)
    rejected = Counter()
    rows = {}
    proof = work / "PortReplay.lean"
    with proof.open("w") as out:
        print("import Solver.Certificate.LinkedPort\nimport Solver.AxiomGate", file=out)
        print("open Solver.Certificate.LinkedPort", file=out)
        for line in lines[1:]:
            pc, *fields = json.loads(line)
            pending.remove(pc)
            if len(fields) == 1:
                rejected[fields[0]] += 1
                continue
            raw, direction, width, port = fields
            if candidates[pc] != bytes(raw):
                raise ValueError("inconsistent port window")
            size = {1: "byte", 2: "word", 4: "dword"}[width]
            imm = "none" if port is None else f"some {port}"
            op = f"\u27e8.{direction}, .{size}, {imm}\u27e9"
            name = f"port{len(rows)}"
            print(f"theorem {name} : Receipt {pc} {raw} {op} := "
                  "replay (by rfl) (by decide +kernel) (by decide +kernel)", file=out)
            print(f"run_cmd unless Klean.constantOk (\u2190 Lean.getEnv) ``{name} do "
                  'throwError "axiom audit failed"', file=out)
            rows[pc] = dict(pc=hex(pc), bytes=bytes(raw).hex(), direction=direction,
                            width=width, port="dx" if port is None else port,
                            theorem=name, residual=[])
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], cwd=ROOT, check=True)
    if pending and lines:
        raise ValueError("incomplete port replay")
    if pending:
        rejected["unsupported_layout"] = len(pending)
    receipts = work / "ports.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows.values()))
    count = len(rows)
    return dict(property="Scalar port retirement iff the register bank accepts the exact request",
                unit="distinct disassembled scalar IN or OUT address", layout_checked=bool(lines),
                receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                directions=Counter(row["direction"] for row in rows.values()),
                widths=Counter(row["width"] for row in rows.values()),
                rejected=rejected,
                tiers=dict(Extracted=len(candidates), LocallyCertified=count,
                           ConditionallyMachineVerified=count, ClosedForProperty=count))


def replay_preemption(elf, work, ranges, blocks, original):
    raw = elf.read_bytes()
    if sha256(raw).hexdigest() != original:
        raise ValueError("ELF changed before counter replay")
    _, symbols = pointers.inventory(raw, set())
    loads, lines = pointers.header(raw, elf, "PreemptionClosure")
    groups = defaultdict(list)
    missed = Counter(no_flat_proof=len(ranges) - len(blocks))
    for row in blocks:
        if row["exit"] != "return":
            missed[row["exit"]] += 1
            continue
        pc, size = int(row["pc"], 16), row["size"]
        text = pointers.locate(loads, pc, size)
        if not text or not text[2] & 1 or (pc, size) not in symbols:
            missed["unbound_extent"] += 1
            continue
        table, symbol = symbols[pc, size]
        groups[text[0]].append(dict(pc=row["pc"], size=size, symbols=row["symbols"],
                                    widths=row["widths"], bytes=row["bytes"], exit=row["exit"],
                                    table=table, symbol=symbol, residual=[]))
    receipts = []
    batches = 0
    for seg, rows in sorted(groups.items()):
        for j in range(0, len(rows), 32):
            part = rows[j:j+32]
            name = f"balance{batches}"
            vals = ", ".join(f"⟨{r['pc']}, {pointers.body(r)}, {r['table']}, {r['symbol']}⟩"
                             for r in part)
            lines.extend([f"def rows{batches} : List Row := [{vals}]",
                          f"theorem {name} : ∀ r ∈ rows{batches}, Receipt binary image r :=",
                          f"  batch parsed ok{seg} mem{seg} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                          'throwError "counter audit failed"'])
            receipts.extend(dict(r, theorem=name) for r in part)
            batches += 1
    proof = work / "Preemption.lean"
    code = "\n".join(lines) + "\n"
    proof.write_text(code)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    if proof.read_text() != code or digest(elf) != original:
        raise ValueError("counter replay input changed")
    ledger = work / "preemption.jsonl"
    ledger.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in receipts))
    count = len(receipts)
    return dict(property="Preemption counter preservation through RET at any fixed memory location",
                unit="distinct nonempty STT_FUNC range", batches=batches, open_ranges=missed,
                proof_sha256=digest(proof), receipts_sha256=digest(ledger),
                tiers=dict(Extracted=len(ranges), LocallyCertified=count,
                           ConditionallyMachineVerified=count, ClosedForProperty=count))


def replay(elf, work):
    elf, work = elf.resolve(), work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    original = digest(elf)
    ranges = inventory(elf)
    spans = work / "spans.txt"
    proposals, ports = propose(elf, ranges, spans)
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
    instruction_fetch = translated.replay(elf, work, ranges, rows, digest)
    port_report = replay_ports(elf, work, ports)
    if digest(elf) != original:
        raise ValueError("ELF changed during replay")
    receipts = work / "linked.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    report = dict(elf_sha256=original, receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                  translated=instruction_fetch,
                  property="Sequential memory preservation through first return or direct jump",
                  unit="distinct nonempty STT_FUNC range", exits=counts,
                  open_ranges=dict(no_complete_proposal=pending, rejected=len(proposals)),
                  tiers=dict(Extracted=len(ranges), LocallyCertified=len(rows),
                             ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)))
    report["preemption"] = replay_preemption(elf, work, ranges, rows, original)
    report["pointers"] = pointers.replay(elf, work, ranges, rows, original)
    report["ports"] = port_report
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
