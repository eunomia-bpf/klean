"""Replay memory, stack and port properties in linked ELF64 files."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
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


def propose(elf, ranges, path, *, entries_only=False):
    # Entry replay also takes operand hints. The shared Lean lift checks every proposal.
    insns = {}
    ports = {}
    with subprocess.Popen(["objdump", "-dw", elf], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            cols = line.split("\t")
            if len(cols) >= 3 and cols[0].endswith(":"):
                addr = int(cols[0][:-1], 16)
                words = cols[2].split()
                if entries_only:
                    if words and words[0] in ("push", "sub", "endbr64"):
                        insns[addr] = bytes.fromhex(cols[1]), words
                    continue
                insns[addr] = bytes.fromhex(cols[1])
                if words and words[0] in ("in", "out", "inb", "inw", "inl", "outb", "outw", "outl"):
                    ports[addr] = insns[addr]
        if proc.wait():
            raise ValueError("disassembly failed")
    if entries_only:
        return insns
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
            # Without an earlier branch the property ends at the first transfer, so
            # later bytes of the symbol are outside it.
            if (parts and parts[-1][0] in (0xc3, 0xe9, 0xeb)
                    and (addr == end or not branched and addr < end)):
                print(pc, *map(len, parts), file=out)
                proposals[pc, size] = parts
    # TEST AL, imm8 followed by a short backward JE. Lean recovers both
    # instructions and the mask from the loaded segment.
    gates = {pc: raw[1] for pc, raw in insns.items()
             if len(raw) == 2 and raw[0] == 0xa8 and raw[1]
             and len(branch := insns.get(pc + 2, b"")) == 2
             and branch[0] == 0x74 and 0x80 <= branch[1] <= 0xfc}
    return proposals, ports, gates


def replay_serial(elf, work, candidates, gates, rows):
    """Check reusable fragments, without inferring calls between their sites."""
    outputs = {pc for pc, raw in candidates.items() if raw == b"\xee"}
    report = dict(property="Exact polled byte stream at linked instruction entries",
                  unit="distinct byte OUT via DX, under driver invocation",
                  tiers=dict(Extracted=len(outputs), LocallyCertified=0,
                             ConditionallyMachineVerified=0, ClosedForProperty=0))
    if not outputs or not gates:
        return report
    maps = translated.layout(elf.read_bytes())
    if maps is None:
        return report
    header, loads, _ = maps
    if not (work / "ElfData.olean").exists():
        translated.compile_image(elf, work, header, loads)
    proof = work / "SerialReplay.lean"
    batches = []
    with proof.open("w") as out:
        print("import ElfData\nimport Solver.EndToEnd.SerialTrace\nimport Solver.AxiomGate", file=out)
        print("open Solver.EndToEnd.SerialTrace", file=out)
        for j, (_, va, _, size, _, flags) in enumerate(loads):
            if not flags & 1:
                continue
            inputs = [pc for pc in rows if va <= pc < va + size and candidates[pc] == b"\xec"]
            writes = [pc for pc in rows if va <= pc < va + size and pc in outputs]
            tests = [(pc, mask) for pc, mask in sorted(gates.items()) if va <= pc <= va + size - 4]
            if not inputs or not writes or not tests:
                continue
            name = f"serial{j}"
            checks = ", ".join(f"⟨{pc}, {mask}⟩" for pc, mask in tests)
            print(f"def inputs{j} : List Nat := {inputs}", file=out)
            print(f"def outputs{j} : List Nat := {writes}", file=out)
            print(f"def gates{j} : List Gate := [{checks}]", file=out)
            print(f"theorem {name} : ∀ rx ∈ inputs{j}, ∀ tx ∈ outputs{j}, ∀ g ∈ gates{j}, "
                  f"Receipt binary ⟨{header[0]}, virt⟩ rx tx g :=", file=out)
            print(f"  batch virtParsed virt{j}Valid virt{j}Mem "
                  "(by decide +kernel) (by decide +kernel) (by decide +kernel)", file=out)
            print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                  'throwError "serial replay audit failed"', file=out)
            batches.append(dict(inputs=list(map(hex, inputs)), outputs=list(map(hex, writes)),
                                tests={hex(pc): mask for pc, mask in tests}, theorem=name))
    translated.check_proof(work, proof)
    count = len({pc for batch in batches for pc in batch["outputs"]})
    report["tiers"].update(LocallyCertified=count, ConditionallyMachineVerified=count,
                           ClosedForProperty=count)
    report.update(batches=batches, proof_sha256=digest(proof),
                  image_proof_sha256=digest(work / "ElfData.lean"))
    return report


def replay_ports(elf, work, candidates, gates):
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
            op = translated.port_instruction(direction, width, "dx" if port is None else port)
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
    report = dict(property="Scalar port retirement iff the register bank accepts the exact request",
                  unit="distinct disassembled scalar IN or OUT address", layout_checked=bool(lines),
                  receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                  serial=replay_serial(elf, work, candidates, gates, rows),
                  directions=Counter(row["direction"] for row in rows.values()),
                  widths=Counter(row["width"] for row in rows.values()),
                  rejected=rejected,
                  tiers=dict(Extracted=len(candidates), LocallyCertified=count,
                             ConditionallyMachineVerified=count, ClosedForProperty=count))
    return report, rows.values()


def replay_allocated(elf, work, ranges, insns):
    """Propose entry operands from disassembly. Lean rechecks the entire byte lift."""
    raw = elf.read_bytes()
    loads, header = pointers.load_map(raw, elf)
    _, symbols = pointers.inventory(raw, {})
    groups = defaultdict(list)
    missed = Counter()
    for (pc, extent), names in sorted(ranges.items()):
        addr = pc
        chunks, saves = [], []
        landing = insns.get(pc, (None, []))[1] == ["endbr64"]
        if landing:
            chunks.append(insns[pc][0])
            addr += len(chunks[-1])
        while addr in insns:
            part, words = insns[addr]
            if len(words) != 2 or words[0] != "push" or words[1] == "%rsp" or not re.fullmatch(
                    r"%r(?:[abcd]x|[sb]p|[sd]i|[89]|1[0-5])", words[1]):
                break
            saves.append(words[1][1:])
            chunks.append(part)
            addr += len(part)
        part, words = insns.get(addr, (None, []))
        if not saves or len(words) != 2 or words[0] != "sub":
            continue
        match = re.fullmatch(r"\$(0x[0-9a-f]+|[0-9]+),%rsp", words[1])
        if not match or not 0 < (amount := int(match[1], 0)) < 2**31:
            continue
        chunks.append(part)
        data = b"".join(chunks)
        text = pointers.locate(loads, pc, len(data))
        if len(data) > extent or (pc, extent) not in symbols:
            missed["symbol_extent"] += 1
            continue
        if not text or not text[2] & 1:
            missed["no_executable_window"] += 1
            continue
        segment, off, _ = text
        if raw[off:off + len(data)] != data:
            raise ValueError("entry disassembly disagrees with executable bytes")
        table, slot = symbols[pc, extent]
        groups[segment].append(dict(pc=hex(pc), extent=extent, symbols=sorted(names),
                                    table=table, symbol=slot, offset=off, bytes=data.hex(),
                                    widths=list(map(len, chunks)), landing=landing, registers=saves,
                                    reserved=amount, written=8 * len(saves), residual=[]))

    def claim(row):
        widths = row["widths"][int(row["landing"]):-1]
        regs = ", ".join(f"(.{reg}, {w})" for reg, w in zip(row["registers"], widths, strict=True))
        return (f"⟨{row['table']}, {row['symbol']}, {row['pc']}, {row['extent']}, "
                f"{pointers.body(row)}, {str(row['landing']).lower()}, [{regs}], "
                f"{row['reserved']}, {row['widths'][-1]}⟩")

    lines = ["import Solver.EndToEnd.LinkedAllocation", "import Solver.AxiomGate",
             "open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd.LinkedAllocation",
             "noncomputable section", "set_option maxHeartbeats 0", "set_option maxRecDepth 8192",
             *header]
    rows = []
    for seg, group in sorted(groups.items()):
        for start in range(0, len(group), 32):
            chunk = group[start:start+32]
            name = f"allocated{len(rows)}"
            lines.extend([f"def {name}Rows : List Row := [{', '.join(map(claim, chunk))}]",
                          f"theorem {name} : ∀ r ∈ {name}Rows, Receipt binary image r :=",
                          f"  batch parsed ok{seg} mem{seg} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                          'throwError "allocation audit failed"'])
            rows.extend(dict(r, theorem=name) for r in chunk)
    proof = work / "Allocated.lean"
    code = "\n".join(lines) + "\n"
    proof.write_text(code)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    if proof.read_text() != code or elf.read_bytes() != raw:
        raise ValueError("allocation replay input changed")
    receipts = work / "allocated.jsonl"
    receipts.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in rows))
    missed["no_allocation_prefix"] = len(ranges) - len(rows) - sum(missed.values())
    return dict(open_ranges=missed, property="Register recovery after entry saves and immediate stack reservation",
                unit="entry prefix of distinct nonempty STT_FUNC range",
                receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                tiers=dict(Extracted=len(ranges), LocallyCertified=len(rows),
                           ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)))


def replay(elf, work, *, ports_only=False, saves_only=False):
    elf, work = elf.resolve(), work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    original = digest(elf)
    ranges = {} if ports_only else inventory(elf)
    spans = work / "spans.txt"
    if saves_only:
        entries = propose(elf, ranges, spans, entries_only=True)
        report = dict(elf_sha256=original, allocated=replay_allocated(elf, work, ranges, entries))
        if digest(elf) != original:
            raise ValueError("ELF changed during allocation replay")
        (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
        return report
    proposals, ports, gates = propose(elf, ranges, spans)
    if ports_only:
        port_report, exchanges = replay_ports(elf, work, ports, gates)
        _, port_report["translated"], _ = translated.replay(
            elf, work, ranges, [], digest, exchanges, len(ports))
        report = dict(elf_sha256=original, ports=port_report)
        report["ports"]["trace"] = translated.port_trace(elf, work, report["ports"], digest)
        if digest(elf) != original:
            raise ValueError("ELF changed during port replay")
        (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
        return report
    pending = len(ranges) - len(proposals)
    result = subprocess.check_output(["lake", "env", "lean", "--run", "solver/isa/Linked.lean",
                                      elf, spans], cwd=ROOT, text=True)
    # Ranges sharing an address can share a checked prefix. Rows arrive in span order.
    checked = defaultdict(list)
    for (pc, size), parts in sorted(proposals.items()):
        checked[pc, sum(map(len, parts))].append(size)
    rows = []
    writes = {}
    counts = Counter()
    proof = work / "LinkedReplay.lean"
    with proof.open("w") as out:
        print("import Solver.EndToEnd.LinkedBound\nimport Solver.EndToEnd.LinkedGraph\n"
              "import Solver.AxiomGate", file=out)
        print("open Solver.EndToEnd", file=out)
        for line in result.splitlines():
            pc, (kind, (detail, chunks)) = json.loads(line)
            parts = list(map(bytes, chunks))
            raw = b"".join(parts)
            key = pc, checked[pc, len(raw)].pop(0)
            if kind == "writes":
                # Store proofs cover whole symbols only.
                if key[1] != len(raw):
                    continue
                if proposals[key] != parts or key in writes:
                    raise ValueError("inconsistent store proposal")
                writes[key] = detail, chunks
                continue
            linear, bounded = kind, detail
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
            if len(raw) < key[1]:
                # Symbol-bound replays need the whole extent.
                extra["extent"] = key[1]
                counts["prefix_of_symbol"] += 1
            rows.append(dict(pc=hex(pc), size=len(raw), symbols=sorted(ranges[key]),
                             widths=list(map(len, parts)), bytes=raw.hex(), exit=end,
                             theorem=name, residual=[], **extra))
    write_report = replay_writes(elf, work, ranges, writes)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", proof], cwd=ROOT, check=True)
    port_report, exchanges = replay_ports(elf, work, ports, gates)
    instruction_fetch, port_report["translated"], interleaved = translated.replay(
        elf, work, ranges, rows, digest, exchanges, len(ports))
    if digest(elf) != original:
        raise ValueError("ELF changed during replay")
    receipts = work / "linked.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    report = dict(elf_sha256=original, receipts_sha256=digest(receipts), proof_sha256=digest(proof),
                  translated=instruction_fetch, writes=write_report, interleaved=interleaved,
                  property="Sequential memory preservation through first return or direct jump",
                  unit="distinct nonempty STT_FUNC range", exits=counts,
                  open_ranges=dict(no_complete_proposal=pending, rejected=len(proposals)),
                  tiers=dict(Extracted=len(ranges), LocallyCertified=len(rows),
                             ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)))
    port_report["trace"] = translated.port_trace(elf, work, port_report, digest)
    if digest(elf) != original:
        raise ValueError("ELF changed during trace replay")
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


def replay_writes(elf, work, ranges, candidates):
    raw = elf.read_bytes()
    loads, header = pointers.load_map(raw, elf)
    _, symbols = pointers.inventory(raw, {})
    proof = work / "Writes.lean"
    rows = []
    with proof.open("w") as out:
        print("import Solver.EndToEnd.LinkedWrites\nimport Solver.AxiomGate",
              "open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd.LinkedWrites",
              "noncomputable section", "set_option maxHeartbeats 0",
              "set_option maxRecDepth 8192", *header, sep="\n", file=out)
        for key, (stores, chunks) in candidates.items():
            pc, size = key
            text = pointers.locate(loads, pc, size)
            if not text or not text[2] & 1 or key not in symbols:
                continue
            segment, off, _ = text
            table, slot = symbols[key]
            name = f"writes{len(rows)}"
            print(f"theorem {name} : Receipt binary image ⟨{table}, {slot}, {pc}, "
                  f"{chunks}, {stores}⟩ := replay parsed ok{segment} mem{segment} "
                  "(by decide +kernel)", file=out)
            print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                  'throwError "store audit failed"', file=out)
            rows.append(dict(pc=hex(pc), size=size, symbols=sorted(ranges[key]),
                             table=table, symbol=slot, offset=off, widths=list(map(len, chunks)),
                             stores=stores, bytes=raw[off:off+size].hex(), theorem=name, residual=[]))
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True)
    receipts = work / "writes.jsonl"
    receipts.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    return dict(property="Sequential data write footprints through return or direct jump",
                unit="distinct nonempty STT_FUNC range", receipts_sha256=digest(receipts),
                proof_sha256=digest(proof), store_widths=Counter(w for r in rows for w in r["stores"]),
                tiers=dict(Extracted=len(ranges), LocallyCertified=len(rows),
                           ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--saves", action="store_true", help="replay entry saves through stack allocation")
    mode.add_argument("--ports", action="store_true", help="only replay port and polling traces")
    args = parser.parse_args()
    print(json.dumps(replay(args.elf, args.work_dir, ports_only=args.ports, saves_only=args.saves)))
