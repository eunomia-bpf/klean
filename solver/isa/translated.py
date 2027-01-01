"""Generate kernel replay for an exact ELF64 file and its two load maps."""
from collections import Counter
import json
import os
from pathlib import Path
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def layout(data):
    entry, off, sh = struct.unpack_from("<QQQ", data, 24)
    stride, count, width, sections = struct.unpack_from("<HHHH", data, 54)
    loads = []
    for i in range(count):
        kind, flags, start, va, pa, size, mem = struct.unpack_from("<IIQQQQQ", data, off + i * stride)
        if kind == 1:
            loads.append((start, va, pa, size, mem, flags))
    # Some executables don't use physical addressing at all. Never assign
    # their virtual receipts to an overlapping physical load map.
    end = 0
    for _, _, pa, _, mem, _ in sorted(loads, key=lambda seg: seg[2]):
        if pa < end or pa + mem > 2**64:
            return None
        end = pa + mem
    slots = {}
    for i in range(1, sections):
        sec = sh + i * width
        if struct.unpack_from("<I", data, sec + 4)[0] not in (2, 11):
            continue
        start, size = struct.unpack_from("<QQ", data, sec + 24)
        if struct.unpack_from("<Q", data, sec + 56)[0] != 24 or start + size > len(data):
            continue
        for k in range(size // 24):
            info, _, index, addr, length = struct.unpack_from("<BBHQQ", data, start + 24*k + 4)
            if info % 16 == 2 and 0 < index < min(sections, 0xff00) and length:
                bits, base, _, span = struct.unpack_from("<QQQQ", data, sh + width * index + 8)
                if bits & 6 == 6 and base <= addr and addr + length <= base + span:
                    slots.setdefault((addr, length), (i, k))
    return (entry, off, stride, count), loads, slots


def emit(out, header, loads):
    entry, off, stride, count = header
    print(Path(__file__).with_name("ElfLiteral.lean").read_text() + "\n", file=out)
    print("noncomputable section\nset_option maxHeartbeats 4000000", file=out)
    print("set_option maxRecDepth 8192\ndef binary : File := elf_literal", file=out)
    for prefix, physical in (("virt", False), ("phys", True)):
        parts, execs = [], {}
        for j, (start, va, pa, size, mem, flags) in enumerate(loads):
            base = pa if physical else va
            fields = f"{start} {size} {base} {mem} {str(bool(flags & 2)).lower()}"
            parts.append(f"binary.segment {fields} {str(bool(flags & 1)).lower()}")
            if flags & 1:
                execs[j] = fields
        print(f"def {prefix} : List Segment := [{', '.join(parts)}]", file=out)
        print(f"theorem {prefix}Parsed : parse binary.bytes {str(physical).lower()} = "
              f"some ⟨{entry}, {prefix}⟩ := by", file=out)
        print(f"  apply File.parsed (off := {off}) (stride := {stride}) (count := {count})", file=out)
        print("  · decide +kernel", file=out)
        print("  · simp only [headers, header, File.le_eq, File.length] <;> rfl", file=out)
        print(f"  · simp only [check, {prefix}, List.all_cons, List.all_nil, File.segment_size] <;> decide +kernel",
              file=out)
        for j, fields in execs.items():
            name = f"{prefix}{j}"
            print(f"def {name} : Mapping := ⟨{fields.replace(' ', ', ')}⟩", file=out)
            print(f"theorem {name}Valid : {name}.ok binary := by decide +kernel", file=out)
            print(f"theorem {name}Mem : {name}.segment binary ∈ {prefix} := by", file=out)
            print(f"  simp [{prefix}, {name}, Mapping.segment]", file=out)


def port_instruction(direction, width, port):
    size = {1: "byte", 2: "word", 4: "dword"}[width]
    imm = "none" if port == "dx" else f"some {port}"
    return f"⟨.{direction}, .{size}, {imm}⟩"


def executable(loads, pc, n):
    return next((j for j, (_, va, _, size, _, flags) in enumerate(loads)
                 if flags & 1 and va <= pc and pc+n <= va+size), None)


def emit_ports(out, loads, ports, receipts):
    print("import ElfData\nimport Solver.EndToEnd.TranslatedPort\nimport Solver.AxiomGate",
          file=out)
    print("open Solver.EndToEnd.TranslatedPort", file=out)
    for row in ports:
        pc, raw = int(row["pc"], 16), list(bytes.fromhex(row["bytes"]))
        j = executable(loads, pc, len(raw))
        if j is None:
            continue
        start, va, base, *_ = loads[j]
        pa = base + pc - va
        op = port_instruction(row["direction"], row["width"], row["port"])
        name = f"exchange{len(receipts)}"
        print(f"theorem {name} : Receipt binary {pc} {pa} {raw} {op} :=", file=out)
        print(f"  replay virtParsed physParsed virt{j}Valid virt{j}Mem phys{j}Valid phys{j}Mem",
              file=out)
        print("    (by decide +kernel) (by decide +kernel) (by rfl) (by decide +kernel)", file=out)
        print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
              'throwError "translated port audit failed"', file=out)
        stream = row["direction"] == "output" and row["width"] == 1 and row["port"] == "dx"
        receipts.append(dict(row, theorem=name, physical=hex(pa), offset=start+pc-va,
                             byte_stream=stream))


def replay(elf, work, ranges, rows, digest, ports, candidates):
    maps = layout(elf.read_bytes())
    counts = Counter()
    counts["no_flat_proof"] = len(ranges) - len(rows)
    receipts = []
    artifacts = {}
    exchanges = []
    port_artifacts = {}
    if maps is None:
        counts["invalid_physical_layout"] = len(rows)
    elif rows or ports:
        header, loads, slots = maps
        source = work / "ElfData.lean"
        obj = source.with_suffix(".olean")
        proof = work / "TranslatedReplay.lean"
        with source.open("w") as out:
            emit(out, header, loads)
        with proof.open("w") as out:
            print("import ElfData\nimport Solver.EndToEnd.TranslatedBlock\nimport Solver.AxiomGate",
                  file=out)
            print("open Solver.EndToEnd.TranslatedBlock", file=out)
            for row in rows:
                if row.get("exit") == "conditional_graph":
                    counts["conditional_graph"] += 1
                    continue
                pc, n = int(row["pc"], 16), row["size"]
                if (pc, n) not in slots:
                    counts["no_executable_symbol"] += 1
                    continue
                table, slot = slots[pc, n]
                j = executable(loads, pc, n)
                if j is None:
                    counts["no_executable_mapping"] += 1
                    continue
                start, va, base, *_ = loads[j]
                pa = base + (pc-va)
                raw = bytes.fromhex(row["bytes"])
                chunks = []
                for width in row["widths"]:
                    chunks.append(list(raw[:width]))
                    raw = raw[width:]
                name = f"translated{len(receipts)}"
                print(f"theorem {name} : Receipt binary {table} {slot} {pc} {pa} {n} {chunks} :=",
                      file=out)
                print(f"  replay virtParsed physParsed virt{j}Valid virt{j}Mem phys{j}Valid phys{j}Mem",
                      file=out)
                print("    " + " ".join(["(by decide +kernel)"] * 4), file=out)
                print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                      'throwError "translated replay audit failed"', file=out)
                receipts.append(dict(row, theorem=name, physical=hex(pa), offset=start+pc-va,
                                     symbol_table=table, slot=slot))
        # Compile the input once so all audits share its checked dependencies.
        env = dict(os.environ, LEANCC_ELF=str(elf))
        lean = ["lake", "env", "lean", "-DwarningAsError=true"]
        subprocess.run([*lean, f"--root={work}", "-o", obj, source], cwd=ROOT, env=env, check=True)
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(work), env.get("LEAN_PATH"))))
        subprocess.run([*lean, proof], cwd=ROOT, env=env, check=True)
        artifacts = dict(image_proof_sha256=digest(source), proof_sha256=digest(proof))
        if ports:
            port_proof = work / "TranslatedPorts.lean"
            with port_proof.open("w") as out:
                emit_ports(out, loads, ports, exchanges)
            subprocess.run([*lean, port_proof], cwd=ROOT, env=env, check=True)
            port_artifacts = dict(image_proof_sha256=digest(source), proof_sha256=digest(port_proof))
    port_path = work / "translated_ports.jsonl"
    port_path.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in exchanges))
    count = len(exchanges)
    missing = "invalid_physical_layout" if maps is None else "no_executable_mapping"
    port_report = dict(
        property="Translated scalar port retirement iff the register bank accepts the request",
        unit="distinct disassembled scalar IN or OUT address", receipts_sha256=digest(port_path),
        byte_stream_sites=sum(row["byte_stream"] for row in exchanges),
        open_sites={"no_flat_proof": candidates - len(ports), missing: len(ports) - count},
        tiers=dict(Extracted=candidates, LocallyCertified=count,
                   ConditionallyMachineVerified=count, ClosedForProperty=count), **port_artifacts)
    path = work / "translated.jsonl"
    path.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in receipts))
    return dict(property="Translated instruction fetch and sequential write exclusion",
                unit="distinct nonempty STT_FUNC range", receipts_sha256=digest(path),
                open_ranges=counts, tiers=dict(Extracted=len(ranges), LocallyCertified=len(receipts),
                                               ConditionallyMachineVerified=len(receipts),
                                               ClosedForProperty=len(receipts)), **artifacts), port_report
