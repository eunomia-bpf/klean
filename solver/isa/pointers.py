"""Bind aligned data words to x86-64 landing instructions and checked bodies."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
LANDING = bytes.fromhex("f30f1efa")
GPRS = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()


def inventory(raw, entries):
    """Section membership and symbol discovery only propose slot addresses."""
    off, = struct.unpack_from("<Q", raw, 40)
    stride, count = struct.unpack_from("<HH", raw, 58)
    if not off:
        return {}, {}
    if stride < 64:
        raise ValueError("invalid section table")
    if not count:
        count, = struct.unpack_from("<Q", raw, off + 32)
    if off + count * stride > len(raw):
        raise ValueError("truncated section table")
    slots, symbols = {}, {}
    for i in range(count):
        kind, flags, va, start, size = struct.unpack_from("<IQQQQ", raw, off + stride*i + 4)
        if kind in (2, 11):  # SYMTAB or DYNSYM
            width, = struct.unpack_from("<Q", raw, off + stride*i + 56)
            if width != 24 or size % width or start + size > len(raw):
                raise ValueError("invalid symbol table")
            for j in range(size // width):
                info, section, pc, extent = struct.unpack_from("<BxHQQ", raw, start + j*width + 4)
                if info & 15 == 2 and 0 < section < min(count, 0xff00) and extent:
                    symbols.setdefault((pc, extent), (i, j))
        if kind != 1 or flags & 6 != 2:  # allocated, non-instruction PROGBITS
            continue
        if start + size > len(raw):
            raise ValueError("truncated data section")
        for j in range(-va % 8, size - 7, 8):
            pc, = struct.unpack_from("<Q", raw, start + j)
            if pc in entries and slots.setdefault(va + j, pc) != pc:
                raise ValueError("conflicting slot proposals")
    return slots, symbols


def load_map(raw, elf, *, physical=False):
    entry, off = struct.unpack_from("<QQ", raw, 24)
    stride, count = struct.unpack_from("<HH", raw, 54)
    loads = {}
    lines = [f"def binary : File := load_map% {json.dumps(str(elf), ensure_ascii=False)}"]
    for i in range(count):
        kind, flags, start, va, pa, size, mem = struct.unpack_from("<II5Q", raw, off + i*stride)
        base = pa if physical else va
        if kind == 1:
            loads[i] = (base, start, size, flags)
            fields = f"{start}, {size}, {base}, {mem}, {str(bool(flags & 2)).lower()}"
            lines.append(f"def seg{i} : Mapping := ⟨{fields}⟩")
    if not loads:
        raise ValueError("missing load segments")
    def segment(i):
        return f"seg{i}.segment binary {str(bool(loads[i][3] & 1)).lower()}"

    segments = ", ".join(map(segment, loads))
    defs = ", ".join(f"seg{i}" for i in loads)
    lines.extend([f"def segments : List Segment := [{segments}]",
                  f"def image : Image := ⟨{entry}, segments⟩",
                  f"theorem parsed : parse binary.bytes {str(physical).lower()} = some image := by",
                  f"  apply File.parsed (off := {off}) (stride := {stride}) (count := {count})",
                  "  · decide +kernel",
                  "  · simp only [headers, header, File.le_eq, File.length] <;> rfl",
                  f"  · simp only [check, segments, {defs}, Mapping.segment, List.all_cons, "
                  "List.all_nil, File.segment_size] <;> decide +kernel"])
    for i in loads:
        lines.extend([f"theorem ok{i} : seg{i}.ok binary := by decide +kernel",
                      f"theorem mem{i} : {segment(i)} ∈ image.segments := by",
                      "  simp [image, segments]"])
    return loads, lines


def header(raw, elf):
    loads, lines = load_map(raw, elf)
    return loads, ["import Solver.Certificate.LinkedPointer", "import Solver.AxiomGate",
                   "open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd.LinkedPointer",
                   "noncomputable section", "set_option maxHeartbeats 0",
                   "set_option maxRecDepth 8192", *lines]


def locate(loads, addr, size):
    for idx, (base, off, length, flags) in loads.items():
        if base <= addr and addr + size <= base + length:
            return idx, off + addr - base, flags
    return None


def body(row):
    if "widths" not in row:
        return []
    data = bytes.fromhex(row["bytes"])
    pos, parts = 0, []
    for n in row["widths"]:
        parts.append(list(data[pos:pos+n]))
        pos += n
    if pos != len(data):
        raise ValueError("incomplete target partition")
    return parts


def replay(elf, work, ranges, blocks, digest):
    raw = elf.read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError("ELF changed before pointer replay")
    entries = defaultdict(set)
    for (pc, _), names in ranges.items():
        entries[pc].update(names)
    slots, symbols = inventory(raw, entries)
    loads, lines = header(raw, elf)
    lines.insert(0, "import Solver.EndToEnd.LinkedInterleave")
    # Only a unique extent can stand for the complete destination.
    extents = Counter(pc for pc, _ in ranges)
    checked = {int(r["pc"], 16): r for r in blocks
               if "extent" not in r and extents[int(r["pc"], 16)] == 1}
    groups, missed = defaultdict(list), Counter()
    for addr, pc in sorted(slots.items()):
        data = locate(loads, addr, 8)
        text = locate(loads, pc, 4)
        if not data or int.from_bytes(raw[data[1]:data[1]+8], "little") != pc:
            missed["unbacked_slot"] += 1
        elif not text or not text[2] & 1:
            missed["no_executable_target"] += 1
        elif raw[text[1]:text[1]+4] != LANDING:
            missed["no_landing"] += 1
        else:
            row = dict(slot=hex(addr), pc=hex(pc), symbols=sorted(entries[pc]), residual=[])
            if pc in checked:
                block = checked[pc]
                table, symbol = symbols[pc, block["size"]]
                row.update(widths=block["widths"], bytes=block["bytes"], exit=block["exit"],
                           table=table, symbol=symbol)
                if "steps" in block:
                    row["steps"] = block["steps"]
            groups[data[0], text[0]].append(row)
    receipts = []
    batches = 0
    for (d, t), rows in sorted(groups.items()):
        for j in range(0, len(rows), 32):
            part = rows[j:j+32]
            name = f"cert{batches}"
            vals = ", ".join(f"⟨{r['slot']}, {r['pc']}, {body(r)}, "
                             f"{r.get('table', 0)}, {r.get('symbol', 0)}⟩" for r in part)
            lines.extend([f"def rows{batches} : List Row := [{vals}]",
                          f"theorem {name} : ∀ r ∈ rows{batches}, Receipt binary image r :=",
                          f"  batch parsed ok{d} mem{d} ok{t} mem{t} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                          'throwError "pointer audit failed"'])
            # Recheck the proposed limits in slot order on the loaded store.
            limits = ", ".join(f"some {r['steps']}" if "steps" in r else "none" for r in part)
            bound = f"{name}_bound"
            lines.extend([f"def limits{batches} : List (Option Nat) := [{limits}]",
                          f"theorem {bound} : ∀ k (h : k < rows{batches}.length) n, "
                          f"limits{batches}[k]? = some (some n) → Bounded image rows{batches}[k] n :=",
                          f"  batchBounds {name} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{bound} do "
                          'throwError "pointer bound audit failed"'])
            # Lean rechecks each proposed fair exit against the graph policy.
            flags = ", ".join(str("steps" in r).lower() for r in part)
            exit_name = f"{name}_exit"
            lines.extend([f"def exits{batches} : List Bool := [{flags}]",
                          f"theorem {exit_name} : ∀ k (h : k < rows{batches}.length), "
                          f"exits{batches}[k]? = some true → SlotExit image rows{batches}[k] :=",
                          f"  batchExits {name} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{exit_name} do "
                          'throwError "pointer exit audit failed"'])
            for k, row in enumerate(part):
                if "steps" in row:
                    row.update(exit_theorem=exit_name, exit_index=k)
                    row.update(bound_theorem=bound, bound_index=k)
                receipts.append(dict(row, theorem=name))
            batches += 1
    proof = work / "Pointers.lean"
    code = "\n".join(lines) + "\n"
    proof.write_text(code)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    if proof.read_text() != code or elf.read_bytes() != raw:
        raise ValueError("pointer replay input changed")
    if len(receipts) + missed.total() != len(slots):
        raise ValueError("incomplete pointer inventory")
    ledger = work / "pointers.jsonl"
    ledger.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in receipts))

    def tiers(rows):
        return dict(Extracted=len(slots), LocallyCertified=len(rows),
                    ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows))

    full = [r for r in receipts if "widths" in r]
    bounded = [r for r in receipts if "steps" in r]
    step_bound = dict(property="At most the recorded instructions to a return or direct jump, "
                               "without interference",
                      tiers=tiers(bounded), largest=max((r["steps"] for r in bounded), default=0),
                      targets=len({r["pc"] for r in bounded}))
    fair_exit = dict(property="The selected CPU leaves the range in every weakly fair run from "
                              "the slot transfer, under interference preserving code and RIP",
                     tiers=tiers(bounded), targets=len({r["pc"] for r in bounded}))
    return dict(unit="aligned absolute slot matching a sized function entry",
                landing=tiers(receipts), write_exclusion=tiers(full), missed=missed,
                targets=len({r["pc"] for r in receipts}), complete_targets=len({r["pc"] for r in full}),
                step_bound=step_bound, fair_exit=fair_exit, landing_only=len(receipts) - len(full),
                with_body=sum(len(r["widths"]) > 2 for r in full),
                exits=Counter(r["exit"] for r in full), batches=batches,
                proof_sha256=sha256(code.encode()).hexdigest(),
                receipts_sha256=sha256(ledger.read_bytes()).hexdigest())


def address_move(code):
    """MOVABS, or the sign-extending MOV, into a 64-bit register. Proposal only.

    Any REX.W byte (0x48-0x4f) selects the 64-bit form; only the B bit
    extends the destination register, so a redundant X bit (e.g. 0x4a)
    proposes the same write as its plain 0x48/0x49 form.
    """
    if not code or not 0x48 <= code[0] <= 0x4f:
        return None
    if len(code) == 10 and 0xb8 <= code[1] <= 0xbf:
        low, value = code[1] - 0xb8, int.from_bytes(code[2:], "little")
    elif len(code) == 7 and code[1] == 0xc7 and 0xc0 <= code[2] <= 0xc7:
        low = code[2] - 0xc0
        value = int.from_bytes(code[3:], "little", signed=True) % 2**64
    else:
        return None
    return GPRS[low + 8 * (code[0] & 1)], value  # REX.B only; X is redundant here


def canonical(addr):
    """Proposal filter only. Solver.Isa.FetchSpan is the checked rule."""
    return (addr % 2**64) >> 47 in (0, 0x1ffff)


def occupied(pc, size):
    return canonical(pc) and canonical(pc + size - 1)


def decodable(work, windows):
    """Ask the decoder which proposed entry instructions it accepts."""
    windows = sorted(windows)
    if not windows:
        return set()
    query = work / "Entries.lean"
    items = ",\n".join(str(list(w)) for w in windows)
    query.write_text("import Solver.Binary.Decode\nset_option maxRecDepth 100000\n"
                     f"def windows : Array (List UInt8) := #[\n{items}]\n"
                     "#eval IO.println (String.ofList (windows.toList.map fun w =>\n"
                     "  if (Solver.Binary.decode w).isSome then '1' else '0'))\n")
    out = subprocess.check_output(["lake", "env", "lean", query], cwd=ROOT, text=True).strip()
    if len(out) != len(windows) or set(out) - {"0", "1"}:
        raise ValueError("invalid entry decode reply")
    return {w for w, bit in zip(windows, out) if bit == "1"}


def replay_addresses(elf, raw, work, ranges, insns):
    """Check the proposed sites against `raw`, the caller's snapshot of `elf`."""
    entries = defaultdict(set)
    for (pc, _), names in ranges.items():
        entries[pc].update(names)
    _, symbols = inventory(raw, {})
    extents = {}
    for pc, extent in sorted(symbols):
        extents.setdefault(pc, extent)
    loads, lines = load_map(raw, elf)
    proposals, missed = [], Counter()
    for site, code in sorted(insns.items()):
        move = address_move(code)
        if not move:
            continue
        reg, pc = move
        target = locate(loads, pc, 1)
        if not target or not target[2] & 1:
            continue  # Not a code address in this file.
        source = locate(loads, site, len(code))
        first = insns.get(pc)
        if not source or raw[source[1]:source[1]+len(code)] != code:
            missed["unbacked_site"] += 1
        elif not source[2] & 1:
            missed["site_not_executable"] += 1
        elif pc not in entries or pc not in extents:
            missed["no_sized_function_entry"] += 1
        elif (not first or len(first) > extents[pc] or not (text := locate(loads, pc, len(first)))
              or raw[text[1]:text[1]+len(first)] != first):
            missed["no_entry_instruction"] += 1
        elif not (occupied(site, len(code)) and canonical(site + len(code))
                  and occupied(pc, len(first))):
            missed["noncanonical_fetch"] += 1
        else:
            table, symbol = symbols[pc, extents[pc]]
            row = dict(site=hex(site), bytes=code.hex(), reg=reg, pc=hex(pc), first=first.hex(),
                       table=table, symbol=symbol, extent=extents[pc],
                       symbols=sorted(entries[pc]), residual=[])
            proposals.append((source[0], text[0], row))
    accepted = decodable(work, {bytes.fromhex(r["first"]) for _, _, r in proposals})
    groups = defaultdict(list)
    for source, text, row in proposals:
        if bytes.fromhex(row["first"]) in accepted:
            groups[source, text].append(row)
        else:
            missed["undecoded_entry"] += 1
    proof = work / "Addresses.lean"
    receipts = []
    batches = 0
    with proof.open("w") as out:
        print("import Solver.Certificate.LinkedPointer", "import Solver.AxiomGate",
              "open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd.LinkedPointer",
              "noncomputable section", "set_option maxHeartbeats 0",
              "set_option maxRecDepth 8192", *lines, sep="\n", file=out)
        for (s, t), rows in sorted(groups.items()):
            for j in range(0, len(rows), 32):
                part = rows[j:j+32]
                name = f"address{batches}"
                vals = ",\n  ".join(
                    f"⟨{int(r['site'], 16)}, {list(bytes.fromhex(r['bytes']))}, .{r['reg']}, "
                    f"{int(r['pc'], 16)}, {list(bytes.fromhex(r['first']))}, "
                    f"{r['table']}, {r['symbol']}, {r['extent']}⟩" for r in part)
                print(f"def rows{batches} : List AddressRow := [\n  {vals}]",
                      f"theorem {name} : ∀ r ∈ rows{batches}, AddressReceipt binary image r :=",
                      f"  addressBatch parsed ok{s} mem{s} ok{t} mem{t} (by decide +kernel)",
                      f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                      'throwError "address audit failed"', sep="\n", file=out)
                receipts.extend(dict(r, theorem=name) for r in part)
                batches += 1
    code = proof.read_bytes()
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    if proof.read_bytes() != code or elf.read_bytes() != raw:
        raise ValueError("address replay input changed")
    ledger = work / "addresses.jsonl"
    ledger.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in receipts))
    count = len(receipts)
    return dict(property="The MOV leaves a function address in its register, keeps memory, and "
                         "a decodable instruction is fetched through that value",
                unit="distinct full-width immediate MOV address naming executable bytes",
                tiers=dict(Extracted=count + missed.total(), LocallyCertified=count,
                           ConditionallyMachineVerified=count, ClosedForProperty=count),
                targets=len({r["pc"] for r in receipts}), missed=missed, batches=batches,
                proof_sha256=sha256(code).hexdigest(),
                receipts_sha256=sha256(ledger.read_bytes()).hexdigest())
