"""Check scalar and void SSA returns against complete named ELF64 functions at link addresses.

Run after building Solver.Certificate.Translation. Supply the same build's
unmodified linked image and extracted .ll directory. Universal proofs cover arbitrary
entry CPUs. Stores require a disjoint return slot. Call transfers are modular
over a linked callee contract. Only fallback receipts name individual ABI inputs.
"""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import elf_projection
import linked_array
import linked_value
import pointers
import translated

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
sys.path.insert(0, str(ROOT / "extractor/elf"))
import cache
from extract_asm_regions import Elf
from summary import extract


def prevailing(definitions):
    """Resolve one external definition over weak defaults, never by return value."""
    strong = [(unit, fn) for unit, fn in definitions if not fn["header"].startswith("define weak ")]
    if len(strong) == 1 and re.match(r"define (dso_local|i[0-9]+|ptr|zeroext|signext|noundef) ",
                                     strong[0][1]["header"]):
        return strong
    return definitions


# Result and parameter attributes that refine the set of non-poison values.
# Without `noundef` on the same value a caller may still pass poison, so a
# receipt universal over concrete entry states would overstate the SSA
# semantics. With `noundef` a poison input is immediate UB, not a value.
POISON_ATTRS = {"range", "nonnull", "align", "dereferenceable", "signext",
                "zeroext", "inreg"}


def _poisonable(segment):
    """True when a define segment carries a refining attribute without noundef."""
    words = []
    i = 0
    while i < len(segment):
        m = re.match(r"\s*([%@]?[A-Za-z_][A-Za-z0-9_.$]*|[0-9]+|\.\.\.)", segment[i:])
        if not m:
            break
        token = m.group(1)
        i += m.end()
        if token.startswith(("%", "@")) or token == "...":
            break
        if token[0].isdigit():
            continue
        words.append(token)
        j = i
        while j < len(segment) and segment[j] == " ":
            j += 1
        if j < len(segment) and segment[j] == "(":
            close = extract.closing_paren(segment, j + 1)
            if close is None:
                break
            i = close + 1
    return bool(POISON_ATTRS.intersection(words)) and "noundef" not in words


def poisonable_signature(fn):
    """True when the result or a parameter refines values without noundef."""
    header = fn["header"]
    at = header.find("@" + fn["name"])
    if at < 0:
        return False
    if _poisonable(header[:at]):
        return True
    open_paren = header.find("(", at)
    close = extract.closing_paren(header, open_paren + 1) if open_paren >= 0 else None
    if open_paren < 0 or close is None:
        return False
    return any(_poisonable(piece) for piece in extract.split_top(header[open_paren + 1:close]))


# Translation.arguments reads parameter i from the i-th System V integer register,
# then from the stack. These attributes place a value elsewhere.
MOVES_ARGUMENT = {"nest", "byval", "inreg", "inalloca", "preallocated", "alignstack",
                  "swiftself", "swifterror", "swiftasync"}


def positional_abi(fn):
    """True when the signature keeps the argument placement the replay assumes."""
    # Names and strings may spell an attribute.
    header = re.sub(r'([%@])(?:"[^"]*"|[-.$\w]+)', r"\1", fn["header"])
    header = re.sub(r'"[^"]*"', "", header)
    at = header.find("@")
    open_paren = header.find("(", at)
    close = extract.closing_paren(header, open_paren + 1) if open_paren >= 0 else None
    if at < 0 or close is None:
        return False
    # Only the C convention and `fastcc`, which x86-64 lowers the same way.
    conventions = re.findall(r"\b(?:cc *[0-9]+|\w+cc)\b", header[:at])
    return (set(conventions) <= {"ccc", "fastcc"}
            and MOVES_ARGUMENT.isdisjoint(re.findall(r"\w+", header[open_paren + 1:close])))


def result_range(fn):
    """Discharge one integer result range only. Never drop parameter obligations."""
    head = fn["header"]
    match = re.search(r"\brange\(i(1|8|16|32|64) (-?\d+), (-?\d+)\)", head.partition("@")[0])
    if not match or fn["ret"] != "i" + match[1]:
        return None
    if poisonable_signature(dict(fn, header=head[:match.start()] + head[match.end():])):
        return None
    modulus = 1 << int(match[1])
    lo, hi = int(match[2]) % modulus, int(match[3]) % modulus
    return (lo, hi) if lo != hi else None


def has_result_range(fn):
    """True when the return type carries a range, regardless of noundef."""
    head = fn["header"]
    return (re.search(r"\brange\(i(1|8|16|32|64) (-?\d+), (-?\d+)\)", head.partition("@")[0])
            is not None and fn["ret"] == "i" + re.search(
                r"\brange\(i(1|8|16|32|64) (-?\d+), (-?\d+)\)", head.partition("@")[0]).group(1))


def nonnull_result(fn):
    """True when a pointer result promises nonnull, which replay does not establish."""
    head = fn["header"]
    at = head.find("@" + fn["name"])
    return (at >= 0 and fn["ret"] == "ptr"
            and "nonnull" in re.findall(r"\w+", head[:at]))


def plain_reads(fn, *, branches=False):
    """Ordinary scalar reads, excluding volatile, atomic and constant expressions."""
    if not branches and len(fn["blocks"]) != 1:
        return None
    reads = []
    for ins in (i for _, block in fn["blocks"] for i in block):
        if ins["op"] == "load":
            match = re.fullmatch(r"load (?:ptr|i(?:1|8|16|32|64)), ptr ([@%][-.$A-Za-z0-9_]+)"
                                 r"(?:, align [0-9]+)?", ins["raw"])
            if not match:
                return None
            reads.append(match[1])
    return reads


def direct_load(fn):
    """A single unannotated scalar load followed by a return."""
    reads = plain_reads(fn)
    if not reads:
        return None
    ops = fn["blocks"][0][1]
    if [ins["op"] for ins in ops] != ["load", "ret"] or ops[0].get("attachments"):
        return None
    return reads[0]


def callback(elf, pairs, targets, loads, params=()):
    """Find an actual aligned absolute pointer to a returning void import.

    This supplies a concrete table instance, never a guess about the value
    of an arbitrary input register. Replay also checks dynamic dispatch.
    """
    entries = {}
    for row, name, (_, fn) in pairs:
        pc = row["pc"]
        if (name in targets and fn["ret"] == "void" and tuple(fn["ptypes"]) == params
                and positional_abi(fn) and row["size"] == len(pointers.LANDING) + 1
                and elf.text[pc-elf.base:pc-elf.base+row["size"]] == pointers.LANDING + b"\xc3"):
            entries[pc] = name
    if not entries:
        return None
    slots, _ = pointers.inventory(elf.data, entries)
    for slot, pc in sorted(slots.items()):
        name = entries[pc]
        _, size, table, index = targets[name]
        text = translated.executable(loads, pc, size)
        for start, va, _, length, mem, flags in loads:
            if text is not None and va <= slot and slot + 8 <= va + length:
                return dict(indirect=True, callee=name, target=pc, target_size=size,
                            target_table=table, target_slot=index, arg_bits=[64 for _ in params],
                            direct=False, optional=False, pointer=slot, text=text,
                            mapping=[start, length, va, mem, bool(flags & 2)], execute=bool(flags & 1))
    return None


def effect_candidate(fn, symbols, chunks, ops, callback_target=None):
    """Ordered scalar writes or one ABI transfer."""
    insns = [i for _, block in fn["blocks"] for i in block]
    if "store" in ops:
        if "call" in ops or ops.count("cbr") > 1 or ops[-1] != "ret":
            return None
        if any(not re.fullmatch(r"store (?:ptr|i(?:1|8|16|32|64)) (?:%[-.$\w]+|-?\d+|null|true|false), "
                            r"ptr [@%][-.$\w]+(?:, align \d+)?", store["raw"])
               for store in insns if store["op"] == "store"):
            return None
        if ops.count("store") > 1 and ("load" in ops or "cbr" in ops):
            return None
        return {"write": True, "guarded_write": True} if "cbr" in ops else {"write": True}
    if ops.count("call") != 1 or ops.count("cbr") > 1 or ops[-1] != "ret":
        return None
    # Pre-call reads are resolved in the entry memory. The callee
    # can change arbitrary data, so the suffix may not reuse that memory.
    if "load" in ops[ops.index("call"):]:
        return None
    call = insns[ops.index("call")]
    name = call.get("callee")
    if call.get("indirect"):
        if callback_target and callback_target.get("global_slot"):
            if (not call["result"] and insns[0]["raw"].startswith("load ptr, ptr @")
                    and any(c[0] == 255 and len(c) > 1 and c[1] & 56 == 16 for c in chunks)
                    and ((ops == ["load", "load", "call", "ret"] and call["arg_tys"] == ["ptr"]
                          and call["operand"] == insns[1]["result"])
                         or (ops == ["load", "icmp", "cbr", "call", "br", "ret"]
                             and not call["args"] and call["operand"] == insns[0]["result"]))):
                return callback_target
            return None
        if (ops == ["gep", "load", "call", "ret"] and not call["args"] and not call["result"]
                and insns[1]["result"] == call["operand"] and insns[1]["raw"].startswith("load ptr,")
                and len(chunks) >= 3 and chunks[0] == list(pointers.LANDING)
                and len(chunks[1]) > 1 and chunks[1][0] == 0xff
                and chunks[1][1] & 0x38 == 0x10):
            return callback_target
        return None
    if name not in symbols or name.startswith("llvm."):
        return None
    if any(v in ("poison", "undef") for v in call["args"]):
        return None
    tys = call.get("arg_tys", [])
    if len(tys) != len(call["args"]) or any(not re.fullmatch(r"ptr|i(1|8|16|32|64)", t) for t in tys):
        return None
    body = [b for b in chunks if b != [243, 15, 30, 250]]
    direct = any(len(b) == 5 and b[0] == 232 for b in body)
    # Pure tail forwarding, including argument loads and conditional dispatch.
    if not direct and not any(b[0] in (233, 235) or 112 <= b[0] <= 127 or
                              b[0] == 15 and len(b) == 6 for b in body):
        return None
    # A conditional path may return without dispatch.
    if direct and not any(b == [195] for b in body):
        return None
    pc, size, table, slot = symbols[name]
    return dict(callee=name, target=pc, target_size=size, target_table=table, target_slot=slot,
                arg_bits=[64 if t == "ptr" else int(t[1:]) for t in tys],
                direct=direct, optional="cbr" in ops)


def candidates(elf, ir, loads, population=None):
    """Require the extracted body to cover all signature and load obligations."""
    for row in body_candidates(elf, ir, loads, population):
        if row["body_only"]:
            if not row["result_range"]:
                continue
            row = dict(row, body_only=False, bounds=row["result_range"])
        if population is not None:
            population["eligible_candidates"] += 1
        yield row


def literals(text):
    """A private unnamed-address byte array may be merged or suffix-shared."""
    pattern = (r'^@([-.$\w]+) = private unnamed_addr constant \[(\d+) x i8\] '
               r'c"((?:[^"\\]|\\[\da-fA-F]{2})*)"')
    for name, length, encoded in re.findall(pattern, text, re.M):
        data = extract.decode_hex_escapes(encoded).encode("latin1")
        if data and len(data) == int(length):
            yield name, data


def literal_object(elf, loads, name, data, pc, chunks):
    """Propose addresses in immediates or RIP-relative displacements.
    The proof still checks both the pointer passed and every literal byte.
    """
    if not data:
        return None
    addresses = set()
    for chunk in chunks:
        pc += len(chunk)
        if len(chunk) >= 5:
            disp = int.from_bytes(bytes(chunk[-4:]), "little", signed=True)
            addresses.update((disp % 2**64, disp % 2**32, (pc + disp) % 2**64))
        if len(chunk) >= 9:
            addresses.add(int.from_bytes(bytes(chunk[-8:]), "little"))
    for addr in sorted(addresses):
        for start, va, _, length, mem, flags in loads:
            off = start + addr - va
            if (not flags & 2 and va <= addr and addr + len(data) <= va + length
                    and elf.data[off:off+len(data)] == data):
                return dict(name=name, addr=addr, size=len(data), table=0, index=0,
                            literal=list(data), mapping=[start, length, va, mem, False],
                            execute=bool(flags & 1))
    return None


def body_candidates(elf, ir, loads, population=None):
    """Enumerate the scalar Fn projection for coverage comparisons.

    Fn has no signature refinements or load attachments. Mark such projections
    explicitly so they never become receipts for the annotated definition.
    """
    rows, addresses, sources = [], defaultdict(set), defaultdict(list)
    global_names = set()
    for (pc, size), symbols in sorted(elf.functions.items()):
        names = {name.decode(): (table, slot) for name, table, slot in sorted(symbols)}
        for name, (table, slot) in names.items():
            # ELF64 st_info binding. A local or weak symbol cannot resolve a tie.
            if elf.data[elf.sections[table][4] + 24 * slot + 4] >> 4 == 1:
                global_names.add(name)
            addresses[name].add((pc, size))
        rows.append(dict(pc=pc, size=size, symbols=names))
    constants = {}
    for unit, path in cache.inputs(ir, None):
        text = path.read_text()
        constants[unit] = dict(literals(text))
        for fn in extract.iter_functions(text):
            if fn["name"] in addresses:
                sources[fn["name"]].append((unit, fn))

    for name in global_names:
        if len(sources.get(name, ())) > 1:
            sources[name] = prevailing(sources[name])

    targets = {name: (r["pc"], r["size"], *where) for r in rows
               for name, where in r["symbols"].items() if len(addresses[name]) == 1}
    pairs = list(linked_value.unique_pairs(rows, addresses, sources))
    if population is not None:
        # Count raw sized STT_FUNC entries, including aliases and both tables.
        population.update(total_elf_symbols=sum(map(len, elf.functions.values())),
                          matched_llvm_functions=len(pairs), eligible_candidates=0)
    wanted = {name: 1 for _, _, (_, fn) in pairs
              for _, block in fn["blocks"] for ins in block
              for value in [*ins.values(), *ins.get("args", [])] if isinstance(value, str)
              for name in re.findall(r"@([-.$A-Za-z0-9_]+)", value)}
    objects = linked_array.symbols(elf, wanted, strict=False) if wanted else {}
    callback_target = callback(elf, pairs, targets, loads)
    unary_target = callback(elf, pairs, targets, loads, ("ptr",))
    base, widths = elf_projection.boundaries(elf.path)
    for row, name, (unit, fn) in pairs:
        if not positional_abi(fn):
            continue
        ops = [ins["op"] for _, insns in fn["blocks"] for ins in insns]
        effect = "store" in ops or "call" in ops
        void = fn["ret"] == "void" and (ops == ["ret"] or effect)
        if not void and not re.fullmatch(r"ptr|i(1|8|16|32|64)", fn["ret"]):
            continue
        if any(not re.fullmatch(r"ptr|i(1|8|16|32|64)", ty) for ty in fn["ptypes"]):
            continue
        if set(ops) & {"call_asm", "extram", "callbr", "switch"}:
            continue
        if effect and (len(ops) > 16 or row["size"] > 64):
            continue
        if not effect and "load" in ops and "cbr" in ops and (
                ops.count("cbr") > 2 or len(ops) > 16 or row["size"] > 64):
            continue
        reads = plain_reads(fn, branches=True)
        if "load" in ops and reads is None:
            continue
        ptr = reads[0] if reads else None
        pc, size = row["pc"], row["size"]
        segment = translated.executable(loads, pc, size)
        if segment is None or not base <= pc < pc + size <= base + len(widths):
            continue
        chunks, pos = [], pc
        while pos < pc + size:
            width = ord(widths[pos-base]) - 65
            if not width or pos + width > pc + size:
                break
            chunks.append(list(elf.text[pos-elf.base:pos-elf.base+width]))
            pos += width
        if pos != pc + size:
            continue
        table, slot = row["symbols"][name]
        target = callback_target
        if effect and ops[0] == "load" and ptr and ptr.startswith("@"):
            target = unary_target if ops.count("load") == 2 else callback_target
            if target:
                target = dict(target, global_slot=True, nested=ops.count("load") == 2)
        extra = effect_candidate(fn, targets, chunks, ops, target) if effect else {}
        if extra is None:
            continue
        body = linked_value.emit_definition(fn, extract)
        if extract.UNSUPPORTED in body or (not effect and extract.open_operand(body)):
            continue
        globals_used = set(re.findall(r'Val.glob(?:Addr)? "([^"]+)"', body))
        obj = objects.get(next(iter(globals_used))) if len(globals_used) == 1 else None
        if effect and len(globals_used) == 1 and obj is None:
            symbol = next(iter(globals_used))
            if symbol in targets and "call" in ops:
                addr, extent, tab, index = targets[symbol]
                obj = dict(name=symbol, addr=addr, size=extent, table=tab, index=index)
            elif "call" in ops:
                obj = literal_object(elf, loads, symbol, constants[unit].get(symbol), pc, chunks)
        if globals_used and (effect or ptr) and obj is None:
            continue
        literal = (ops == ["ret"] and
                   re.fullmatch(r"-?[0-9]+|null|true|false", str(fn["blocks"][0][1][0].get("v"))) is not None)
        annotated = any(
            ins.get("attachments") for _, block in fn["blocks"] for ins in block if ins["op"] == "load")
        signature = poisonable_signature(fn)
        interval = result_range(fn) if not annotated else None
        promise = nonnull_result(fn)
        # The wrapping interval [1, 0) contains precisely the nonzero pointers.
        if promise and not signature and not annotated:
            interval = (1, 0)
        if extra.get("global_slot"):
            if not obj or obj["size"] != 8 or "literal" in obj:
                continue
            extra = dict(extra, image_entry=translated.layout(elf.data)[0][0])
        if extra.get("indirect") and (promise or has_result_range(fn)):
            continue
        yield dict(**extra, name=name, nonnull_result=promise,
                   body_only=signature or annotated or has_result_range(fn) or promise, result_range=interval,
                   unit=unit, pc=pc, size=size, segment=segment, table=table,
                   literal=literal, void=void, compare="icmp" in ops, select="select" in ops, load=ptr, obj=obj,
                   slot=slot, chunks=chunks, blocks=len(fn["blocks"]), branch="cbr" in ops,
                   fuel=max(len(ops), len(chunks)), body=body)


PRELUDE = """import Solver.Certificate.Translation
open Klean.Llvm Solver.Certificate.LinkedValue Solver.Certificate.Translation
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def sample (pc seed : Nat) : X86.Cpu :=
  let arg := fun i => BitVec.ofNat 64 (if seed == 1 then seed + i else seed)
  { rip := BitVec.ofNat 64 pc
    regs := { rsp := 0x1008, rdi := arg 0, rsi := arg 1,
              rdx := arg 2, rcx := arg 3,
              r8 := arg 4, r9 := arg 5 } }
"""


DISPATCH = """
def entrySample (pc seed p value : Nat) : X86.Cpu :=
  let a := sample pc seed
  if value = 0 then a else
    { a with mem := a.mem.writeSize .q (BitVec.ofNat 64 p) (BitVec.ofNat 64 value) }

-- Search for a taken arm. Only the fetched proof can establish execution.
def dispatchInput (pc : Nat) (g : Solver.Binary.Graph) : Option (Nat × Nat × Nat) := Id.run do
  let constants := g.filterMap fun inst => match inst.2 with
    | .user ⟨.bin _ _ _ (.imm v), _⟩ => some v.toNat
    | _ => none
  for seed in [1, 0, 2, 18446744073709551615] ++ constants do
    let base := sample pc seed
    let slots := g.filterMap fun (ip, ins) => match ins with
      | .user ⟨.mov _ _ (.mem ea), len⟩ | .user ⟨.bin _ _ (.mem ea) _, len⟩ =>
        some (ea.addr base (BitVec.ofNat 64 (ip + len))).toNat
      | _ => none
    for (p, v) in (0, 0) :: slots.flatMap (fun p => (1 :: 2 :: constants).map (p, ·)) do
      let mut a := entrySample pc seed p v
      for _ in [:g.length] do
        let some (_, .user ins) := g.find? (fun b => b.1 == a.rip.toNat) | break
        if let .call (.rel _) := ins.op then return some (seed, p, v)
        if (Symbolic.Modular.update ins a (a.rip + BitVec.ofNat 64 ins.len)).isSome then
          return some (seed, p, v)
        a := Symbolic.machineStep ins a
  return none
"""


def lean(source, work, *, search=False):
    proc = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true",
                           "-M6144", "--stdin", *(["--json"] if search else [])],
                          input=source, text=True, cwd=ROOT, capture_output=True,
                          env=dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(
                              filter(None, (str(work), os.getenv("LEAN_PATH"))))))
    if search:
        failures = {msg["pos"]["line"] for msg in map(json.loads, proc.stdout.splitlines())
                    if msg["severity"] == "error"}
        if not proc.returncode or failures:
            return failures
    if proc.returncode:
        raise RuntimeError(proc.stdout + proc.stderr)
    return proc.stdout


def declarations(i, row):
    return (f"namespace Input{i}\n{row['body']}\ndef code : Chunks := {row['chunks']}\n"
            f"end Input{i}\n")


def arguments(i, row):
    return f"Input{i}.fn_{extract.lean_symbol(row['name'])} {row['pc']} Input{i}.code"


def proof_args(row, graph):
    """Supply the same witness to open-term search and file-bound replay."""
    if row.get("global_slot"):
        obj = row["obj"]
        return ("Symbolic.Modular.Indirect.Global",
                f'⟨⟨{json.dumps(obj["name"])}, {obj["addr"]}, {obj["size"]}, '
                f'{obj["table"]}, {obj["index"]}⟩, {str(row["nested"]).lower()}⟩ '
                f'⟨{json.dumps(row["callee"])}, {row["target"]}, {row["target_size"]}, '
                f'{row["target_table"]}, {row["target_slot"]}, {row["arg_bits"]}, true, false, false⟩', graph)
    if row.get("indirect"):
        return ("Symbolic.Modular.Indirect",
                f'⟨{row["ea"]}, {len(row["chunks"][1])}⟩ '
                f'⟨{json.dumps(row["callee"])}, {row["target"]}, {row["target_size"]}, '
                f'{row["target_table"]}, {row["target_slot"]}, [], false, false, false⟩', graph)
    if row.get("write"):
        return "Symbolic.Modular", "none", graph
    if "callee" in row:
        flags = ", ".join(str(x).lower() for x in (row["direct"], row["optional"], "push" in row))
        return ("Symbolic.Modular",
                f'(some ⟨{json.dumps(row["callee"])}, {row["target"]}, {row["target_size"]}, '
                f'{row["target_table"]}, {row["target_slot"]}, {row["arg_bits"]}, {flags}⟩)', graph)
    if row["load"] or row["obj"]:
        obj = row["obj"]
        binding = "none" if obj is None else (
            f'(some ⟨{json.dumps(obj["name"])}, {obj["addr"]}, {obj["size"]}, '
            f'{obj["table"]}, {obj["index"]}⟩)')
        return "Symbolic.Load", binding, graph
    if "push" in row:
        return "Symbolic.Spill", str(row["fuel"]), f'{graph} ({row["push"]})'
    return "Symbolic", str(row["fuel"]), graph


def bounds_arg(row):
    if row.get("global_slot"):
        return ""
    obj = row.get("obj")
    if obj and ("callee" in row or row.get("write")):
        bounds = f'(some ({row["bounds"][0]}, {row["bounds"][1]}))' if "bounds" in row else "none"
        return (f' {bounds} (some ⟨{json.dumps(obj["name"])}, {obj["addr"]}, {obj["size"]}, '
                f'{obj["table"]}, {obj["index"]}⟩)')
    if "bounds" not in row:
        return ""
    lo, hi = row["bounds"]
    return f" (some ({lo}, {hi}))"


def symbolic(rows, graphs, work):
    """Try open-term proofs. A successful search must still pass file-bound replay."""
    for batch in cache.shards(sorted(graphs), 6):
        code = PRELUDE + "set_option maxHeartbeats 2400000\n"
        lines = {}
        for i in batch:
            row = rows[i]
            code += declarations(i, row)
            lines[code.count("\n") + 1] = i
            ns, param, witness = proof_args(row, graphs[i])
            code += (f"example : {ns}.Check {arguments(i, row)} {param} "
                     f"{witness}{bounds_arg(row)} := by tv_symbolic\n")
        failed = lean(code, work, search=True)
        if failed - lines.keys():
            # An interrupted batch can report errors on later declarations.
            # Retry separately so no unchecked example can count as a success.
            if len(batch) == 1:
                raise RuntimeError(f"unexpected elaboration errors for {row['name']} on {sorted(failed)}")
            for i in batch:
                yield from symbolic(rows, {i: graphs[i]}, work)
            continue
        yield from (i for line, i in lines.items() if line not in failed)


def propose(batch, work, *, hints=(), discover=True):
    """Use the executable checker to search. Only the later kernel proofs count."""
    code = [PRELUDE, DISPATCH]
    for i, row in enumerate(batch):
        args = arguments(i, row)
        fn, pc, chunks = args.split()
        code.append(declarations(i, row))
        code.append(f"""run_cmd do
  if let some (.ret v) := Solver.Certificate.LinkedValue.check {pc} none {chunks} then
    if {str("bounds" not in row and "callee" not in row and "write" not in row).lower()} && returns {fn} v then
      IO.println s!"tv [{i},null,[],{{v}}]"
      return
  if let some g := Solver.Binary.lift (Solver.Binary.layout {pc} {chunks}) then
    if {str(bool(row.get("indirect") and not row.get("global_slot"))).lower()} then
      let some (_, Solver.Binary.Insn.user ⟨.call (.indirect (.mem ea)), _⟩) := g[1]? | return
      IO.println ("ea {i} " ++ (reprStr ea).replace "\\n" " ")
    if {str(bool(row.get("guarded_write") or row.get("direct") and row["optional"])).lower()} then
      if let some (seed, p, v) := dispatchInput {pc} g then
        IO.println s!"dispatch {i} {{seed}} {{p}} {{v}}"
    let body := g.dropWhile fun inst => match inst.2 with
      | .user ⟨.endbr64, _⟩ => true
      | _ => false
    -- The framed transfer supports one explicit save plus the return PC.
    if {str("callee" in row).lower()} && (body.countP (fun inst => match inst.2 with
        | .user ⟨.push .q _, _⟩ => true
        | _ => false)) > 1 then return
    let saves := if {str("callee" in row).lower()} then body.filter (fun inst => match inst.2 with
      | .user ⟨.push .q _, _⟩ => true
      | _ => false) else body
    if let (_, .user ⟨.push .q x, _⟩) :: _ := saves then
      IO.println ("push {i} " ++ (reprStr x).replace "\\n" " ")
    if g.any (fun inst => match inst.2 with
        | .user ⟨.cmov .., _⟩ | .user ⟨.jcc .., _⟩ => true
        | _ => false) then
      IO.println "conditional {i}"
    if g.any (fun inst => match inst.2 with
        | .user ⟨.setcc .., _⟩ => true
        | _ => false) then
      IO.println "setcc {i}"
    IO.println ("graph {i} " ++ (reprStr g).replace "\\n" " ")
  if {str("callee" in row or "write" in row).lower()} then return
  for seed in [0, 1, 18446744073709551615] do
    if let some (ns, v) := checkInput {args} {row['fuel']} (sample {pc} seed) then
      IO.println s!"tv [{i},{{seed}},{{ns}},{{v}}]"
""")
    inputs, graphs = defaultdict(list), {}
    for line in lean("".join(code), work).splitlines():
        if line.startswith("dispatch "):
            _, i, *params = line.split()
            batch[int(i)]["dispatch_seed"] = list(map(int, params))
        if line.startswith("ea "):
            _, i, ea = line.split(" ", 2)
            batch[int(i)]["ea"] = ea.replace("ripWf := _", "ripWf := by decide")
        if line.startswith("push "):
            _, i, operand = line.split(" ", 2)
            batch[int(i)]["push"] = operand.replace("ripWf := _", "ripWf := by decide")
        if line.startswith("setcc "):
            batch[int(line.split()[1])]["setcc"] = True
        if line.startswith("conditional "):
            batch[int(line.split()[1])]["conditional"] = True
        if line.startswith("graph "):
            _, i, graph = line.split(" ", 2)
            # The kernel checks the complete graph against the actual bytes.
            graphs[int(i)] = graph.replace("ripWf := _", "ripWf := by decide")
        if line.startswith("tv "):
            i, seed, widths, value = json.loads(line[3:])
            inputs[i].append((batch[i], seed, widths, value))
    # Framed stores have a separate theorem without a result-range premise.
    graphs = {i: g for i, g in graphs.items()
              if not ("bounds" in batch[i] and "push" in batch[i] and "callee" not in batch[i])}
    # An earlier proof can skip speculative search, never file-bound replay.
    universal = {i for i in graphs if (batch[i]["pc"], batch[i]["name"], "bounds" in batch[i]) in hints}
    if discover:
        universal.update(symbolic(batch, {i: g for i, g in graphs.items() if i not in universal}, work))
    for i, row in enumerate(batch):
        if i in universal:
            yield dict(row, graph=graphs[i]), None, None, None
        elif "bounds" not in row and "callee" not in row and "write" not in row:
            yield from inputs[i]


def indirect_proof(i, row, args, ns, param):
    mapping = json.dumps(row["mapping"])[1:-1]
    execute = str(row["execute"]).lower()
    text = row["text"]
    ip = row["pc"] + len(row["chunks"][0])
    site, target = param.split("⟩ ⟨")
    return f"""open Solver.EndToEnd.LinkedPointer in
def pointer_{i} : Row := ⟨{row["pointer"]}, {row["target"]}, [landing, [0xc3]],
  {row["target_table"]}, {row["target_slot"]}⟩
def mapping_{i} : Solver.Binary.Artifact.Mapping := ⟨{mapping}⟩
def site_{i} : {ns}.Site := {site}⟩
def target_{i} : Symbolic.Modular.Target := ⟨{target}
open Solver.CallGraph.Linked Solver.EndToEnd.LinkedPointer in
def call_{i} : Solver.CallGraph.Linked.Call := ⟨{ip}, {row["chunks"][1]}, {row["chunks"][2]},
  [(pointer_{i}.slot, target_{i}.pc)], [target_{i}.pc], 8, [], true⟩
open Solver.EndToEnd.LinkedPointer Solver.CallGraph.Linked Solver.Machine.Image in
theorem cert_{i} : {ns}.Universal binary {args} {param} ∧
    ∃ img, Receipt binary img pointer_{i} ∧
      ∀ prior (a : X86.Cpu), a.rip.toNat = {row["pc"]} →
        a.mem = store img prior → ({ns}.slot a site_{i}).toNat = pointer_{i}.slot →
        ({ns}.table target_{i}).matches [{ns}.row a site_{i} target_{i}] ({ns}.read a) = true := by
  refine ⟨{ns}.sound (g := {row["graph"]}) bytes_{i} (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by tv_symbolic), ?_⟩
  have h := batch (rows := [pointer_{i}]) (data := mapping_{i}) (exec := {execute})
    virtParsed (by decide +kernel) (by simp [virt, mapping_{i}, Solver.Binary.Artifact.Mapping.segment])
    virt{text}Valid virt{text}Mem (by decide +kernel)
  have receipt := h pointer_{i} (by simp)
  refine ⟨_, receipt, ?_⟩
  intro prior a rip mem slot
  have bytes := (receipt.2 prior).1
  have bound : Slots call_{i} ({ns}.atCall a).mem := by
    intro pair member
    simp only [call_{i}, List.mem_singleton] at member
    subst pair
    change (Solver.CallGraph.Linked.word (fetch (Solver.EndToEnd.LinkedBlock.mirror a.mem)
      pointer_{i}.slot 8)).toNat = target_{i}.pc
    rw [mem, Solver.Binary.Artifact.fetch_slice (r := mapping_{i}) (f := binary) (exec := {execute}) (by decide +kernel)
      (by simp [virt, mapping_{i}, Solver.Binary.Artifact.Mapping.segment])
      bytes (by decide +kernel) (by decide +kernel)]
    decide +kernel
  have back : {ns}.back a site_{i} = call_{i}.next := by
    have pc : a.rip = BitVec.ofNat 64 {row["pc"]} := by
      rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    unfold {ns}.back {ns}.atCall
    change a.rip + 4 + _ = _
    rw [pc]
    rfl
  have sel : call_{i}.Selector ({ns}.atCall a) (.indirect (.mem site_{i}.ea)) := by
    intro _
    refine ⟨target_{i}.pc, ?_⟩
    rw [← back]
    exact List.mem_singleton.mpr (Prod.ext slot rfl)
  have hit := included (by decide +kernel) bound sel
  simp only [call_{i}, List.mem_singleton] at hit
  have eq : ({ns}.word a site_{i}).toNat = target_{i}.pc := by
    unfold {ns}.word {ns}.slot
    rw [back]
    exact hit
  simp [{ns}.table, Solver.CallGraph.Table.matches, {ns}.row, {ns}.read,
    show (a.readMem .q ({ns}.slot a site_{i})).toNat = _ from eq]
"""


def global_proof(i, row, args, ns, param):
    """Bind the initializer to a real slot, then execute a concrete selection.

    The global is runtime state. For an extra indirection it holds the slot
    address. Otherwise its contents are the word copied from that slot.
    """
    mapping = json.dumps(row["mapping"])[1:-1]
    execute = str(row["execute"]).lower()
    seg = row["text"]
    site, target = param.split("⟩ ⟨")
    count = next(j + 1 for j, chunk in enumerate(row["chunks"])
                 if chunk[0] == 255 and len(chunk) > 1 and chunk[1] & 56 == 16)
    addr = row["pc"]
    back = addr + sum(map(len, row["chunks"][:count]))
    value = row["pointer"] if row["nested"] else row["target"]
    slot = row["pointer"] if row["nested"] else row["obj"]["addr"]
    pc = row["target"]
    leaf = f"[({pc}, .user ⟨.endbr64, 4⟩), ({pc+4}, .user ⟨.ret, 1⟩)]"
    return f"""open Solver.EndToEnd.LinkedPointer in
def pointer_{i} : Row := ⟨{row["pointer"]}, {pc}, [landing, [0xc3]],
  {row["target_table"]}, {row["target_slot"]}⟩
def mapping_{i} : Solver.Binary.Artifact.Mapping := ⟨{mapping}⟩
def site_{i} : {ns}.Site := {site}⟩
def target_{i} : Symbolic.Modular.Target := ⟨{target}
def graph_{i} : Solver.Binary.Graph := {row["graph"]}
def caller_{i} : X86.Cpu :=
  let a := sample {addr} 1
  let m := a.mem.writeSize .q {row["pointer"]} {pc}
  {{ a with mem := m.writeSize .q {row["obj"]["addr"]} {value} }}
def entry_{i} := (graph_{i}.take {count}).foldl (fun a ins => match ins.2 with
  | .user inst => Symbolic.machineStep inst a
  | _ => a) caller_{i}
open Solver.EndToEnd.LinkedPointer Solver.Machine.Image Solver.Binary.Artifact
  Solver.Certificate.Translation.Symbolic.Modular in
theorem cert_{i} : {ns}.Universal binary {args} {param} ∧
    ∃ img, Receipt binary img pointer_{i} ∧
      (∀ prior, (pointer pointer_{i}.slot).load
        (Solver.EndToEnd.LinkedBlock.mirror (store img prior)) 0 = ({ns}.target caller_{i} site_{i}).toNat) ∧
      caller_{i}.stopped = false ∧ caller_{i}.rip.toNat = {addr} ∧
      X86.canonical (dst caller_{i}) = true ∧ X86.canonical ({ns}.target caller_{i} site_{i}) = true ∧
      {ns}.slot caller_{i} site_{i} = {slot} ∧ {ns}.Selector caller_{i} site_{i} target_{i} ∧
      ∀ before, {ns}.Prefix (load img before) caller_{i} ({ns}.target caller_{i} site_{i})
          entry_{i} (some {back}) ∧
        Requires (load img before) caller_{i} entry_{i} ({ns}.cut entry_{i} {back} target_{i}) := by
  have lift : Solver.Binary.lift (Solver.Binary.layout {addr} Input{i}.code) = some graph_{i} :=
    by decide +kernel
  refine ⟨{ns}.sound bytes_{i} (by decide +kernel) (by decide +kernel) lift (by tv_symbolic), ?_⟩
  have h := batch (rows := [pointer_{i}]) (data := mapping_{i}) (exec := {execute})
    virtParsed (by decide +kernel) (by simp [virt, mapping_{i}, Mapping.segment])
    virt{seg}Valid virt{seg}Mem (by decide +kernel)
  have receipt := h pointer_{i} (by simp)
  refine ⟨_, receipt, fun prior => (receipt.2 prior).2.1, rfl, rfl, rfl, rfl, rfl, rfl, fun before => ?_⟩
  obtain ⟨img, parsed, raw⟩ := bytes_{i}.2
  rw [virtParsed] at parsed
  cases parsed
  constructor
  · have run : {ns}.route graph_{i} ({ns}.target caller_{i} site_{i})
        (fun b ret => b = entry_{i} ∧ ret = some {back}) Input{i}.code.length caller_{i} := by
      repeat' first
        | apply And.intro
        | rfl
        | intro h; first | exact absurd h (by decide +kernel) | skip
    obtain ⟨_, _, path, rfl, rfl⟩ := {ns}.route_sound lift
      (Solver.Binary.Control.bound_chunks (raw before)) rfl rfl (.refl _ _) run
    exact path
  · let leaf : Chunks := [[243, 15, 30, 250], [195]]
    have bytes : fetch (load ⟨{row["image_entry"]}, virt⟩ before) {pc} leaf.flatten.length =
        leaf.flatten := by
      rw [fetch_slice virt{seg}Valid virt{seg}Mem (load_loaded (parse_check virtParsed) before)
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    have bound := Solver.Binary.Control.bound_chunks bytes
    have decode : Solver.Binary.lift (Solver.Binary.layout {pc} leaf) =
        some {leaf} := by decide +kernel
    obtain ⟨n, p⟩ := fetched decode bound (a := entry_{i}) rfl
      (i := ⟨.endbr64, 4⟩) (by decide +kernel)
    obtain ⟨m, q⟩ := fetched decode bound (a := Symbolic.machineStep ⟨.endbr64, 4⟩ entry_{i})
      rfl (i := ⟨.ret, 1⟩) (by decide +kernel)
    exact ⟨⟨n, [m], p.trans q, rfl, rfl⟩, fun _ => rfl⟩
"""


def replay_source(batch):
    """Expose the complete file-bound declarations for independent instantiation."""
    include = "import Solver.CallGraph.Linked\n" if any(r.get("indirect") for r, *_ in batch) else ""
    code = [cache.AUDIT_IMPORT, include, "import ElfData\n", PRELUDE]
    if any("dispatch_seed" in row for row, *_ in batch):
        code.append(DISPATCH)
    for i, (row, seed, widths, value) in enumerate(batch):
        args = arguments(i, row)
        code.append(declarations(i, row))
        seg = row["segment"]
        code.append(f"""theorem bytes_{i} : Installed binary {args} :=
  install (tab := {row['table']}) (slot := {row['slot']}) virtParsed virt{seg}Valid virt{seg}Mem
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
""")
        if "bounds" in row and ("graph" not in row or ("push" in row and "callee" not in row)):
            raise ValueError("a result range needs a universal return proof")
        if "graph" in row:
            ns, param, _ = proof_args(row, row["graph"])
            if row.get("indirect"):
                emit = global_proof if row.get("global_slot") else indirect_proof
                code.append(emit(i, row, args, ns, param))
                continue
            extra = f" {param}" if ns in ("Symbolic.Load", "Symbolic.Modular") else ""
            fuel = "" if extra else f" (fuel := {param})"
            push = f' (x := {row["push"]})' if ns == "Symbolic.Spill" else ""
            check = " (by decide +kernel)" if extra or push else ""
            named = "(by decide +kernel)"
            literal = ""
            if (obj := row.get("obj")) and "literal" in obj:
                literal = f' (some {obj["literal"]})'
                mapping = json.dumps(obj["mapping"])[1:-1]
                execute = str(obj["execute"]).lower()
                named = (f"⟨by decide +kernel, Symbolic.Modular.literal (r := ⟨{mapping}⟩) "
                         f"(exec := {execute}) virtParsed (by decide +kernel) "
                         f"(by simp [virt, Solver.Binary.Artifact.Mapping.segment]) "
                         f"(by decide +kernel) (by decide +kernel) (by decide +kernel)⟩")
            prop = f"{ns}.Universal binary {args}{extra}{bounds_arg(row)}{literal}"
            term = (f"{ns}.sound{fuel}{push} (g := {row['graph']}) bytes_{i} "
                    f"{named}{check} (by tv_symbolic)")
            if "dispatch_seed" in row:
                reached = "Stored" if row.get("guarded_write") else "Reached"
                # Universal correspondence covers both arms. Count a CALL only
                # with a second proof that a concrete entry executes it.
                prop += f" ∧ {ns}.{reached} binary {row['pc']} {param}"
                term = f"""by
  refine ⟨{term}, {ns}.{reached.lower()} (g := {row['graph']}) bytes_{i} (by decide +kernel)
    (entrySample {row['pc']} {" ".join(map(str, row["dispatch_seed"]))}) rfl rfl rfl ?_⟩
  tv_reduce
  all_goals decide +kernel"""
            code.append(f"theorem cert_{i} : {prop} := {term}\n")
            continue
        if seed is None:
            prop, rule = f"Constant binary {args} {value}", "constant"
        else:
            cpu = f"(sample {row['pc']} {seed})"
            prop = f"ClosedForProperty binary {args} {row['fuel']} {cpu} {widths} {value}"
            rule = "closed"
        code.append(f"theorem cert_{i} : {prop} := {rule} bytes_{i} (by decide +kernel)\n")
    return "".join(code) + cache.AUDIT.format(len(batch))


def replay(batch, work):
    lean(replay_source(batch), work)
    for row, seed, widths, value in batch:
        receipt = {k: v for k, v in row.items() if k not in ("body", "graph")}
        if "graph" in row:
            kind = "universal_constant" if row["literal"] else "universal_symbolic"
            rule = proof_args(row, row["graph"])[0] + ".sound"
            if row["load"] or "push" in row or row.get("write") or row.get("direct"):
                kind = "universal_memory"
        elif seed is None:
            kind, rule = "universal_constant", "constant"
        else:
            kind, rule = "specific_input", "closed"
        yield dict(receipt, seed=seed, widths=widths, value=value, kind=kind,
                   theorem="Solver.Certificate.Translation." + rule)


def validate(path, ir, work, population=None, *, body=False):
    elf = Elf(path)
    header, loads, _ = translated.layout(elf.data)
    prepare(path, work, header, loads)
    search = body_candidates if body else candidates
    for rows in cache.shards(search(elf, ir, loads, population), 48):
        if body and population is not None:
            population["eligible_candidates"] += len(rows)
        for batch in cache.shards(propose(rows, work), 24):
            yield from replay(batch, work)


def prepare(path, work, header, loads):
    image = work / "ElfData.lean"
    with image.open("w") as out:
        translated.emit(out, header, loads)
    subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "-M6144", f"--root={work}",
                    "-o", image.with_suffix(".olean"), image], cwd=ROOT, check=True,
                   env=dict(os.environ, LEANCC_ELF=str(path), LEAN_NUM_THREADS="1"))


def _scoped_report(receipts, population=None):
    """Count PCs once. Conditional jumps and moves can also occur in read proofs."""
    by_kind = defaultdict(set)
    branching, flags, void = set(), set(), set()
    writes, calls, tails, spills = set(), set(), set(), set()
    indirect = set()
    for row in receipts:
        by_kind[row["kind"]].add(row["pc"])
        if row["kind"] == "specific_input":
            continue
        pc = row["pc"]
        if row.get("write") and (not row.get("guarded_write") or "dispatch_seed" in row):
            writes.add(pc)
        if "callee" in row:
            if row.get("indirect"):
                indirect.add(pc)
            elif not row["direct"]:
                tails.add(pc)
            elif not row["optional"] or "dispatch_seed" in row:
                calls.add(pc)
        if "push" in row and (not row.get("optional") or "dispatch_seed" in row):
            spills.add(pc)
        if row.get("void"):
            void.add(row["pc"])
        if row.get("setcc") and row.get("compare"):
            flags.add(row["pc"])
        if row.get("conditional") and (row["branch"] or row["select"]):
            branching.add(row["pc"])
    constants = by_kind["universal_constant"]
    memory = by_kind["universal_memory"] - constants
    symbolic = by_kind["universal_symbolic"] - constants - memory
    universal = constants | symbolic | memory
    specific = by_kind["specific_input"] - universal
    counts = dict(population or {})
    if "eligible_candidates" in counts:
        matched = counts["matched_llvm_functions"]
        eligible = counts["eligible_candidates"]
        counts.update(unmatched_entries=counts["total_elf_symbols"] - matched,
                      ineligible_matches=matched - eligible,
                      without_receipt=eligible - len(universal | specific))
    return dict(counts, universal_const=len(constants), universal_symbolic=len(symbolic),
                universal_spills=len(spills), universal_writes=len(writes),
                universal_direct_calls=len(calls), universal_indirect_calls=len(indirect),
                universal_tail_transfers=len(tails),
                universal_branching=len(branching & universal), universal_memory=len(memory),
                universal_setcc=len(flags & universal), universal_void=len(void & universal),
                universal_total=len(universal), sample_only=len(specific),
                contract_transfers=len(universal), receipts=len(receipts))


def report(receipts, population=None):
    """Count PCs once per scope. Projection-only receipts never enter default totals."""
    # Single traversal: each input row lands in exactly one scope, so a
    # one-shot iterator yields the same report as a re-iterable list.
    default, body = [], []
    for row in receipts:
        (body if row.get("body_only") else default).append(row)
    totals = _scoped_report(default, population)
    body_totals = _scoped_report(body)
    return dict(totals,
                body_universal_const=body_totals["universal_const"],
                body_universal_symbolic=body_totals["universal_symbolic"],
                body_universal_branching=body_totals["universal_branching"],
                body_universal_memory=body_totals["universal_memory"],
                body_universal_setcc=body_totals["universal_setcc"],
                body_universal_void=body_totals["universal_void"],
                body_universal_total=body_totals["universal_total"],
                body_sample_only=body_totals["sample_only"],
                body_receipts=body_totals["receipts"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("ir", type=Path)
    parser.add_argument("--receipts", type=Path, required=True)
    parser.add_argument("--body", action="store_true",
                        help="compare extracted bodies without signature or attachment refinements")
    args = parser.parse_args()
    population = {}
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        rows = list(validate(args.elf.resolve(), args.ir.resolve(), Path(tmp), population, body=args.body))
    args.receipts.write_text("".join(json.dumps(r) + "\n" for r in rows))
    summarize = _scoped_report if args.body else report
    print(json.dumps(summarize(rows, population)))


if __name__ == "__main__":
    main()
