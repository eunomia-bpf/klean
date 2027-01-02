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


def effect_candidate(fn, symbols, chunks, ops):
    """One ordinary scalar write, or one statically bound ABI transfer."""
    insns = [i for _, block in fn["blocks"] for i in block]
    if "store" in ops:
        if ops not in (["store", "ret"], ["gep", "store", "ret"]):
            return None
        if not re.fullmatch(r"store (?:ptr|i(?:8|16|32|64)) (?:%[-.$\w]+|-?\d+|null), "
                            r"ptr %[-.$\w]+(?:, align \d+)?", insns[-2]["raw"]):
            return None
        return {"write": True}
    if ops.count("call") != 1 or ops.count("cbr") > 1 or ops[-1] != "ret":
        return None
    # A single pre-call read is resolved in the entry memory. The callee
    # can change arbitrary data, so the suffix may not reuse that memory.
    if ops.count("load") > 1 or ops.count("gep") > 1 or "load" in ops[ops.index("call"):]:
        return None
    call = insns[ops.index("call")]
    name = call.get("callee")
    if call.get("indirect") or name not in symbols or name.startswith("llvm."):
        return None
    if any(v in ("poison", "undef") for v in call["args"]):
        return None
    tys = call.get("arg_tys", [])
    if len(tys) != len(call["args"]) or any(not re.fullmatch(r"ptr|i(1|8|16|32|64)", t) for t in tys):
        return None
    body = [b for b in chunks if b != [243, 15, 30, 250]]
    direct = any(len(b) == 5 and b[0] == 232 for b in body)
    # Pure tail forwarding, including argument loads and conditional dispatch.
    if not direct and not ("cbr" in ops or "load" in ops or len(body) == 1):
        return None
    if not direct and not any(b[0] in (233, 235) or 112 <= b[0] <= 127 or
                              b[0] == 15 and len(b) == 6 for b in body):
        return None
    # Count CALL only for straight-line dispatch. Conditional wrappers
    # use the tail rule, where one branch can return without dispatch.
    if direct and ("cbr" in ops or not any(b == [195] for b in body)):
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
    for unit, path in cache.inputs(ir, None):
        for fn in extract.iter_functions(path.read_text()):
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
    wanted = {name: 1 for _, _, (_, fn) in pairs if len(fn["blocks"]) == 1
              for ins in fn["blocks"][0][1] for value in ins.values() if isinstance(value, str)
              for name in re.findall(r"@([-.$A-Za-z0-9_]+)", value)}
    objects = linked_array.symbols(elf, wanted, strict=False) if wanted else {}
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
        reads = plain_reads(fn, branches=effect)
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
        extra = effect_candidate(fn, targets, chunks, ops) if effect else {}
        if extra is None:
            continue
        body = linked_value.emit_definition(fn, extract)
        if extract.UNSUPPORTED in body:
            continue
        globals_used = set(re.findall(r'Val.glob "([^"]+)"', body))
        obj = objects.get(next(iter(globals_used))) if len(globals_used) == 1 else None
        if globals_used and (effect or (ptr and obj is None)):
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


def lean(source, work, *, search=False):
    proc = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true",
                           "-M3200", "--stdin", *(["--json"] if search else [])],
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


def propose(batch, work):
    """Use the executable checker to search. Only the later kernel proofs count."""
    code = [PRELUDE]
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
    let body := g.dropWhile fun inst => match inst.2 with
      | .user ⟨.endbr64, _⟩ => true
      | _ => false
    -- The framed transfer supports one explicit save plus the return PC.
    if {str("callee" in row).lower()} && (body.countP (fun inst => match inst.2 with
        | .user ⟨.push .q _, _⟩ => true
        | _ => false)) > 1 then return
    if let (_, .user ⟨.push .q x, _⟩) :: _ := body then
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
    universal = set(symbolic(batch, graphs, work))
    for i, row in enumerate(batch):
        if i in universal:
            yield dict(row, graph=graphs[i]), None, None, None
        elif "bounds" not in row and "callee" not in row and "write" not in row:
            yield from inputs[i]


def replay(batch, work):
    code = [cache.AUDIT_IMPORT, "import ElfData\n", PRELUDE]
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
            extra = f" {param}" if ns in ("Symbolic.Load", "Symbolic.Modular") else ""
            fuel = "" if extra else f" (fuel := {param})"
            push = f' (x := {row["push"]})' if ns == "Symbolic.Spill" else ""
            check = " (by decide +kernel)" if extra or push else ""
            code.append(f"""theorem cert_{i} : {ns}.Universal binary {args}{extra}{bounds_arg(row)} :=
  {ns}.sound{fuel}{push} (g := {row['graph']}) bytes_{i}
    (by decide +kernel){check} (by tv_symbolic)
""")
            continue
        if seed is None:
            prop, rule = f"Constant binary {args} {value}", "constant"
        else:
            cpu = f"(sample {row['pc']} {seed})"
            prop = f"ClosedForProperty binary {args} {row['fuel']} {cpu} {widths} {value}"
            rule = "closed"
        code.append(f"theorem cert_{i} : {prop} := {rule} bytes_{i} (by decide +kernel)\n")
    lean("".join(code) + cache.AUDIT.format(len(batch)), work)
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
    subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "-M3200", f"--root={work}",
                    "-o", image.with_suffix(".olean"), image], cwd=ROOT, check=True,
                   env=dict(os.environ, LEANCC_ELF=str(path), LEAN_NUM_THREADS="1"))


def _scoped_report(receipts, population=None):
    """Count PCs once. Conditional jumps and moves can also occur in read proofs."""
    by_kind = defaultdict(set)
    branching, flags, void = set(), set(), set()
    writes, calls, tails, spills = set(), set(), set(), set()
    for row in receipts:
        by_kind[row["kind"]].add(row["pc"])
        if row["kind"] == "specific_input":
            continue
        pc = row["pc"]
        if row.get("write"):
            writes.add(pc)
        if "callee" in row:
            if not row["direct"]:
                tails.add(pc)
            elif not row["optional"]:
                calls.add(pc)
        if "push" in row and not row.get("optional"):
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
                universal_direct_calls=len(calls), universal_tail_transfers=len(tails),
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
