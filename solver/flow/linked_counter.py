"""Bind a guarded SSA counter pair to an x86-64 ELF entry and its fast return."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

import summary

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import linked_array
import translated


def quiet(ins):
    """Do not cross an unproved call, store or arbitrary assembly site."""
    op = ins["op"]
    if op == "call":
        return ins["callee"] == "llvm.assume"
    if "site" in ins:
        s = ins["site"]
        return (s["kind"] == "emptyMemoryClobber" or
                (s["text"] in ("movq %gs:$1, $0", "movl %gs:$1, $0")
                 and s["constraints"].startswith("=r,*m,") and not s["flags"]))
    return op not in ("store", "atomicrmw", "cmpxchg", "invoke", "callbr", "extram")


# Normalize branch polarity before matching walks. LLVM may invert a
# conditional branch and swap its successors during block placement.
CONDITIONS = {"eq": "je", "ne": "jne", "sgt": "jg", "sle": "jle", "slt": "jl", "sge": "jge",
              "ult": "jb", "uge": "jae", "ugt": "ja", "ule": "jbe"}
INVERSE = {"je": "jne", "jg": "jle", "jl": "jge", "jb": "jae", "ja": "jbe", "js": "jns"}
INVERSE.update({v: k for k, v in INVERSE.items()})


def routes(blocks, start, stop, skip=()):
    """Simple call-free SSA walks, indexed by data predicates."""
    labels = {"%" + label: i for i, (label, _) in enumerate(blocks)}
    todo = [(start, [], ())]
    found = {}
    while todo:
        b, seen, tests = todo.pop()
        if b in seen:
            continue
        body = blocks[b][1]
        if not all(quiet(i) for i in body if i not in skip):
            continue
        term = body[-1]
        path = seen + [b]
        if b == stop or (stop is None and term["op"] == "ret"):
            found.setdefault(tests, path)
        elif term["op"] == "br":
            todo.append((labels[term["target"]], path, tests))
        elif term["op"] == "cbr":
            cmp = next((i for i in body if i.get("result") == term["cond"]
                        and i["op"] == "icmp"), None)
            if cmp and (op := CONDITIONS.get(cmp["pred"])):
                if cmp["rhs"] == "0" and op == "jl":
                    op = "js"
                todo.append((labels[term["t"]], path, tests + (op,)))
                todo.append((labels[term["f"]], path, tests + (INVERSE[op],)))
    return found


def pair(fn, row, rules):
    """Match one guarded pair, including the DEC flag use and false edge."""
    if row["status"] != "candidate" or row["proof"][2:] != [[], []]:
        return
    actions = row["flow_actions"]
    if len(actions) != 3 or not actions[1][1].startswith("acq:"):
        return
    key = actions[1][1][4:]
    inc, dec = actions[1][0], actions[2][0]
    if actions != [(inc, "ban:" + key), (inc, "acq:" + key), (dec, "rel:" + key)]:
        return
    blocks = fn["blocks"]
    updates = [i for _, block in blocks for i in block if "site" in i
               and len(sel := summary.extract.asm_selector(i["site"])) == 3 and sel[:2] in rules]
    if len(updates) != 2:
        return
    up, down = updates
    body = blocks[dec][1]
    if (up not in blocks[inc][1] or len(body) < 5 or body[-5] is not down
            or [i["op"] for i in body[-4:]] != ["icmp", "call", "trunc", "cbr"]):
        return
    test, assume, trunc, branch = body[-4:]
    left, right = up["site"], down["site"]
    selector = summary.extract.asm_selector(left)
    if selector[2] != "inc":
        return
    if (summary.extract.asm_selector(right) != (*selector[:2], "dec")
            or (left["text"], right["text"]) != ("incq %gs:$0", "decq %gs:$0")
            or left["constraints"] != "=*m,*m,~{dirflag},~{fpsr},~{flags}"
            or right["constraints"] != "=*m,={@cce},*m,~{memory},~{dirflag},~{fpsr},~{flags}"
            or left["signature"] != "void" or right["signature"] != "i8"
            or left["flags"] or right["flags"] != ["sideeffect"]
            or left["operands"] != right["operands"]
            or left["operands"] != [f"ptr nonnull elementtype(i64) @{selector[1]}"] * 2):
        return
    if (not down["result"] or test["pred"] != "ult" or test["ty"] != "i8"
            or test["lhs"] != down["result"] or test["rhs"] != "2"
            or assume["callee"] != "llvm.assume" or assume["args"] != [test["result"]]
            or trunc["from"] != "i8" or trunc["to"] != "i1" or trunc["v"] != down["result"]
            or branch["cond"] != trunc["result"] or branch["t"] == branch["f"]):
        return
    dst = next(i for i, (label, _) in enumerate(blocks) if "%" + label == branch["f"])
    entry = row["proof"][0]["entry"]
    to_inc = routes(blocks, entry, inc, updates)
    to_dec = routes(blocks, inc, dec, updates)
    after = routes(blocks, dst, None)
    paths = {(a, b, c): (front[:-1] + mid, end) for a, front in to_inc.items()
             for b, mid in to_dec.items() for c, end in after.items()
             if not set(front[:-1]).intersection(mid)}
    if paths:
        return selector[1], key, paths


def candidates(ir, rules, profile=None):
    names, proposed = Counter(), []
    active = singles = 0
    for path in sorted(ir.rglob("*.ll")):
        text = path.read_text()
        rows = list(summary.summarize(text, rules))
        names.update(row["name"] for row in rows)
        local = [r for r in rows if r["status"] == "candidate" and r["flow_actions"]]
        active += len(local)
        singles += sum(len(r["flow_actions"]) == 3 for r in local)
        if not any(len(r["flow_actions"]) == 3 for r in local):
            continue
        for fn, row in zip(summary.extract.iter_functions(text), rows, strict=True):
            if match := pair(fn, row, rules):
                proposed.append((row, match))
    unique = [(r, m) for r, m in proposed if names[r["name"]] == 1]
    if profile is not None:
        profile.update(active=active, three_actions=singles, guarded_walk=len(proposed),
                       unique_ssa=len(unique))
    return sum(names.values()), unique


def prefix(elf, loads, name, obj):
    try:
        syms = linked_array.symbols(elf, {name: 2, obj: 1})
    except ValueError:
        return
    fn, counter = syms[name], syms[obj]
    pc = fn["addr"]
    j = translated.executable(loads, pc, 23)
    if j is None or fn["size"] < 23 or counter["size"] != 8:
        return
    start, base, *_ = loads[j]
    offset = start + pc - base
    raw = elf.data[offset:offset + 23]
    if (raw[:8] != bytes.fromhex("f30f1efa6548ff05") or raw[12:16] != bytes.fromhex("6548ff0d")
            or raw[20:21] != b"\x74" or raw[22:] != b"\xc3"):
        return
    # Propose both displacements from the named object. Lean checks the
    # decoded operands independently against that symbol and the loaded bytes.
    inc, dec = ((counter["addr"] - pc - n) % (1 << 64) for n in (12, 20))
    jump = int.from_bytes(raw[21:22], "little", signed=True) % (1 << 64)
    chunks = [list(raw[a:b]) for a, b in ((0, 4), (4, 12), (12, 20), (20, 22), (22, 23))]
    return fn, counter, chunks, j, inc, dec, jump


def instructions(elf):
    """Only the kernel decoder gives these proposed boundaries meaning."""
    table = {}
    with subprocess.Popen(["objdump", "-dw", elf], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            fields = line.split("\t")
            if len(fields) >= 3 and fields[0].endswith(":") and fields[2].strip():
                table[int(fields[0][:-1], 16)] = (bytes.fromhex(fields[1]), fields[2].split())
        if proc.wait():
            raise ValueError("disassembly failed")
    return table


def plans(table, fn, paths):
    """Follow internal branches through exactly one INC, DEC and zero test."""
    start = fn["addr"]
    todo = [(start, [], [], ((), (), ()))]
    while todo:
        pc, seen, cuts, tests = todo.pop()
        if not start <= pc < start + fn["size"] or pc in seen or pc not in table:
            continue
        raw, words = table[pc]
        op = words[0]
        nxt = pc + len(raw)
        n = len(cuts)
        if op == "ret":
            if n == 2 and len(seen) > cuts[-1] + 1 and tests in paths:
                yield seen + [pc], cuts, paths[tests]
            continue
        if n == 2 and len(seen) == cuts[-1] + 1:
            if op not in ("je", "jne"):
                continue
            nxt = nxt if op == "je" else int(words[1], 16)
        elif raw[:4] in (b"\x65\x48\xff\x05", b"\x65\x48\xff\x0d"):
            if n == 2 or raw[3] != (5, 13)[n]:
                continue
            cuts = cuts + [len(seen)]
        elif op.startswith("j"):
            if words[1].startswith("*"):
                continue
            target = int(words[1], 16)
            if op == "jmp":
                nxt = target
            else:
                if op in INVERSE:
                    for dst, test in ((target, op), (nxt, INVERSE[op])):
                        seq = tests[n] + (test,)
                        branch = tests[:n] + (seq,) + tests[n+1:]
                        if any(key[:n] == tests[:n] and key[n][:len(seq)] == seq for key in paths):
                            todo.append((dst, seen + [pc], cuts, branch))
                continue
        elif not op.startswith(("mov", "test", "cmp", "lea", "set", "cmov", "bt", "endbr",
                                "nop", "xor", "and", "or", "sub", "add", "sh", "not", "neg")):
            continue
        todo.append((nxt, seen + [pc], cuts, tests))


def plan_literal(table, pcs, cuts):
    a, b = cuts
    rows = [f"⟨{pc}, {list(table[pc][0])}⟩" for pc in pcs]

    def group(items):
        return "[" + ", ".join(items) + "]"

    return (f"⟨{group(rows[:a])}, {rows[a]}, {group(rows[a+1:b])}, {rows[b]}, "
            f"{rows[b+1]}, {group(rows[b+2:-1])}, {rows[-1]}⟩")


WITNESS = """
open LinkedCounter.Fast X86
def sample (pc slot arg : Val) (words : List (Val × Val)) : LinkedCounter.Arch :=
  let mem := words.foldl (fun m w => m.writeSize .q w.1 w.2) Mem.empty
  let data := mem.writeSize .q slot 1
  ⟨{ rip := pc, regs := { rdi := arg, rsi := arg }, mem := data },
    .kernel, fun _ => 0, fun _ => 0, 0, false, []⟩
"""


def samples(table, pcs):
    """Search for entry examples only. Replay checks every chosen word."""
    mask = (1 << 64) - 1
    values = {1, mask}
    offsets = {0}
    roots, globals_ = set(), set()
    for pc in pcs:
        raw, words = table[pc]
        text = " ".join(words).split("#")[0]
        for value in re.findall(r"\$(-?0x[\da-f]+)", text):
            imm = int(value, 16)
            values.update({imm & mask, -imm & mask})
            if words[0].startswith("mov") and imm:
                roots.add(imm & mask)
        for value, base in re.findall(r"(-?0x[\da-f]+)\(([^)]*)\)", text):
            off = int(value, 16)
            if base == "%rip":
                if "%gs:" not in text:
                    globals_.add((pc + len(raw) + off) & mask)
            else:
                offsets.add(off & mask)
    yield 0, []
    for v in sorted(values - {0}):
        yield v, []
        for off in sorted(offsets | globals_):
            yield 0, [(off, v)]
    # Try an empty circular list or one non-null node with a live field.
    for root in sorted(roots):
        yield 0, [(addr, 1) for addr in sorted(globals_)] + [(root, root)]
        for off in sorted(offsets):
            yield 0, [(root, 8), ((8 + off) & mask, 1)]


def proposals(elf, image, loads, rows, work, profile):
    if not rows:
        return
    table = instructions(elf)
    attempts = []
    probe = work / "Explore.lean"
    with probe.open("w") as out:
        out.write("import Solver.EndToEnd.LinkedCounter\nopen Solver.EndToEnd\n" + WITNESS)
        for row, (obj, key, paths) in rows:
            try:
                syms = linked_array.symbols(image, {row["name"]: 2, obj: 1})
            except ValueError:
                continue
            fn, slot = syms[row["name"]], syms[obj]
            j = translated.executable(loads, fn["addr"], fn["size"])
            if j is None or slot["size"] != 8:
                continue
            profile["linked"] += 1
            previous = len(attempts)
            for pcs, cuts, route in plans(table, fn, paths):
                literal = plan_literal(table, pcs, cuts)
                seeds = list(samples(table, pcs))
                i = len(attempts)
                pc, addr = fn["addr"], slot["addr"]
                out.write(f"def q{i} : Plan := {literal}\n"
                          f"#eval ({seeds} : List (Val × List (Val × Val))).findIdx? "
                          f"(fun (a,b) => domain q{i} {pc} {addr} (sample {pc} {addr} a b))\n")
                chunks = [list(table[p][0]) for p in pcs]
                attempts.append((row, key, fn, slot, j, literal, route, pcs, chunks, seeds))
            if len(attempts) > previous:
                profile["machine_walk"] += 1
    if not attempts:
        return
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", probe],
                            cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise ValueError(result.stdout)
    seen = set()
    for attempt, answer in zip(attempts, result.stdout.splitlines(), strict=True):
        row, key, fn, slot, j, literal, route, pcs, chunks, seeds = attempt
        if answer == "none" or row["name"] in seen:
            continue
        seed = seeds[int(answer.removeprefix("some "))]
        seen.add(row["name"])
        yield row, key, fn, slot, j, literal, route, pcs, chunks, seed


HEADER = """import ElfData
import EnvSpec.Flow
import Solver.EndToEnd.LinkedCounter
import Solver.AxiomGate
open Klean.Flow Solver.Certificate Solver.EndToEnd
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
"""


def certificate(i, row, key, dst, proposal):
    fn, obj, chunks, j, inc, dec, jump = proposal
    return summary.render(i, row["proof"]) + f"""
theorem counter{i} : LinkedCounter.Receipt binary {linked_array.literal(fn)}
    {linked_array.literal(obj)} {chunks} cfg_f{i} {dst} {json.dumps(key)} :=
  LinkedCounter.replay virtParsed virt{j}Valid virt{j}Mem
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (LinkedCounter.closed {inc} {dec} {jump} (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (EnvSpec.Flow.check_sound cert_{i}).1
      (key := {json.dumps(key)}) (by decide +kernel))
    (LinkedCounter.preempt {inc} {dec} {jump} (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel))
""" + audit(i, False)


def fast_certificate(i, row, key, fn, slot, j, literal, route, seed):
    arg, words = seed
    before, after = route
    return summary.render(i, row["proof"]) + f"""
def plan{i} : Plan := {literal}
theorem counter{i} : LinkedCounter.Fast.Receipt binary {linked_array.literal(fn)}
    {linked_array.literal(slot)} plan{i} cfg_f{i} ⟨{before}, {after}⟩ {json.dumps(key)} :=
  LinkedCounter.Fast.replay virtParsed virt{j}Valid virt{j}Mem
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (EnvSpec.Flow.check_sound cert_{i}).1 (by decide +kernel)
    (sample {fn['addr']} {slot['addr']} {arg} {words}) (by decide +kernel)
""" + audit(i, True)


def audit(i, fast):
    via = (f"""
      (``counter{i}, ``LinkedCounter.Fast.replay),
      (``LinkedCounter.Fast.replay, ``LinkedCounter.Fast.closed),
      (``LinkedCounter.Fast.closed, ``LinkedCounter.Fast.path),
      (``LinkedCounter.Fast.path, ``LinkedCounter.Fast.test_flags),
      (``LinkedCounter.Fast.path, ``LinkedCounter.Fast.write_path),
      (``LinkedCounter.Fast.path, ``LinkedCounter.Fast.through_path),
      (``LinkedCounter.Fast.closed, ``CounterTransfer.routed),
      (``CounterTransfer.routed, ``CounterTransfer.transfer),""" if fast else f"""
      (``counter{i}, ``LinkedCounter.replay),
      (``counter{i}, ``LinkedCounter.closed),
      (``counter{i}, ``LinkedCounter.preempt),
      (``LinkedCounter.closed, ``CounterTransfer.transfer),""")
    return f"""
run_cmd do
  let env ← Lean.getEnv
  unless Klean.constantOk env ``counter{i} do throwError "counter audit failed"
  for (src, target) in [{via}
      (``CounterTransfer.transfer, ``FlowOwnership.verified),
      (``FlowOwnership.verified, ``UPred.ownM_update_frame),
      (``CounterTransfer.transfer, ``Solver.Resource.Shared.stateInterp_update),
      (``Solver.Resource.Shared.stateInterp_update, ``Solver.Resource.Shared.view_update),
      (``Solver.Resource.Shared.view_update, ``UPred.ownM_update_frame),
      (``CounterTransfer.transfer, ``CounterTransfer.moves),
      (``CounterTransfer.moves, ``Solver.Resource.counter_valid),
      (``CounterTransfer.moves, ``MoverLogic.right_commute_state)] do
    let some (.thmInfo th) := env.find? src | throwError "missing theorem {{src}}"
    unless th.value.getUsedConstants.contains target do
      throwError "missing proof dependency {{src}} -> {{target}}"
"""


def replay(elf, ir, pack, work):
    work = work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    (work / "counter.json").unlink(missing_ok=True)
    image = linked_array.Elf(elf)
    if image.kind != 2:
        raise ValueError("expected a fixed-address ELF executable")
    header, loads, _ = translated.layout(image.data)
    pack_data = pack.read_bytes()
    profile = dict(linked=0, machine_walk=0)
    total, rows = candidates(ir, summary.load_pack(pack), profile)
    proof = work / "Counter.lean"
    receipts = []
    with proof.open("w") as out:
        out.write(HEADER + WITNESS)
        general = []
        for row, (obj, key, paths) in rows:
            route = paths.get(((), (), ()))
            if not route or len(route[0]) != 1 or len(route[1]) != 1:
                general.append((row, (obj, key, paths)))
                continue
            proposal = prefix(image, loads, row["name"], obj)
            if proposal is None:
                general.append((row, (obj, key, paths)))
                continue
            i = len(receipts)
            profile["linked"] += 1
            profile["machine_walk"] += 1
            out.write(certificate(i, row, key, route[1][0], proposal))
            fn, counter, chunks, *_ = proposal
            receipts.append(dict(symbol=row["name"], ir_hash=row["ir_hash"], pc=hex(fn["addr"]),
                                 size=fn["size"], counter=obj, slot=hex(counter["addr"]),
                                 bytes=bytes(sum(chunks, [])).hex(), resource=key,
                                 theorem=f"counter{i}", residual=[]))
        for row, key, fn, slot, j, literal, route, pcs, chunks, seed in proposals(
                elf, image, loads, general, work, profile):
            i = len(receipts)
            out.write(fast_certificate(i, row, key, fn, slot, j, literal, route, seed))
            receipts.append(dict(symbol=row["name"], ir_hash=row["ir_hash"], pc=hex(fn["addr"]),
                                 size=fn["size"], counter=slot["name"], slot=hex(slot["addr"]),
                                 bytes=bytes(sum(chunks, [])).hex(), resource=key,
                                 pcs=list(map(hex, pcs)), lengths=list(map(len, chunks)),
                                 blocks=route, witness=seed, domain=f"Fast.domain plan{i}",
                                 theorem=f"counter{i}", residual=[]))
    if receipts:
        translated.compile_image(elf, work, header, loads)
        translated.check_proof(work, proof)
    if elf.read_bytes() != image.data or pack.read_bytes() != pack_data:
        raise ValueError("inputs changed during replay")
    report = dict(property="Guarded SSA counter balance on the nonzero, nonwrapping return",
                  profile=profile, unit="distinct SSA function", elf_sha256=sha256(image.data).hexdigest(),
                  pack_sha256=sha256(pack_data).hexdigest(), proof_sha256=sha256(proof.read_bytes()).hexdigest(),
                  preconditions=["live CPU at entry", "0 < GS word < 2^64 - 1",
                                 "follow the recorded data branches where present"],
                  preemption="acquire/release adequacy between selected instructions; outside "
                             "steps are assumed to keep this CPU's registers, the text and the word",
                  tiers=dict(Extracted=total, LocallyCertified=len(receipts),
                             ConditionallyMachineVerified=len(receipts),
                             ClosedForProperty=len(receipts)), receipts=receipts)
    (work / "counter.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    for arg in ("ir", "pack", "work"):
        parser.add_argument("--" + arg, type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(replay(**vars(args))))
