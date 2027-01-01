"""Propose function entries from ELF symbols. Lean reads the file independently."""
from collections import defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def entries(path):
    data = subprocess.check_output(["readelf", "-WSs", path], text=True, env=dict(os.environ, LC_ALL="C"))
    section = re.search(r"\[\s*(\d+)\]\s+\.text\s+PROGBITS\s+(\w+)\s+\w+\s+(\w+)\s", data)
    if not section:
        raise ValueError("missing .text")
    index, start, size = section.groups()
    first = int(start, 16)
    end = first + int(size, 16)
    symbols = defaultdict(set)
    sizes = defaultdict(set)
    for line in data.splitlines():
        row = line.split()
        if len(row) < 8 or row[3] != "FUNC" or row[6] != index:
            continue
        pc = int(row[1], 16)
        if first <= pc < end:
            symbols[pc].add(row[7])
            if length := int(row[2], 0):
                sizes[pc].add(length)
    addresses = sorted(symbols)
    for pc, limit in zip(addresses, addresses[1:] + [end]):
        # Zero-sized assembly symbols have no declared end. Never cross
        # another function entry, even for overlapping symbol extents.
        yield pc, min({limit - pc, *sizes[pc]}), sorted(symbols[pc])


# File paths and symbol strings do not enter the generated declarations.
# Search only selects which concrete byte lists to send to the kernel.
DRIVER = r"""
import Solver.Certificate.LinkedCopy
import Solver.Certificate.LinkedResume
import Solver.Certificate.LinkedFrame
import Solver.Certificate.LinkedValue
import Solver.AxiomGate
open Lean Elab Command Solver.Certificate Solver.Certificate.LinkedImage Solver.Certificate.LinkedLeaf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Values
open Solver.Certificate.LinkedValue
def chunksOf (data : List (List Nat)) : Chunks := data.map (·.map UInt8.ofNat)

/-- Lengths come from the same proposals as the graph pass. Search
ends at the first control transfer, never at an arbitrary byte match. -/
def discover (l : Layout) (width : Nat → Nat) (start extent : Nat) :
    Option (Result × Chunks) := do
  let mut pc := start
  let mut chunks := #[]
  for _ in [:extent] do
    let n := width pc
    guard (0 < n && n ≤ 15 && pc+n ≤ start+extent)
    let bs ← Solver.Certificate.LinkedImage.project l pc n
    chunks := chunks.push bs
    match ← Solver.Binary.decode bs with
    | .trap | .user ⟨.ret, _⟩ | .user ⟨.jmp (.rel _), _⟩ =>
      return (← Solver.Certificate.LinkedValue.check start none chunks.toList, chunks.toList)
    | .user u => guard (classify u.op).isSome
    pc := pc + n
  none
end Values

run_cmd do
  let some path ← IO.getEnv "KLEAN_ELF" | throwError "missing file"
  let file ← IO.FS.readBinFile path
  let bias : Nat := BIAS
  let some l := layout file bias | throwError "unsupported ELF layout"
  unless valid l (fun _ => 0) do throwError "invalid relocation footprint"
  IO.println ("slots " ++ toString (l.slots.map Slot.kind))
  let widths := "WIDTHS".toUTF8
  let width := fun pc => if pc < BASE + bias then 0 else
    (widths[pc - (BASE + bias)]?.getD 65).toNat - 65
  let mut count := 0
  let entries : Array (Nat × Nat) := ENTRIES
  let starts := entries.foldl (fun set pair => set.insert (pair.1 + bias)) (∅ : Std.HashSet Nat)
  let mut values := 0
  let mut frames := 0
  let mut copies : Std.HashMap Nat (List (List Nat) × Solver.Binary.Transfer.Forward.Layout) := {}
  let mut saves := #[]
  let mut restores := #[]
  let mut dispatches := #[]
  for (addr, extent) in entries do
    let pc := addr + bias
    if let some body := LinkedResume.discover l width pc extent then
      match body with
      | .inl xs => saves := saves.push (addr, xs)
      | .inr ys => restores := restores.push (addr, ys)
    if let some (xs, plan) := LinkedCopy.discover l width pc extent then
      let data := xs.map (·.map UInt8.toNat)
      match plan with
      | .inl f =>
        let name := Name.mkSimple s!"copy_{pc}"
        let id := mkIdent name
        elabCommand (← `(theorem $id : LinkedCopy.Verified $(quote addr) $(quote bias)
          (Values.chunksOf $(quote data)) none :=
          LinkedCopy.forward ⟨$(quote f.repLen), $(quote f.jumpLen)⟩
            (by decide +kernel) (by decide +kernel)))
        unless Klean.constantOk (← getEnv) name do throwError "copy certificate audit failed"
        IO.println s!"copy {addr} forward {data}"
        copies := copies.insert pc (data, f)
      | .inr j => dispatches := dispatches.push (addr, data, j)
    if let some (peak, trap, g) := Solver.Certificate.LinkedStack.discover l width pc extent widths.size then
      let rows := Solver.Certificate.LinkedStack.rowsOf g
      let name := Name.mkSimple s!"frame_{frames}"
      let id := mkIdent name
      let hints := if trap then [] else LinkedFrame.propose g pc
      let restored := !trap && LinkedFrame.check g peak pc (LinkedFrame.plan g hints)
      if restored then
        elabCommand (← `(theorem $id : LinkedFrame.Verified $(quote addr) $(quote bias)
          (LinkedStack.graphOf $(quote rows)) $(quote peak) :=
          LinkedFrame.verified (LinkedFrame.plan (LinkedStack.graphOf $(quote rows)) $(quote hints))
            (by decide +kernel) (by decide +kernel)))
      else
        elabCommand (← `(theorem $id : LinkedStack.Verified $(quote addr) $(quote bias)
          (LinkedStack.graphOf $(quote rows)) $(quote peak) $(quote trap) :=
          LinkedStack.verified (by decide +kernel)))
      unless Klean.constantOk (← getEnv) name do throwError "frame certificate audit failed"
      let data := rows.map fun ((a, sp, slots, bs) : Solver.Certificate.LinkedStack.Row) =>
        [a, sp, slots.length] ++ slots.flatMap (fun (kv : Nat × Nat) => [kv.1, kv.2]) ++ bs
      let simd := g.any fun (_, bs) => (LinkedStack.decode bs).any LinkedStack.Action.simd
      IO.println s!"frame {addr} {peak} {trap} {restored} {simd} {data}"
      frames := frames + 1
    if let some (result, chunks) := Values.discover l width pc extent then
      if (match result with | .tail dst => starts.contains dst | _ => true) then
        let data := chunks.map (·.map UInt8.toNat)
        let name := Name.mkSimple s!"observation_{values}"
        let id := mkIdent name
        let (kind, value, term) ← match result with
          | .tail v => pure ("tail", v, ← `(Solver.Certificate.LinkedValue.Result.tail $(quote v)))
          | .ret v => pure ("ret", v, ← `(Solver.Certificate.LinkedValue.Result.ret $(quote v)))
          | .enter v k => pure ("syscall", v, ← `(Solver.Certificate.LinkedValue.Result.enter $(quote v) $(quote k)))
        elabCommand (← `(theorem $id : Solver.Certificate.LinkedValue.Verified $(quote addr) $(quote bias)
          (Values.chunksOf $(quote data)) $term := Solver.Certificate.LinkedValue.verified (by decide +kernel)))
        unless Klean.constantOk (← getEnv) name do throwError "value certificate audit failed"
        IO.println s!"value {addr} {kind} {value} {data}"
        values := values + 1
    let name := Name.mkSimple s!"cert_{count}"
    let ident := mkIdent name
    if let some (rank, bs) := discover l pc extent then
      elabCommand (← `(theorem $ident : Solver.Certificate.LinkedImage.Verified
        $(quote addr) $(quote bias) ($(quote (bs.map UInt8.toNat)).map UInt8.ofNat) $(quote rank) :=
        Solver.Certificate.LinkedImage.verified (by decide +kernel)))
      IO.println s!"leaf {addr} {rank} {bs}"
    else
      let some (stack, g) := Solver.Certificate.LinkedFlow.discover l width pc extent widths.size
        | continue
      let rows := g.map fun ((a, ctx), bs) => (a, ctx, bs.map UInt8.toNat)
      elabCommand (← `(theorem $ident : Solver.Certificate.LinkedFlow.Verified
        $(quote addr) $(quote bias) (Solver.Certificate.LinkedFlow.codeOf $(quote rows))
        $(quote stack) := Solver.Certificate.LinkedFlow.verified (by decide +kernel)))
      let data := rows.map fun (a, ctx, bs) => [a, if ctx then 1 else 0] ++ bs
      IO.println s!"graph {addr} {stack} {data}"
    unless Klean.constantOk (← getEnv) name do throwError "certificate audit failed"
    count := count + 1
  -- Resolve targets only after every entry has been checked, in either address order.
  let mut moves := 0
  for (addr, data, j) in dispatches do
    let target := (j.target (BitVec.ofNat 64 (addr + bias))).toNat
    let some (body, f) := copies[target]? | continue
    let name := Name.mkSimple s!"move_{addr}"
    let id := mkIdent name
    elabCommand (← `(theorem $id : LinkedCopy.Verified $(quote addr) $(quote bias)
      (Values.chunksOf $(quote data)) (some ($(quote target), Values.chunksOf $(quote body))) :=
      LinkedCopy.move ⟨BitVec.ofNat 64 $(quote j.disp.toNat), $(quote j.jumpLen), $(quote j.repLen)⟩
        ⟨$(quote f.repLen), $(quote f.jumpLen)⟩ (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)))
    unless Klean.constantOk (← getEnv) name do throwError "move certificate audit failed"
    IO.println s!"copy {addr} {target} {data}"
    moves := moves + 1
  let mut pairs := 0
  for (addr, xs) in saves do
    for (dest, ys) in restores do
      unless LinkedResume.check (addr + bias) xs (dest + bias) ys do continue
      let left := xs.map (·.map UInt8.toNat)
      let right := ys.map (·.map UInt8.toNat)
      let name := Name.mkSimple s!"resume_{addr}_{dest}"
      let id := mkIdent name
      elabCommand (← `(theorem $id : LinkedResume.Verified $(quote addr) $(quote dest) $(quote bias)
        (Values.chunksOf $(quote left)) (Values.chunksOf $(quote right)) :=
        LinkedResume.verified (by decide +kernel)))
      unless Klean.constantOk (← getEnv) name do throwError "continuation certificate audit failed"
      IO.println s!"resume {addr} {dest} {[left, right]}"
      pairs := pairs + 1
  IO.println s!"checked {count} {values} {frames} {copies.size + moves} {saves.size * restores.size} {pairs}"
"""


def boundaries(path):
    """Dense byte offsets. The disassembler proposes lengths only."""
    lines = subprocess.check_output(["objdump", "-dw", "-j", ".text", path],
                                    text=True, env=dict(os.environ, LC_ALL="C"))
    widths = bytearray()
    base = None
    for line in lines.splitlines():
        fields = line.split("\t")
        if len(fields) < 3 or not fields[0].endswith(":"):
            continue
        pc = int(fields[0][:-1], 16)
        if base is None:
            base = pc
        size = len(fields[1].split())
        if 0 < size <= 15 and pc >= base + len(widths):
            widths.extend(b"A" * (pc - base - len(widths)))
            widths.append(65 + size)
    return base or 0, widths.decode("ascii")


def replay(path, bias=0):
    path = path.resolve()
    digest = sha256(path.read_bytes()).hexdigest()
    rows = {pc: dict(address=pc, symbols=names, extent=size)
            for pc, size, names in entries(path)}
    if not rows:
        raise ValueError("no defined .text functions")
    pcs = ", ".join(f"({pc}, {row['extent']})" for pc, row in rows.items())
    source = DRIVER.replace("BIAS", str(bias)).replace("ENTRIES", "#[" + pcs + "]")
    base, widths = boundaries(path)
    source = source.replace("BASE", str(base)).replace("WIDTHS", widths)
    run = subprocess.run(["lake", "env", "lean", "-j2", "--stdin"], input=source, cwd=ROOT,
                         text=True, stdout=subprocess.PIPE, env=dict(os.environ, KLEAN_ELF=str(path)))
    if run.returncode:
        raise ValueError(run.stdout[-3000:])
    slots = count = values = frames = copies = candidates = pairs = None
    resumed = {"save": set(), "restore": set()}
    edges = set()
    copied = set()
    framed = set()
    observed = set()
    closed = set()
    leaves = stack_graphs = callers = 0
    for line in run.stdout.splitlines():
        tag, _, value = line.partition(" ")
        if tag == "slots":
            slots = json.loads(value)
        elif tag == "leaf":
            addr, rank, data = value.split(" ", 2)
            pc = int(addr)
            window = bytes(json.loads(data))
            if pc in closed or not 0 < len(window) - 14 <= rows[pc]["extent"]:
                raise ValueError("inconsistent leaf receipt")
            rows[pc].update(runtime_pc=pc + bias, rank=int(rank), text=window[:-14].hex(),
                            lookahead=window[-14:].hex(), residual=[])
            closed.add(pc)
            leaves += 1
        elif tag == "graph":
            addr, mode, data = value.split(" ", 2)
            pc = int(addr)
            graph = [dict(pc=a, nested=bool(ctx), text=bytes(bs).hex())
                     for a, ctx, *bs in json.loads(data)]
            keys = {(r["pc"], r["nested"]) for r in graph}
            if (pc in closed or mode not in {"true", "false"} or len(keys) != len(graph)
                    or (pc + bias, False) not in keys):
                raise ValueError("inconsistent graph receipt")
            stack = mode == "true"
            rows[pc].update(runtime_pc=pc + bias, graph=graph, stack_pushes=stack, residual=[])
            stack_graphs += stack
            callers += any(r["nested"] for r in graph)
            closed.add(pc)
        elif tag == "value":
            addr, kind, number, data = value.split(" ", 3)
            pc = int(addr)
            chunks = [bytes(bs) for bs in json.loads(data)]
            if (pc in observed or kind not in {"ret", "syscall", "tail"}
                    or (kind == "tail" and int(number) - bias not in rows)
                    or not 0 < sum(map(len, chunks)) <= rows[pc]["extent"]):
                raise ValueError("inconsistent boundary receipt")
            rows[pc].update(runtime_pc=pc + bias, boundary=dict(
                kind=kind, value=int(number), residual=[], chunks=[bs.hex() for bs in chunks]))
            observed.add(pc)
        elif tag == "copy":
            addr, target, data = value.split(" ", 2)
            pc = int(addr)
            chunks = [bytes(bs) for bs in json.loads(data)]
            if (pc in copied or not 0 < sum(map(len, chunks)) <= rows[pc]["extent"]
                    or any(not 0 < len(bs) <= 15 for bs in chunks)):
                raise ValueError("inconsistent copy receipt")
            receipt = dict(kind="forward", chunks=[bs.hex() for bs in chunks], residual=[])
            if target != "forward":
                dest = int(target) - bias
                if dest not in copied or rows[dest]["copy"]["kind"] != "forward":
                    raise ValueError("missing forward copy target")
                receipt.update(kind="move", target=int(target))
            rows[pc].update(runtime_pc=pc + bias, copy=receipt)
            copied.add(pc)
        elif tag == "resume":
            addr, dest, data = value.split(" ", 2)
            left, right = json.loads(data)
            a, b = int(addr), int(dest)
            if (a, b) in edges or a == b:
                raise ValueError("duplicate or self-referential continuation")
            edges.add((a, b))
            for kind, pc, peer, body in [("save", a, b, left), ("restore", b, a, right)]:
                chunks = [bytes(bs) for bs in body]
                if (pc not in rows or not 0 < sum(map(len, chunks)) <= rows[pc]["extent"]
                        or any(not 0 < len(bs) <= 15 for bs in chunks)):
                    raise ValueError("inconsistent continuation extent")
                text = [bs.hex() for bs in chunks]
                receipt = rows[pc].setdefault("resume", dict(kind=kind, chunks=text, peers=[], residual=[]))
                if receipt["kind"] != kind or receipt["chunks"] != text:
                    raise ValueError("inconsistent continuation body")
                receipt["peers"].append(peer + bias)
                rows[pc]["runtime_pc"] = pc + bias
                resumed[kind].add(pc)
        elif tag == "frame":
            addr, peak, trap, restored, simd, data = value.split(" ", 5)
            pc = int(addr)
            graph, keys = [], set()
            for a, sp, depth, *tail in json.loads(data):
                saved = list(zip(tail[:2*depth:2], tail[1:2*depth:2]))
                body = bytes(tail[2*depth:])
                if len(saved) != depth or not 0 < len(body) <= 15:
                    raise ValueError("invalid stack node")
                keys.add((a, sp, tuple(saved)))
                graph.append(dict(pc=a, offset=sp, saved=saved, text=body.hex()))
            if (pc in framed or trap not in {"true", "false"} or len(keys) != len(graph)
                    or simd not in {"true", "false"}
                    or restored not in {"true", "false"} or trap == restored == "true"
                    or (pc + bias, 0, ()) not in keys
                    or (trap == "true") != any(r["text"] == "0f05" for r in graph)):
                raise ValueError("inconsistent stack receipt")
            rows[pc].update(runtime_pc=pc + bias, frame=dict(
                peak=int(peak), syscall_cut=trap == "true", graph=graph, residual=[],
                callee_saved=restored == "true", has_simd=simd == "true",
                call_depth=max(len(r["saved"]) for r in graph)))
            framed.add(pc)
        elif tag == "checked":
            count, values, frames, copies, candidates, pairs = map(int, value.split())
    if (count != len(closed) or values != len(observed) or frames != len(framed)
            or copies != len(copied) or pairs != len(edges) or candidates < pairs or slots is None
            or sha256(path.read_bytes()).hexdigest() != digest):
        raise ValueError("incomplete replay or changed ELF")

    def tiers(n):
        return dict(Extracted=len(rows), LocallyCertified=n,
                    ConditionallyMachineVerified=n, ClosedForProperty=n)

    boundary = dict(theorem="Solver.Certificate.LinkedValue.verified",
                    property="exact trace and unchanged memory with constant RAX at SYSCALL or RET, or fixed tail RIP")
    for kind in ("syscall", "ret", "tail"):
        boundary[kind] = tiers(sum(rows[pc]["boundary"]["kind"] == kind for pc in observed))
    copy = dict(property="exact byte copy, destination frame, result and step count through RET",
                theorems=dict(forward="Solver.Certificate.LinkedCopy.forward",
                              move="Solver.Certificate.LinkedCopy.move"))
    for kind in ("forward", "move"):
        copy[kind] = tiers(sum(rows[pc]["copy"]["kind"] == kind for pc in copied))
    resume = dict(theorem="Solver.Certificate.LinkedResume.verified",
                  property="save a continuation through RET or restore registers through an indirect jump",
                  save=tiers(len(resumed["save"])), restore=tiers(len(resumed["restore"])),
                  pairs=dict(Extracted=candidates, LocallyCertified=pairs,
                             ConditionallyMachineVerified=pairs, ClosedForProperty=0,
                             residual=["reach the restore on the same running CPU",
                                       "preserve the record address and saved words"]))
    proofs = [rows[pc]["frame"] for pc in framed]
    frame = dict(theorem="Solver.Certificate.LinkedStack.verified",
                 property="data unchanged outside the reported window below entry RSP",
                 callee_saved_theorem="Solver.Certificate.LinkedFrame.verified",
                 callee_saved=tiers(sum(r["callee_saved"] for r in proofs)),
                 through_return=tiers(sum(not r["syscall_cut"] for r in proofs)),
                 syscall_cut=tiers(sum(r["syscall_cut"] for r in proofs)),
                 simd_graphs=sum(r["has_simd"] for r in proofs),
                 direct_callers=sum(r["call_depth"] > 0 for r in proofs),
                 nested_callers=sum(r["call_depth"] > 1 for r in proofs))
    return dict(sha256=digest, load_bias=bias, unit="distinct .text function entry",
                property="data writes confined to quadword pushes through outer RET",
                theorems=dict(leaf="Solver.Certificate.LinkedImage.verified",
                              graph="Solver.Certificate.LinkedFlow.verified"),
                bounded_leaves=leaves, read_only=count - stack_graphs, stack_graphs=stack_graphs,
                direct_callers=callers,
                relocations=dict(relative=slots.count(8), glob_dat=slots.count(6), jump_slot=slots.count(7)),
                tiers=tiers(count), boundary=boundary, frame=frame, copy=copy, resume=resume,
                LinkedBinaryClosed=len(closed.union(observed, framed, copied, *resumed.values())),
                entries=list(rows.values()))


def copy_entries(report, entries):
    """Reconcile the two copy tiers and their runtime edges before counting the union."""
    pcs = {"forward": set(), "move": set()}
    targets = set()
    for row in entries:
        if "copy" not in row:
            continue
        receipt = row["copy"]
        kind, addr = receipt["kind"], row["address"]
        if (kind not in pcs or receipt["residual"] != []
                or row["runtime_pc"] != addr + report["load_bias"]
                or ("target" in receipt) != (kind == "move")):
            raise ValueError("inconsistent copy receipt")
        pcs[kind].add(addr)
        if kind == "move":
            targets.add(receipt["target"] - report["load_bias"])
    if not targets <= pcs["forward"]:
        raise ValueError("missing forward copy target")
    for kind, addresses in pcs.items():
        if len(addresses) != report["copy"][kind]["ClosedForProperty"]:
            raise ValueError("inconsistent copy totals")
    return pcs["forward"] | pcs["move"]


def resume_entries(report, entries):
    """Count distinct endpoints only for reciprocal runtime continuation pairs."""
    peers = {"save": set(), "restore": set()}
    bias = report["load_bias"]
    for row in entries:
        if "resume" not in row:
            continue
        receipt = row["resume"]
        kind, addr = receipt["kind"], row["address"]
        if (kind not in peers or row["runtime_pc"] != addr + bias or receipt["residual"] != []
                or not receipt["peers"] or len(set(receipt["peers"])) != len(receipt["peers"])):
            raise ValueError("inconsistent continuation receipt")
        peers[kind].update((addr, other - bias) for other in receipt["peers"])
    pairs = report["resume"]["pairs"]
    if (peers["save"] != {(a, b) for b, a in peers["restore"]}
            or len(peers["save"]) != pairs["ConditionallyMachineVerified"]
            or len(peers["save"]) != pairs["LocallyCertified"]
            or len(peers["save"]) > pairs["Extracted"] or pairs["ClosedForProperty"] != 0):
        raise ValueError("inconsistent continuation pairs")
    pcs = {kind: {a for a, _ in edges} for kind, edges in peers.items()}
    for kind, addresses in pcs.items():
        if len(addresses) != report["resume"][kind]["ClosedForProperty"]:
            raise ValueError("inconsistent continuation totals")
    return pcs["save"] | pcs["restore"]


def pair(report, work, build):
    """Check memory correspondence only for unambiguous symbol matches."""
    from io import StringIO
    import sys
    sys.path.insert(0, str(ROOT / "solver/flow"))
    import cache
    import linked_stack
    import linked_value
    from summary import extract

    addresses = defaultdict(list)
    for row in report["entries"]:
        for symbol in row["symbols"]:
            addresses[symbol].append(row)
    sources = defaultdict(list)
    paths, digests = {}, {}
    for unit, path in cache.inputs(work, build):
        if unit in paths:
            raise ValueError(f"duplicate SSA input: {unit}")
        text = path.read_text()
        paths[unit] = path
        digests[unit] = sha256(text.encode()).digest()
        for fn in extract.iter_functions(text):
            if fn["name"] in addresses:
                sources[fn["name"]].append((unit, fn))

    def candidates():
        for row in report["entries"]:
            matches = [name for name in row["symbols"] if name in sources]
            if row.get("residual") != [] or row.get("stack_pushes") or len(matches) != 1:
                continue
            name, = matches
            if len(addresses[name]) != 1 or len(sources[name]) != 1:
                continue
            (unit, fn), = sources[name]
            stream = StringIO()
            extract.emit_lean_fn(stream, fn)
            definition = stream.getvalue().partition("\ndef asmSites_")[0]
            if any(op in definition for op in ("Instr.store", "Instr.call", "Instr.extram", "Term.callbr")):
                continue
            yield row, unit, name, definition

    count = 0
    for batch in cache.shards(candidates(), 16):
        code = ["import Solver.Certificate.LinkedRead\nopen Klean.Llvm\n"
                "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"]
        for i, (row, unit, name, definition) in enumerate(batch):
            code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n")
            if "graph" in row:
                nodes = ", ".join(f"({r['pc']}, {str(r['nested']).lower()}, {list(bytes.fromhex(r['text']))})"
                                  for r in row["graph"])
                args = f"(Solver.Certificate.LinkedFlow.codeOf [{nodes}])"
                prop, proof = "FlowPaired", "flowPaired"
            else:
                body = list(bytes.fromhex(row["text"] + row["lookahead"]))
                args = f"{body} {row['rank']}"
                prop, proof = "Paired", "paired"
            code.append(f"theorem cert_{i} : Solver.Certificate.LinkedRead.{prop} "
                        f"Input{i}.fn_{extract.lean_symbol(name)} {json.dumps(name)} "
                        f"{row['address']} {report['load_bias']} {args} := "
                        f"Solver.Certificate.LinkedRead.{proof} (by decide +kernel)\n")
        audited = cache.AUDIT_IMPORT + "".join(code) + cache.AUDIT.format(len(batch))
        subprocess.run(["lake", "env", "lean", "-j1", f"-M{cache.MEMORY_MIB}", "--stdin"],
                       cwd=ROOT, text=True, input=audited, check=True, stdout=sys.stderr)
        for row, unit, name, definition in batch:
            row["ssa"] = dict(unit=unit, name=name, sha256=sha256(definition.encode()).hexdigest(),
                              theorem="Solver.Certificate.LinkedRead." +
                              ("flowPaired" if "graph" in row else "paired"))
            count += 1
    report["paired_read_only"] = count
    linked_value.pair(report, addresses, sources)
    linked_stack.pair(report, addresses, sources, paths)
    for unit, path in paths.items():
        if sha256(path.read_text().encode()).digest() != digests[unit]:
            raise ValueError(f"changed SSA input: {unit}")
    report["paired_entries"] = sum("ssa" in r or "ssa" in r.get("boundary", {}) or "ssa" in r.get("frame", {})
                                   for r in report["entries"])
