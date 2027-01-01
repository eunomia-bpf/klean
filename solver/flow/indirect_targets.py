"""Field-sensitive proposals for the call graph checker.

A typed LLVM 'ptr @f' initializer is a symbolic relocation. The binding of
the selected definition to loaded bytes is a separate Lean obligation.
Untracked values mean top, never the empty set. Mutable globals require an
explicit ownership projection, including entry contents and interference.
"""
from collections import deque
from dataclasses import dataclass
import re

from summary import extract, flow


@dataclass(frozen=True)
class Targets:
    initial: frozenset
    updates: frozenset = frozenset()
    needs_ownership: bool = False

    def union(self, other):
        if other is None:
            return None
        return Targets(self.initial | other.initial, self.updates | other.updates,
                       self.needs_ownership or other.needs_ownership)


def join(values):
    result = Targets(frozenset())
    for value in values:
        if value is None:
            return None
        result = result.union(value)
    return result if result.initial else None


# Linkages whose definition may be replaced, merged or overridden at link time.
# Both plain and _odr forms are excluded conservatively so no interposable
# table is treated as final without whole-link verification.
INTERPOSABLE_LINKAGES = frozenset({
    "weak",
    "weak_odr",
    "linkonce",
    "linkonce_odr",
    "common",
    "extern_weak",
    "available_externally",
    "appending",
    "external",
})

LOCAL_LINKAGES = frozenset({"internal", "private"})

_GLOBAL_DEF_RE = re.compile(rf"(@{extract.SYMBOL}) = ([^=]*?)\b(constant|global) (.*)")


def _prefix_tokens(prefix):
    return set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", prefix))


def non_local_globals(text):
    """Return global symbol names with non-local definitions in one LLVM IR unit."""
    defined = set()
    for line in text.splitlines():
        if not line.startswith("@"):
            continue
        m = _GLOBAL_DEF_RE.match(line)
        if not m:
            continue
        tokens = _prefix_tokens(m[2])
        if tokens & LOCAL_LINKAGES or "external" in tokens:
            continue
        defined.add(m[1])
    return defined


def ambiguous_globals(texts):
    """Return non-local global names defined in more than one translation unit."""
    counts = {}
    for text in texts:
        for sym in non_local_globals(text):
            counts[sym] = counts.get(sym, 0) + 1
    return frozenset(sym for sym, n in counts.items() if n > 1)


def initializers(text, owned, ambiguous=frozenset()):
    """Index nested aggregates by typed field path, retaining unknown leaves.

    Rejects interposable linkages (weak, linkonce, common, extern_weak,
    available_externally, appending and _odr forms) and non-local tables whose
    symbol has multiple non-local definitions across translation units.
    """
    roots, slots, mutable = {}, {}, set()

    def visit(item, key, protected):
        ty, pos = extract.read_ty(item, 0)
        value = item[pos:].strip()
        if value.startswith("<{") and value.endswith("}>"):
            value = value[1:-1]
        if value.startswith(("[", "{")) and value.endswith(("]", "}")):
            for i, part in enumerate(extract.split_top(value[1:-1])):
                visit(part.strip(), (*key, i), protected)
        elif ty == "ptr" and re.fullmatch(rf"@{extract.SYMBOL}", value):
            slots[key] = Targets(frozenset([value[1:]]), needs_ownership=protected)
            if protected:
                mutable.add(key)

    for line in text.splitlines():
        if not line.startswith("@") or "ptr @" not in line:
            continue
        m = _GLOBAL_DEF_RE.match(line)
        if not m:
            continue
        tokens = _prefix_tokens(m[2])
        if tokens & INTERPOSABLE_LINKAGES:
            continue
        is_local = bool(tokens & LOCAL_LINKAGES)
        if not is_local and m[1] in ambiguous:
            continue
        if m[3] == "global" and m[1][1:] not in owned:
            continue
        item = extract.split_top(m[4])[0].strip()
        roots[m[1]] = extract.read_ty(item, 0)[0]
        visit(item, (m[1],), m[3] == "global")
    return roots, slots, mutable


def addresses(ins, roots, slots):
    """Accept in-object typed GEP paths. A dynamic final array index
    selects all elements only if every element is subsequently resolved."""
    base, ty = ins["base"], ins["elem"]
    steps = [v for _, v in ins["steps"]]
    if roots.get(base) != ty or not steps or steps[0] != "0":
        return None
    if len(steps) == 2 and steps[1].startswith("%"):
        array = re.fullmatch(r"\[(\d+) x ptr\]", ty)
        if array and int(array[1]) <= len(slots):
            return [(base, i) for i in range(int(array[1]))]
    if all(i.isdigit() for i in steps[1:]):
        return [(base, *(int(i) for i in steps[1:]))]
    return None


def points_to(fn, tables):
    """Forward worklist with simultaneous phi on incoming edges.

    A store to an owned slot extends the permitted replacements. Calls,
    unclassified writes and alias uncertainty kill mutable memory facts,
    but cannot retroactively change a previously loaded SSA register.
    """
    roots, slots, mutable = tables
    blocks = fn["blocks"]
    if not blocks or not any(i.get("indirect") for _, b in blocks for i in b):
        return {}
    labels = {name: n for n, (name, _) in enumerate(blocks)}
    if len(labels) != len(blocks):
        return {}
    successors = [[] for _ in blocks]
    for src, dst in flow.cfg_of_fn(fn)["edges"]:
        successors[src].append(dst)
    pointers = {}
    for _, block in blocks:
        if not block or block[-1]["op"] not in ("ret", "br", "cbr", "switch", "unreachable"):
            return {}
        for ins in block:
            if ins["op"] == "gep":
                pointers[ins["result"]] = addresses(ins, roots, slots)

    def locate(addr):
        if addr in roots:
            return [(addr,)]
        if addr.startswith("getelementptr"):
            m = re.fullmatch(r"getelementptr( inbounds)? \((.*)\)", addr)
            if m:
                gep = extract.parse_one_insn("getelementptr " + m[2])
                return addresses(gep, roots, slots)
        return pointers.get(addr)

    def value(env, operand):
        if re.fullmatch(rf"@{extract.SYMBOL}", operand):
            return Targets(frozenset([operand[1:]]))
        return env.get(operand)

    incoming = {0: {k: slots[k] for k in mutable}}
    pending = deque([0])
    result = {}
    while pending:
        b = pending.popleft()
        label, block = blocks[b]
        state = incoming[b].copy()
        for index, ins in enumerate(block):
            op, dest = ins["op"], ins.get("result")
            if op == "phi":
                continue
            if ins.get("indirect"):
                result[b, index] = value(state, ins["operand"])
            fact = None
            if op == "select" and ins["ty"] == "ptr":
                fact = join(value(state, ins[k]) for k in ("t", "f"))
            elif op == "load":
                parts = extract.split_top(ins["raw"])
                if len(parts) > 1 and parts[0] == "load ptr" and parts[1].strip().startswith("ptr "):
                    keys = locate(parts[1].strip()[4:])
                    fact = join(state.get(k) if k in mutable else slots.get(k) for k in keys or [])
            elif mutable and op in ("store", "call", "call_asm", "extram", "atomicrmw", "cmpxchg"):
                parts = extract.split_top(ins["raw"]) if op == "store" else []
                if (len(parts) > 1 and parts[0].startswith("store ptr ")
                        and parts[1].strip().startswith("ptr ")):
                    keys = locate(parts[1].strip()[4:])
                    new = value(state, parts[0][10:])
                    if keys and new and all(k in mutable for k in keys):
                        for k in keys:
                            if k in state:
                                old = state[k]
                                state[k] = Targets(old.initial, old.updates | new.initial | new.updates, True)
                        continue
                for k in mutable:
                    state.pop(k, None)
            if dest:
                if fact:
                    state[dest] = fact
                else:
                    state.pop(dest, None)
        for dst in successors[b]:
            edge = state.copy()
            for phi in blocks[dst][1]:
                if phi["op"] != "phi":
                    break
                pred = fn["entry_slot"] if b == 0 and fn["entry_slot"] else "%" + label
                operands = [v for v, src in phi["incoming"] if src == pred]
                fact = value(state, operands[0]) if len(operands) == 1 else None
                if fact:
                    edge[phi["result"]] = fact
                else:
                    edge.pop(phi["result"], None)
            if dst in incoming:
                old = incoming[dst]
                edge = {k: old[k].union(edge[k]) for k in old.keys() & edge.keys()}
                if edge == old:
                    continue
            incoming[dst] = edge
            pending.append(dst)
    return result


# Search reads the proposed widths once. The final declarations independently
# reduce the file literal, decode every accepted edge and bind all data reads.
LINKED_SCAN = r"""
import Solver.Certificate.LinkedFlow
open Solver.Binary Solver.Certificate.LinkedFlow
def main (args : List String) : IO Unit := do
  let [file, lengths] := args | throw (IO.userError "expected ELF and widths")
  let raw ← IO.FS.readBinFile file
  let widths ← IO.FS.readBinFile lengths
  let mut output := ""
  for i in [:widths.size] do
    let n := widths[i]!.toNat - 65
    if n == 0 then continue
    let pc := BASE + i
    let bs := (raw.extract (OFFSET+i) (OFFSET+i+n)).data.toList
    let some ins := Solver.Binary.decode bs | continue
    let nr := BitVec.ofNat 64 (pc+n)
    let target := fun k : X86.Val => (nr+k).toNat
    let kind := match ins with
      | .trap => "end"
      | .user u => match u.op with
        | .call (.indirect (.mem ea)) =>
          if ea.ripRel && ea.seg.isNone then s!"slot {target ea.disp}"
          else match ea.base, ea.index, ea.scale with
            | some b, some _, .s8 => s!"indexed {b.index.val} {ea.disp.toNat}"
            | _, _, _ => "unknown"
        | .lea .q d ea =>
          if d == X86.GPR.rsp then "end"
          else if ea.ripRel then s!"base {d.index.val} {target ea.disp}" else "next"
        | .call (.indirect _) => "unknown"
        | _ => match classify u.op with
          | some (.call d) => s!"call {target d}"
          | some (.branch _ d) => s!"branch {target d}"
          | some (.jump d) => s!"jump {target d}"
          | some .ret => "ret"
          | some (.plain d a) => if decide (d ≠ X86.GPR.rsp) && a.valid then "next" else "end"
          | _ => "end"
    output := output ++ s!"{pc} {kind}\n"
    if output.utf8ByteSize > 8192 then
      IO.print output
      output := ""
  IO.print output
"""


def linked_graph(path, raw, loads, root):
    """Propose edges and table reads at link addresses."""
    import subprocess
    import tempfile
    from pathlib import Path
    from solver.isa import elf_projection, pointers

    base, widths = elf_projection.boundaries(path)
    text = pointers.locate(loads, base, len(widths))
    if not widths or not text or not text[2] & 1:
        raise ValueError("expected .text in a file-backed executable segment")
    segment, offset, _ = text
    # Stream from an IO entry point. Embedding a multi-megabyte width
    # string in a metaprogram makes repeated indexing prohibitively slow.
    with tempfile.TemporaryDirectory(dir=root / ".lake") as tmp:
        driver, lengths = Path(tmp) / "Scan.lean", Path(tmp) / "widths"
        driver.write_text(LINKED_SCAN.replace("BASE", str(base)).replace("OFFSET", str(offset)))
        lengths.write_bytes(widths.encode("ascii"))
        scan = subprocess.run(["lake", "env", "lean", "-j2", "--run", driver, path, lengths],
                              text=True, cwd=root, stdout=subprocess.PIPE)
    if scan.returncode:
        raise ValueError(scan.stdout[-2048:])
    edges, calls, decoded, bases, indexed = {}, {}, set(), {}, {}
    # Object extents and register provenance are search hints only. The
    # effective address bound remains explicit in every indexed theorem.
    symbols = subprocess.check_output(["readelf", "-Ws", path], text=True)
    sizes = {}
    for line in symbols.splitlines():
        fields = line.split()
        if len(fields) >= 7 and fields[3] == "OBJECT" and fields[6].isdigit():
            sizes.setdefault(int(fields[1], 16), set()).add(int(fields[2], 0))
    for line in scan.stdout.splitlines():
        address, kind, *operand = line.split()
        pc = int(address)
        decoded.add(pc)
        after = pc + ord(widths[pc - base]) - 65
        if kind == "base":
            bases[operand[0]] = int(operand[1])
            edges[pc] = (after,)
        elif kind == "next":
            edges[pc] = (after,)
        elif kind == "ret":
            edges[pc] = ()
        elif kind == "jump":
            edges[pc] = (int(operand[0]),)
        elif kind == "branch":
            edges[pc] = (after, int(operand[0]))
        elif kind == "call":
            target = int(operand[0])
            edges[pc] = (after, target)
            calls[pc] = (after, target, None, segment)
        elif kind == "slot":
            slot = int(operand[0])
            data = pointers.locate(loads, slot, 8)
            if data:
                idx, pos, _ = data
                calls[pc] = (after, int.from_bytes(raw[pos:pos+8], "little"), slot, idx)
            else:
                calls[pc] = None
        elif kind == "indexed":
            calls[pc] = None
            if operand[0] in bases:
                addr = (bases[operand[0]] + int(operand[1])) % (1 << 64)
                extents = sizes.get(addr, set())
                if len(extents) == 1 and (size := next(iter(extents))) and size % 8 == 0:
                    data = pointers.locate(loads, addr, size)
                    if data:
                        idx, pos, _ = data
                        slots = [(addr+j, int.from_bytes(raw[pos+j:pos+j+8], "little"))
                                 for j in range(0, size, 8)]
                        indexed[pc] = after, slots, idx
        elif kind == "unknown":
            calls[pc] = None
        if kind not in ("next", "base"):
            bases.clear()

    def chunk(pc):
        i = pc - base
        return list(raw[offset+i:offset+i+ord(widths[i])-65])

    return segment, decoded, calls, edges, chunk, indexed
