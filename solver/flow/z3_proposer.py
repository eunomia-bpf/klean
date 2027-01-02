"""Untrusted interval, witness and pointer-IV search with upstream z3-solver (MIT).

Inputs are extractor functions or cutpoint_tv.extract_rows records. Search
handles unsigned scalar SSA with constant-step loops, treating addresses as
opaque. Only replay checks a certificate. A failed search proves nothing.
"""
from collections import deque
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess

import z3

import reduced_product as rp


ROOT = Path(__file__).resolve().parents[2]
ENTRY = ("", "entry")


def replay(source, theorem, work=None):
    """Check the final theorem, including its transitive axiom dependencies."""
    env = dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1")
    if work:
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(work), env.get("LEAN_PATH"))))
    proc = subprocess.run(["lake", "env", "lean", "-j1", "-M8192", "-DwarningAsError=true",
                           "--stdin"], cwd=ROOT, env=env, input=source, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    output = " ".join(proc.stdout.split())
    prefix = f"'{theorem}' depends on axioms: ["
    if prefix in output:
        names, end, _ = output.split(prefix, 1)[1].partition("]")
        if not end or set(names.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(proc.stdout)
    elif f"'{theorem}' does not depend on any axioms" not in output:
        raise ValueError(proc.stdout)
    return proc.stdout


def _block(fn, edge, snapshot):
    """One symbolic transfer shared by the CHCs and concrete path search."""
    pred, label = edge
    body = dict(fn["blocks"])[label]
    env = snapshot.copy()

    def read(v, regs=env, ty=None):
        if v.startswith("%"):
            return regs[v]
        return z3.IntVal(int(v) % (1 << int(ty[1:]))) if ty else z3.IntVal(v)

    for ins in body[:-1]:
        op = ins["op"]
        if op == "phi":
            value = read(rp.incoming(ins, pred, fn.get("entry_slot")), snapshot, ins["ty"])
        elif op in ("add", "sub"):
            a, b = read(ins["lhs"], ty=ins["ty"]), read(ins["rhs"], ty=ins["ty"])
            modulus = 1 << int(ins["ty"][1:])
            # One carry or borrow suffices for two unsigned words. Keep the
            # CHCs piecewise linear so large trip counts do not require unrolling.
            if op == "add":
                value = z3.If(a + b >= modulus, a + b - modulus, a + b)
            else:
                value = z3.If(a < b, a - b + modulus, a - b)
        elif op == "icmp":
            a, b = (read(v, ty=ins["ty"]) for v in rp.extract.icmp_operands(ins))
            test = {"eq": a == b, "ne": a != b, "ult": a < b, "ule": a <= b,
                    "ugt": a > b, "uge": a >= b}[ins["pred"]]
            value = z3.If(test, 1, 0)
        elif op == "zext":
            value = read(ins["v"], ty=ins["from"])
        elif op in ("gep", "store"):
            # No pointer-derived scalar or memory fact in this projection.
            continue
        else:
            raise ValueError(f"unsupported scalar instruction: {op}")
        env[ins["result"]] = z3.simplify(value)
    term = body[-1]
    if term["op"] == "ret":
        yield None, z3.BoolVal(True), read(term["v"], ty=fn["ret"])
    elif term["op"] == "br":
        yield (label, term["target"].lstrip("%")), z3.BoolVal(True), env
    elif term["op"] == "cbr":
        cond = read(term["cond"]) != 0
        for dst, guard in zip(rp.successors(term), (cond, z3.Not(cond))):
            yield (label, dst), guard, env
    else:
        raise ValueError("unsupported terminator")


def _outside(x, span):
    return z3.Or(x < span.lo, x > span.hi)


def _project(cover, x):
    opt = z3.Optimize()
    opt.set(priority="box")
    opt.add(cover)
    lo, hi = opt.minimize(x), opt.maximize(x)
    if opt.check() != z3.sat:
        raise ValueError("empty or unknown cover")
    return rp.Span(lo.value().as_long(), hi.value().as_long())


@dataclass
class Interval:
    cuts: dict
    post: rp.Span

    def source(self, fn):
        symbol = rp.extract.lean_symbol(fn["name"])
        return rp.HEADER + rp.declaration(fn) + f"""
open Klean.Llvm.Reduced
def row : Row := ⟨fn_{symbol}, {rp.certificate(self.cuts)}, 0, some ({rp.bound(self.post)}), true⟩
theorem checked : checkTable [row] = true := by decide +kernel
theorem interval : ∀ n v, Prefix [row] fn_{symbol} n (.halted v) →
    ∃ x, v = .word x ∧ {self.post.lo} ≤ x ∧ x ≤ {self.post.hi} := by
  intro n v run
  obtain ⟨x, h, bounds⟩ := prefixes checked row n (by simp) _ run
  exact ⟨x, Option.some.inj h, bounds⟩
#print axioms interval
"""

    def step_source(self, fn):
        """Rank ascending self edges by the residual width of a projected IV."""
        blocks = dict(fn["blocks"])
        ids = {edge: i for i, edge in enumerate(self.cuts)}
        cfg, rows = [], []
        for edge, env in self.cuts.items():
            pred, label = edge
            body = blocks[label]
            targets = [(label, d) for d in rp.successors(body[-1])]
            yes, no = ([ids[t] for t in targets] + [0, 0])[:2]
            rank, bands = "none", 1
            if edge in targets:
                key = body[-2].get("lhs")
                span = env.get(key)
                if not span or span.hi is None:
                    raise ValueError("expected a bounded ascending latch operand")
                bands = span.hi - span.lo + 1
                rank = f"some ({json.dumps(key[1:])}, [0, {bands - 1}])"
            cfg.append((edge if pred else "entry", len(body) * bands, set(targets) - {edge}))
            rows.append((rp.cutpoint(pred, label, env), yes, no, rank))
        ranked = rp.scc_summary.rank_blocks(cfg, [], {})
        if ranked is None:
            raise ValueError("expected acyclic flow outside the ranked self edges")
        credits, limit = ranked
        credit = dict(credits)
        table = ", ".join(f"⟨{cut}, {cost + credit.get(node, 0)}, {y}, {n}, {rank}⟩"
                          for (node, cost, _), (cut, y, n, rank) in zip(cfg, rows))
        symbol = rp.extract.lean_symbol(fn["name"])
        return "import Solver.Certificate.InductiveBound\n" + rp.HEADER + rp.declaration(fn) + f"""
open Solver.Certificate
theorem bounded : ∀ x, Dispatch.entry fn_{symbol} x → LoopBound.Within {limit} x :=
  InductiveBound.atArity (rows := #[{table}]) (by decide +kernel)
#print axioms bounded
"""


@dataclass
class Witness:
    args: list[int]
    blocks: int
    result: int
    post: rp.Span

    def source(self, fn):
        symbol = rp.extract.lean_symbol(fn["name"])
        return rp.HEADER + rp.declaration(fn) + f"""
theorem violation : runEntry fn_{symbol} {self.blocks} {self.args} = some {self.result} ∧
    ¬ ({self.post.lo} ≤ ({self.result} : Nat) ∧ {self.result} ≤ {self.post.hi}) := by
  decide +kernel
#print axioms violation
"""


def _witness(fn, post, inputs, domain):
    # Search only after Spacer reaches a bad return. A cover alone may
    # contain unreachable assignments. Solve the actual path constraints.
    pending = deque([(ENTRY, inputs, domain, 1)])
    while pending:
        edge, env, path, depth = pending.popleft()
        for dst, guard, out in _block(fn, edge, env):
            feasible = z3.And(path, guard)
            solver = z3.Solver()
            solver.add(feasible)
            if dst is None:
                solver.add(_outside(out, post))
            if solver.check() != z3.sat:
                continue
            if dst is None:
                assignment = solver.model()
                args = [assignment.eval(x).as_long() for x in inputs.values()]
                return Witness(args, depth, assignment.eval(out).as_long(), post)
            pending.append((dst, out, feasible, depth + 1))
    raise ValueError("no feasible refutation")


def propose(fn, post):
    """One Horn predicate per incoming edge, including cyclic predecessors.

    Use the reduced product for live register schemas and lower thresholds.
    Spacer must exclude every bad return. Optimize projects its inductive
    covers for computed SSA values. Keep the original parameter assumptions.
    """
    cuts = rp.infer(fn)
    if not cuts or post.hi is None:
        raise ValueError("expected a scalar CFG and a finite return interval")
    fp = z3.Fixedpoint()
    fp.set(engine="spacer", **{"xform.inline_linear": False, "xform.inline_eager": False,
                               "xform.slice": False})
    inputs = {key: z3.Int(f"arg{i}") for i, key in enumerate(fn["pnames"])}
    domain = z3.And(*(z3.And(x >= 0, x < 1 << int(rp.extract.iw(ty, 64)))
                      for x, ty in zip(inputs.values(), fn["ptypes"])))
    widths = {i["result"]: 1 if i["op"] == "icmp" else int(rp.extract.iw(i.get("to", i.get("ty"))))
              for _, body in fn["blocks"] for i in body
              if i.get("result") and i["op"] != "gep"}
    scalar = {n for n, t in zip(inputs, fn["ptypes"]) if t.startswith("i")}
    scalar.update(widths)
    regs = {edge: {n: z3.Int(f"v{i}_{j}") for j, n in enumerate(sorted(scalar & env.keys()))}
            for i, (edge, env) in enumerate(cuts.items())}
    rel = {e: z3.Function(f"edge{i}", *([z3.IntSort()] * len(xs)), z3.BoolSort())
           for i, (e, xs) in enumerate(regs.items())}
    bad = z3.Function("bad", z3.BoolSort())
    fp.register_relation(bad, *rel.values())
    fp.declare_var(*inputs.values(), *(x for xs in regs.values() for x in xs.values()))

    def at(edge, env):
        return rel[edge](*(env[n] for n in regs[edge]))

    fp.rule(at(ENTRY, inputs), domain)
    for edge, xs in regs.items():
        here = at(edge, xs)
        for n, x in xs.items():
            fp.rule(bad(), [here, x < cuts[edge][n].lo])
        for dst, guard, out in _block(fn, edge, xs):
            if dst is None:
                fp.rule(bad(), [here, guard, _outside(out, post)])
            elif dst in regs:
                fp.rule(at(dst, out), [here, guard])
    status = fp.query(bad())
    if status == z3.sat:
        return _witness(fn, post, inputs, domain)
    if status != z3.unsat:
        raise ValueError(fp.reason_unknown())
    for edge, xs in regs.items():
        if xs:
            cover = z3.substitute_vars(fp.get_cover_delta(-1, rel[edge]), *xs.values())
            for n, x in xs.items():
                if n not in inputs:
                    cuts[edge][n] = _project(z3.And(cover, x >= 0, x < 1 << widths[n]), x)
    return Interval(cuts, post)


def verify(fn, post):
    """Return a checked interval or a checked concrete violation of post."""
    proposal = propose(fn, post)
    replay(proposal.source(fn), "violation" if isinstance(proposal, Witness) else "interval")
    return proposal

@dataclass(frozen=True)
class Affine:
    index: str
    total: str
    base: str
    length: str
    pointer: str
    counter: str
    stride: int

    def source(self, row):
        """Reconstruct the SSA base from the current machine pointer at every latch."""
        fn = row["fn"]
        pos, path = row["cycle"]
        blocks = dict(fn["blocks"])
        names = list(fn["pnames"])
        for label in path:
            for ins in blocks[label]:
                if ins["result"]:
                    names.insert(0, ins["result"])
        hints = {
            self.base: f"Load.external (a.regs.get .{self.pointer} - BitVec.ofNat 64 i * {self.stride})",
            self.length: "i + remaining a",
            self.index: "i",
            self.total: "(a.regs.get .rax).toNat",
        }
        regs = []
        for key in names:
            name = json.dumps(key[1:])
            value = hints.get(key, f"old r {name}")
            regs.append(f"({name}, .word ({value}))")
        symbol = rp.extract.lean_symbol(fn["name"])
        seg = row["segment"]
        return f"""import ElfData
import Solver.Certificate.CutpointTV
open Klean.Llvm Solver.Certificate.LinkedValue Solver.Certificate.Translation
open Solver.Certificate.Translation.Symbolic Solver.Certificate.CutpointTV
set_option maxRecDepth 32768
set_option maxHeartbeats 0
{row['body']}
abbrev fn := fn_{symbol}
def code : Chunks := {row['chunks']}
def graph : Solver.Binary.Graph := {row['graph']}
def old (r : Rt) (n : String) := ((r.get n).bind Scalar.concrete).getD 0
def remaining (a : X86.Cpu) := (a.regs.get .{self.counter}).toNat
def plan : Plan where
  pc := {row['header']}
  header := fn.blocks[{list(blocks).index(path[pos])}]!
  latch := {json.dumps(path[-1])}
  countdown := some remaining
  guard a r := decide (0 < remaining a) &&
    decide (old r {json.dumps(self.index[1:])} + remaining a < 2^64)
  regs a r :=
    let i := old r {json.dumps(self.index[1:])}
    [{", ".join(regs)}]

theorem establish : Entry fn {row['pc']} graph plan := by
  intro a
  tv_reduce
  all_goals cutpoint_arith

theorem preserve : Back fn graph plan := by
  intro a r
  tv_reduce
  all_goals cutpoint_arith

theorem refinement : Universal binary fn {row['pc']} code false (some remaining) :=
  validate (g := graph) (p := plan)
    (install (tab := {row['table']}) (slot := {row['slot']}) virtParsed virt{seg}Valid virt{seg}Mem
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) establish preserve
#print axioms refinement
"""


def affine(row):
    """Match a two-argument SysV reduction with a pointer add and a countdown."""
    from capstone import Cs, CS_ARCH_X86, CS_MODE_64, CS_OP_IMM, CS_OP_REG
    from capstone.x86 import X86_INS_ADD

    fn = row["fn"]
    pos, path = row["cycle"]
    body = dict(fn["blocks"])[path[pos]]
    gep, = (ins for ins in body if ins["op"] == "gep")
    (_, iv), = gep["steps"]
    phis = {i["result"]: rp.incoming(i, path[-1], fn.get("entry_slot"))
            for i in body if i["op"] == "phi"}
    index = phis.pop(iv)
    total, = phis.values()
    update, = (i for i in body if i["result"] == index)
    if update["op"] != "add" or update["lhs"] != iv:
        raise ValueError("expected an additive index")
    regs = dict(zip(fn["pnames"], ("rdi", "rsi"), strict=True))
    base = gep["base"]
    length, = regs.keys() - {base}
    pointer, counter = regs[base], regs[length]

    decoder = Cs(CS_ARCH_X86, CS_MODE_64)
    decoder.detail = True
    code = bytes(byte for chunk in row["chunks"] for byte in chunk)
    delta, = (i.operands[1].imm for i in decoder.disasm(code, row["pc"])
              if i.address >= row["header"] and i.id == X86_INS_ADD
              and i.operands[0].type == CS_OP_REG and i.reg_name(i.operands[0].reg) == pointer
              and i.operands[1].type == CS_OP_IMM)
    # Preservation of p = base + stride*i after simultaneous updates
    # cancels base and i, leaving stride*index_step = pointer_step.
    stride = z3.Int("stride")
    solver = z3.Solver()
    solver.add(stride > 0, stride * int(update["rhs"]) == delta,
               stride * 8 == int(gep["elem"][1:]))
    if solver.check() != z3.sat:
        raise ValueError("inconsistent SSA and machine strides")
    return Affine(index, total, base, length, pointer, counter, solver.model()[stride].as_long())


def verify_affine(row, work):
    """Replay against the installed ELF prepared by the CutpointTV frontend."""
    proposal = affine(row)
    replay(proposal.source(row), "refinement", work)
    return proposal
