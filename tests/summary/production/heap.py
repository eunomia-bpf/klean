"""Replay the unmodified compact SSA on initialized private byte arrays."""
import json
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "solver/flow"))
import forward
import reduced_product as rp

UNIT = "linux/lib_string.c.ll"
X, Y = 1 << 64, 2 << 64
# Args, returned word, maximum block visits. The needle is the terminator.
CASES = {
    "strchrnul": ([X, 0], X+2, 5),
    "strchr": ([X, 0], X+2, 6),
    "strrchr": ([X, 0], X+2, 5),
    "strnchr": ([X, 5, 0], X+2, 10),
    "strnchrnul": ([X, 5, 0], X+2, 10),
    "memchr": ([X, 0, 5], X+2, 10),
    "memscan": ([X, 0, 5], X+2, 10),
    "strcpy": ([Y, X], Y, 5),
    "stpcpy": ([Y, X], Y+2, 5),
    "strcat": ([Y, X], Y, 6),
    "memcmp": ([X, 3 << 64, 5], 0, 16),
    "strncat": ([Y, X, 5], Y, 16),
    "memchr_inv": ([X+1, 66, 5], X+2, 12),
    "strcmp": ([X, 3 << 64], 0, 9),
    "strncmp": ([X, 3 << 64, 5], 0, 9),
}

PRELUDE = """
open Klean.Llvm.Effect Solver.Certificate.InductiveBound.Sentinel
def buf (xs : List UInt8) : Data :=
  { bytes := xs, init := List.replicate xs.length true, poison := List.replicate xs.length false }
def state (sentinel : UInt8) : Rt :=
  { mem := ⟨4, [(3, buf [65,66,0,68,69,70,71,72]), (1, buf [65,66,sentinel,68,69,70,71,72]), (2, buf [0,0,0,0,0,0,0,0])]⟩,
    privateBlocks := [1,2,3] }
def layout (b : UInt8) := terminated (state b).mem (state b).privateBlocks (ptrOf 1 0) 2
"""
GENERAL = """
theorem cert_0 (r : Rt) (x n : Nat) (ok : terminated r.mem r.privateBlocks x n = true) :
    runLocal fn_strchrnul (n+3) (entryState fn_strchrnul [x,0] r) "entry" =
      some (.word (endPtr x n)) :=
  complete (s := ⟨⟨"4","11","0","5","6","7","10"⟩,"1","3","8","9"⟩)
    rfl rfl rfl rfl (by decide) n ok

theorem cert_1 : layout 0 = true ∧ layout 88 = false ∧
    runLocal fn_strchrnul 5 (entryState fn_strchrnul [ptrOf 1 0,0] (state 0)) "entry" =
      some (.word (ptrOf 1 2)) ∧
    runLocal fn_strchrnul 5 (entryState fn_strchrnul [ptrOf 1 0,0] (state 88)) "entry" = none :=
  by decide +kernel
"""


def proof(unit, name, args, result, fuel):
    if name == "strchrnul":
        return GENERAL, 2
    call = f"runLocalFrame fn_{name} {fuel} (entryState fn_{name} {args} (state b))"
    if name in ("strcpy", "stpcpy", "strcat", "strncat"):
        goal = f"some (Scalar.word {result}, [65,66,0,0,0,0,0,0])"
        project = "(fun p => (p.2, p.1.rt.mem.bytesOf 2))"
    else:
        goal = f"some (Scalar.word {result})"
        project = "Prod.snd"
    mutation = 66 if name == "memchr_inv" else 88
    concrete = f"""
def observed (b : UInt8) := ({call}).map {project}
theorem cert_0 : layout 0 = true ∧ observed 0 = {goal} ∧
    layout {mutation} = false ∧ observed {mutation} ≠ {goal} := by decide +kernel
"""
    if unit == UNIT and name in ("strchr", "strrchr"):
        return ((HERE / "Scan.lean.in").read_text() + "\n"
                + (HERE / (name + ".lean.in")).read_text()
                + concrete.replace("cert_0", "cert_1")), 2
    return concrete, 1


def linked(ir, unit, name, n):
    fn = next(v for v in rp.extract.iter_functions((ir / unit).read_text()) if v["name"] == name)
    body = rp.declaration(fn)
    assert forward.cyclic(fn) and not rp.extract.unresolved(body) and not rp.extract.has_extram(body)
    code = forward.HEADER + "open Klean.Llvm.Effect\n" + body + (HERE / "Cells.lean.in").read_text()
    code += f"""
open Cells Solver.Certificate.LoopBound.Direct
theorem cert_0 : chain (before 0) ∧ ¬ chain (before 8) ∧
    result fn_{name} {n} 0 = some (16, after) ∧ result fn_{name} {n} 8 = none := by decide +kernel

theorem cert_1 : ∃ x, start fn_{name} = some x ∧
    run {n} x (before 0) = some (.halted (.word 16), after) ∧ Steps x {n} (.halted (.word 16)) :=
  reversed cert_0.2.2.1

theorem cert_2 (h : Heap) (inv : chain h) : ∃ x g, start fn_{name} = some x ∧
    run {n} x h = some (.halted (.word 16), g) ∧ Steps x {n} (.halted (.word 16)) ∧ Covers after g :=
  framed cert_0.2.2.1 inv
"""
    print(name, flush=True)
    rp.cache.run_lean(code, 3, 4096)
    return dict(unit=unit, name=name, general=True, theoremCount=3, instructions=n,
                args=[8], expected=16, traversal="mutable pointer chain", lean=code,
                ssa_sha256=sha256(body.encode()).hexdigest(), replay="passed",
                mutation=dict(address=16, before=0, after=8), mutationRejected=True)


def run(ir):
    receipts = []
    cases = [(UNIT, name, case) for name, case in CASES.items()]
    cases.append(("linux/arch_x86_boot_compressed_string.c.ll", "strchr", ([X, 0], X+2, 8)))
    for unit, name, (args, result, fuel) in cases:
        fn = next(v for v in rp.extract.iter_functions((ir / unit).read_text()) if v["name"] == name)
        assert forward.cyclic(fn)
        body = rp.declaration(fn)
        assert not rp.extract.unresolved(body) and not rp.extract.has_extram(body)
        checks, count = proof(unit, name, args, result, fuel)
        code = forward.HEADER + PRELUDE + body + checks
        print(name, flush=True)
        rp.cache.run_lean(code, count, 4096)
        receipts.append(dict(unit=unit, name=name, args=args, expected=result, blockBudget=fuel,
                             theoremCount=count, general=count == 2,
                             ssa_sha256=sha256(body.encode()).hexdigest(), lean=code,
                             mutation=dict(block=1, offset=2, before=0, after=66 if name == "memchr_inv" else 88),
                             replay="passed", mutationRejected=True))
    receipts.append(linked(ir, "linux/lib_llist.c.ll", "llist_reverse_order", 22))
    receipts.append(linked(ir, "busybox/libbb_llist.c.ll", "llist_rev", 27))
    # Preserve the two earlier exit-only claims at their original granularity.
    for unit in (UNIT, "linux/arch_x86_boot_compressed_string.c.ll"):
        functions = rp.extract.iter_functions((ir / unit).read_text())
        fn = next(v for v in functions if v["name"] == "strlen")
        scan = forward.sentinel_plan(fn)
        body = rp.declaration(fn)
        ns = "Solver.Certificate.InductiveBound.Sentinel"
        code = (forward.HEADER + body +
                f'theorem cert_0 : {ns}.Verified fn_strlen "{scan["head"]}" "{scan["exit"]}" := '
                f'{ns}.verified (w := {scan["rows"]}) rfl rfl rfl '
                '⟨by decide, by decide, by decide, by decide⟩ (by decide)\n')
        rp.cache.run_lean(code, 1, 4096)
        receipts.append(dict(unit=unit, name="strlen", general=True, exitOnly=True,
                             theoremCount=1, plan=scan, lean=code, replay="passed",
                             ssa_sha256=sha256(body.encode()).hexdigest()))
    (HERE / "heap.json").write_text(json.dumps(receipts, indent=2) + "\n")


if __name__ == "__main__":
    run(Path(sys.argv[1]))
