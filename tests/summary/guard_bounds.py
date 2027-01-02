"""Replay both outgoing bounds of unsigned SSA guards."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "guard_bounds.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]
    accepted = 0

    def accept(bodies, selected):
        nonlocal accepted
        assert selected
        chunks.append(rp.theorem(len(chunks) - 1, bodies, selected, ranks))
        accepted += 1

    def check_local(name, variant):
        # Retain the per-edge cuts even if a uniform proof would suffice.
        bodies = list(rp.extract.iter_functions(variant))
        root = names[name]
        plan = rp.propose(bodies[root], {}, {})
        assert plan
        accept(bodies, {root: plan})
        return plan.cuts

    def reject(selected, old=None, new=None):
        bodies = functions
        if old is not None:
            bodies = list(rp.extract.iter_functions(source.replace(old, new)))
            assert any(rp.declaration(bodies[i]) != rp.declaration(functions[i]) for i in selected)
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # All eight spellings must protect the shift and the division. Swap
    # the destinations when the predicate selects the high interval.
    op = names["guarded_operations"]
    for comparison, high_first in (
        ("ult i8 %n, 8", False), ("ule i8 %n, 7", False),
        ("ugt i8 8, %n", False), ("uge i8 7, %n", False),
        ("uge i8 %n, 8", True), ("ugt i8 %n, 7", True),
        ("ule i8 8, %n", True), ("ult i8 7, %n", True),
    ):
        variant = source.replace("ult i8 %n, 8", comparison)
        if high_first:
            variant = variant.replace("label %shift, label %divide", "label %divide, label %shift")
        cuts = check_local("guarded_operations", variant)
        assert cuts["entry", "shift"]["%n"] == rp.Span(0, 7)
        assert cuts["entry", "divide"]["%n"] == rp.Span(8, 15)

    local = rp.dispatch(op, functions, bindings, posts, plans)
    assert local
    reject(local, "ult i8 %n, 8", "ult i8 %n, 9")
    reject(local, "ult i8 %n, 8", "ult i8 %n, 0")
    reject(local, "ult i8 %n, 8", "ule i8 %n, 8")
    reject(local, "ult i8 %n, 8", "uge i8 8, %n")
    reject(local, "ult i8 %n, 8", "sgt i8 %n, 8")
    reject(local, "ult i8 %n, 8", "ugt i8 8, %x")
    for dst, forged in (("shift", rp.Span(0, 6)), ("divide", rp.Span(9, 15))):
        cuts = local[op].cuts.copy()
        cuts["entry", dst] = {**cuts["entry", dst], "%n": forged}
        reject({op: replace(local[op], cuts=cuts)})

    # A constant guard needs no cut for its impossible successor. The same
    # certificate must fail once the guard can take that successor.
    guard = names["guard_limits"]
    for comparison, dead, live, weaker in (
        ("ule i8 %n, -1", "no", "yes", "ule i8 %n, -2"),
        ("ugt i8 0, %n", "yes", "no", "ugt i8 1, %n"),
    ):
        variant = source.replace("ule i8 %n, -1", comparison)
        cuts = check_local("guard_limits", variant)
        assert cuts["entry", live]["%n"] == rp.Span(0, 255)
        assert ("entry", dead) not in cuts
        bodies = list(rp.extract.iter_functions(variant))
        index = len(chunks) - 1
        changed = list(rp.extract.iter_functions(variant.replace(comparison, weaker)))
        defs, refs = rp.table(index, changed, {guard: rp.propose(bodies[guard], {}, {})}, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # A single (predecessor, destination) cut must cover both outcomes.
    same_edge = source.replace("label %shift, label %divide", "label %divide, label %divide")
    shared = next(fn for fn in rp.extract.iter_functions(same_edge)
                  if fn["name"] == "guarded_operations")
    assert rp.infer(shared) is None
    reject(local, "label %shift, label %divide", "label %divide, label %divide")

    caller, callee = names["use_guarded_divisor"], names["guarded_divisor"]
    assert rp.infer(functions[caller]) is None
    selected = rp.dispatch(caller, functions, bindings, posts, plans)
    accept(functions, selected)
    assert selected[caller].dependencies == (callee,)
    assert posts[callee] == rp.Span(248, 255)
    assert selected[callee].cuts["entry", "keep"]["%d"] == rp.Span(248, 255)
    # Reuse the same caller and callee certificates across equivalent
    # guards. Negative literals must be masked before shifting the cut.
    for comparison in ("ule i8 %d, -9", "uge i8 -9, %d"):
        variant = source.replace("ult i8 %d, -8", comparison)
        accept(list(rp.extract.iter_functions(variant)), selected)
    # Equality takes the false edge, so 248 cannot be dropped.
    reject({**selected, callee: replace(selected[callee], post=rp.Span(249, 255))})
    reject(selected, "ult i8 %d, -8", "ult i8 %d, -9")
    reject(selected, "[ 250, %fallback ]", "[ 0, %fallback ]")
    reject(selected, "br i1 %small, label %fallback", "br i1 %other, label %fallback")
    reject(selected, "br i1 %small, label %fallback",
           "%extra = freeze i8 %x\n  br i1 %small, label %fallback")
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked {accepted} unsigned guard tables and rejected {len(chunks) - 1 - accepted} invalid tables")


if __name__ == "__main__":
    main()
