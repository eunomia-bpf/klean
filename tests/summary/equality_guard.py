"""Check equality guards on emitted SSA, including a caller that needs both bounds."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "equality_guard.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    caller, callee = names["use_count"], names["nonzero_count"]
    chunks = [rp.HEADER]

    def accept(bodies, rows):
        chunks.append(rp.theorem(len(chunks) - 1, bodies, rows, ranks))

    def reject(bodies, rows):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, rows, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    assert rp.infer(functions[caller]) is None
    assert posts[callee] == rp.Span(1, 7)
    selected = rp.dispatch(caller, functions, bindings, posts, plans)
    assert selected and selected[caller].dependencies == (callee,)
    plan = selected[callee]
    assert plan.cuts["entry", "adjust"]["%n"] == rp.Span(0, 0)
    assert plan.cuts["entry", "keep"]["%n"] == rp.Span(1, 7)

    for pred in ("eq", "ne"):
        for operands in ("%n, 0", "0, %n"):
            variant = source.replace("eq i8 %n, 0", f"{pred} i8 {operands}")
            if pred == "ne":
                variant = variant.replace("label %adjust, label %keep", "label %keep, label %adjust")
            bodies = list(rp.extract.iter_functions(variant))
            assert rp.propose(bodies[callee], {}, {}) == plan
            accept(bodies, selected)

    split = names["split_range"]
    for literal, yes, no in (
        (-1, rp.Span(0, 254), rp.Span(255, 255)),
        (42, rp.Span(0, 255), rp.Span(42, 42)),
    ):
        variant = source.replace("ne i8 -1,", f"ne i8 {literal},")
        bodies = list(rp.extract.iter_functions(variant))
        local = rp.propose(bodies[split], {}, {})
        assert local.cuts["entry", "yes"]["%n"] == yes
        assert local.cuts["entry", "no"]["%n"] == no
        accept(bodies, {split: local})

    accepted = len(chunks) - 1
    for comparison in ("ne i8 %n, 0", "eq i8 %n, 1", "eq i8 %n, poison", "eq i8 %x, 0"):
        bodies = list(rp.extract.iter_functions(source.replace("eq i8 %n, 0", comparison)))
        assert rp.declaration(bodies[callee]) != rp.declaration(functions[callee])
        reject(bodies, selected)
    for edge, forged in (("adjust", rp.Span(1, 1)), ("keep", rp.Span(2, 7))):
        cuts = {**plan.cuts, ("entry", edge): {"%n": forged}}
        reject(functions, {**selected, callee: replace(plan, cuts=cuts)})
    # Looser guarantees still cover the callee but invalidate the caller.
    for post in (rp.Span(0, 7), rp.Span(1, 8)):
        reject(functions, {**selected, callee: replace(plan, post=post)})
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked {accepted} equality guard tables and rejected {len(chunks) - 1 - accepted} invalid tables")


if __name__ == "__main__":
    main()
