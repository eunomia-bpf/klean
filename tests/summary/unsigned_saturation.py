"""Replay unsigned saturation across a cutpoint and a caller's selector."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    for op, expected in (("uadd", rp.Span(7, 255)), ("usub", rp.Span(0, 7))):
        ins = dict(op="call", callee=f"llvm.{op}.sat.i8")
        env = {"%x": rp.Span(255, 256)}
        assert rp.evaluate(dict(ins, args=["7", "%x"]), env, None, None, None, {}) == expected
        for args in (["%x"], ["%x", "7", "0"], ["poison", "7"], ["7", "poison"]):
            assert rp.evaluate(dict(ins, args=args), env, None, None, None, {}) is None

    path = HERE / "unsigned_saturation.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    count, root, diff = names["sat_count"], names["use_sat_count"], names["sat_difference"]
    assert plans[count].cuts["entry", "offset"]["%high"] == rp.Span(249, 255)
    assert posts[count] == rp.Span(1, 7)
    assert posts[diff] == rp.Span(0, 6)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (count,)
    single = {diff: plans[diff]}
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks),
              rp.theorem(1, functions, single, ranks)]

    def reject(bodies, proposals):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Narrower results fail at return. Wider ones lose division or shift safety.
    for post in (rp.Span(2, 7), rp.Span(1, 6), rp.Span(0, 7), rp.Span(1, 8)):
        reject(functions, {**selected, count: replace(selected[count], post=post)})
    for post in (rp.Span(1, 6), rp.Span(0, 5)):
        reject(functions, {diff: replace(plans[diff], post=post)})

    def mutate(old, new, expected):
        assert source.count(old) == 1
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[count]) != rp.declaration(functions[count])
        plan = rp.propose(changed[count], {}, {})
        assert plan.post == expected
        reject(changed, selected)
        if expected is None:
            # Even with fresh edge facts, poison defeats a defined-word claim.
            reject(changed, {count: replace(plan, post=rp.WORD)})

    mutate("i8 249", "i8 248", rp.Span(0, 7))
    mutate("i8 248", "i8 247", rp.Span(2, 8))
    mutate("i8 %n, i8 249", "i8 poison, i8 249", None)
    mutate("i8 248", "i8 poison", None)
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two unsigned saturation tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
