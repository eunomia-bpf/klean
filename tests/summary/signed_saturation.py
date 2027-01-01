"""Check signed saturation against concrete arithmetic and replay SSA calls."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def check_bounds():
    for width in range(1, 5):
        sign = 1 << (width - 1)
        modulus = 2 * sign
        signed = [*range(sign), *range(-sign, 0)]
        spans = [(rp.Span(i, j), signed[i:j + 1])
                 for i in range(modulus) for j in range(i, modulus)]
        for op in ("sadd", "ssub"):
            ins = dict(op="call", callee=f"llvm.{op}.sat.i{width}", args=["%x", "%y"])
            for a, xs in spans:
                for b, ys in spans:
                    result = rp.evaluate(ins, {"%x": a, "%y": b}, None, None, None, {})
                    values = [max(-sign, min(sign - 1, x + y if op == "sadd" else x - y))
                              % modulus for x in xs for y in ys]
                    lo, hi = min(values), max(values)
                    assert result.lo <= lo <= hi <= result.hi, (ins, a, b, result)
                    # Converting a word range across the sign bit can fill a gap.
                    if xs[0] <= xs[-1] and ys[0] <= ys[-1]:
                        assert result == rp.Span(lo, hi), (ins, a, b, result)
            for args in (["0"], ["0", "0", "0"], ["poison", "0"], ["0", "poison"]):
                assert rp.evaluate(dict(ins, args=args), {}, None, None, None, {}) is None


def main():
    check_bounds()
    path = HERE / "signed_saturation.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    assert plans[names["signed_count"]].cuts["entry", "offset"]["%high"] == rp.Span(121, 127)
    chunks = [rp.HEADER]

    def reject(bodies, proposals):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    for name, lo, hi, wider, mutations in (
        ("signed_count", 1, 7, [rp.Span(0, 7), rp.Span(1, 8)],
         [("i8 121", "i8 120"), ("i8 120", "i8 119"), ("i8 121", "i8 poison")]),
        ("negative_difference", 128, 134, [rp.Span(128, 255)],
         [("i8 -122", "i8 -1"), ("i8 -122", "i8 poison")]),
    ):
        caller, callee = names["use_" + name], names[name]
        assert posts[callee] == rp.Span(lo, hi)
        assert rp.infer(functions[caller]) is None
        selected = rp.dispatch(caller, functions, bindings, posts, plans)
        assert selected and selected[caller].dependencies == (callee,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        # Narrower promises fail at return. Wider ones lose caller safety.
        for post in [rp.Span(lo + 1, hi), rp.Span(lo, hi - 1), *wider]:
            reject(functions, {**selected, callee: replace(selected[callee], post=post)})
        for old, new in mutations:
            assert source.count(old) == 1
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
            reject(changed, selected)
            plan = rp.propose(changed[callee], {}, {})
            if "poison" in new:
                assert plan.post is None
                reject(changed, {callee: replace(plan, post=rp.WORD)})
            else:
                assert rp.infer(changed[caller], {name: plan.post}) is None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two signed saturation tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
