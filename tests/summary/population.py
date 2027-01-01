"""Replay a population count used as both a divisor and a shift count."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    def count(span, *args):
        ins = dict(op="call", callee="llvm.ctpop.i8", args=args)
        return rp.evaluate(ins, {"%x": span}, None, None, None, {})

    assert count(rp.Span(9, 12), "%x") == rp.Span(2, 3)
    assert count(rp.Span(255, 256), "%x") == rp.Span(0, 8)
    assert count(rp.WORD, "-1") == rp.Span(8, 8)
    assert count(rp.WORD, "%x") == rp.Span(0, 8)
    for args in ((), ("%x", "%x"), ("poison",)):
        assert count(rp.WORD, *args) is None

    path = HERE / "population.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    for callee, caller in (("count_bits", "use_count"), ("count_interior", "use_interior")):
        dep, root = names[callee], names[caller]
        assert posts[dep] == rp.Span(1, 7)
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))

        # Narrowing loses a possible return. Widening loses a caller obligation.
        for post in (rp.Span(2, 7), rp.Span(1, 6), rp.Span(0, 7), rp.Span(1, 8)):
            reject(functions, {**selected, dep: replace(selected[dep], post=post)})

        for operand, expected in (("0", rp.Span(0, 0)), ("-1", rp.Span(8, 8)), ("poison", None)):
            changed = list(rp.extract.iter_functions(source.replace("i8 %bits)", f"i8 {operand})")))
            assert rp.propose(changed[dep], {}, {}).post == expected
            reject(changed, selected)
            if expected is None:
                reject(changed, {dep: replace(plans[dep], post=rp.WORD)})

        if callee == "count_interior":
            # Restore just zero or just 255 to break division or shifting respectively.
            for offset, expected in ((0, rp.Span(0, 7)), (2, rp.Span(1, 8))):
                body = source.replace("add nuw i8 %low, 1", f"add nuw i8 %low, {offset}")
                changed = list(rp.extract.iter_functions(body))
                reject(changed, selected)
                revised, revised_plans, _ = rp.analyze(changed, bindings, graph)
                assert revised[dep] == expected
                assert rp.dispatch(root, changed, bindings, revised, revised_plans) is None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two population count tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
