"""Replay leading-zero summaries through a divisor and shift count."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    ins = dict(op="call", callee="llvm.ctlz.i8")
    env = {"%x": rp.Span(255, 256), "%flag": rp.Span(0, 0)}
    for args in (["%x", "1"], ["%x", "%flag"], ["%x", "2"], ["%x"], ["%x", "0", "1"]):
        assert rp.evaluate(dict(ins, args=args), env, None, None, None, {}) is None
    assert rp.evaluate(dict(ins, args=["%x", "0"]), env, None, None, None, {}) == rp.Span(0, 8)

    path = HERE / "leading_zeros.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    count, root = names["leading_count"], names["use_leading_count"]
    assert posts[count] == rp.Span(1, 7)
    assert plans[count].cuts["entry", "measure"]["%positive"] == rp.Span(1, 127)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (count,)

    zero = names["defined_zero"]
    assert posts[zero] == rp.Span(4, 8)
    single = {zero: plans[zero]}
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks),
              rp.theorem(1, functions, single, ranks)]

    def reject(bodies, proposals):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Narrower claims fail in the callee. Wider ones lose division or shift safety.
    for post in (rp.Span(2, 7), rp.Span(1, 6), rp.Span(0, 7), rp.Span(1, 8)):
        reject(functions, {**selected, count: replace(selected[count], post=post)})

    def mutate(dep, table, old, new, expected):
        assert source.count(old) == 1
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        plan = rp.propose(changed[dep], {}, {})
        assert plan.post == expected
        reject(changed, table)
        if expected is None:
            # Even with fresh edge facts, poison cannot promise a defined word.
            reject(changed, {dep: replace(plan, post=rp.WORD)})

    mutate(count, selected, "or i8 %low, 1", "or i8 %low, 0", None)
    mutate(count, selected, "i8 %positive, i1", "i8 poison, i1", None)
    mutate(count, selected, "i8 %x, 126", "i8 %x, 254", rp.Span(0, 7))
    mutate(zero, single, "i8 %small, i1 false", "i8 %small, i1 true", None)
    mutate(zero, single, "i8 %x, 15", "i8 %x, 16", rp.Span(3, 8))

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two leading-zero tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
