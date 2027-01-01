"""Signed maximum over a negative span, in its unsigned encoding.

The masked offset becomes [-8,-1] = [248,255] and clamping below at minus
four returns [-4,-1] = [252,255]. Replay the call table, reject stale
tables, and check the encoding of every signed maximum on small words.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def signed_values(span, width):
    sign = 1 << (width - 1)
    hi = (1 << width) - 1 if span.hi is None else span.hi
    return [v - 2 * sign if v >= sign else v for v in range(span.lo, hi + 1)]


def evaluate_smax(width, span, c):
    ins = dict(op="call", callee=f"llvm.smax.i{width}", args=["%x", str(c)])
    return rp.evaluate(ins, {"%x": span}, None, None, None, {})


def check_bounds():
    # Soundness on every signed span against every signed constant, and
    # exactness while the operand lies on one side of the sign bit.
    for width in range(2, 6):
        modulus = 1 << width
        sign = modulus // 2
        for lo in range(modulus):
            for hi in range(lo, modulus):
                for c in range(modulus):
                    results = [max(x, y) % modulus
                               for x in signed_values(rp.Span(lo, hi), width)
                               for y in signed_values(rp.Span(c, c), width)]
                    actual = evaluate_smax(width, rp.Span(lo, hi), c)
                    assert actual is not None, (width, lo, hi, c)
                    top = modulus - 1 if actual.hi is None else actual.hi
                    assert all(actual.lo <= r <= top for r in results), \
                        (width, lo, hi, c, actual)
                    if lo < sign <= hi:
                        continue
                    assert actual == rp.Span(min(results), max(results)), \
                        (width, lo, hi, c, actual)

    # Negative source spans at practical widths keep their upper half.
    for width in (8, 32):
        sign = 1 << (width - 1)
        modulus = 1 << width
        assert evaluate_smax(width, rp.Span(modulus - 8, modulus - 1), -4) == \
            rp.Span(modulus - 4, modulus - 1)
        assert evaluate_smax(width, rp.Span(modulus - 1, modulus - 1), -sign) == \
            rp.Span(modulus - 1, modulus - 1)
        assert evaluate_smax(width, rp.Span(0, sign - 1), -4) == rp.Span(0, sign - 1)


def main():
    check_bounds()
    path = HERE / "negative_max.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def verdict(bodies, selected, expected):
        index = len(chunks) - 1
        defs, rows = rp.table(index, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(rows)}] "
                      f"= {str(expected).lower()} := by decide +kernel\n")

    def reject(bodies, selected):
        verdict(bodies, selected, False)

    callee, caller = names["negative_clamp"], names["use_negative_clamp"]
    assert posts[callee] == rp.Span(252, 255), posts[callee]
    assert rp.infer(functions[caller]) is None
    selected = rp.dispatch(caller, functions, bindings, posts, plans)
    assert selected and selected[caller].dependencies == (callee,)
    chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
    # A tighter promise misses one end of the clamped range.
    for forged in (rp.Span(253, 255), rp.Span(252, 254)):
        reject(functions, {**selected, callee: replace(selected[callee], post=forged)})

    # Clamp mutations: a wider clamp leaves the old table stale and is
    # rejected; a narrower one still satisfies the old table and is
    # accepted with its own tighter post.
    for new, expected, stale in (
            ("i8 %neg, i8 -3", rp.Span(253, 255), False),
            ("i8 %neg, i8 -16", rp.Span(248, 255), True),
            ("i8 %neg, i8 4", rp.Span(4, 4), True)):
        old = "i8 %neg, i8 -4"
        assert source.count(old) == 1
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
        assert rp.propose(changed[callee], {}, {}).post == expected
        verdict(changed, selected, not stale)
        proposal = {**selected, callee: replace(selected[callee], post=expected)}
        if stale:
            reject(changed, proposal)
        else:
            chunks.append(rp.theorem(len(chunks) - 1, changed, proposal, ranks))

    poisoned = list(rp.extract.iter_functions(
        source.replace("i8 %neg, i8 -4", "i8 poison, i8 -4")))
    assert rp.declaration(poisoned[callee]) != rp.declaration(functions[callee])
    assert rp.propose(poisoned[callee], {}, {}).post is None
    reject(poisoned, {**selected, callee: replace(selected[callee], post=rp.WORD)})

    # A crossing operand keeps the whole word for signed max against a
    # negative floor, since half its words exceed the floor.
    crossing = names["crossing_max"]
    assert posts[crossing] == rp.Span(0, 255), posts[crossing]
    single = {crossing: plans[crossing]}
    chunks.append(rp.theorem(len(chunks) - 1, functions, single, ranks))
    onepost = {crossing: replace(plans[crossing], post=rp.Span(252, 254))}
    reject(functions, onepost)
    # Swapping to unsigned max drops the negative words, so the signed
    # table no longer covers, while the unsigned post is accepted.
    changed = list(rp.extract.iter_functions(
        source.replace("@llvm.smax.i8(i8 %span", "@llvm.umax.i8(i8 %span")))
    assert rp.declaration(changed[crossing]) != rp.declaration(functions[crossing])
    assert rp.propose(changed[crossing], {}, {}).post == rp.Span(252, 255)
    reject(changed, onepost)
    chunks.append(rp.theorem(len(chunks) - 1, changed,
                             {crossing: replace(plans[crossing], post=rp.Span(252, 255))}, ranks))
    reject(changed, {crossing: replace(plans[crossing], post=rp.Span(253, 255))})

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked negative signed max and crossing tables, {len(chunks) - 1} certificates")


if __name__ == "__main__":
    main()
