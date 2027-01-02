"""Replay an exact i16 zero dividend over a non-singleton divisor interval.

The callee returns 0 for every divisor in [2,9], so the caller shifts
1 by 0+15 and compares against 32768. The test is independent of any
solver change: it uses only the existing reduced-product replay.

Stale tables are rejected after introducing a zero divisor, an inexact
dividend, or a poison operand, and after narrowing the callee post.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "exact_zero_i16.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    callee, caller = names["exact_zero_i16"], names["use_exact_zero_i16"]
    assert posts[callee] == rp.Span(0, 0)
    assert rp.infer(functions[caller]) is None
    selected = rp.dispatch(caller, functions, bindings, posts, plans)
    assert selected and set(selected[caller].dependencies) == {callee}
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Narrowing the callee post would drop the only reachable return word.
    for forged in (rp.Span(1, 1), rp.Span(0, 1)):
        reject(functions, {**selected, callee: replace(selected[callee], post=forged)})

    # Zero divisor, inexact dividend, poison dividend, poison divisor.
    original = "udiv exact i16 0, %den"
    for mutated in ("udiv exact i16 0, 0", "udiv exact i16 1, %den",
                    "udiv exact i16 poison, %den", "udiv exact i16 0, poison"):
        assert source.count(original) == 1
        changed = list(rp.extract.iter_functions(source.replace(original, mutated)))
        assert any(rp.declaration(changed[i]) != rp.declaration(functions[i]) for i in selected)
        reject(changed, selected)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked an exact i16 zero-dividend summary and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
