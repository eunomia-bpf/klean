"""Replay a strictly negative i16 arithmetic shift by counts 0..15.

The value is [-300,-45]. Arithmetic right shifts keep it negative:
the largest shift (15) yields -1 and the smallest (0) yields -300,
so the returned word is [65236,65535], never zero. The caller
divides by that word and branches on the quotient. A narrowed range
loses an endpoint, and allowing count 16 would widen the result to
[65236,65535] only if the shift were unmasked; masking the count to
15 is what keeps every count legal, so the count-16 variant is
rejected as a changed declaration.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "ashr_negative_i16.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    callee, caller = names["negative_shift_i16"], names["use_negative_shift_i16"]
    assert posts[callee] == rp.Span(65236, 65535)
    assert rp.infer(functions[caller]) is None
    selected = rp.dispatch(caller, functions, bindings, posts, plans)
    assert selected and selected[caller].dependencies == (callee,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Narrowing either endpoint drops a reachable return word.
    for forged in (rp.Span(65237, 65535), rp.Span(65236, 65534)):
        reject(functions, {**selected, callee: replace(selected[callee], post=forged)})

    # Allow count 16: the count mask is what keeps shifts legal.
    old, new = "and i16 %k, 15", "and i16 %k, 16"
    assert source.count(old) == 1
    changed = list(rp.extract.iter_functions(source.replace(old, new)))
    assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
    reject(changed, selected)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked a negative i16 shift summary and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
