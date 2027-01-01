"""Freeze preserves a bounded shift count across a call summary.

The callee masks its argument to 0..15 and freezes the result, so the
caller shift selector is certified. Changing the mask to 31 makes the
same narrow summary stale and it must be rejected. Freezing poison
still yields a defined word, but with no bound, so the narrow summary
and the caller selector must be rejected there too.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "freeze_count.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    caller, callee = names["use_frozen_count"], names["frozen_count"]

    assert posts[callee] == rp.Span(0, 15), posts[callee]
    assert rp.infer(functions[caller]) is None
    selected = rp.dispatch(caller, functions, bindings, posts, plans)
    assert selected and selected[caller].dependencies == (callee,)

    chunks = [rp.HEADER]
    chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))

    def reject(bodies, proposal, old=None, new=None):
        if old is not None:
            bodies = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(bodies[callee]) != rp.declaration(functions[callee])
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposal, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # A stale table for the wider mask is rejected.
    reject(functions, {**selected, callee: replace(selected[callee], post=rp.Span(0, 15))},
           "and i32 %n, 15", "and i32 %n, 31")
    # Poison still freezes to a defined word, so the callee still has a
    # summary, but it is unbounded and the narrow bound is stale.
    poisoned = list(rp.extract.iter_functions(
        source.replace("and i32 %n, 15", "and i32 poison, 15")))
    assert rp.declaration(poisoned[callee]) != rp.declaration(functions[callee])
    frozen_poison = rp.propose(poisoned[callee], {}, {})
    assert frozen_poison is not None
    assert frozen_poison.post in (None, rp.WORD), frozen_poison.post
    reject(poisoned, {**selected, callee: replace(selected[callee], post=rp.Span(0, 15))},
           None, None)
    # Fresh search with the unknown count cannot certify the selector.
    assert rp.infer(functions[caller]) is None
    unknown = rp.dispatch(caller, functions, bindings, {callee: rp.WORD}, plans)
    assert not unknown or unknown[caller].dependencies != (callee,)
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked frozen-count table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
