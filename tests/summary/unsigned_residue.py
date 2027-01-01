"""Unsigned i16 remainder below a variable divisor, as a returning SSA value.

Dividend [1, 15] is strictly below every divisor in [16, 31], so `urem`
returns the dividend unchanged: both endpoints survive and the result is
nonzero, so a caller may use it as a shift count and as a division
divisor. Replay checks forged bounds, equality, zero divisors and poison.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "unsigned_residue.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    root, dep = names["use_residue"], names["residue"]
    assert posts[dep] == rp.Span(1, 15), posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, plans_):
        index = len(chunks) - 1
        defs, rows = rp.table(index, bodies, plans_, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(rows)}] "
                      "= false := by decide +kernel\n")

    # Each forged promise fails either at the callee return or at the caller.
    for post in (rp.Span(2, 15), rp.Span(1, 14), rp.Span(1, 16),
                 rp.Span(0, 15), rp.Span(0, 16)):
        reject(functions, {**selected, dep: replace(selected[dep], post=post)})

    def mutate(old, new, expected):
        assert source.count(old) == 1
        text = source.replace(old, new)
        changed = list(rp.extract.iter_functions(text))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        assert rp.propose(changed[dep], {}, {}).post == expected
        reject(changed, selected)
        if expected is None:
            # Undefined results defeat even a defined-word promise.
            reject(changed, {dep: replace(plans[dep], post=rp.WORD)})
        return changed

    # A zero divisor can make the result undefined.
    mutate("add nuw nsw i16 %ymask, 16", "add nuw nsw i16 %ymask, 0", None)
    # Lowering the divisor offset admits equality, so the remainder can be
    # zero and the stale positive promise fails.
    changed = mutate("add nuw nsw i16 %ymask, 16", "add nuw nsw i16 %ymask, 15",
                     rp.Span(0, 15))
    # Raising the dividend offset admits equality with the smallest divisor.
    mutate("add nuw nsw i16 %xmask, 1", "add nuw nsw i16 %xmask, 2", rp.Span(0, 16))
    mutate("add nuw nsw i16 %xmask, 1", "add nuw nsw i16 %xmask, poison", None)
    mutate("and i16 %y, 15", "and i16 poison, 15", None)

    # With the lowered divisor the fresh summary admits zero, so a caller
    # dividing by the remainder gets no credit at all.
    fresh_posts, fresh_plans, _ = rp.analyze(changed, bindings, graph)
    assert fresh_posts[dep] == rp.Span(0, 15)
    assert rp.dispatch(root, changed, bindings, fresh_posts, fresh_plans) is None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked an unsigned residue table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
