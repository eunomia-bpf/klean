"""Replay reversed bit masks through divisors in returning SSA calls."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def evaluate(name, span, *args):
    ins = dict(op="call", callee=f"llvm.{name}", args=args)
    return rp.evaluate(ins, {"%x": span}, None, None, None, {})


def check_intervals():
    # For [1, 4], reversing the endpoints misses the interior maximum at 3.
    # Check containment against the exact hull for every interval up to i8.
    for w in range(1, 9):
        values = [sum(((x >> i) & 1) << (w - 1 - i) for i in range(w))
                  for x in range(1 << w)]
        for lo, first in enumerate(values):
            low = high = first
            for hi in range(lo, len(values)):
                low, high = min(low, values[hi]), max(high, values[hi])
                result = evaluate(f"bitreverse.i{w}", rp.Span(lo, hi), "%x")
                assert 0 <= result.lo <= low <= high <= result.hi < 1 << w
                if lo == hi:
                    assert result == rp.Span(first, first)

    assert evaluate("bswap.i16", rp.Span(254, 257), "%x") == rp.Span(0, 0xff01)
    assert evaluate("bswap.i32", rp.WORD, "66051") == rp.Span(0x03020100, 0x03020100)
    assert evaluate("bswap.i24", rp.WORD, "%x") is None
    for name, limit in (("bitreverse.i8", 255), ("bswap.i16", 65535)):
        assert evaluate(name, rp.Span(limit, limit + 1), "%x") == rp.Span(0, limit)
        for args in ((), ("%x", "%x"), ("poison",)):
            assert evaluate(name, rp.WORD, *args) is None


def main():
    check_intervals()
    path = HERE / "reversal.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    assert plans[names["swap_prefix"]].cuts["entry", "swap"]["%tag"] == rp.Span(256, 511)
    chunks = [rp.HEADER]

    def reject(bodies, proposals):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    for name, width, upper in (("reverse", 8, 253), ("swap", 16, 0xff01)):
        dep, root = names[name + "_prefix"], names["use_" + name]
        assert posts[dep] == rp.Span(1, upper)
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))

        # Narrowing excludes real results. Widening to zero breaks the caller.
        for post in (rp.Span(2, upper), rp.Span(1, upper - 1), rp.Span(0, upper)):
            reject(functions, {**selected, dep: replace(selected[dep], post=post)})

        poison = source.replace(f"i{width} %tag)", f"i{width} poison)")
        changed = list(rp.extract.iter_functions(poison))
        proposal = rp.propose(changed[dep], {}, {})
        assert proposal.post is None
        reject(changed, {dep: replace(proposal, post=rp.WORD)})

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two reversal tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
