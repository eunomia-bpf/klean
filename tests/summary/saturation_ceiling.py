"""Replay an always-saturating i16 addition summary into a nonzero divisor."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    ins = dict(op="call", callee="llvm.uadd.sat.i16")
    env = {"%a": rp.Span(32768, 65535), "%b": rp.Span(49152, 65535),
           "%top": rp.Span(65535, 65535), "%w": rp.WORD}
    ceil = rp.Span(65535, 65535)
    assert rp.evaluate(dict(ins, args=["%a", "%b"]), env, None, None, None, {}) == ceil
    assert rp.evaluate(dict(ins, args=["%top", "%w"]), env, None, None, None, {}) == ceil
    assert rp.evaluate(dict(ins, args=["%w", "%top"]), env, None, None, None, {}) == ceil
    # One word lower bound loses the saturation guarantee.
    assert rp.evaluate(dict(ins, args=["%w", "%a"]), env, None, None, None, {}) == rp.Span(32768, 65535)
    for args in (["%a"], ["%a", "%b", "%top"], ["poison", "%b"], ["%a", "poison"]):
        assert rp.evaluate(dict(ins, args=args), env, None, None, None, {}) is None

    path = HERE / "saturation_ceiling.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def reject(bodies, selected):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    def mutate(callee, selected, old, new, expected=None):
        assert source.count(old) == 1, old
        changed = source.replace(old, new)
        bodies = list(rp.extract.iter_functions(changed))
        idx = names[callee]
        assert rp.declaration(bodies[idx]) != rp.declaration(functions[idx])
        plan = rp.propose(bodies[idx], {}, {})
        assert plan.post == expected, (plan.post, expected)
        reject(bodies, selected)
        if expected is None:
            # Poison defeats even an arbitrary defined-word promise.
            reject(bodies, {idx: replace(plans[idx], post=rp.WORD)})

    for callee, caller in (("ceiling_sum", "use_ceiling_sum"),
                            ("fixed_ceiling", "use_fixed_ceiling")):
        dep, root = names[callee], names[caller]
        assert posts[dep] == ceil, (callee, posts[dep])
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,), callee
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        # A lower result is not proven at the return; a wider one is stale.
        for post in (rp.Span(0, 65534), rp.Span(0, 65535)):
            reject(functions, {**selected, dep: replace(selected[dep], post=post)})

        if callee == "ceiling_sum":
            # Dropping either mask lets the lower bound fall below saturation.
            mutate(callee, selected, "or i16 %x, -32768", "or i16 %x, 0",
                   rp.Span(49152, 65535))
            mutate(callee, selected, "or i16 %y, -16384", "or i16 %y, 0",
                   rp.Span(32768, 65535))
            mutate(callee, selected, "i16 %a, i16 %b", "i16 poison, i16 %b")
            mutate(callee, selected, "i16 %a, i16 %b", "i16 %a, i16 poison")
        else:
            mutate(callee, selected, "or i16 %x, -1", "and i16 %x, -1", rp.Span(0, 65535))
            mutate(callee, selected, "i16 %top, i16 %y", "i16 poison, i16 %y")
            mutate(callee, selected, "i16 %top, i16 %y", "i16 %top, i16 poison")
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two saturation-ceiling tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
