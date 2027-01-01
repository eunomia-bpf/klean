"""Replay unsigned saturated addition at the i16 ceiling across a call."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    # Unit check: any operand plus 65535 saturates to the i16 ceiling.
    ins = dict(op="call", callee="llvm.uadd.sat.i16")
    env = {"%x": rp.Span(0, 65536)}
    assert rp.evaluate(dict(ins, args=["%x", "65535"]), env, None, None, None, {}) == rp.Span(65535, 65535)
    assert rp.evaluate(dict(ins, args=["%x"]), env, None, None, None, {}) is None
    assert rp.evaluate(dict(ins, args=["poison", "65535"]), env, None, None, None, {}) is None

    path = HERE / "saturation_ceiling.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    callee, root = names["sat_ceiling"], names["use_sat_ceiling"]
    assert posts[callee] == rp.Span(65535, 65535)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (callee,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    def mutate(old, new, expected):
        assert source.count(old) == 1
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
        plan = rp.propose(changed[callee], {}, {})
        assert plan.post == expected
        reject(changed, selected)

    mutate("i16 65535", "i16 65534", rp.Span(65534, 65535))
    mutate("i16 %n, i16 65535", "i16 poison, i16 65535", None)
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked the i16 saturation ceiling and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
