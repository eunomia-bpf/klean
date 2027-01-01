"""Discovery cannot promise a defined cttz.i16 result on zero when the
zero-poison flag is set; Lean rejects a forged defined return. The same
range is defined with the flag disabled."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def count(span, flag):
    ins = dict(op="call", callee="llvm.cttz.i16", args=["%x", flag])
    return rp.evaluate(ins, {"%x": span}, None, None, None, {})


def main():
    # Direct evaluation: a zero-containing range is poison with the flag on,
    # defined ([0, 16]) with it off; a nonzero range is the same either way.
    assert count(rp.Span(0, 3), "true") is None
    assert count(rp.Span(0, 3), "false") == rp.Span(0, 16)
    assert count(rp.Span(0, 0), "true") is None
    assert count(rp.Span(1, 3), "true") == rp.Span(0, 1)
    assert count(rp.Span(1, 3), "false") == rp.Span(0, 1)

    path = HERE / "trailing_zero_poison.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    poisoned, defined = names["poisoned_trailing"], names["defined_trailing"]
    assert posts[poisoned] is None
    assert posts[defined] == rp.Span(0, 16)

    single = {defined: plans[defined]}
    chunks = [rp.HEADER, rp.theorem(0, functions, single, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # A forged defined return for the poisoned function is rejected, both
    # with the discovered plan and with a hand-widened WORD claim.
    plan = rp.propose(functions[poisoned], {}, {})
    assert plan.post is None
    reject(functions, {poisoned: replace(plan, post=rp.WORD)})
    reject(functions, {poisoned: replace(plan, post=rp.Span(0, 16))})
    # Narrowing the defined postcondition loses an actual result.
    reject(functions, {defined: replace(plans[defined], post=rp.Span(0, 15))})

    # Contrast: flipping only the flag on the defined function poisons it.
    changed = list(rp.extract.iter_functions(
        source.replace("i16 %x, i1 false", "i16 %x, i1 true")))
    assert rp.declaration(changed[defined]) != rp.declaration(functions[defined])
    assert rp.propose(changed[defined], {}, {}).post is None
    reject(changed, single)
    reject(changed, {defined: replace(plans[defined], post=rp.WORD)})

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked one defined trailing-zero table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
