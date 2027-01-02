"""Replay checked arithmetic at a branch and through a returning call."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "overflow_pair.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["wrapped_product"], names["use_product"]
    plan = plans[dep]
    assert plan.cuts["entry", "multiply"] == {"%x": rp.WORD, "%y": rp.WORD}
    assert plan.cuts["multiply", "wrap"]["%low"] == rp.Span(0, 255)
    assert posts[dep] == rp.Span(0, 255) and rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, {dep: plan}, ranks),
              rp.theorem(1, functions, selected, ranks)]

    def reject(bodies, proposals):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # 255 * 2 wraps to 254 and takes the overflow edge.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(0, 253))})

    # Check every signedness and operation on the extracted bodies.
    for op in ("sadd", "uadd", "ssub", "usub", "smul"):
        changed = list(rp.extract.iter_functions(source.replace("umul.", op + ".")))
        assert rp.propose(changed[dep], {}, {}) == plan
        chunks.append(rp.theorem(len(chunks) - 1, changed, {dep: plan}, ranks))

    def mutate(old, new):
        assert source.count(old) == 1
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        assert rp.infer(changed[dep]) is None
        # Rebuild all edges, even when a new block separates the projections.
        fresh = rp.propose(changed[dep], {}, {}, selectors=False)
        reject(changed, {dep: replace(fresh, post=None)})

    # Neither poison nor an intervening instruction may justify the selector.
    operands = "overflow.i8(i8 %x, i8 %y)"
    mutate(operands, "overflow.i8(i8 poison, i8 %y)")
    mutate(operands, "overflow.i8(i8 %x, i8 poison)")
    # At x = 127 this register carries poison into the checked operation.
    call = "%pair = call { i8, i1 } @llvm.umul.with." + operands
    mutate(call, "%risky = add nsw i8 %x, 1\n  " + call.replace("%x", "%risky"))
    mutate("%overflow =", "%extra = add i8 %x, 1\n  %overflow =")
    # Since #1186 a general extractvalue is an arbitrary value but keeps
    # the pair source, so it no longer ends the projection run. A
    # non-extractvalue instruction does: freeze clears the pair source
    # and the following projection is unproven.
    mutate("%overflow =", "%extra = freeze i8 %x\n  %overflow =")

    # A member-form extractvalue (no `idx`, e.g. from zeroinitializer)
    # lowers to Instr.extractvalue and likewise keeps the pair source,
    # so the following idx-form projections still certify (#1239).
    member = list(rp.extract.iter_functions(
        source.replace("  %low = extractvalue { i8, i1 } %pair, 0",
                       "  %extra = extractvalue { i8, i8 } zeroinitializer, 0\n"
                       "  %low = extractvalue { i8, i1 } %pair, 0")))
    assert rp.propose(member[dep], {}, {}) == plan
    chunks.append(rp.theorem(len(chunks) - 1, member, {dep: plan}, ranks))
    mutate("%overflow =", "br label %next\nnext:\n  %overflow =")
    mutate("%overflow =", "%second = call { i8, i1 } @llvm.umul.with.overflow.i8(i8 %x, i8 %y)\n"
                         "  %overflow =")
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print("Checked both overflow projections, a returning call and eight invalid tables")


if __name__ == "__main__":
    main()
