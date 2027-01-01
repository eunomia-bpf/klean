"""Replay fixed-count funnels across SSA calls and challenge the return bounds."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def check_transfer():
    # The high operand crosses the byte boundary. Its raw prefix cannot be used.
    env = {"%a": rp.Span(255, 256), "%b": rp.Span(1, 6), "%n": rp.Span(2, 3)}
    for op in ("fshl", "fshr"):
        def shift(*args):
            ins = dict(op="call", callee=f"llvm.{op}.i8", args=args)
            return rp.evaluate(ins, env, None, None, None, {})

        assert shift("%a", "%b") is None
        assert shift("%a", "%b", "0", "0") is None
        assert shift("%a", "%b", "%n") == rp.Span(0, 252 if op == "fshl" else 224)
        # Endpoints 1 and 6 give 64 and 128. Interior values 4 and 3 give 0 and 192.
        amount = "6" if op == "fshl" else "2"
        assert shift("%b", "0", amount) == rp.Span(0, 192)
        for n in ("0", "8", "256"):
            expected = rp.Span(0, 255) if op == "fshl" else env["%b"]
            assert shift("%a", "%b", n) == expected
        for n in ("2", "10", "-6"):
            expected = rp.Span(0, 252) if op == "fshl" else rp.Span(0, 193)
            assert shift("%a", "%b", n) == expected


def main():
    check_transfer()
    path = HERE / "funnel.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def reject(bodies, proposals):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    for direction, lo, width in (("left", 2, 8), ("right", 8, 16)):
        dep, root = names[direction + "_count"], names["use_" + direction]
        assert posts[dep] == rp.Span(lo, width - 1)
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        # Narrowing loses a return. Widening can lose division or shift safety.
        for post in (rp.Span(lo + 1, width - 1), rp.Span(lo, width - 2),
                     rp.Span(0, width - 1), rp.Span(lo, width)):
            reject(functions, {**selected, dep: replace(selected[dep], post=post)})

    dep = names["left_count"]
    for old, new in (("i8 %hi,", "i8 poison,"), ("i8 %lo,", "i8 poison,"),
                     ("i8 %amount)", "i8 poison)"), ("i8 %b, i8 0)", "i8 poison, i8 0)")):
        # Even a zero shift needs a defined discarded operand.
        assert source.count(old) == 1
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        plan = rp.propose(changed[dep], {}, {})
        assert plan.post is None
        reject(changed, {dep: replace(plan, post=rp.WORD)})

    # A defined variable count still permits a word, but invalidates the old interval.
    changed = list(rp.extract.iter_functions(source.replace("i8 %amount)", "i8 %a)")))
    plan = rp.propose(changed[dep], {}, {})
    assert plan.post == rp.Span(0, 255)
    chunks.append(rp.theorem(len(chunks) - 1, changed, {dep: plan}, ranks))
    reject(changed, {dep: plans[dep]})
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked three funnel tables and rejected {len(chunks) - 4} invalid tables")


if __name__ == "__main__":
    main()
