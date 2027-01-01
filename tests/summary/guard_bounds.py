"""Replay both outgoing bounds of unsigned SSA guards."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "guard_bounds.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def accept(name):
        root = names[name]
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        return selected

    def reject(selected, old=None, new=None):
        bodies = functions
        if old is not None:
            bodies = list(rp.extract.iter_functions(source.replace(old, new)))
            assert any(rp.declaration(bodies[i]) != rp.declaration(functions[i]) for i in selected)
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    local = accept("guarded_operations")
    cuts = local[names["guarded_operations"]].cuts
    assert cuts["entry", "shift"]["%n"] == rp.Span(0, 7)
    assert cuts["entry", "divide"]["%n"] == rp.Span(8, 15)
    reject(local, "ult i8 %n, 8", "ult i8 %n, 9")
    reject(local, "ult i8 %n, 8", "ult i8 %n, 0")

    # A single (predecessor, destination) cut must cover both outcomes.
    same_edge = source.replace("label %shift, label %divide", "label %divide, label %divide")
    shared = next(fn for fn in rp.extract.iter_functions(same_edge)
                  if fn["name"] == "guarded_operations")
    assert rp.infer(shared) is None
    reject(local, "label %shift, label %divide", "label %divide, label %divide")

    caller, callee = names["use_guarded_divisor"], names["guarded_divisor"]
    assert rp.infer(functions[caller]) is None
    selected = accept("use_guarded_divisor")
    assert selected[caller].dependencies == (callee,)
    assert posts[callee] == rp.Span(248, 255)
    assert selected[callee].cuts["entry", "keep"]["%d"] == rp.Span(248, 255)
    # Equality takes the false edge, so 248 cannot be dropped.
    reject({**selected, callee: replace(selected[callee], post=rp.Span(249, 255))})
    reject(selected, "ult i8 %d, -8", "ult i8 %d, -9")
    reject(selected, "[ 250, %fallback ]", "[ 0, %fallback ]")
    reject(selected, "br i1 %small, label %fallback", "br i1 %other, label %fallback")
    reject(selected, "br i1 %small, label %fallback",
           "%extra = freeze i8 %x\n  br i1 %small, label %fallback")
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two unsigned guard tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
