"""Replay switch destinations excluded by selector bounds."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "switch_bounds.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]
    selected = {}
    for name in ("masked_switch", "negative_keys", "use_masked_divisor"):
        selected[name] = rp.dispatch(names[name], functions, bindings, posts, plans)
        assert selected[name], name
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected[name], ranks))
    accepted = len(chunks) - 1
    assert posts[names["masked_divisor"]] == rp.Span(7, 8)
    assert rp.infer(functions[names["widened_switch"]]) is None

    def reject(name, old, new):
        bodies = list(rp.extract.iter_functions(source.replace(old, new)))
        plan = selected[name]
        assert any(rp.declaration(bodies[i]) != rp.declaration(functions[i]) for i in plan)
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, plan, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # A wider mask reaches the default, and then the listed arm 9.
    reject("masked_switch", "and i8 %x, 3", "and i8 %x, 7")
    reject("use_masked_divisor", "and i8 3, %x", "and i8 7, %x")
    # Dropping a key or moving it reopens the default.
    reject("masked_switch", "i8 3, label %high", "i8 4, label %high")
    reject("negative_keys", "i8 -1, label %done", "i8 1, label %done")
    reject("negative_keys", "or i8 %x, -2", "or i8 %x, -4")
    # A key inside the bounds that names the poisoned arm is feasible.
    reject("masked_switch", "i8 2, label %high", "i8 2, label %trap")
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked {accepted} switch tables and rejected {len(chunks) - 1 - accepted} invalid tables")


if __name__ == "__main__":
    main()
