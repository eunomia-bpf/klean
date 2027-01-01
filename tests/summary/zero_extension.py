"""Check zext nneg just below the source sign bit across an SSA call."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "zero_extension.ll"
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

    def accept(bodies, selected):
        chunks.append(rp.theorem(len(chunks) - 1, bodies, selected, ranks))

    root, dep = names["shift_below_sign"], names["below_sign"]
    assert posts[dep] == rp.Span(0, 126)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    accept(functions, selected)
    # A stale callee promise reaching the sign bit breaks nneg.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(0, 128))})
    for old, new, valid in [
        ("zext nneg i8 %z to i16", "zext i8 %z to i16", True),
        ("and i8 %x, 126", "and i8 %x, 255", False),
        ("and i8 %x, 126", "and i8 poison, 126", False),
    ]:
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep]) or old.startswith("zext")
        assert rp.declaration(changed[root]) != rp.declaration(functions[root]) or old.startswith("and")
        (accept if valid else reject)(changed, selected)
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked one zext nneg table, one nneg-free table and "
          f"rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
