"""Sign-extension across the source sign bit on emitted SSA.

The callee clamps its i8 input to [126, 129], straddling the sign bit:
126 and 127 are non-negative while 128 and 129 are negative. Sign
extending to i16 reaches both the low word and the high word, so the
full inferred extent is the whole i16 word. A zero-extended table
(126..129) drops the negative half and a negative-only table
(65408..65409) drops the positive half; both must be rejected.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "sign_crossing.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    root, dep = names["test_cross_sign"], names["cross_sign"]
    assert posts[dep] == rp.WORD, posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Zero-extended upper endpoint: keeps 126..129, drops the high word.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(126, 129))})
    # Negative-only lower endpoint: keeps the high word only.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(65408, 65409))})
    # A poison source invalidates even the full-word table.
    changed = list(rp.extract.iter_functions(source.replace("sext i8 %v to i16",
                                                            "sext i8 poison to i16")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    reject(changed, selected)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked one sign-crossing table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
