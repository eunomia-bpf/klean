"""A false select ignores a poison true arm.

The defined false arm bounds the return to exactly 7. Swapping the arms
makes the poison arm selected, so the same summary is stale and must be
rejected by Reduced.checkTable.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "select_poison.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    index = next(i for i, fn in enumerate(functions) if fn["name"] == "select_false_poison")

    # The poison true arm is unselected, so the inferred return bound is exact.
    assert posts[index] == rp.Span(7, 7), posts[index]
    proposal = rp.propose(functions[index], {}, {})
    assert proposal is not None and proposal.post == rp.Span(7, 7), proposal
    # Preserve the return bound in the replayed row, including for a root.
    selected = {index: proposal}

    chunks = [rp.HEADER]
    chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))

    # Swapping the arms selects poison. The stale summary must be rejected.
    swapped = list(rp.extract.iter_functions(
        source.replace("select i1 false, i8 poison, i8 7", "select i1 false, i8 7, i8 poison")))
    assert rp.declaration(swapped[index]) != rp.declaration(functions[index])
    stale = rp.propose(swapped[index], {}, {})
    assert stale is None or stale.post in (None, rp.WORD), stale
    stale_index = len(chunks) - 1
    defs, refs = rp.table(stale_index, swapped, selected, ranks)
    chunks.append(defs + f"theorem cert_{stale_index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print("Checked false select with poison true arm and rejected swapped-arm table")


if __name__ == "__main__":
    main()
