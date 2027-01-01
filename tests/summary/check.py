"""Adversarial replay on the same emitted SSA as the forward solver."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    text = (HERE / "selectors.ll").read_text()
    functions = {f["name"]: f for f in rp.extract.iter_functions(text)}
    proofs = {k: rp.infer(v) for k, v in functions.items()}
    assert {n for n, p in proofs.items() if p is None} == {"unknown_shift", "poison_backedge"}
    chunks = [rp.HEADER]

    def reject(fn, cuts):
        index = len(chunks) - 1
        code = rp.declaration(fn)
        name = f"Negative{index}.fn_{rp.extract.lean_symbol(fn['name'])}"
        chunks.append(f"namespace Negative{index}\n{code}end Negative{index}\n"
                      f"theorem cert_{index} : Reduced.check {name} "
                      f"{rp.certificate(cuts)} = false := by decide +kernel\n")

    def mutated(old, new, name):
        fn = next(f for f in rp.extract.iter_functions(text.replace(old, new)) if f["name"] == name)
        assert rp.infer(fn) is None
        reject(fn, proofs[name])

    # Widening at a back edge must stabilize without dropping the induction bound.
    assert proofs["bounded_cycle"]["loop", "loop"]["%next"] == rp.Span(5, 15)
    loop = proofs["guarded_count"]
    assert loop["loop", "body"]["%i"] == rp.Span(0, 126)
    assert loop["body", "loop"]["%next"] == rp.Span(1, 127)
    missing = loop.copy()
    del missing["body", "loop"]
    reject(functions["guarded_count"], missing)
    forged = loop.copy()
    forged["body", "loop"] = {"%next": rp.Span(1, 126)}
    reject(functions["guarded_count"], forged)
    forged = proofs["masked_shift"].copy()
    forged["", "entry"] = {"%x": rp.WORD, "%n": rp.Span(0, 31)}
    reject(functions["masked_shift"], forged)
    mutated("ult i8 %i, 127", "ult i8 %i, 128", "guarded_count")
    mutated("and i32 %n, 31", "and i32 %n, 63", "masked_shift")
    mutated("and i8 %n, 15", "and i8 %n, 255", "extended_count")
    mutated("[ %a, %loop ]", "[ poison, %loop ]", "swap")
    mutated("br i1 %t,", "br i1 poison,", "baseline")
    reject(functions["unknown_shift"], proofs["masked_shift"])

    # Reading the just-written first phi here would miss the poison from
    # its old binding. A parallel swap must read both old bindings.
    bad = text.replace("[ 2, %entry ]", "[ poison, %entry ]")
    bad = bad.replace("icmp eq i32 %shifted, %a", "icmp eq i32 %shifted, 0")
    swap = next(f for f in rp.extract.iter_functions(bad) if f["name"] == "swap")
    assert rp.infer(swap) is None
    reject(swap, proofs["swap"])
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Rejected {len(chunks)-1} invalid certificates")


if __name__ == "__main__":
    main()
