"""Adversarial replay on the same emitted SSA as the forward solver."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import forward
import reduced_product as rp


def loop_bounds():
    text = (HERE / "loops.ll").read_text()
    batch = []
    for fn in rp.extract.iter_functions(text):
        assert "StepBound" not in forward.solve(fn)
        batch.append((rp.declaration(fn), dict(name=fn["name"], plans=forward.search(fn, loop_visits=16))))
    proposed = forward.loop_bounds(batch)
    limits = {row["name"]: row["plans"]["StepBound"]["limit"] for _, row in proposed
              if "StepBound" in row["plans"]}
    assert limits == {"choose_trip_count": 15, "rotate_switch": 10, "copy_twice": 14, "skip_cycle": 2}
    # Losing the bound must not discard an independently checked selector.
    assert any(row["name"] == "optional_spin" and "Dispatch" in row["plans"] for _, row in proposed)
    ns = "Solver.Certificate.LoopBound"
    checks = []
    chunks = [forward.HEADER]
    for definition, row in batch:
        chunks.append(definition)
        name = row["name"]
        fn = f"fn_{name}"
        if name in limits:
            checks.append(forward.statement(len(checks), fn, "StepBound", row["plans"]["StepBound"]))
            checks.append(f"theorem cert_{len(checks)} : {ns}.bound {fn} 16 ≠ some {limits[name]-1} "
                          ":= by decide +kernel\n")
        else:
            checks.append(f"theorem cert_{len(checks)} : {ns}.bound {fn} 16 = none := by decide +kernel\n")

    # The first arm finishes in three visits. The other arm is still pending.
    checks.append(f"theorem cert_{len(checks)} : {ns}.bound fn_choose_trip_count 3 = none "
                  ":= by decide +kernel\n")
    for i, (name, old, new) in enumerate([
            ("choose_trip_count", "sub nuw i8 %i, 1", "sub nuw i8 %i, 0"),
            ("rotate_switch", "i8 2, label %done", "i8 4, label %done"),
            ("copy_twice", "icmp ult i32 %next, 2", "icmp ult i32 %x, 2"),
            ("skip_cycle", "br i1 false", "br i1 true"),
            ("copy_twice", "load i32, ptr %src", "call i32 @unknown(ptr %src)")]):
        assert old in text
        changed = next(f for f in rp.extract.iter_functions(text.replace(old, new)) if f["name"] == name)
        chunks.append(f"namespace Changed{i}\n{rp.declaration(changed)}end Changed{i}\n")
        checks.append(f"theorem cert_{len(checks)} : {ns}.bound Changed{i}.fn_{name} 16 = none "
                      ":= by decide +kernel\n")
    rp.cache.run_lean("".join(chunks + checks), len(checks), rp.cache.MEMORY_MIB)
    print(f"Checked {len(limits)} loop bounds and {len(checks) - len(limits)} negative cases")


def main():
    loop_bounds()
    text = (HERE / "selectors.ll").read_text()
    functions = {f["name"]: f for f in rp.extract.iter_functions(text)}
    proofs = {k: rp.infer(v) for k, v in functions.items()}
    assert {n for n, p in proofs.items() if p is None} == {"unknown_shift", "poison_backedge"}
    chunks = [rp.HEADER]

    def replay(fn, cuts, expected):
        index = len(chunks) - 1
        code = rp.declaration(fn)
        name = f"Replay{index}.fn_{rp.extract.lean_symbol(fn['name'])}"
        chunks.append(f"namespace Replay{index}\n{code}end Replay{index}\n"
                      f"theorem cert_{index} : Reduced.check {name} "
                      f"{rp.certificate(cuts)} = {str(expected).lower()} := by decide +kernel\n")

    def reject(fn, cuts):
        replay(fn, cuts, False)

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
    mutated("or disjoint i8 4, %field", "or disjoint i8 8, %field", "packed_divisor")
    mutated("or disjoint i8 4, %field", "or disjoint i8 4, poison", "packed_divisor")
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
    rejected = len(chunks) - 1
    # With overlap, plain OR still supplies a defined word.
    assert rp.binary("or", {}, 8, rp.Span(8, 11), rp.Span(8, 8)) == rp.WORD
    plain = text.replace("or disjoint i8 4, %field", "or i8 4, %field")
    assert plain != text
    for source in (text, plain):
        fn = next(f for f in rp.extract.iter_functions(source) if f["name"] == "packed_divisor")
        cuts = rp.infer(fn)
        assert cuts is not None
        replay(fn, cuts, True)
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked both OR forms and rejected {rejected} invalid certificates")


def pointers():
    """Replay the extracted comparisons, including the branches that consume them."""
    chunks = [rp.HEADER]
    checks = []

    def branch(name, params, comparison, layout=""):
        fn, = rp.extract.iter_functions(f"""{layout}
@g = global i8 0
@h = global i8 0
define i32 @{name}({params}) {{
entry:
  %c = icmp {comparison}
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 0
}}
""")
        return fn

    def compare(name, params, comparison):
        fn = branch(name, params, comparison)
        chunks.append(rp.declaration(fn))
        cuts = rp.infer(fn)
        assert cuts is not None
        checks.append(f"Reduced.check fn_{name} {rp.certificate(cuts)} = true")
        return rp.certificate(cuts)

    null_cuts = compare("isnull", "ptr %p", "eq ptr %p, null")
    compare("equal", "ptr %p, ptr %q", "eq ptr %p, %q")
    compare("different", "ptr %p, ptr %q", "ne ptr %p, %q")
    compare("global", "", "eq ptr @g, null")
    compare("globals", "", "eq ptr @g, @h")
    compare("less", "ptr %p, ptr %q", "ult ptr %p, %q")
    compare("signedLess", "ptr %p", "slt ptr %p, null")
    compare("literal", "ptr %p", "eq ptr %p, inttoptr (i32 -1 to ptr)")
    compare("space", "ptr addrspace(3) %p", "eq ptr addrspace(3) %p, null")
    compare("narrow", "i32 %x", "eq i32 %x, 0")
    compare("wide", "i64 %x", "eq i64 %x, 0")
    checks.extend([
        'Dispatch.check fn_isnull [("entry", ["p"])] false = true',
        'Dispatch.check fn_global [] false = true',
        'runEntry fn_isnull 4 [0] = some 1',
        'runEntry fn_isnull 4 [0xffff888100000000] = some 0',
        'runEntry fn_isnull 4 [ptrOf 7 0] = some 0',
        'runEntry fn_isnull 4 [ptrOf 7 0x100000000] = some 0',
        'runEntry fn_equal 4 [ptrOf 7 16, ptrOf 9 16] = some 0',
        'runEntry fn_equal 4 [ptrOf 7 16, ptrOf 7 16] = some 1',
        'runEntry fn_different 4 [ptrOf 7 0, ptrOf 9 0] = some 1',
        'runEntry fn_different 4 [ptrOf 7 0, ptrOf 7 0] = some 0',
        'runEntry fn_global 4 [] = some 0',
        'runEntry fn_global 4 [] {mem := Mem.empty, globalAddr := fun _ => 0} = some 1',
        'runEntry fn_globals 4 [] = some 0',
        'runEntry fn_globals 4 [] {mem := Mem.empty, globalAddr := fun _ => ptrOf 8 0} = some 1',
        'runEntry fn_less 4 [ptrOf 7 0, ptrOf 7 0x100000000] = some 1',
        'runEntry fn_signedLess 4 [0xffff888100000000] = some 1',
        'runEntry fn_literal 4 [0xffffffff] = some 1',
        'runEntry fn_space 4 [ptrOf 5 0] = some 0',
        'runEntry fn_narrow 4 [0x100000000] = some 1',
        'runEntry fn_wide 4 [ptrOf 7 0] = some 1',
    ])
    for bit in (0, 1):
        checks.append('runEntry fn_less 4 [ptrOf 7 16, ptrOf 9 16] '
                      f'{{mem := Mem.empty, ptrOrder := fun _ _ _ => {str(bool(bit)).lower()}}} = some {bit}')
    for name, expression in (("badLeft", "eq ptr poison, null"), ("badRight", "ne ptr null, poison")):
        fn = branch(name, "", expression)
        assert rp.infer(fn) is None
        chunks.append(rp.declaration(fn))
        checks.append(f"runEntry fn_{name} 4 [] = none")
    assert rp.read({}, "@g", 64) == rp.WORD
    for fn in (branch("unsupported", "ptr %p", "eq ptr %p, getelementptr (i8, ptr @g, i64 8)"),
               branch("layout", "ptr %p", "eq ptr %p, null", 'target datalayout = "e-p:32:32"'),
               branch("nonintegral", "ptr addrspace(3) %p", "eq ptr addrspace(3) %p, null",
                      'target datalayout = "e-p:64:64-ni:3"')):
        assert rp.infer(fn) is None and "Instr.extram" in rp.declaration(fn)
        chunks.append(rp.declaration(fn))
        checks.append(f"Reduced.check fn_{fn['name']} {null_cuts} = false")
        checks.append(f"runEntry fn_{fn['name']} 4 [0] = none")
    for i, test in enumerate(checks):
        chunks.append(f"theorem cert_{i} : {test} := by decide +kernel\n")
    rp.cache.run_lean("".join(chunks), len(checks), rp.cache.MEMORY_MIB)
    print(f"Checked {len(checks)} comparison regressions")


def choices():
    path = HERE / "choices.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    assert posts[names["fixed_address"]] == rp.Span(7, 7)
    assert posts[names["choose_address"]] == rp.Span(3, 7)
    cases = [rp.HEADER, *(rp.declaration(fn) for fn in functions)]
    checks = [
        "runEntry fn_select_address 4 [1] = some 0",
        "runEntry fn_select_address 4 [0] = some 1",
        "runEntry fn_phi_address 4 [1] = some 1",
        "runEntry fn_phi_address 4 [0] = some 0",
        "runEntry fn_fixed_address 4 [] = some 7",
        "runEntry fn_known_arm 4 [32] = some 1",
    ]
    # Nested array types and quoted predecessor names must not swallow
    # the other alternative. Unsupported addresses remain unproved.
    phi = rp.extract.parse_one_insn(
        '%v = phi ptr [ getelementptr ([4 x i8], ptr @g, i64 1), %a ], '
        '[ inttoptr (i32 -1 to ptr), %"label,other" ]')
    assert phi["incoming"] == [("poison", "%a"), ("4294967295", '%"label,other"')]
    abi = rp.extract.DataLayout('target datalayout = "e-p:64:64-ni:3"', {})
    bad = rp.extract.parse_one_insn(
        "ret ptr addrspace(3) inttoptr (i64 9 to ptr addrspace(3))", abi=abi)
    assert bad["v"] == "poison"

    # These literals also cross typed uses outside comparisons.
    for name, expr, expected in [
        ("freeze_ptr", "freeze ptr inttoptr (i8 -1 to ptr)", "some 255"),
        ("cast_ptr", "ptrtoint ptr inttoptr (i64 4294967296 to ptr) to i64", "some 4294967296"),
        ("gep_ptr", "getelementptr i8, ptr inttoptr (i64 9 to ptr), i64 0", "some 9"),
        ("true_arm", "select i1 true, ptr inttoptr (i8 7 to ptr), ptr poison", "some 7"),
        ("unsupported", "select i1 true, ptr getelementptr ([4 x i8], ptr @g, i64 1), ptr null", "none"),
    ]:
        ty = "i64" if expr.startswith("ptrtoint") else "ptr"
        fn, = rp.extract.iter_functions(f"""target datalayout = "e-p:64:64"
@g = global [4 x i8] zeroinitializer
define {ty} @{name}() {{
entry:
  %v = {expr}
  ret {ty} %v
}}
""")
        cases.append(rp.declaration(fn))
        checks.append(f"runEntry fn_{name} 3 [] = {expected}")
        if name == "true_arm":
            assert rp.propose(fn, {}, {}).post == rp.Span(7, 7)
    for i, prop in enumerate(checks):
        cases.append(f"theorem cert_{i} : {prop} := by decide +kernel\n")
    rp.cache.run_lean("".join(cases), len(checks), rp.cache.MEMORY_MIB)

    chunks = [rp.HEADER]
    for name, changes in [
        ("select_address", [("e-p:64:64", "e-p:32:32"),
                            ("i1 %pick, ptr inttoptr", "i1 poison, ptr inttoptr")]),
        ("phi_address", [("inttoptr (i32 -1 to ptr)", "poison")]),
        ("known_arm", [("and i1 false, false", "and i1 true, true")]),
        ("choose_count_in_block", [("i64 63", "i64 64"), ("i64 63", "i64 poison")]),
        ("use_choice", [("i8 3", "i8 0"), ("freeze ptr %p", "freeze ptr poison"),
                        ("18446744073709551623", "18446744073709551680")]),
    ]:
        selected = rp.dispatch(names[name], functions, bindings, posts, plans)
        assert selected
        chunks.append(rp.theorem(len(chunks)-1, functions, selected, ranks))
        for old, new in changes:
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            j = len(chunks)-1
            defs, refs = rp.table(j, changed, selected, ranks)
            chunks.append(defs + f"theorem cert_{j} : Reduced.checkTable [{', '.join(refs)}] "
                          "= false := by decide +kernel\n")
    rp.cache.run_lean("".join(chunks), len(chunks)-1, rp.cache.MEMORY_MIB)
    print(f"Checked {len(checks)} concrete choices and {len(chunks)-1} certificate cases")


def calls():
    path = HERE / "calls.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    assert posts[names["choose_count"]] == rp.Span(0, 15)
    assert posts[names["divisor"]] == rp.Span(2, 9)
    assert ranks[names["even_step"]] == ranks[names["odd_step"]]
    assert ranks[names["bounded"]] < ranks[names["choose_count"]]
    assert posts[names["nonzero_address"]] == rp.Span(1, 32)
    for name in ("divisor", "untrusted_response", "stack_read", "constant_read"):
        assert rp.dispatch(names[name], functions, bindings, posts, plans) is None
    chunks = [rp.HEADER]
    rejected = 0

    def replay(name, *mutations):
        nonlocal rejected
        index = len(chunks) - 1
        root = names[name]
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected
        original = rp.theorem(index, functions, selected, ranks)
        chunks.append(original)
        for old, new in mutations:
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            # Replay exactly the old proposals against the changed bodies.
            # Recomputing the cutpoints could hide a stale summary.
            j = len(chunks) - 1
            defs, refs = rp.table(j, changed, selected, ranks)
            assert any(rp.declaration(functions[i]) != rp.declaration(changed[i]) for i in selected)
            rows = ", ".join(refs)
            chunks.append(defs + f"theorem cert_{j} : Reduced.checkTable [{rows}] = false "
                          ":= by decide +kernel\n")
            rejected += 1

    replay("use_count", ("and i32 %x, 15", "and i32 %x, 31"),
           ("i32 1, %k", "i32 65536, %k"),
           ("sdiv i32 %shift, -3", "sdiv i32 %shift, -1"))
    replay("recursive_client", ("ret i32 0", "ret i32 poison"))
    replay("use_divisor", ("ret i32 9", "ret i32 0"),
           ("udiv i32", "udiv exact i32"))
    replay("use_address", ("i64 %base, 1", "i64 %base, 0"), ("i64 64, %offset", "i64 62, %offset"))
    replay("unused_response", ("i32 %v, 2", "i32 %v, 1073741824"),
           ("@llvm.umin.i32(i32 %x", "@llvm.umin.i32(i32 poison"))
    root = names["packed_count"]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (names["bounded"],)
    # Both endpoints 1 and 16 miss bit 3, but the interior value 8 sets it.
    # Bit 6 is disjoint, but the resulting shift always exceeds the width.
    replay("packed_count", ("or disjoint i32 %field, 32", "or disjoint i32 %field, 8"),
           ("or disjoint i32 %field, 32", "or disjoint i32 %field, 64"),
           ("and i32 %x, 15", "and i32 %x, 31"))
    rp.cache.run_lean("".join(chunks), len(chunks)-1, rp.cache.MEMORY_MIB)
    print(f"Checked six call certificates and rejected {rejected} mutations")


if __name__ == "__main__":
    main()
    pointers()
    choices()
    calls()
