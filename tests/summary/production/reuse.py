"""Exercise the production sweep entry point on a slice of the real inventory."""
from hashlib import sha1, sha256
import json
import re
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "usecases/linux/scripts"), str(ROOT / "solver/flow")]
import sweep
import ssa
import dispatch
import reduced_product as rp

UNITS = {
    "mm_early_ioremap.c.ll": "early_ioremap_setup",
    "kernel_sched_build_utility.c.ll": "wait_bit_init",
    "arch_x86_boot_compressed_misc.c.ll": "xz_crc32_init",
}


def loop_mutation(fn, cuts, step):
    """The narrowed environment that every checker must reject on a loop."""
    encoded = rp.certificate(cuts)
    # Retain only the first back-edge value while retaining the same CFG.
    # Each checker must independently reject the narrowed environment.
    bad = dict(cuts)
    edge, = [k for k in bad if k[0] == k[1]]
    key, = bad[edge]
    span = bad[edge][key]
    bad[edge] = {key: rp.Span(span.lo, span.lo)}
    before, after = (rp.cutpoint(*edge, env[edge]) for env in (cuts, bad))
    invalid = rp.certificate(bad)
    assert invalid == encoded.replace(before, after) and invalid != encoded
    f = "fn_" + rp.extract.lean_symbol(fn["name"])
    negative = ssa.forward.HEADER + rp.declaration(fn) + "open Klean.Llvm.Reduced\n"
    negative += (f"theorem cert_0 : check {f} {invalid} = false ∧ "
                 f"checkPlan {f} (storePlan {invalid}) = false")
    rows = step["rows"].replace(before, after)
    assert rows != step["rows"]
    negative += f" ∧ Solver.Certificate.InductiveBound.check {f} {rows} {step['limit']} = false"
    negative += " := by decide +kernel\n"
    return negative, after, ["dispatch.selectors", "ssa.stores", "ssa.steps"]


def branch_sources(fn, cuts, step):
    """The positive batch and rejected mutation of one acyclic subject."""
    encoded = rp.certificate(cuts)
    f = "fn_" + rp.extract.lean_symbol(fn["name"])
    ns = "Solver.Certificate.InductiveBound"
    source = ssa.forward.HEADER + rp.declaration(fn)
    positive = (source + ssa.forward.statement(0, f, "Dispatch", dict(cuts=encoded))
                + rp.store_theorem(1, f, dict(cuts=encoded))
                + f"theorem cert_2 : ∀ x, Dispatch.entry {f} x → "
                  f"Solver.Certificate.LoopBound.Within {step['limit']} x := "
                  f"{ns}.atArity (rows := {step['rows']}) (by decide +kernel)\n")
    # Prefer a finite range to a defined but otherwise unrestricted word.
    choices = [(span.hi is None, edge, key) for edge, env in cuts.items() if edge[0]
               for key, span in env.items() if span.hi != span.lo]
    _, edge, key = min(choices)
    env = cuts[edge]
    lo = env[key].lo
    altered = {**env, key: rp.Span(lo, lo)}
    before, after = (rp.cutpoint(*edge, values) for values in (env, altered))
    invalid = rp.certificate({**cuts, edge: altered})
    rows = step["rows"].replace(before, after)
    assert encoded != invalid and rows != step["rows"]
    negative = (source + "open Klean.Llvm.Reduced\n"
                + f"theorem cert_0 : check {f} {invalid} = false ∧ "
                  f"checkPlan {f} (storePlan {invalid}) = false ∧ "
                  f"{ns}.checkAtArity {f} {rows} {step['limit']} = false := by decide +kernel\n")
    return positive, negative, after


def evidence(unit, fn):
    """Rebuild every Lean text of one subject from its definition, without Lean.

    The archive must equal this output, so the propositions the kernel checks
    are the generator's and never those read back from archived text.
    """
    count, cuts, step, product = project(fn, unit)
    consumers = ["dispatch.selectors", "ssa.stores", "ssa.steps"]
    if step["ranking"] == "acyclic":
        positive, negative, after = branch_sources(fn, cuts, step)
        batches = [(positive, 3)]
    else:
        plans = {ssa.LOOPS: step, "reduced_stores": rp.store_plan(fn, product)}
        code, total, _ = ssa.batch_source([(dict(name=fn["name"]), rp.emit(fn)[0], plans)])
        selected = dispatch.candidate(unit, fn, False, product)
        batches = [(code, total), (dispatch.certificates([selected]), 1)]
        negative, after, consumers = loop_mutation(fn, cuts, step)
    return dict(inferences=count, cuts=cuts, step=step,
                replay=[dict(lean=code, certificates=total, result="passed")
                        for code, total in batches],
                mutation=dict(cut=after, rejected=consumers, lean=negative, replay="passed"))


def check_unit(path, name):
    text = path.read_text()
    fn = next(fn for fn in rp.extract.iter_functions(text) if fn["name"] == name)
    unit = path.name
    digest = sha1(rp.extract.canon_fn(fn).encode()).hexdigest()[:16]
    inventory = dict(function_hashes={name + "@" + unit: digest}, functions_extracted=1)
    computed, consumers, replays = [], {}, []
    infer, candidate, store = rp.infer, dispatch.candidate, rp.store_plan
    loop, check = ssa.loop_step_plan, rp.cache.run_lean

    def inference(*args, **kwargs):
        cuts = infer(*args, **kwargs)
        computed.append(cuts)
        return cuts

    def selectors(unit, fn, twice, product):
        result = candidate(unit, fn, twice, product)
        consumers["dispatch.selectors"] = product, product.cuts, result[1]["cuts"]
        return result

    def stores(fn, product):
        result = store(fn, product)
        consumers["ssa.stores"] = product, product.cuts, result["cuts"]
        return result

    def step_plan(fn, product):
        result = loop(fn, product)
        consumers["ssa.steps"] = product, product.step_cuts, result["rows"]
        return result

    def audit(code, count, memory, libs=()):
        assert memory == 4096
        check(code, count, memory, libs)
        replays.append(dict(lean=code, certificates=count, result="passed"))

    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "ir").mkdir()
        # Retain the exact module layout, attributes, types and selected
        # definition. The inventory deliberately has one function per run.
        source = re.sub(r"^define [^\n]*?@([\w.$-]+)\(.*?^\}", lambda m:
                        m[0] if m[1] == name else "", text, flags=re.M | re.S)
        (work / "ir" / unit).write_text(source)
        with (patch.object(rp.cache, "MEMORY_MIB", 4096),
              patch.object(rp, "infer", inference),
              patch.object(dispatch, "candidate", selectors),
              patch.object(rp, "store_plan", stores),
              patch.object(ssa, "loop_step_plan", step_plan),
              patch.object(rp.cache, "run_lean", audit)):
            selectors_report, properties = sweep.replay_ssa(
                work, None, ROOT / "tests/extractor/preempt.toml", work / "lock", inventory, {unit: {}})
        summary = {"dispatch.selectors": selectors_report,
                   "ssa.stores": properties["defined_stores"]["reduced_product"],
                   "ssa.steps": properties["step_bounds"]["loops"]}
        assert all(v["tiers"]["ClosedForProperty"] == 1 for v in summary.values())
        step = json.loads((work / "loop-step-bounds.jsonl").read_text())
        assert step["ranking"] == "ascending"
        for receipt in ("dispatch", "reduced-stores"):
            assert json.loads((work / (receipt + ".jsonl")).read_text())["cuts"] == rp.certificate(computed[0])

    assert len(computed) == 1 and len(replays) == 2
    # What the production entry point checked is what the validator rebuilds.
    assert replays == evidence("linux/" + unit, fn)["replay"]
    product, cuts, encoded = consumers["dispatch.selectors"]
    assert consumers["ssa.stores"][2] is encoded
    assert cuts is computed[0] and cuts is product.step_cuts
    assert all(other is product and env is cuts for other, env, _ in consumers.values())
    assert consumers["ssa.steps"][2] == step["rows"]
    table = []
    for (pred, label), env in sorted(cuts.items()):
        cut = rp.cutpoint(pred, label, env)
        for _, _, proof in consumers.values():
            assert cut in proof
        table.append(dict(pred=pred, label=label, cut=cut,
                          id=sha256(cut.encode()).hexdigest(),
                          intervals={k: vars(v) for k, v in sorted(env.items())}))
    assert any(c["intervals"] for c in table)
    negative, after, rejected = loop_mutation(fn, computed[0], step)
    check(negative, 1, 4096)
    return dict(unit="linux/" + unit, name=name, ir_hash=digest, function=fn, inferences=len(computed),
                sameProduct=True, sameCutMap=True, identicalSelectorStoreEncoding=True,
                invariant=sha256(encoded.encode()).hexdigest(), cuts=table,
                consumers=list(consumers), sweep=summary, step=step, replay=replays,
                mutation=dict(cut=after, rejected=rejected, lean=negative, replay="passed"),
                residual=dict(selectors="selector definedness", stores="store payload definedness",
                              steps="singleton interval bands and edge credits"))


# For acyclic bodies, spend the exact longest remaining path at each cut.
# Use the same entry arity as dispatch and store verification.
BRANCHES = {
    "busybox/libbb_printable.c.ll": "visible",
    "linux/arch_x86_boot_compressed_misc.c.ll": "xz_dec_bcj_reset",
    "linux/arch_x86_mm_pat_memtype.c.ll": "memtype_reserve",
    "linux/drivers_tty_tty_buffer.c.ll": "tty_buffer_set_limit",
    "linux/fs_open.c.ll": "build_open_how",
    "linux/kernel_bpf_bpf_iter.c.ll": "bpf_iter_num_new",
    "linux/kernel_range.c.ll": "add_range",
    "linux/kernel_time_timer.c.ll": "calc_wheel_index",
    "musl/src_thread_pthread_attr_setstack.c.ll": "pthread_attr_setstack",
}


def fixtures():
    """The (unit, symbol) subjects published in reuse.json, in order."""
    return ([dict(unit="linux/" + unit, name=name) for unit, name in UNITS.items()]
            + [dict(unit=unit, name=name) for unit, name in BRANCHES.items()])


def priced(product):
    cuts = product.cuts
    ids = {edge: i for i, edge in enumerate(sorted(cuts))}
    graph = {l: rp.successors(body[-1]) for l, body in product.blocks.items()}
    assert not ssa.forward.cycles(graph)
    costs = {}

    def cost(label):
        if label not in costs:
            costs[label] = len(product.blocks[label]) + max(map(cost, graph[label]), default=0)
        return costs[label]

    rows = []
    for pred, label in ids:
        links = [ids.get((label, target), 0) for target in graph[label]]
        yes, no = (links + [0, 0])[:2]
        cut = rp.cutpoint(pred, label, cuts[pred, label])
        rows.append(f"⟨{cut}, {cost(label)}, {yes}, {no}, none⟩")
    return dict(limit=cost("entry"), rows="#[" + ", ".join(rows) + "]",
                ranking="acyclic", points=len(ids), entry="matching arity")


def project(fn, unit):
    # Count actual fixed-point calls, including any inside the projections.
    with patch.object(rp, "infer", wraps=rp.infer) as calls:
        product = rp.ReducedProduct(fn)
        _, selectors = dispatch.candidate(unit, fn, False, product)
        cuts = product.cuts
        stores = rp.store_plan(fn, product)
        step = ssa.loop_step_plan(fn, product) if ssa.forward.cyclic(fn) else priced(product)
        assert calls.call_count == 1 and product.cuts is cuts
        assert selectors["cuts"] is stores["cuts"] is product.encoded
        if step["ranking"] == "ascending":
            assert product.step_cuts is cuts
        for edge, env in cuts.items():
            assert rp.cutpoint(*edge, env) in step["rows"]
        return calls.call_count, cuts, step, product


def branch(unit, fn):
    name = fn["name"]
    count, cuts, step, _ = project(fn, unit)
    assert step["ranking"] == "acyclic"
    encoded = rp.certificate(cuts)
    positive, negative, after = branch_sources(fn, cuts, step)
    rp.cache.run_lean(positive, 3, 4096)
    rp.cache.run_lean(negative, 1, 4096)
    consumers = ["dispatch.selectors", "ssa.stores", "ssa.steps"]
    return dict(unit=unit, name=name, ir_hash=sha1(rp.extract.canon_fn(fn).encode()).hexdigest()[:16],
                function=fn, inferences=count, sameProduct=True, sameCutMap=True,
                identicalSelectorStoreEncoding=True, consumers=consumers, step=step,
                cuts=[dict(pred=p, label=l, cut=rp.cutpoint(p, l, env),
                           intervals={k: vars(v) for k, v in sorted(env.items())})
                      for (p, l), env in sorted(cuts.items())],
                invariant=sha256(encoded.encode()).hexdigest(),
                replay=[dict(lean=positive, certificates=3, result="passed")],
                mutation=dict(cut=after, rejected=consumers, lean=negative, replay="passed"))


if __name__ == "__main__":
    rows = []
    for unit, name in UNITS.items():
        print(name, flush=True)
        rows.append(check_unit(Path(sys.argv[1]) / "linux" / unit, name))
    for unit, name in BRANCHES.items():
        print(name, flush=True)
        text = (Path(sys.argv[1]) / unit).read_text()
        fn = next(fn for fn in rp.extract.iter_functions(text) if fn["name"] == name)
        rows.append(branch(unit, fn))
    assert [(r["unit"], r["name"]) for r in rows] == [
        (f["unit"], f["name"]) for f in fixtures()]
    (HERE / "reuse.json").write_text(json.dumps(rows, indent=2) + "\n")
