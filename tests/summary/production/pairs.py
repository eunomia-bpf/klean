"""Rebuild and replay the cyclic call proofs against the input IR."""
from hashlib import sha1, sha256
import json
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "usecases/linux/scripts"), str(ROOT / "solver/flow")]
import callees
import forward
import reduced_product as rp
import ssa
from cycles import candidate, pricing


def function(ir, unit, name, plan):
    text = (ir / unit).read_text()
    linkage = callees.linkage(text)[name]
    assert linkage != "weak"
    functions = rp.extract.iter_functions(text, expand_addresses=plan.get("explicitAddresses", False))
    fn = next(v for v in functions if v["name"] == name)
    if plan.get("byteLoops"):
        fn = rp.byte_loops(fn)
    code = rp.declaration(fn).removesuffix("\n")
    assert not rp.extract.has_extram(code) and not rp.extract.unresolved(code)
    key = sha1(rp.extract.canon_fn(fn).encode()).hexdigest()[:16]
    return fn, code, dict(unit=unit, name=name, ir_hash=key, linkage=linkage,
                          ssa_sha256=sha256(code.encode()).hexdigest())


def bindings(ir, build):
    # Flat names in the Linux subset are relative to source/build.
    entries = callees.linked_units(build)
    linked = {"linux/" + src.split("/kernel/linux/")[-1].split("/kernel/build-minimal/")[-1]
              .replace("/", "_") + ".ll" for src in entries}
    providers = {}
    for unit, path in rp.cache.inputs(ir / "linux", None):
        key = "linux/" + unit
        if key in linked:
            for name, kind in callees.linkage(path.read_text()).items():
                if kind == "strong":
                    providers.setdefault(name, []).append(key)
    return linked, providers


def pair(ir, bindings, fixture):
    linked, providers = bindings
    unit, name, form, targets, sample = fixture
    options = (dict(byteLoops=True, explicitAddresses=True) if form == "expandedBytes"
               else {form: True} if form else {})
    fn, src, caller = function(ir, unit, name, options)
    exclude = rp.extract.repeated_returns((ir / unit).read_text())
    item = candidate(unit, fn, exclude, None, 0) or candidate(unit, fn, exclude, None, 0, offset=ssa.offset_plan)
    if not item:
        item = candidate(unit, fn, exclude, None, 0, offset=pricing.offset)
    assert item[0] == src
    plan = item[1]["plans"]["CallerBound"]
    plan.update(options)
    assert not plan.get("returning") and callees.step_calls(fn) is None
    f = "fn_" + rp.extract.lean_symbol(name)
    code = forward.HEADER + src + "\n"
    code += (ssa.offset_certificate(0, f, plan, caller=True) if "flow" in plan
             else forward.statement(0, f, "CallerBound", plan))
    bodies, symbols, costs, proofs = {}, [], [], []
    for target in targets:
        leaf, dst, identity = function(ir, *target, {})
        if unit != identity["unit"]:
            assert identity["linkage"] == "strong"
            assert {unit, identity["unit"]} <= linked
            identity["strongProviders"] = providers[identity["name"]]
            assert identity["strongProviders"] == [identity["unit"]]
        blocks = dict(leaf["blocks"])
        graph = {l: forward.edges(b[-1]) for l, b in blocks.items()}
        entry = forward.linear_bound(leaf, blocks, graph, acyclic=True)
        if not entry:
            entry = ssa.offset_plan(leaf) or pricing.offset(leaf)
        costs.append(entry["limit"])
        symbols.append("fn_" + rp.extract.lean_symbol(leaf["name"]))
        rule = "Solver.Certificate.InductiveBound.Linear"
        facts = ""
        if "flow" in entry:
            rule += ".Offset"
            facts = f" (facts := {entry['flow']})"
        proofs.append(f"({rule}.directEntry (a := {entry['rows']}){facts} (by decide +kernel))")
        code += dst + "\n"
        bodies[leaf["name"]] = dict(identity, returnType=leaf["ret"], plan=entry)

    graph = {l: forward.edges(b[-1]) for l, b in fn["blocks"]}
    cyclic = set().union(*forward.cycles(graph))
    sites = []
    pointer = False
    for label, body in fn["blocks"]:
        for i, ins in enumerate(body):
            if ins["op"] != "call" or "checked" in ins or forward.intrinsic(ins):
                continue
            target = bodies[ins["callee"]]
            transport = "discard word"
            if ins.get("result"):
                if target["returnType"] == "ptr":
                    marker = re.escape(ins["result"]) + r" = .*call .*ptr @" + re.escape(ins["callee"]) + r"\("
                    assert any(re.match(marker, line.strip()) for line in fn["body"])
                    assert len(targets) == 1
                    pointer = True
                    transport = "pointer via 64-bit reply"
                else:
                    assert ins.get("ret_ty") == target["returnType"]
                    transport = ins["ret_ty"]
            sites.append(dict(label=label, index=i, cyclic=label in cyclic, target=target["name"],
                              result=ins.get("result"), arguments=ins["args"],
                              transport=transport))
    assert cyclic
    in_cycle = any(s["cyclic"] and s["target"] == targets[0][1] for s in sites)
    assert {s["target"] for s in sites} == bodies.keys()
    limit = plan["limit"] * (max(costs) + 2)
    ns = "Solver.Certificate.LoopBound.Direct"
    if pointer:
        code += (HERE / "PointerCall.lean.in").read_text()
        ns = "PointerCall"
    params = f"(cost := {costs[0]})"
    if len(costs) == 2:
        ns += ".Pair"
        params = f"(u := {costs[0]}) (v := {costs[1]})"
    checks = "(by decide +kernel) " * (1 + len(costs))
    code += (f"theorem cert_1 : {ns}.Verified {f} {' '.join(symbols)} {limit} := "
             f"{ns}.verified {params} cert_0 {checks}{' '.join(proofs)}\n")
    witness = None
    if sample:
        label, seed, args, load, steps, word = sample
        site = next(s for s in sites if s["label"] == label and s["target"] == targets[0][1])
        assert site["cyclic"] == in_cycle
        result = site["result"]
        dest = f'(some "{result[1:]}")' if result else "none"
        cut = f'(Sample.site {f} "{label}" "{targets[0][1]}" {seed})'
        term = f"{symbols[0]} {cut} {args} {load} {steps} {word} {dest}"
        code += (HERE / "Trace.lean").read_text().split("\n", 1)[1]
        code += f"\ntheorem cert_2 : Sample.Played {term} := Sample.played (by decide +kernel)\n"
        witness = dict(start="cyclic call site" if in_cycle else "acyclic call site", label=label, registerSeed=seed,
                       calleeArgs=args, loadReply=load, calleeSteps=steps, returnedWord=word,
                       destination=result, resumedSteps=1, total=steps+3)
    count = 2 + int(bool(sample))
    if name in STARTS:
        load_reply = load
        inputs, load, before = STARTS[name]
        reached = f'(Sample.reached {f} {inputs} {load} {before} "{label}")'
        code += (f"theorem cert_3 : Sample.Played {term.replace(cut, reached)} := "
                 "Sample.played (by decide +kernel)\n")
        length = before + steps + 3
        code += f"""
theorem cert_4 : ∃ x, Klean.Llvm.Effect.enter {f} {inputs} Sample.base = some x ∧
    Solver.Certificate.LoopBound.Direct.Prefix {symbols[0]} x {length} ∧ {length} ≤ {limit} := by
  obtain ⟨x, enter, prefixPath⟩ := Sample.fromEntry (caller := {f}) (leaf := {symbols[0]})
    (inputs := {inputs}) (load := {load}) (n := {before}) (label := "{label}")
    (args := {args}) (v := {load_reply}) (m := {steps}) (w := {word}) (dst := {dest})
    (by decide +kernel)
  obtain ⟨y, eq, bound⟩ := cert_1.2.2.2 {inputs} Sample.base
  cases Option.some.inj (enter.symm.trans eq)
  exact ⟨x, enter, prefixPath, bound _ prefixPath⟩
"""
        witness["fromEntry"] = dict(inputs=inputs, loadReply=load, beforeCall=before, total=length)
        code += (f"theorem cert_5 : Sample.Matched {symbols[0]} {reached} {args} := "
                 "Sample.matched (by decide +kernel)\n")
        witness["fromEntry"]["matchedArguments"] = True
        count += 3
        if name in FINISH:
            rest, answer = FINISH[name]
            code += (f"theorem cert_6 : Sample.Completed {f} {symbols[0]} {inputs} {load} "
                     f'{before} "{label}" {args} {load_reply} {steps} {word} {rest} {answer} {limit} := '
                     "Sample.completed cert_1 cert_5 (by decide +kernel)\n")
            witness["completed"] = dict(resumedSteps=rest, returnedWord=answer,
                                        total=before + steps + 2 + rest)
            count += 1
    if name == "prandom_bytes_state":
        # One 32-byte request, including seven traversals of the back edge.
        inputs, visits, gap, tail = [1 << 64, 2 << 64, 32], 8, 7, 3
        code += (HERE / "Rounds.lean.in").read_text()
        code += (f"\ntheorem cert_{count} : Sample.Repeated {f} {symbols[0]}\n"
                 f'    {inputs} ⟨"{label}", {args}, {load_reply}, {steps}, {word}, {gap}⟩\n'
                 f"    {before} {visits} {tail} 0 {limit} := Sample.repeated cert_1 (by decide +kernel)\n")
        count += 1
        prefixes = [before + i * (steps + 2 + gap) for i in range(1, visits + 1)]
        witness["repeated"] = dict(inputs=inputs, prefixes=prefixes, resumedPerVisit=gap,
                                   finalSteps=tail, total=prefixes[-1] + tail, returnedWord=0)
    rp.cache.run_lean(code, count, 4096)
    return dict(caller=caller, cyclicSite=in_cycle, targets=list(bodies.values()), sites=sites, callerPlan=plan,
                limit=limit, witness=witness, lean=code, certificates=count, replay="passed")


def main(ir, build):
    index = bindings(ir, build)
    results = []
    for fixture in CASES:
        print(fixture[1], flush=True)
        results.append(pair(ir, index, fixture))
    assert sum(r["cyclicSite"] and bool(r["witness"]) for r in results) >= 22
    (HERE / "pairs.json").write_text(json.dumps(results, indent=2) + "\n")


STARTS = {
    "__uuid_parse": ([1 << 64] * 3, 45, 605),
    "tty_value_to_baud": ([0], 0, 5),
    "prandom_bytes_state": ([1 << 64, 1 << 64, 4], 0, 4),
    "find_equiv_id": ([1 << 64, 0], 0, 1),
    "con_is_bound": ([1 << 64], 0, 3),
    "xattr_resolve_name": ([1 << 64, 1 << 64], 0, 5),
    "hash": ([1 << 64, 1 << 64, 1, 1], 0, 6),
    "check_cb_pad": ([1 << 64, 0], 1, 15),
    "find_good_pkt_pointers": ([1 << 64, 1 << 64, 0, 0], 0, 4),
}

FINISH = {
    "tty_value_to_baud": (4, 0),
    "prandom_bytes_state": (10, 0),
    "find_equiv_id": (9, 0),
    "xattr_resolve_name": (4, 18446744073709551521),
    "hash": (6, 0),
    "check_cb_pad": (11, 0),
}

CASES = [
    ('busybox/libbb_process_escape_sequence.c.ll', 'strcpy_and_process_escape_sequences', 'explicitAddresses',
     [('busybox/libbb_process_escape_sequence.c.ll', 'bb_process_escape_sequence')],
     None),
    ('busybox/libbb_speed_table.c.ll', 'tty_value_to_baud', None,
     [('busybox/libbb_speed_table.c.ll', 'tty_baud_to_value')],
     ('do.body', 18446744073709551616, [0], 0, 14, 0)),
    ('linux/arch_x86_events_intel_ds.c.ll', 'intel_pmu_pebs_late_setup', None,
     [('linux/arch_x86_events_core.c.ll', 'is_x86_event')],
     None),
    ('linux/arch_x86_lib_insn.c.ll', 'insn_get_prefixes', None,
     [('linux/arch_x86_lib_inat.c.ll', 'inat_get_opcode_attribute')],
     ('99', 18446744073709551616, [0], 0, 4, 0)),
    ('linux/drivers_cpufreq_freq_table.c.ll', 'cpufreq_frequency_table_cpuinfo', None,
     [('linux/drivers_cpufreq_cpufreq.c.ll', 'cpufreq_boost_enabled')],
     None),
    ('linux/drivers_tty_vt_vt.c.ll', 'vc_uniscr_copy_line', 'byteLoops',
     [('linux/drivers_tty_vt_consolemap.c.ll', 'inverse_translate')],
     ('46', 18446744073709551616, [18446744073709551616, 0, 0], 0, 9, 0)),
    ('linux/fs_filesystems.c.ll', 'find_filesystem', None,
     [('linux/lib_string.c.ll', 'strncmp')],
     ('10', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 4, 0)),
    ('linux/fs_proc_generic.c.ll', 'pde_subdir_find', None,
     [('linux/lib_string.c.ll', 'memcmp')],
     ('17', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 9, 0)),
    ('linux/fs_proc_generic.c.ll', 'pde_subdir_after', None,
     [('linux/lib_string.c.ll', 'memcmp')],
     ('18', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 9, 0)),
    ('linux/kernel_bpf_bpf_lru_list.c.ll', '__bpf_lru_list_rotate', None,
     [('linux/kernel_bpf_bpf_lru_list.c.ll', '__bpf_lru_node_move')],
     ('17', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 255, 5, 0)),
    ('linux/kernel_bpf_equation_join.c.ll', 'find_sum_part', None,
     [('linux/kernel_bpf_equation_join.c.ll', 'translate_expr')],
     ('60', 18446744073709551616, [18446744073709551616, 0, 18446744073709551616], 0, 5, 1)),
    ('linux/kernel_bpf_fixups.c.ll', 'bpf_mark_may_goto_nops', None,
     [('linux/kernel_bpf_verifier.c.ll', 'bpf_is_may_goto_insn')],
     ('45', 18446744073709551616, [18446744073709551616], 0, 5, 0)),
    ('linux/kernel_bpf_flow.c.ll', 'bpf_flow_drop_guards', None,
     [('linux/kernel_bpf_loops.c.ll', 'bpf_loop_at_index')],
     None),
    ('linux/kernel_bpf_pads.c.ll', 'bpf_pads_conflict', None,
     [('linux/kernel_bpf_pads.c.ll', 'bpf_pad_must_unwind')],
     ('15', 18446744073709551616, [18446744073709551616, 18446744073709551616], 0, 11, 1)),
    ('linux/kernel_bpf_trampoline.c.ll', 'init_trampolines', 'byteLoops',
     [('linux/kernel_locking_mutex.c.ll', 'mutex_init_generic')],
     ('1', 18446744073709551616, [18446744073709551616], 0, 8, 0)),
    ('linux/lib_maple_tree.c.ll', 'mas_wr_store_type', None,
     [('linux/lib_maple_tree.c.ll', 'mas_wr_walk_descend')],
     None),
    ('linux/lib_maple_tree.c.ll', 'mas_wr_walk_index', None,
     [('linux/lib_maple_tree.c.ll', 'mas_wr_walk_descend')],
     None),
    ('linux/lib_random32.c.ll', 'prandom_bytes_state', None,
     [('linux/lib_random32.c.ll', 'prandom_u32_state')],
     ('5', 18446744073709551616, [18446744073709551616], 0, 38, 0)),
    ('linux/lib_uuid.c.ll', '__uuid_parse', None,
     [('linux/lib_hexdump.c.ll', 'hex_to_bin')],
     ('26', 18446744073709551616, [45], 0, 18, 4294967295)),
    ('linux/mm_memblock.c.ll', '__next_mem_range_rev', None,
     [('linux/mm_memblock.c.ll', 'should_skip_region')],
     ('32', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 5, 0)),
    ('linux/fs_xattr.c.ll', 'xattr_supports_user_prefix', None,
     [('linux/lib_string.c.ll', 'strncmp'), ('linux/fs_bad_inode.c.ll', 'is_bad_inode')],
     ('26', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 4, 0)),
    ('linux/arch_x86_kernel_cpu_microcode_amd.c.ll', 'find_equiv_id', None,
     [('linux/arch_x86_lib_cpu.c.ll', 'x86_family')],
     ('entry', 18446744073709551616, [0], 0, 8, 0)),
    ('linux/drivers_base_cacheinfo.c.ll', 'get_cpu_cacheinfo_id', None,
     [('linux/kernel_cpu.c.ll', 'lockdep_assert_cpus_held')],
     ('entry', 18446744073709551616, [], 0, 1, 0)),
    ('linux/drivers_tty_vt_vt.c.ll', 'con_is_bound', None,
     [('linux/kernel_printk_printk.c.ll', 'is_console_locked')],
     ('4', 18446744073709551616, [], 0, 3, 0)),
    ('linux/fs_proc_proc_sysctl.c.ll', 'erase_header', None,
     [('linux/lib_rbtree.c.ll', 'rb_erase')],
     ('10', 18446744073709551616, [18446744073709551616, 18446744073709551616], 0, 19, 0)),
    ('linux/fs_xattr.c.ll', 'xattr_resolve_name', None,
     [('linux/fs_bad_inode.c.ll', 'is_bad_inode')],
     ('7', 18446744073709551616, [18446744073709551616], 0, 4, 0)),
    ('linux/kernel_bpf_bloom_filter.c.ll', 'hash', None,
     [('linux/kernel_bpf_bloom_filter.c.ll', 'jhash')],
     ('98', 18446744073709551616, [18446744073709551616, 1, 1], 0, 41, 1657627059)),
    ('linux/kernel_bpf_verifier.c.ll', 'get_max_map_key', None,
     [('linux/kernel_bpf_cnum.c.ll', 'cnum64_umax')],
     ('77', 18446744073709551616, [0, 0], 0, 2, 0)),
    ('linux/kernel_bpf_verifier.c.ll', 'check_cb_pad', None,
     [('linux/arch_x86_net_bpf_jit_comp.c.ll', 'bpf_jit_supports_unwind')],
     ('17', 18446744073709551616, [], 0, 1, 1)),
    ('linux/kernel_bpf_verifier.c.ll', 'find_good_pkt_pointers', None,
     [('linux/kernel_bpf_cnum.c.ll', 'cnum64_umax')],
     ('entry', 18446744073709551616, [0, 0], 0, 2, 0)),
    ('linux/mm_slub.c.ll', '__kmem_obj_info', None,
     [('linux/lib_stackdepot.c.ll', 'stack_depot_fetch')],
     ('107', 18446744073709551616, [0, 18446744073709551616], 0, 5, 0)),
    ('linux/kernel_bpf_btf.c.ll', 'btf_ctx_arg_offset', None,
     [('linux/kernel_bpf_btf.c.ll', '__btf_resolve_size')],
     ('37', 18446744073709551616, [18446744073709551616, 18446744073709551616, 18446744073709551616, 18446744073709551616, 18446744073709551616, 18446744073709551616, 18446744073709551616], 0, 16, 18446744073709551594)),
    ('busybox/libbb_percent_decode.c.ll', 'percent_decode_in_place', 'explicitAddresses',
     [('busybox/libbb_percent_decode.c.ll', 'hex_to_bin')],
     ('if.end11', 18446744073709551616, [0], 0, 12, 4294967295)),
    ('linux/kernel_bpf_pads.c.ll', 'bpf_pad_insns_before', None,
     [('linux/kernel_bpf_pads.c.ll', 'set_insns'), ('linux/kernel_bpf_pads.c.ll', 'clear_insns')],
     ('97', 18446744073709551616, [18446744073709551616, 0, 18446744073709551616], 0, 15, 0)),
    ('linux/kernel_bpf_pads.c.ll', 'bpf_pad_insns_after', 'expandedBytes',
     [('linux/kernel_bpf_pads.c.ll', 'clear_insns'), ('linux/kernel_bpf_pads.c.ll', 'set_insns')],
     ('24', 18446744073709551616, [18446744073709551616, 0, 18446744073709551616, 0, 18446744073709551616], 0, 7, 4294967295)),
    ('linux/kernel_bpf_verifier.c.ll', 'leave_loops', 'explicitAddresses',
     [('linux/kernel_bpf_flow.c.ll', 'bpf_flow_put_header_state')],
     ('8', 18446744073709551616, [18446744073709551616], 0, 5, 0)),
    ('linux/kernel_bpf_verifier.c.ll', 'leave_callback', 'explicitAddresses',
     [('linux/kernel_bpf_flow.c.ll', 'bpf_flow_put_header_state')],
     ('19', 18446744073709551616, [18446744073709551616], 0, 5, 0)),
    ('linux/kernel_events_core.c.ll', 'perf_event_set_state', None,
     [('linux/kernel_events_core.c.ll', 'perf_event_update_time')],
     None),
    ('linux/kernel_resource.c.ll', '__insert_resource', 'explicitAddresses',
     [('linux/kernel_resource.c.ll', '__request_resource')],
     ('4', 18446744073709551616, [18446744073709551616, 18446744073709551616], 0, 26, 0)),
    ('linux/kernel_sched_build_policy.c.ll', 'pick_next_pushable_dl_task', None,
     [('linux/lib_rbtree.c.ll', 'rb_next')],
     None),
    ('linux/mm_memblock.c.ll', '__next_mem_range', 'explicitAddresses',
     [('linux/mm_memblock.c.ll', 'should_skip_region')],
     ('22', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 5, 0)),
]


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
