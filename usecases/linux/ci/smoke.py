"""Exercise the Linux fixtures using Clang, Python and optionally Lean."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
import compare
import verify
from cross_config import idr, percpu, profiles, replay, trylock
import kernel_extract


def check_sequence(directory):
    # Dry-run the build commands without a kernel checkout or network access.
    root = directory / "fresh"
    profiles = verify.PROFILES
    with patch.object(verify, "run") as run, patch.object(verify, "check_source"):
        builds = verify.build_profiles(root, profiles, 2)
        for index, (name, build) in enumerate(zip(profiles, builds, strict=True)):
            assert build == (root / "linux", root / "build", name)
            commands = [call.args for call in run.call_args_list]
            fetches = [cmd for cmd in commands if "fetch" in cmd]
            if index == 0:
                assert len(fetches) == 1 and fetches[0][-1] == verify.PIN["commit"]
            else:
                assert not fetches
            targets = [cmd[-1] for cmd in commands if cmd[0] == "make"]
            assert targets == (["mrproper"] if index else []) + [
                "tinyconfig", "olddefconfig", "bzImage"
            ]
            merge = root / "linux/scripts/kconfig/merge_config.sh"
            assert (merge, "-m", ".config", *verify.profile_fragments(name)) in commands
            assert commands[-1][-2:] == ("-d", root / "build")
            run.reset_mock()
        with unittest.TestCase().assertRaisesRegex(ValueError, "new directory"):
            next(verify.build_profiles(root, profiles, 2))
        run.assert_not_called()


def check_profiles(directory, lean):
    reports = []
    header = directory / "include/generated/autoconf.h"
    header.parent.mkdir(parents=True)
    config = directory / ".config"
    checks = unittest.TestCase()
    for profile in compare.ORDER:
        options = {}
        for path in verify.profile_fragments(profile):
            options.update(verify.settings(path))
        if profile != "bpf-seccomp-net":
            del options["CONFIG_SECCOMP_FILTER"]
        options.setdefault("CONFIG_BPF", "y")
        options.setdefault("CONFIG_NR_CPUS", "1" if options["CONFIG_SMP"] == "n" else "2")
        options = {k: v for k, v in options.items() if v != "n"}
        config.write_text("".join(f"{k}={v}\n" for k, v in options.items())
                          + 'CONFIG_TEST=m\nCONFIG_LABEL="test build"\nCONFIG_SIZE=10\n')
        header.write_text("".join(f"#define {k} {1 if v == 'y' else v}\n"
                                  for k, v in options.items())
                          + '#define CONFIG_TEST_MODULE 1\n#define CONFIG_LABEL "test build"\n'
                          + '#define CONFIG_SIZE 10\n')
        assert verify.check_config(directory, profile)["profile"] == profile
        selected = profiles.selectors(options)
        command = ["clang", "-O2", "-include", str(header),
                   "-include", str(profiles.header(directory, selected)), "-c", "-o", "locks.o",
                   str(replay.HERE / "locks.c")]
        report = replay.extract(directory, options, command)
        functions = {fn["name"]: fn for fn in
                     kernel_extract.iter_functions((directory / "locks.ll").read_text())}
        check_trylock(functions, report)
        overlays = verify.PIN["combinations"].get(profile, [profile])
        check_percpu(functions, report, "up" not in overlays)
        assert report["bpf_syscall"] == ("no-bpf" not in overlays)
        reports.append(dict(profile=profile, selectors=selected, locks=report))
        expected = {"raw_sleep": ["raw"]}
        missing = {}
        rt = "preempt-rt" in overlays
        if rt:
            expected.update(raw_then_spin=["raw"], irq_then_spin=["irq"],
                            raw_irqsave_then_spin=["raw", "irq"],
                            spin_after_raw_irqrestore=["irq"])
            missing["spin_irqsave_guard"] = ["irq"]
            missing["spin_irq_guard"] = ["irq"]
            missing["spin_irqsave_then_raw_irqsave"] = ["irq"]
            with checks.assertRaisesRegex(ValueError, "unexpected plain operation"):
                replay.extract(directory, {}, command)
        assert report["sleep_in_atomic"] == expected
        assert report["missing_required"] == missing
        assert report["masked_entry"] == {
            "raw_irqsave_guard": dict(exit_masked=True, sleep_in_atomic=[]),
            "spin_irqsave_guard": dict(exit_masked=True, sleep_in_atomic=["irq"] if rt else []),
            "raw_irq_guard": dict(exit_masked=False, sleep_in_atomic=[]),
            "spin_irq_guard": dict(exit_masked=rt, sleep_in_atomic=["irq"] if rt else []),
        }
        if profile == "minimal-boot":
            with checks.assertRaisesRegex(ValueError, "CONFIG_SMP"):
                verify.check_config(directory, "up")
            with checks.assertRaisesRegex(ValueError, "CONFIG_BPF_SYSCALL"):
                verify.check_config(directory, "no-bpf")
            with checks.assertRaisesRegex(ValueError, "CONFIG_NET"):
                verify.check_config(directory, "bpf-seccomp-net")
    compare.check_profiles(reports)
    locks = [r["locks"] for r in reports]
    # The mode matrix alone accepts a repeated baseline in place of each
    # of these distinct configurations, even if all findings match.
    for name in ("bpf-seccomp-net", "fs-mm-debug", "smp"):
        index = compare.ORDER.index(name)
        changed = reports.copy()
        changed[index] = reports[0]
        replay.check_matrix([r["locks"] for r in changed])
        with checks.assertRaisesRegex(ValueError, "each pinned profile"):
            compare.check_profiles(changed)
        changed[index] = dict(reports[0], profile=name)
        with checks.assertRaisesRegex(ValueError, "resolved selectors"):
            compare.check_profiles(changed)
    with checks.assertRaisesRegex(ValueError, "lock mode"):
        compare.check_profiles([dict(reports[0], locks=locks[-1]), *reports[1:]])
    # A duplicate can preserve the report count and both values of every
    # flag while omitting an entire combination.
    for i, profile in enumerate(compare.ORDER):
        if profile in verify.PIN["combinations"]:
            with checks.assertRaisesRegex(ValueError, "missing .* combinations"):
                replay.check_matrix(locks[:i] + locks[i + 1:] + [locks[0]])
    changed = deepcopy(locks)
    up_rt = changed[compare.ORDER.index("up-preempt-rt-no-bpf")]
    up_rt["percpu"]["raw_to_spin_overlap"]["sleep_in_atomic"] = []
    with checks.assertRaisesRegex(ValueError, "lock evidence differs"):
        replay.check_matrix(changed)
    if lean:
        replay.prove(reports)
    assert verify.check_config(directory, None)["profile"] is None
    config.write_text(config.read_text().replace("CONFIG_TEST=m", "CONFIG_TEST=y"))
    with checks.assertRaisesRegex(ValueError, "CONFIG_TEST"):
        verify.check_config(directory, None)
    return reports


def check_percpu(functions, report, smp):
    slots = report["percpu"]
    assert report["smp"] == smp
    assert slots.keys() == {"raw_cpu_slot", "spin_cpu_slot", "nested_cpu_slot",
                            "relock_cpu_slot", "refresh_cpu_slot", "raw_to_spin_refresh",
                            "raw_to_spin_overlap", "raw_to_spin_gap",
                            "spin_to_raw_overlap", "spin_to_raw_gap", "raw_to_spin_pinned",
                            "raw_to_spin_late_disable", "raw_to_spin_early_enable",
                            "raw_to_spin_pinned_overlap"}
    gaps = {"relock_cpu_slot", "raw_to_spin_gap", "spin_to_raw_gap",
            "raw_to_spin_late_disable", "raw_to_spin_early_enable"}
    overlaps = {"raw_to_spin_overlap", "raw_to_spin_pinned_overlap"}
    for name, row in slots.items():
        assert row["pin_lost"] == (smp and name in gaps)
        blocks = report["preempt_rt"] and name in overlaps
        assert row["sleep_in_atomic"] == (["raw"] if blocks else [])
        assert row["trace"].count("capture") == int(smp)
    assert (slots["relock_cpu_slot"] == slots["refresh_cpu_slot"]) == (not smp)
    assert (slots["raw_to_spin_gap"] == slots["raw_to_spin_refresh"]) == (not smp)
    spec = replay.PACK["percpu"]
    overlay = replay.PACK["preempt_rt"] if report["preempt_rt"] else {}
    resources = replay.PACK["resources"] | overlay.get("resources", {})
    fn = functions["nested_cpu_slot"]
    raw, plain = fn["pnames"]
    changes = [
        (1, {"args": [plain]}, "pinning lock"),
        (-4, {"args": [plain]}, "pinning lock"),
        (-3, {"args": [raw]}, "slot operand"),
    ]
    if smp:
        read = fn["blocks"][0][1][2]
        changes.extend([
            (2, {"args": ["@other"]}, "CPU offset"),
            (2, {"site": dict(read["site"], text="movq $1, $0")}, "CPU offset"),
            (3, {"lhs": "0"}, "slot address"),
            (3, {"rhs": "ptrtoint (ptr @other to i64"}, "slot address"),
            (4, {"v": read["result"]}, "slot address"),
            (-3, {"args": [spec["slot"]]}, "slot operand"),
        ])
    for index, replacement, error in changes:
        changed = deepcopy(fn)
        changed["blocks"][0][1][index].update(replacement)
        with unittest.TestCase().assertRaisesRegex(ValueError, error):
            percpu.extract(changed, spec, resources, smp)
    with unittest.TestCase().assertRaises(ValueError):
        percpu.extract(fn, spec, resources, not smp)
    # Reordering the middle calls changes continuity even though both
    # locks still balance. The two directions use the same non-RT symbols.
    for other in ("raw_to_spin_gap", "spin_to_raw_overlap", "nested_cpu_slot"):
        changed = dict(functions[other], name="raw_to_spin_overlap")
        with unittest.TestCase().assertRaises(ValueError):
            percpu.extract(changed, spec, resources, smp)
    # All variants balance both locks and the migration calls. Moving
    # either boundary or overlapping the locks changes the guarantee.
    pinned = functions["raw_to_spin_pinned"]
    for other in ("raw_to_spin_late_disable", "raw_to_spin_early_enable",
                  "raw_to_spin_pinned_overlap", "raw_to_spin_gap"):
        changed = dict(functions[other], name=pinned["name"])
        with unittest.TestCase().assertRaises(ValueError):
            percpu.extract(changed, spec, resources, smp)
    for symbol, replacement in (("migrate_disable", {"args": [pinned["pnames"][0]]}),
                                ("migrate_enable", {"callee": "migrate_disable"})):
        changed = deepcopy(pinned)
        call = next(i for i in changed["blocks"][0][1] if i.get("callee") == symbol)
        call.update(replacement)
        with unittest.TestCase().assertRaisesRegex(ValueError, "pinning lock"):
            percpu.extract(changed, spec, resources, smp)
    if smp:
        # The same lock is held at use. Only the lookup site differs.
        changed = dict(functions["relock_cpu_slot"], name="refresh_cpu_slot")
        with unittest.TestCase().assertRaisesRegex(ValueError, "expected call"):
            percpu.extract(changed, spec, resources, smp)


def check_trylock(functions, report):
    rt = report["preempt_rt"]
    assert report["trylock"].keys() == {"raw_try_guard", "spin_try_guard"}
    for name, rows in report["trylock"].items():
        plain_rt = rt and name == "spin_try_guard"
        assert [(r["masked"], r["success"]) for r in rows] == [
            (False, True), (False, False), (True, True), (True, False)]
        for row in rows:
            assert row["exit_masked"] == row["masked"]
            missing = plain_rt and row["success"] and not row["masked"]
            assert row["missing_required"] == (["irq"] if missing else [])
        assert rows[1]["trace"] == ([] if plain_rt else ["mask:irq", "enable:irq"])
        assert rows[3]["trace"] == ([] if plain_rt else ["mask:irq"])

        fn = functions[name]
        hit = 1 if plain_rt else 3
        changes = [
            (0, -3, {"args": ["null"]}, "trylock"),
            (0, -2, {"lhs": "0"}, "zero test"),
            (0, -1, {"cond": "false"}, "zero test"),
            (hit, 0, {"callee": "schedule"}, "IRQ guard"),
            (hit, 1, {"args": ["null"]}, "success restore"),
        ]
        if not plain_rt:
            changes.extend([
                (0, 0, {"result": None}, "flags save"),
                (1, 0, {"rhs": "256"}, "saved IF test"),
                (1, 0, {"lhs": "0"}, "saved IF test"),
                (1, 1, {"pred": "ne"}, "zero test"),
                (2, 0, {"site": {"kind": "x86Cli"}}, "failure restore"),
                (hit, 1, {"args": [fn["pnames"][0], "0"]}, "success restore"),
            ])
        for b in ([0] if plain_rt else [0, 1]):
            term = fn["blocks"][b][1][-1]
            changes.append((b, -1, {"t": term["f"], "f": term["t"]}, "branch direction"))
        for b, index, replacement, message in changes:
            changed = deepcopy(fn)
            changed["blocks"][b][1][index].update(replacement)
            with unittest.TestCase().assertRaisesRegex(ValueError, message):
                list(trylock.paths(changed, replay.PACK, rt))


def check_irqsave():
    ir = """define void @spin_then_raw_irqsave(ptr %raw, ptr %plain) {
entry:
  call void @_raw_spin_lock(ptr %plain)
  %flags = call i64 @_raw_spin_lock_irqsave(ptr %raw)
  call void @requires_irqs_disabled()
  call void @_raw_spin_unlock_irqrestore(ptr %raw, i64 %flags)
  call void @_raw_spin_unlock(ptr %plain)
  ret void
}
"""
    spec = replay.PACK["probes"]["spin_then_raw_irqsave"]

    def project(text):
        fn, = kernel_extract.iter_functions(text)
        return list(replay.events(fn, spec, replay.PACK["resources"]))

    assert project(ir) == spec["trace"]
    restore = "call void @_raw_spin_unlock_irqrestore(ptr %raw, i64 %flags)"
    for replacement in (restore.replace("%flags", "0"), restore.replace("%raw", "%plain")):
        with unittest.TestCase().assertRaisesRegex(ValueError, "wrong IRQ restore"):
            project(ir.replace(restore, replacement))
    with unittest.TestCase().assertRaisesRegex(ValueError, "missing IRQ restore"):
        project(ir.replace(restore, ""))


def check_irq_pair(directory):
    # The wrong pair has the same guard and exit mask for an enabled caller.
    # Reject the substitution before replaying it for a masked caller.
    ir = """define void @raw_irq_guard(ptr %raw) {
entry:
  %flags = call i64 @_raw_spin_lock_irqsave(ptr %raw)
  call void @requires_irqs_disabled()
  call void @_raw_spin_unlock_irqrestore(ptr %raw, i64 %flags)
  ret void
}
"""
    (directory / "locks.ll").write_text(ir)
    with patch.object(kernel_extract, "emit_ll", return_value=(0, "")):
        with unittest.TestCase().assertRaisesRegex(ValueError, "unexpected trace for raw_irq_guard"):
            replay.extract(directory, {}, [])


def check_nested_irqsave():
    ir = """define void @spin_irqsave_then_raw_irqsave(ptr %raw, ptr %plain) {
entry:
  %outer = call i64 @_raw_spin_lock_irqsave(ptr %plain)
  %inner = call i64 @_raw_spin_lock_irqsave(ptr %raw)
  call void @requires_irqs_disabled()
  call void @_raw_spin_unlock_irqrestore(ptr %raw, i64 %inner)
  call void @requires_irqs_disabled()
  call void @_raw_spin_unlock_irqrestore(ptr %plain, i64 %outer)
  ret void
}
"""
    spec = replay.PACK["probes"]["spin_irqsave_then_raw_irqsave"]

    def project(text):
        fn, = kernel_extract.iter_functions(text)
        return list(replay.events(fn, spec, replay.PACK["resources"]))

    assert project(ir) == spec["trace"]
    inner = "call void @_raw_spin_unlock_irqrestore(ptr %raw, i64 %inner)"
    outer = "call void @_raw_spin_unlock_irqrestore(ptr %plain, i64 %outer)"
    for old, new, error in [
        ("i64 %inner", "i64 %outer", "wrong IRQ restore"),
        ("i64 %outer", "i64 %inner", "wrong IRQ restore"),
        (inner, outer, "wrong IRQ restore"),
        (outer, "", "missing IRQ restore"),
        (inner, 'call void asm sideeffect "sti", "~{memory}"()', "unexpected IRQ transition"),
    ]:
        with unittest.TestCase().assertRaisesRegex(ValueError, error):
            project(ir.replace(old, new))


def check_map_fd(rt):
    # Same block order as the pinned IR. Only RT merges the unlock sites.
    take = "call void @_raw_spin_lock_bh(ptr @map_idr_lock)"
    release = "call void @_raw_spin_unlock_bh(ptr @map_idr_lock)"
    inc = "%ref = call ptr @__bpf_map_inc_not_zero(ptr %map, i1 true)"
    if rt:
        take = """call void @__local_bh_disable_ip(i64 1, i32 512)
  call void @rt_spin_lock(ptr @map_idr_lock)"""
        release = """call void @rt_spin_unlock(ptr @map_idr_lock)
  call void @__local_bh_enable_ip(i64 1, i32 512)"""
    ir = f"""define void @bpf_map_get_fd_by_id(i1 %cond) {{
entry:
  call ptr @memchr_inv(ptr null, i32 0, i64 172)
  br i1 %cond, label %perm, label %exit
perm:
  br i1 %cond, label %flags, label %exit
flags:
  br i1 %cond, label %lookup, label %exit
lookup:
  {take}
  %map = call ptr @idr_find(ptr @map_idr, i64 1)
  %missing = icmp eq ptr %map, null
  br i1 %missing, label %{"second" if rt else "first"}, label %{"first" if rt else "second"}
first:
  {inc if rt else release}
  br label %{"second" if rt else "error"}
second:
  {"%arg = phi ptr [ %ref, %first ], [ inttoptr (i64 -2 to ptr), %lookup ]" if rt else inc}
  {release}
  %bad = icmp ugt ptr {"%arg" if rt else "%ref"}, inttoptr (i64 -4096 to ptr)
  br i1 %bad, label %error, label %create
error:
  br label %exit
create:
  %fd = call i32 @anon_inode_getfd(ptr null, ptr @bpf_map_fops, ptr {"%arg" if rt else "%ref"}, i32 0)
  %failed = icmp slt i32 %fd, 0
  br i1 %failed, label %cleanup, label %exit
cleanup:
  call void @bpf_map_put_with_uref(ptr {"%arg" if rt else "%ref"})
  br label %exit
exit:
  ret void
}}
"""

    def project(text):
        fn, = kernel_extract.iter_functions(text)
        cfg = idr.project_map_fd(fn, rt)
        return cfg, idr.guard_actions(fn, cfg)

    cfg, guards = project(ir)
    middle = [(4, "inc")] if rt else [(4, "rel:bh"), (5, "inc")]
    assert guards == [(3, "acq:bh"), (3, "access"), *middle, (5, "rel:bh"),
                      (7, "fd"), (8, "put"), (9, "ret")]
    assert [b for b, a in cfg["actions"] if a == "unlock"] == ([5] if rt else [4, 5])
    assert (4, 5 if rt else 6) in cfg["edges"]
    assert cfg["branches"] == [(3, 5, 4) if rt else (3, 4, 5), (5, 6, 7), (7, 8, 9)]
    for branch in ("%missing", "%bad", "%failed"):
        line = next(line for line in ir.splitlines() if f"br i1 {branch}," in line)
        test, yes, no = line.split(", ")
        with unittest.TestCase().assertRaisesRegex(ValueError, "branch direction"):
            project(ir.replace(line, f"{test}, {no}, {yes}"))
    if rt:
        with unittest.TestCase().assertRaisesRegex(ValueError, "reference result"):
            project(ir.replace("inttoptr (i64 -2 to ptr)", "null"))
    for old, new, error in [
        ("eq ptr %map", "ne ptr %map", "eq guard"),
        ("i64 -4096", "i64 -4095", "ugt guard"),
        ("br i1 %bad", "br i1 %cond", "ugt guard"),
        ("slt i32 %fd", "slt i32 1", "slt guard"),
        ("slt i32", "ult i32", "slt guard"),
        (release, "", "call count"),
        (release, release.replace("@map_idr_lock", "@link_idr_lock"), "lock release"),
        (inc, inc.replace("%map", "null"), "lookup result"),
        (inc, inc.replace("%ref", "%other"), "reference result"),
        ("@bpf_map_fops", "@other", "FD creation"),
        ("@bpf_map_put_with_uref(ptr %", "@bpf_map_put_with_uref(ptr %bad", "cleanup"),
    ]:
        with unittest.TestCase().assertRaisesRegex(ValueError, error):
            project(ir.replace(old, new, 1))
    return ir


def iterator_ir(obj, take, drop):
    # Only links test whether the object has settled before attempting a reference.
    settled = """settled:
  br i1 %cond, label %attempt, label %retry
""" if obj == "link" else ""
    return f"""define void @bpf_{obj}_get_curr_or_next(i1 %cond) {{
entry:
  {take.replace("map", obj)}
  call ptr @idr_get_next(ptr @{obj}_idr, ptr null)
  br i1 %cond, label %found, label %exit
found:
  br i1 %cond, label %{"settled" if settled else "attempt"}, label %retry
{settled}attempt:
  br i1 %cond, label %test, label %done
test:
  br i1 %cond, label %attempt, label %retry
done:
  br i1 %cond, label %retry, label %exit
retry:
  call ptr @idr_get_next(ptr @{obj}_idr, ptr null)
  br i1 %cond, label %found, label %exit
exit:
  {drop.replace("map", obj)}
  ret void
}}
"""


def check_idr(directory, lock_reports, lean):
    checks = unittest.TestCase()
    assert idr.extract(directory, {}, {}) == ({}, None, {})
    with checks.assertRaisesRegex(ValueError, "source selection"):
        idr.extract(directory, {}, {"CONFIG_BPF_SYSCALL": "y"})

    projections = {}
    commands = {idr.SPEC["source"]: {"file": "syscall.c"}}
    (directory / "ir").mkdir()
    path = Path(kernel_extract.ll_path(directory / "ir", commands[idr.SPEC["source"]]))
    for rt in (False, True):
        if rt:
            take = "call void @rt_spin_lock(ptr @map_idr_lock)"
            drop = "call void @rt_spin_unlock(ptr @map_idr_lock)"
        else:
            take = "%flags = call i64 @_raw_spin_lock_irqsave(ptr @map_idr_lock)"
            drop = "call void @_raw_spin_unlock_irqrestore(ptr @map_idr_lock, i64 %flags)"
        ir = f"""define void @bpf_map_free_id(i1 %empty) {{
entry:
  br i1 %empty, label %exit, label %remove
remove:
  {take}
  call ptr @idr_remove(ptr @map_idr, i64 1)
  {drop}
  br label %exit
exit:
  ret void
}}
"""

        def project(text):
            fn, = kernel_extract.iter_functions(text)
            cfg = idr.project(fn, rt)
            return cfg, idr.guard_actions(fn, cfg)

        cfg, actions = project(ir)
        assert actions == ([(1, "access")] if rt else [
            (1, "acq:irq"), (1, "access"), (1, "rel:irq")]) + [(2, "ret")]
        assert cfg["edges"] == [(0, 1), (0, 2), (1, 2)]
        for before, after, error in [
            (take, take.replace("@map_idr_lock", "@prog_idr_lock"), "acquisition"),
            ("@map_idr,", "@link_idr,", "ID access"),
            (drop, "", "call count"),
            ("br label %exit", "br label %lost", "successor"),
            (drop, "call void @schedule()\n  " + drop, "call count"),
        ]:
            with checks.assertRaisesRegex(ValueError, error):
                project(ir.replace(before, after))
        if not rt:
            with checks.assertRaisesRegex(ValueError, "IRQ flags"):
                project(ir.replace("i64 %flags", "i64 0"))
            bh_take = "call void @_raw_spin_lock_bh(ptr @map_idr_lock)"
            bh_drop = "call void @_raw_spin_unlock_bh(ptr @map_idr_lock)"
        else:
            skipped = dict(cfg, edges=[(0, 2), (1, 2)])
            with checks.assertRaisesRegex(ValueError, "direct path"):
                idr.atomic_conflicts(rt, {"bpf_map_free_id": skipped})
            disable = "call void @__local_bh_disable_ip(i64 1, i32 512)"
            enable = "call void @__local_bh_enable_ip(i64 1, i32 512)"
            bh_take, bh_drop = disable + "\n  " + take, drop + "\n  " + enable
        link = ir.replace(take, bh_take).replace(drop, bh_drop)
        if rt:
            for changed in (link.replace("enable_ip(i64 1", "enable_ip(i64 2"),
                            link.replace("i32 512", "i32 256"),
                            link.replace(", i32 512", "")):
                with checks.assertRaisesRegex(ValueError, "BH pair"):
                    project(changed.replace("map", "link"))
        link_cfg, bh = project(link.replace("map", "link"))
        assert link_cfg == cfg
        assert bh == [(1, "acq:bh"), (1, "access"), (1, "rel:bh"), (2, "ret")]
        graphs = {"bpf_map_free_id": cfg, "bpf_link_free_id": link_cfg}
        conflicts = idr.atomic_conflicts(rt, graphs)
        assert conflicts == ({name: [0, 1] for name in graphs} if rt else {})
        helpers = [ir, ir.replace("map", "prog"), link.replace("map", "link"),
                   *(iterator_ir(obj, bh_take, bh_drop) for obj in ("map", "prog", "link")),
                   check_map_fd(rt)]
        options = {"CONFIG_BPF_SYSCALL": "y", "CONFIG_PREEMPT_RT": "y" if rt else "n"}
        path.write_text("".join(helpers))
        projections[rt] = idr.extract(directory, commands, options)
        all_graphs, _, guards = projections[rt]
        assert len(all_graphs) == 6 and len(guards) == 7
        assert sum(len(g["edges"]) for g in all_graphs.values()) == 47
        path.write_text("".join(helpers[1:]))
        with checks.assertRaisesRegex(ValueError, "missing ID helpers"):
            idr.extract(directory, commands, options)
        path.write_text("".join(helpers + [ir]))
        with checks.assertRaisesRegex(ValueError, "duplicate helper"):
            idr.extract(directory, commands, options)
    assert projections[False][0] == projections[True][0]
    reports = []
    for sample in lock_reports:
        locks = sample["locks"]
        rt = locks["preempt_rt"]
        graphs, fd, guards = projections[rt] if locks["bpf_syscall"] else ({}, None, {})
        reports.append(dict(sample, idr_graphs=graphs, map_fd_graph=fd, idr_guards=guards,
                            idr_atomic_conflicts=idr.atomic_conflicts(rt, graphs)))
    idr.check_matrix(reports)
    enabled = next(r for r in reports if r["locks"]["bpf_syscall"])
    disabled = next(r for r in reports if not r["locks"]["bpf_syscall"])
    for changed, error in [
        (dict(enabled, locks=disabled["locks"]), "ID helper coverage"),
        (dict(disabled, locks=enabled["locks"]), "ID helper coverage"),
        (dict(disabled, idr_atomic_conflicts={"missing": [0]}), "without an ID graph"),
        (dict(enabled, map_fd_graph=None), "map FD coverage"),
        (dict(enabled, idr_guards={}), "interrupt guard coverage"),
    ]:
        with checks.assertRaisesRegex(ValueError, error):
            idr.check_matrix([*reports, changed])
    # Keep the graph count and both locking modes, but change just one UP retry.
    changed = list(reports)
    index = compare.ORDER.index("up")
    up = changed[index] = deepcopy(reports[index])
    up["idr_graphs"]["bpf_link_get_curr_or_next"]["edges"].remove((6, 1))
    with checks.assertRaisesRegex(ValueError, "ID evidence differs"):
        idr.check_matrix(changed)
    if lean:
        idr.prove(reports)


def check_pillars(directory):
    spec = tomllib.loads((HERE / "pillars.toml").read_text())

    def calls(fn):
        return [i for _, block in fn["blocks"] for i in block if i["op"] == "call"]

    for broken in (False, True):
        flags = ["-DBROKEN"] if broken else []
        cmd = ["clang", "-O1", *flags, "-c", str(HERE / "pillars.c")]
        obj = directory / "fixture.ko"
        subprocess.run([*cmd, "-o", obj], check=True)
        sections = subprocess.check_output(["readelf", "-SW", obj], text=True)
        assert ".init.text" in sections and ".exit.text" in sections
        text = subprocess.check_output([*cmd, "-S", "-emit-llvm", "-o", "-"], text=True)
        fns = {fn["name"]: fn for fn in kernel_extract.iter_functions(text)}
        module = spec["module"]
        init, exit_fn = (fns[n] for n in module["init_exit_pair"])
        register, = calls(init)
        assert register["callee"] == module["acquire"] and register["args"] == ["@device"]
        paired = [(c["callee"], c["args"]) for c in calls(exit_fn)] == [
            (module["release"], register["args"])]
        assert paired == (not broken)

        old, new = (fns[n] for n in spec["livepatch"]["pair"])
        assert (old["ptypes"], old["ret"]) == (new["ptypes"], new["ret"])
        same = kernel_extract.canon_fn(old) == kernel_extract.canon_fn(new)
        assert same == (not broken)

        kfunc = spec["kfunc"]
        take, drop = calls(fns[kfunc["caller"]])
        assert (take["callee"], drop["callee"]) == (kfunc["acquire"], kfunc["release"])
        assert (drop["args"] == [take["result"]]) == (not broken)


def check_bounds(directory):
    asm = '.ascii "->SPINLOCK_SIZE $24 sizeof(spinlock_t)"\n.ascii "->NR_CPUS_BITS $3 bits"'
    with patch.object(subprocess, "check_output", return_value=asm):
        result = compare.bounds(HERE, directory, ["clang"])
        assert result == {"SPINLOCK_SIZE": 24, "NR_CPUS_BITS": 3}
        header = (directory / "include/generated/bounds.h").read_text()
        assert "#define SPINLOCK_SIZE 24" in header
    with patch.object(subprocess, "check_output", return_value=""):
        with unittest.TestCase().assertRaisesRegex(ValueError, "missing spinlock size"):
            compare.bounds(HERE, directory, ["clang"])


def check_sample(directory):
    # Both runs use the same input and command, changing only the generated header.
    fixture = HERE / "locking.c"
    cmd = ["clang", "-O1", "-Iinclude", "-include", "generated/autoconf.h",
           "-c", "-o", "fixture.o", str(fixture)]
    entry = dict(directory=str(directory), file=str(fixture), command=shlex.join(cmd))
    checks = unittest.TestCase()
    with checks.assertRaisesRegex(ValueError, "CONFIG_NR_CPUS"):
        profiles.selectors({})
    with checks.assertRaisesRegex(ValueError, "CONFIG_NET"):
        profiles.selectors({"CONFIG_NET": "m", "CONFIG_NR_CPUS": "1"})
    selectors = profiles.selectors({"CONFIG_NR_CPUS": "1"})
    with patch.object(compare, "SOURCES", (fixture.name,)):
        with checks.assertRaisesRegex(ValueError, "missing compilation"):
            compare.sample([], HERE, directory, directory, selectors)
        with checks.assertRaisesRegex(ValueError, "expected one"):
            compare.sample([entry, entry], HERE, directory, directory, selectors)
        versions = []
        for index, header in enumerate(("", "#define CONFIG_LOCK_TESTS 1\n")):
            work = directory / f"sample-{index}"
            generated = work / "include/generated"
            generated.mkdir(parents=True)
            autoconf = generated / "autoconf.h"
            autoconf.write_text("#define CONFIG_NR_CPUS 1\n" + header)
            entries = compare.sample([entry], HERE, directory, work, selectors)
            hashes = {}
            result = verify.analyze(HERE, directory, work, 1, entries=entries, hashes=hashes)
            assert result["flow"]["suspects"] == 2 * index
            assert result["jobs"] == 1 and set(result["seconds"]) == {"extract", "flow"}
            versions.append(hashes)
            # A stale forced include must fail even for an otherwise identical TU.
            flags = compare.probe_flags(entries[0], directory)
            for macro in ("CONFIG_NR_CPUS 8", "CONFIG_NET 1", "CONFIG_EXT4_FS_MODULE 1"):
                autoconf.write_text(f"#define CONFIG_NR_CPUS 1\n#define {macro}\n")
                result = subprocess.run([*flags, "-fsyntax-only", fixture],
                                        capture_output=True, text=True)
                assert result.returncode and "in sampled configuration" in result.stderr
        assert compare.delta(*versions) == dict(added=2, removed=0, changed=0)
        assert compare.delta({"x": 0, "y": 1}, {"x": 2}) == dict(added=0, removed=1, changed=1)


def check(directory, lean):
    fixture = HERE / "locking.c"
    db = []
    for name, flags in (
        ("normal", ["-Wp,-MMD,fixture.d", "-UCONFIG_LOCK_TESTS"]),
        ("extra", ["-MMD", "-MF", "fixture.d", "-DCONFIG_LOCK_TESTS"]),
    ):
        cmd = ["clang", "-O1", *flags,
               "-c", "-o", name + ".o", str(fixture)]
        db.append(dict(directory=str(directory), file=str(fixture), command=shlex.join(cmd)))
    db.append(dict(file="entry.S"))
    (directory / "compile_commands.json").write_text(json.dumps(db))
    work = directory / "work"
    work.mkdir()
    shards = work / "shards"
    result = verify.analyze(HERE, directory, work, 2, shards)
    assert result["non_c_skipped"] == 1
    assert result["extraction"]["functions_extracted"] == 4
    assert result["extraction"]["ops_total"] > 0
    assert result["extraction"]["atomic_ops"] == 2
    assert result["flow"] == dict(total=4, ok=2, suspects=2, certificate_candidates=2,
                                  suspects_by_verdict={"release-unheld": 1, "sleep-in-atomic": 1})
    flow = json.loads((work / "flow.json").read_text())
    assert {(s["fn"], s["verdict"]) for s in flow["suspects"]} == {
        ("double_release", "release-unheld"), ("sleep_in_rcu", "sleep-in-atomic")
    }
    assert not (directory / "fixture.d").exists()
    assert not list(directory.glob("*.o"))
    shard = shards / "Shard0.lean"
    assert shard.read_text().count("theorem cert_") == 2
    if lean:
        subprocess.run(["lake", "env", "lean", shard], cwd=verify.ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="check the generated certificates")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="linux smoke ") as temp:
        check_sequence(Path(temp))
        lock_reports = check_profiles(Path(temp), args.lean)
        check_irqsave()
        check_irq_pair(Path(temp))
        check_nested_irqsave()
        check_pillars(Path(temp))
        check_idr(Path(temp), lock_reports, args.lean)
        check_bounds(Path(temp))
        check_sample(Path(temp))
        check(Path(temp), args.lean)
    print("Linux smoke passed")
