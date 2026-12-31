#!/usr/bin/env python3
"""Lower extracted LLVM IR functions to `Klean.Flow.Cfg` lock/RCU action CFGs.

Reads the `--work-dir` of `extractor/llvm/extract.py` (the `.ll` files it
emitted) and, for each function whose body contains lock/unlock/RCU calls or
asm, builds a CFG whose edges are block terminators and whose actions are the
lock-family calls in each block:

  acq:spinlock  _raw_spin_lock / _raw_spin_lock_irq / _raw_spin_lock_irqsave
                / _raw_spin_lock_bh / spin_lock*
  rel:spinlock  _raw_spin_unlock / _raw_spin_unlock_irqrestore / _raw_spin_unlock_irq
                / _raw_spin_unlock_bh / spin_unlock*
  acq:mutex     mutex_lock / mutex_lock_interruptible
  rel:mutex     mutex_unlock
  acq:rcu       rcu_read_lock / rcu_read_lock_bh
  rel:rcu       rcu_read_unlock / rcu_read_unlock_bh
  ret           (block terminator `ret`)

It emits a self-contained Lean module (`--emit-lean`) that imports `Klean.Flow`
and asserts `balancedK` for each CFG, plus a JSON report with per-function
verdicts.  Nothing is specific to a config or file list: every `.ll` in the
work dir is scanned.
"""
import argparse
import glob
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "extractor", "llvm"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import extract as K  # noqa: E402

def read_ir(build_dir, work_dir, jobs):
    """Re-emit `.ll` for all TUs (or reuse existing files) like kernel_extract."""
    os.makedirs(work_dir, exist_ok=True)
    cc = json.load(open(os.path.join(build_dir, "compile_commands.json")))
    paths = []
    need = []
    for e in cc:
        p = K.ll_path(work_dir, e)
        paths.append(p)
        if not (os.path.exists(p) and os.path.getsize(p) > 0):
            need.append((e, p))
    if need:
        import concurrent.futures
        with concurrent.futures.ThreadPoolExecutor(max(1, jobs)) as ex:
            futs = [ex.submit(K.emit_ll, e["command"], build_dir, p) for e, p in need]
            for f in futs:
                f.result()
    return paths

ACQ = {
    "_raw_spin_lock": "spinlock", "_raw_spin_lock_irq": "spinlock",
    "_raw_spin_lock_irqsave": "spinlock", "_raw_spin_lock_bh": "spinlock",
    "spin_lock": "spinlock", "spin_lock_irq": "spinlock",
    "spin_lock_irqsave": "spinlock", "spin_lock_bh": "spinlock",
    "mutex_lock": "mutex", "mutex_lock_interruptible": "mutex",
    "mutex_lock_killable": "mutex",
    "rcu_read_lock": "rcu", "rcu_read_lock_bh": "rcu",
    "down_read": "rwsem", "down_write": "rwsem",
}
REFINC = {"refcount_inc", "refcount_inc_not_zero", "kref_get"}
REFDEC = {"refcount_dec_and_test", "refcount_dec", "kref_put"}
SLEEP = {
    "schedule", "__schedule", "schedule_timeout", "schedule_timeout_uninterruptible",
    "schedule_timeout_interruptible", "schedule_timeout_killable", "schedule_hrtimeout",
    "schedule_hrtimeout_range", "schedule_hrtimeout_range_clock",
    "msleep", "msleep_interruptible", "usleep_range", "usleep_range_state",
    "might_sleep", "__might_sleep", "__might_resched", "cond_resched",
    "cond_resched_lock", "cond_resched_rwlock_read", "cond_resched_rwlock_write",
    "_copy_from_user", "_copy_to_user", "copy_from_user_nofault", "copy_to_user_nofault",
    "do_nanosleep", "io_schedule", "io_schedule_timeout", "schedule_preempt_disabled",
}

REL = {
    "_raw_spin_unlock": "spinlock", "_raw_spin_unlock_irq": "spinlock",
    "_raw_spin_unlock_irqrestore": "spinlock", "_raw_spin_unlock_bh": "spinlock",
    "spin_unlock": "spinlock", "spin_unlock_irq": "spinlock",
    "spin_unlock_irqrestore": "spinlock", "spin_unlock_bh": "spinlock",
    "mutex_unlock": "mutex",
    "rcu_read_unlock": "rcu", "rcu_read_unlock_bh": "rcu",
    "up_read": "rwsem", "up_write": "rwsem",
}


def cfg_of_fn(fn):
    labels = [l for l, _ in fn["blocks"]]
    idx = {l: i for i, l in enumerate(labels)}
    edges = []
    actions = []
    for bi, (lbl, insns) in enumerate(fn["blocks"]):
        lbl_n = lbl.lstrip("%")
        bi_n = idx.get(lbl_n, bi)
        has_ret = False
        for ins in insns:
            op = ins.get("op")
            if op == "call":
                c = ins.get("callee")
                if c in ACQ:
                    actions.append((bi_n, "acq:" + ACQ[c]))
                elif c in REL:
                    actions.append((bi_n, "rel:" + REL[c]))
                elif c in SLEEP:
                    actions.append((bi_n, "sleep"))
                elif c in REFINC:
                    actions.append((bi_n, "acq:refcount"))
                elif c in REFDEC:
                    actions.append((bi_n, "rel:refcount"))
            if op in ("br", "cbr", "switch", "callbr", "ret", "unreachable"):
                if op == "br":
                    t = ins["target"].lstrip("%")
                    if t in idx:
                        edges.append((bi_n, idx[t]))
                elif op == "cbr":
                    for key in ("t", "f"):
                        t = ins[key].lstrip("%")
                        if t in idx:
                            edges.append((bi_n, idx[t]))
                elif op == "switch":
                    t = ins.get("default", "").lstrip("%")
                    if t in idx:
                        edges.append((bi_n, idx[t]))
                    for _, c in ins.get("cases", []):
                        c = c.lstrip("%")
                        if c in idx:
                            edges.append((bi_n, idx[c]))
                elif op == "callbr":
                    for t in [ins.get("t", "")] + list(ins.get("other", [])):
                        t = t.lstrip("%")
                        if t in idx:
                            edges.append((bi_n, idx[t]))
                elif op == "ret":
                    has_ret = True
        if has_ret:
            actions.append((bi_n, "ret"))
    return {"n": len(labels), "edges": sorted(set(edges)), "actions": actions,
            "entry": 0}


def lean_cfg(name, cfg):
    es = ", ".join(f"({a}, {b})" for a, b in cfg["edges"])
    acs = ", ".join(f"({b}, {json.dumps(a)})" for b, a in cfg["actions"])
    return (f"def cfg_{name} : Cfg := {{ n := {cfg['n']}, entry := {cfg['entry']}, "
            f"edges := [{es}], actions := [{acs}] }}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--build-dir", default=None,
                    help="Linux build dir with compile_commands.json")
    ap.add_argument("--work-dir", default="/tmp/klean_ll")
    ap.add_argument("--out-lean", default=None)
    ap.add_argument("--json", default=None)
    ap.add_argument("--emit-lean", dest="emit_lean", default=None,
                    help="directory for kernel-checked `Klean.Flow` certificate shards")
    ap.add_argument("--shard-size", type=int, default=100)
    ap.add_argument("--only", default=None, help="substring filter on .ll path")
    ap.add_argument("--limit", type=int, default=0)
    args = ap.parse_args()

    if args.build_dir:
        files = read_ir(args.build_dir, args.work_dir, 16)
        files = [f for f in files if os.path.exists(f) and os.path.getsize(f) > 0]
    else:
        files = sorted(glob.glob(os.path.join(args.work_dir, "*.ll")))
    if args.only:
        files = [f for f in files if args.only in f]
    if args.limit:
        files = files[: args.limit]

    KINDS = ("spinlock", "mutex", "rcu", "rwsem")

    def entry_held(cfg):
        acq = {a[4:] for _, a in cfg["actions"] if a.startswith("acq:")}
        rel = {a[4:] for _, a in cfg["actions"] if a.startswith("rel:")}
        return sorted(rel - acq)

    def dataflow(cfg, h0):
        """Per-block sets of held states via a worklist.

        Blocks may be reached with several entry states (early returns before a
        lock, asm-wrapped unlock paths); states are merged per block.  States
        that exceed a small bound are reported as `state-conflict`."""
        n = cfg["n"]
        succ = [[] for _ in range(n)]
        for a, b in cfg["edges"]:
            if 0 <= a < n and 0 <= b < n:
                succ[a].append(b)
        acts = [[] for _ in range(n)]
        for b, a in cfg["actions"]:
            if 0 <= b < n:
                acts[b].append(a)

        def step_block(b, h):
            h = list(h)
            ret = False
            for a in acts[b]:
                if a == "ret":
                    ret = True
                elif a.startswith("acq:"):
                    h = [a[4:]] + h
                elif a.startswith("rel:"):
                    k = a[4:]
                    if k not in h:
                        return None, ret
                    h = [x for x in h if x != k]
                elif a == "sleep":
                    if "spinlock" in h or "rcu" in h:
                        return None, ret
            return tuple(h), ret

        # kinds acquired but never released in this function are "held on return"
        # by design (lock helpers such as `lock_vector_lock`).
        acquired = {a[4:] for b2 in range(n) for a in acts[b2] if a.startswith("acq:")}
        released = {a[4:] for b2 in range(n) for a in acts[b2] if a.startswith("rel:")}
        hold_on_return = acquired - released

        inv = {cfg["entry"]: {tuple(h0)}}
        wl = [cfg["entry"]]
        bad = None
        while wl and bad is None:
            b = wl.pop()
            for h in list(inv[b]):
                h1, ret = step_block(b, h)
                if h1 is None:
                    # distinguish sleep-in-atomic from release-unheld
                    hh = list(h); kind = "release-unheld"
                    for a in acts[b]:
                        if a.startswith("acq:"):
                            hh = [a[4:]] + hh
                        elif a.startswith("rel:"):
                            k = a[4:]
                            if k not in hh:
                                kind = "release-unheld"; break
                            hh = [x for x in hh if x != k]
                        elif a == "sleep":
                            if "spinlock" in hh or "rcu" in hh:
                                kind = "sleep-in-atomic"; break
                    bad = (kind, b)
                    break
                if ret:
                    leaked = [k for k in h1 if k not in h0 and k not in hold_on_return]
                    if leaked:
                        bad = ("leak:" + ",".join(leaked), b)
                        break
                    continue
                for s in succ[b]:
                    cur = inv.get(s)
                    if cur is None:
                        inv[s] = {h1}
                        wl.append(s)
                    elif h1 not in cur:
                        if len(cur) >= 64:
                            bad = ("state-conflict", s)
                            break
                        cur.add(h1)
                        wl.append(s)
        return inv, bad

    def py_balance_leak(cfg):
        h0 = entry_held(cfg)
        acq = {a[4:] for _, a in cfg["actions"] if a.startswith("acq:")}
        rel = {a[4:] for _, a in cfg["actions"] if a.startswith("rel:")}
        hold_on_return = acq - rel
        inv, bad = dataflow(cfg, h0)
        if bad:
            return bad[0], None
        cert = []
        okc = True
        for b in range(cfg["n"]):
            st = inv.get(b)
            if st is None:
                cert.append(None)
            elif len(st) == 1:
                cert.append(list(next(iter(st))))
            else:
                okc = False
                break
        if okc:
            # exit state: unique held list at all ret blocks (if consistent)
            exits = set()
            for b in range(cfg["n"]):
                if any(a == "ret" for bb, a in cfg["actions"] if bb == b):
                    st = inv.get(b)
                    if st is None or len(st) != 1:
                        return "ok", (cert, None)
                    h1 = list(next(iter(st)))
                    # apply block effect for ret block
                    for bb, a in cfg["actions"]:
                        if bb != b:
                            continue
                        if a.startswith("acq:"):
                            h1 = [a[4:]] + h1
                        elif a.startswith("rel:"):
                            k = a[4:]
                            if k in h1:
                                h1 = [x for x in h1 if x != k]
                    exits.add(tuple(h1))
            he = list(next(iter(exits))) if len(exits) == 1 else None
            return "ok", (cert, he)
        return "ok", None

    verdicts = []
    certs = []
    for f in files:
        txt = open(f, errors="replace").read()
        if not any(w in txt for w in ("lock", "rcu_read", "_copy_from_user", "_copy_to_user", "schedule", "might_sleep", "kmalloc")):
            continue
        for fn in K.parse_ll(txt):
            cfg = cfg_of_fn(fn)
            if not any(a.startswith("acq:") or a.startswith("rel:") or a == "sleep"
                       for _, a in cfg["actions"]):
                continue
            eh = entry_held(cfg)
            v, cert = py_balance_leak(cfg)
            verdicts.append({"file": os.path.basename(f), "fn": fn["name"],
                             "blocks": cfg["n"], "verdict": v,
                             "entry_held": eh, "certified": cert is not None})
            if cert is not None and isinstance(cert, tuple):
                certs.append((fn["name"], cfg, cert[0], cert[1]))
    if args.emit_lean:
        os.makedirs(args.emit_lean, exist_ok=True)
        shard = args.shard_size
        nsh = (len(certs) + shard - 1) // shard
        for si in range(nsh):
            chunk = certs[si * shard:(si + 1) * shard]
            lines = ["import Klean.Flow", "open Klean.Flow", "",
                     "set_option maxRecDepth 100000", "", f"namespace FlowShard{si}", ""]
            for j, (nm, cfg, cert, he) in enumerate(chunk):
                lines.append(lean_cfg(f"f{j}", cfg))
                inv_items = []
                for k in range(cfg["n"]):
                    c = cert[k] if k < len(cert) else None
                    if c is None:
                        inv_items.append("none")
                    else:
                        inv_items.append("some [" + ", ".join(json.dumps(x) for x in c) + "]")
                lines.append(f"def inv_f{j} : Inv := #[{', '.join(inv_items)}]")
                eh = sorted({a[4:] for _, a in cfg["actions"] if a.startswith("rel:")}
                            - {a[4:] for _, a in cfg["actions"] if a.startswith("acq:")})
                h0s = "[" + ", ".join(json.dumps(x) for x in eh) + "]"
                hes = "[" + ", ".join(json.dumps(x) for x in (he or [])) + "]"
                if eh or (he or []):
                    lines.append(f"theorem cert_{j} : checkInvE cfg_f{j} inv_f{j} {h0s} {hes} = true := by decide")
                else:
                    lines.append(f"theorem cert_{j} : checkInv cfg_f{j} inv_f{j} = true := by decide")
            lines.append("")
            lines.append(f"end FlowShard{si}")
            open(os.path.join(args.emit_lean, f"Shard{si}.lean"), "w").write("\n".join(lines) + "\n")
        print(f"emitted {nsh} certificate shards ({len(certs)} kernel-checkable CFGs)")
    bad = [v for v in verdicts if v["verdict"] != "ok"]
    print(f"{len(verdicts)} lock/rcu CFGs from {len(files)} files, "
          f"ok={len(verdicts)-len(bad)} certified={len(certs)} suspects={len(bad)}")
    for v in bad[:15]:
        print(f"  {v['file']} {v['fn']} -> {v['verdict']}")
    if args.json:
        json.dump({"total": len(verdicts), "ok": len(verdicts) - len(bad),
                   "certified": len(certs),
                   "suspects": bad, "verdicts": verdicts},
                  open(args.json, "w"), indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
