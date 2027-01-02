"""Audit the published Lean terms and rerun inference without an IR tree."""
from hashlib import sha1, sha256
import sys
from report import HERE, cross_tab, cycles, executions, key, lines, read, table
import reuse

CONSUMERS = {"dispatch.selectors", "ssa.stores", "ssa.steps"}


def replay(source, count):
    cycles.rp.cache.run_lean(source, count, 4096)


def check_evidence(row):
    """Require the archived subject to equal what its definition generates.

    Archived Lean text is never parsed: comments, extra declarations and
    altered propositions all differ from the generator's output.
    """
    fn = row["function"]
    assert row["name"] == fn["name"]
    assert row["ir_hash"] == sha1(reuse.rp.extract.canon_fn(fn).encode()).hexdigest()[:16]
    assert set(row["consumers"]) == CONSUMERS
    expected = reuse.evidence(row["unit"], fn)
    assert row["replay"] == expected["replay"], "archived certificates differ from the generator"
    assert row["mutation"] == expected["mutation"], "archived mutation differs from the generator"
    cuts, step = expected["cuts"], expected["step"]
    assert row["inferences"] == expected["inferences"] == 1
    assert row["sameProduct"] and row["sameCutMap"]
    # A loop receipt also carries its unit and residual columns.
    assert all(row["step"][k] == v for k, v in step.items())
    assert row["invariant"] == sha256(reuse.rp.certificate(cuts).encode()).hexdigest()
    assert len(row["cuts"]) == len(cuts) > 1
    for item, ((pred, label), env) in zip(row["cuts"], sorted(cuts.items())):
        assert (item["pred"], item["label"]) == (pred, label)
        assert item["intervals"] == {k: vars(v) for k, v in env.items()}
        assert item["cut"] == reuse.rp.cutpoint(pred, label, env)
    return expected


def validate(stats, rows):
    """Bind the reuse archive to the producer fixture identities and summary."""
    expected = [(item["unit"], item["name"]) for item in reuse.fixtures()]
    keys = [key(row) for row in rows]
    assert len(keys) == len(set(keys)) == len(expected)
    assert keys == expected
    assert stats["reuse"] == len(rows)
    assert stats["sharedStepRows"] == sum(bool(row["step"]["rows"]) for row in rows)
    assert stats["sharedLoopRows"] == sum(row["step"]["ranking"] == "ascending" for row in rows)
    for row in rows:
        check_evidence(row)
    return rows


def shared(row):
    expected = check_evidence(row)
    if expected["step"]["ranking"] == "ascending":
        assert all(row["sweep"][k]["tiers"]["ClosedForProperty"] == 1 for k in CONSUMERS)
    # Check the regenerated text, which the archive was just required to equal.
    for batch in expected["replay"]:
        replay(batch["lean"], batch["certificates"])
    replay(expected["mutation"]["lean"], 1)


def reused(rows):
    for row in rows:
        shared(row)
    print(f"Reuse: {len(rows)} functions, 1 inference each, {3 * len(rows)} mutation rejections")


def main(argv):
    assert argv in ([], ["--shared"]), "usage: replay.py [--shared]"
    stats = read(HERE / "summary.json")
    rows = validate(stats, read(HERE / "reuse.json"))
    if argv:
        return reused(rows)
    inventory = list(lines(HERE / "cycles.jsonl"))
    assert len(set(map(key, inventory))) == len(inventory) == 5011
    assert table(inventory) == stats["bounds"] and stats["loopVisits"] == 0
    checked = {key(r): r for r in inventory if r["status"] == "checked"}
    for row in checked.values():
        plan, = row["plans"].values()
        assert row["pricingGraph"] == ("recurrence" if plan["induction"] else "acyclic")
    for graph, metric in [("recurrence", "ranked"), ("acyclic", "invariantOnly")]:
        assert table(r for r in checked.values() if r["pricingGraph"] == graph)["all"] == stats[metric]
    retained = read(HERE / "retained.json")["rows"]
    assert len(set(map(key, retained))) == len(retained) == 262
    for row in retained:
        if row["currentSameInternal"]:
            current = checked[key(row)]
            assert "StepBound" in current["plans"] and current["ssa_sha256"] == row["ssa_sha256"]
        else:
            replay(row["lean"], row["certificates"])
    print(f"Inventory: {len(checked)}/{len(inventory)} checked, {len(retained)} historical internal", flush=True)
    heaps = read(HERE / "heap.json")
    assert len(set(map(key, heaps))) == len(heaps)
    returns = [r for r in heaps if not r.get("exitOnly")]
    assert len(returns) == stats["completion"] >= 18
    assert sum(r["general"] for r in returns) == stats["generalCompletion"] >= 3
    assert sum(bool(r.get("traversal")) for r in returns) == stats["mutableTraversal"] >= 1
    assert all(r["mutationRejected"] for r in returns)
    original = {"strchrnul", "strchr", "strrchr", "strnchr", "strnchrnul", "memchr",
                "memscan", "strcpy", "stpcpy", "strcat", "strcmp", "strncmp"}
    assert original <= {r["name"] for r in returns if r["unit"] == "linux/lib_string.c.ll"
                        and "layout 88 = false" in r["lean"]}
    assert len(heaps) - len(returns) == stats["exitOnly"]
    for row in heaps:
        replay(row["lean"], row["theoremCount"])
    print(f"Heap: {len(returns)} returns, {stats['generalCompletion']} universal, "
          f"{stats['mutableTraversal']} mutable, {stats['exitOnly']} exit-only, "
          f"{len(returns)} mutations rejected", flush=True)
    pairs = read(HERE / "pairs.json")
    assert len({key(r["caller"]) for r in pairs}) == len(pairs)
    cross = read(HERE / "cross-tab.json")
    assert cross_tab(cross["historicalRows"], pairs) == cross
    counts = executions(pairs)
    assert all(stats[k] == v for k, v in counts.items())
    assert counts["pairs"] >= 30 and counts["witnessed"] >= 22
    assert counts["fromEntry"] >= 8 and counts["matchedArguments"] >= 3
    assert counts["cyclicCompleted"] >= 2
    for row in pairs:
        price = max(t["plan"]["limit"] for t in row["targets"])
        assert row["limit"] == row["callerPlan"]["limit"] * (price + 2)
        assert row["cyclicSite"] == any(s["cyclic"] and s["target"] == row["targets"][0]["name"]
                                       for s in row["sites"])
        witness = row["witness"] or {}
        if "fromEntry" in witness:
            assert "Sample.Matched" in row["lean"] and "Sample.fromEntry" in row["lean"]
            assert witness["fromEntry"]["total"] <= row["limit"]
        if "completed" in witness:
            assert "Sample.Completed" in row["lean"] and witness["completed"]["total"] <= row["limit"]
        if "repeated" in witness:
            repeated = witness["repeated"]
            assert row["cyclicSite"] and "Sample.Repeated" in row["lean"]
            assert repeated["total"] <= row["limit"]
            assert repeated["prefixes"][-1] + repeated["finalSteps"] == repeated["total"]
        replay(row["lean"], row["certificates"])
    print(f"Calls: {counts['pairs']} cyclic budgets, {counts['witnessed']} cyclic sites, "
          f"{cross['roots']} historical roots", flush=True)
    print(f"Entry: {counts['fromEntry']} prefixes ({counts['cyclicFromEntry']} cyclic sites), "
          f"{counts['matchedArguments']} argument matches, {counts['completed']} caller returns "
          f"({counts['cyclicCompleted']} cyclic sites)", flush=True)
    print(f"Repeated call: {counts['repeatedVisits']} visits in one completed caller execution", flush=True)
    assert len(rows) == stats["sharedStepRows"] >= 10
    reused(rows)


if __name__ == "__main__":
    main(sys.argv[1:])
