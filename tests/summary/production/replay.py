"""Audit the published Lean terms and rerun inference without an IR tree."""
from report import HERE, cross_tab, cycles, executions, key, lines, read, table
import reuse


def replay(source, count):
    cycles.rp.cache.run_lean(source, count, 4096)


def shared(row):
    fn = row["function"]
    assert row["name"] == fn["name"]
    count, cuts, step = reuse.project(fn, row["unit"])
    assert count == row["inferences"] == 1 and row["sameProduct"] and row["sameCutMap"]
    assert step["rows"] == row["step"]["rows"] and step["limit"] == row["step"]["limit"]
    assert len(cuts) == len(row["cuts"]) > 1
    for item, ((pred, label), env) in zip(row["cuts"], sorted(cuts.items())):
        assert (item["pred"], item["label"]) == (pred, label)
        assert item["intervals"] == {k: vars(v) for k, v in env.items()}
        assert item["cut"] == reuse.rp.cutpoint(pred, label, env)
    expected = {"dispatch.selectors", "ssa.stores", "ssa.steps"}
    assert set(row["consumers"]) == set(row["mutation"]["rejected"]) == expected
    if step["ranking"] == "ascending":
        assert all(row["sweep"][k]["tiers"]["ClosedForProperty"] == 1 for k in expected)
    declaration = reuse.rp.declaration(fn).strip()
    positive = "".join(batch["lean"] for batch in row["replay"])
    assert positive.count(reuse.rp.certificate(cuts)) >= 2 and step["rows"] in positive
    for batch in row["replay"]:
        assert declaration in batch["lean"]
        replay(batch["lean"], batch["certificates"])
    negative = row["mutation"]["lean"]
    assert declaration in negative and negative.count(row["mutation"]["cut"]) >= 3
    replay(negative, 1)


def main():
    stats = read(HERE / "summary.json")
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
    rows = read(HERE / "reuse.json")
    assert len(set(map(key, rows))) == len(rows) == stats["sharedStepRows"] >= 10
    for row in rows:
        shared(row)
    print(f"Reuse: {len(rows)} functions, 1 inference each, {3 * len(rows)} mutation rejections")


if __name__ == "__main__":
    main()
