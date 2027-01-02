"""Audit the published Lean terms and rerun inference without an IR tree."""
import re
from report import HERE, cross_tab, cycles, executions, key, lines, read, table
import reuse

PUBLIC = re.compile(r"^theorem\s+(cert_\d+)\s*:\s*(.*?):=", re.M | re.S)
CONSUMERS = {"dispatch.selectors", "ssa.stores", "ssa.steps"}


def replay(source, count):
    cycles.rp.cache.run_lean(source, count, 4096)


def check_evidence(row):
    """Check the archived structure of one shared-cutpoint subject without Lean."""
    fn = row["function"]
    assert row["name"] == fn["name"]
    assert set(row["consumers"]) == CONSUMERS
    assert set(row["mutation"]["rejected"]) == CONSUMERS
    step = row["step"]
    assert step["ranking"] in ("ascending", "acyclic")
    assert step["limit"] > 0 and step["rows"]
    declaration = reuse.rp.declaration(fn).strip()
    f = "fn_" + reuse.rp.extract.lean_symbol(fn["name"])
    batches = row["replay"]
    assert isinstance(batches, list) and batches
    headers, certificates = [], 0
    for batch in batches:
        assert batch.get("result") == "passed"
        code = batch["lean"]
        assert isinstance(code, str) and declaration in code
        found = PUBLIC.findall(code)
        names = [name for name, _ in found]
        assert len(found) == batch["certificates"] == len(set(names))
        assert names == [f"cert_{i}" for i in range(len(names))]
        certificates += len(names)
        headers.extend(" ".join(header.split()) for _, header in found)
    assert certificates == len(headers) == 3
    assert len([h for h in headers if h.startswith("Solver.EndToEnd.Dispatch.Verified ")]) == 1
    assert len([h for h in headers if h.startswith("Klean.Llvm.Reduced.StoresVerified ")]) == 1
    assert all(f in h for h in headers)
    if step["ranking"] == "ascending":
        bounds = [h for h in headers if h.startswith("Solver.Certificate.LoopBound.Verified ")]
        assert len(bounds) == 1 and bounds[0].split()[2] == str(step["limit"])
    else:
        bounds = [h for h in headers if "Solver.Certificate.LoopBound.Within " in h]
        assert len(bounds) == 1
        assert re.fullmatch(r"∀ x, Dispatch\.entry \S+ x → "
                            rf"Solver\.Certificate\.LoopBound\.Within {step['limit']} x",
                            bounds[0])
    negative = row["mutation"]["lean"]
    assert isinstance(negative, str) and declaration in negative
    found = PUBLIC.findall(negative)
    assert [name for name, _ in found] == ["cert_0"]
    body = " ".join(found[0][1].split())
    assert body.count("= false") == 3
    assert f"check {f} " in body and f"checkPlan {f} " in body
    check = ("Solver.Certificate.InductiveBound.check " if step["ranking"] == "ascending"
             else "Solver.Certificate.InductiveBound.checkAtArity ")
    assert check in body
    assert negative.count(row["mutation"]["cut"]) >= 3
    return "".join(batch["lean"] for batch in batches), negative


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
    fn = row["function"]
    positive, negative = check_evidence(row)
    count, cuts, step = reuse.project(fn, row["unit"])
    assert count == row["inferences"] == 1 and row["sameProduct"] and row["sameCutMap"]
    assert step["rows"] == row["step"]["rows"] and step["limit"] == row["step"]["limit"]
    assert len(cuts) == len(row["cuts"]) > 1
    for item, ((pred, label), env) in zip(row["cuts"], sorted(cuts.items())):
        assert (item["pred"], item["label"]) == (pred, label)
        assert item["intervals"] == {k: vars(v) for k, v in env.items()}
        assert item["cut"] == reuse.rp.cutpoint(pred, label, env)
    if step["ranking"] == "ascending":
        assert all(row["sweep"][k]["tiers"]["ClosedForProperty"] == 1 for k in CONSUMERS)
    assert positive.count(reuse.rp.certificate(cuts)) >= 2 and step["rows"] in positive
    for batch in row["replay"]:
        replay(batch["lean"], batch["certificates"])
    replay(negative, 1)


def main():
    stats = read(HERE / "summary.json")
    rows = validate(stats, read(HERE / "reuse.json"))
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
    for row in rows:
        shared(row)
    print(f"Reuse: {len(rows)} functions, 1 inference each, {3 * len(rows)} mutation rejections")


if __name__ == "__main__":
    main()
