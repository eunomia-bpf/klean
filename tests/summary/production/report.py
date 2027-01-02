"""Join replayed identities and write the zero-visit inventory and cross-tab."""
from collections import Counter
import json
from pathlib import Path
import sys

import cycles
import history

HERE = Path(__file__).resolve().parent


def key(row):
    return row["unit"], row["name"]


def read(path):
    return json.loads(path.read_text())


def lines(path):
    with path.open() as stream:
        yield from map(json.loads, stream)


def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")


def cross_tab(historical, pairs):
    assert len({key(r) for r in historical}) == len(historical) == 201
    roots = {key(r) for r in historical}
    reach = {tuple(target) for r in historical for target in r["callees"]}
    def role(k):
        return dict(historicalRoot=k in roots, historicalCallee=k in reach)
    joined = []
    for index, pair in enumerate(pairs):
        caller, leaf = key(pair["caller"]), key(pair["targets"][0])
        joined.append(dict(pairIndex=index, caller=list(caller), callee=list(leaf),
                           callerRole=role(caller), calleeRole=role(leaf),
                           cyclicSite=pair["cyclicSite"], siteWitness=bool(pair["witness"]),
                           fromEntry=bool((pair["witness"] or {}).get("fromEntry")),
                           completed=bool((pair["witness"] or {}).get("completed"))))
    def match(ids, field):
        return [r["pairIndex"] for r in joined if tuple(r[field]) in ids]
    rows = []
    for root in historical:
        closure = set(map(tuple, root["callees"]))
        rows.append(dict(root, rootAsCaller=match({key(root)}, "caller"),
                         rootAsCallee=match({key(root)}, "callee"),
                         descendantsAsCaller=match(closure, "caller"),
                         descendantsAsCallee=match(closure, "callee")))
    assert not any(r["rootAsCaller"] for r in rows)
    return dict(revision=history.DIRECT, identity=["unit", "name"], roots=len(rows),
                crossUnit=sum(any(u != r["unit"] for u, _ in r["callees"]) for r in rows),
                largestLimit=max(r["limit"] for r in rows), pairRows=joined, historicalRows=rows)


def metrics(r):
    if not r.get("plans"):
        return Counter(open=1)
    (kind, p), = r["plans"].items()
    category = ("internal" if kind == "StepBound" else
                "returning" if p.get("returning") else "direct")
    return Counter({category: 1}, comparable=int(category != "returning"),
                   expanded=1, localCycles=int(category == "internal" or "localCycles" in p),
                   nested=int(p.get("ranking") == "lexicographic"))


def table(rows):
    groups = {"all": Counter()}
    for r in rows:
        unit = r["unit"].split("/")[0]
        groups.setdefault(unit, Counter()).update(metrics(r))
        groups["all"].update(metrics(r))
    return groups


def executions(pairs):
    cyclic = [p for p in pairs if p["cyclicSite"]]
    reached = [p for p in pairs if (p["witness"] or {}).get("fromEntry")]
    completed = [p for p in reached if p["witness"].get("completed")]
    return dict(pairs=len(cyclic), witnessed=sum(bool(p["witness"]) for p in cyclic),
                callerBodies=len(pairs), fromEntry=len(reached),
                cyclicFromEntry=sum(p["cyclicSite"] for p in reached),
                matchedArguments=sum(p["witness"]["fromEntry"]["matchedArguments"] for p in reached),
                repeatedVisits=sum(len(p["witness"].get("repeated", {}).get("prefixes", [])) for p in reached),
                completed=len(completed), cyclicCompleted=sum(p["cyclicSite"] for p in completed))


def report(output, prior, historical, path):
    checked = list(lines(output / "checked.jsonl"))
    verified = {key(r): r for r in checked}
    assert len(verified) == len(checked)
    inventory = list(lines(output / "inventory.jsonl"))
    assert len(inventory) == len(set(map(key, inventory))) == 5011
    assert verified.keys() <= set(map(key, inventory))
    proposed = {key(r) for _, r in lines(output / "plans.jsonl")}
    rows = []
    for row in inventory:
        k = key(row)
        if k in verified:
            plan, = verified[k]["plans"].values()
            graph = "recurrence" if plan["induction"] else "acyclic"
            row.update(verified[k], status="checked", pricingGraph=graph)
        else:
            row.update(status="replay open" if k in proposed else "no certificate")
        rows.append(row)
    with (HERE / "cycles.jsonl").open("w") as stream:
        for row in rows:
            print(json.dumps(row, ensure_ascii=False, separators=(",", ":")), file=stream)

    old = list(lines(prior / "checked.jsonl"))
    assert len(old) == len(set(map(key, old))) == 262
    definitions = {key(r): (body, r) for body, r in lines(prior / "plans.jsonl")}
    retention = []
    for r in old:
        k, digest = key(r), r["ssa_sha256"]
        assert r == definitions[k][1]
        current = verified.get(k, {})
        same = current.get("ssa_sha256") == digest and "StepBound" in current.get("plans", {})
        proof = dict(unit=k[0], name=k[1], ssa_sha256=digest, checked=True,
                     limit=r["plans"]["StepBound"]["limit"], currentSameInternal=same)
        if not same:
            proof["lean"], proof["certificates"] = cycles.emit([definitions[k]])
        retention.append(proof)
    save(HERE / "retained.json", dict(revision=history.LOOPS, rows=retention))

    pairs = read(HERE / "pairs.json")
    cross = cross_tab(read(historical), pairs)
    save(HERE / "cross-tab.json", cross)
    heaps, reuse = read(HERE / "heap.json"), read(HERE / "reuse.json")
    def plan(r):
        return next(iter(r["plans"].values()))
    def totals(select):
        return table(r for r in verified.values() if select(plan(r)))["all"]
    def transfers(p):
        return p.get("byteLoops") or p.get("moveLoops")
    stats = dict(loopVisits=0, inventory=read(output / "counts.json"),
                 bounds=table(rows), priorReplay=len(retention),
                 identicalInternal=sum(t["currentSameInternal"] for t in retention),
                 byteTransfers=totals(transfers),
                 moveTransfers=totals(lambda p: p.get("moveLoops")),
                 unlowered=totals(lambda p: not transfers(p)),
                 explicitAddresses=totals(lambda p: p.get("explicitAddresses")),
                 edgePricing=totals(lambda p: p.get("edgePricing")),
                 invariantOnly=totals(lambda p: "flow" in p and not p["induction"]),
                 invariantWithRank=totals(lambda p: "flow" in p and p["induction"]),
                 ranked=totals(lambda p: p["induction"]),
                 replayOpen=[key(r) for r in rows if r["status"] == "replay open"],
                 completion=sum(not h.get("exitOnly") for h in heaps),
                 generalCompletion=sum(h["general"] and not h.get("exitOnly") for h in heaps),
                 exitOnly=sum(bool(h.get("exitOnly")) for h in heaps),
                 mutableTraversal=sum(bool(h.get("traversal")) for h in heaps),
                 **executions(pairs),
                 historicalRoots=cross["roots"],
                 rootMatches=sum(bool(r["rootAsCaller"]) for r in cross["historicalRows"]),
                 reuse=len(reuse), sharedStepRows=sum(bool(r["step"]["rows"]) for r in reuse),
                 sharedLoopRows=sum(r["step"]["ranking"] == "ascending" for r in reuse))
    assert stats["ranked"]["expanded"] + stats["invariantOnly"]["expanded"] == len(verified)
    save(HERE / "summary.json", stats)
    save(path, dict(summary=stats, cyclic=rows, prior=retention, heap=heaps, pairs=pairs,
                    directCrossTab=cross, reducedProduct=reuse))
    print(json.dumps(stats, indent=2))


if __name__ == "__main__":
    report(*map(Path, sys.argv[1:]))
