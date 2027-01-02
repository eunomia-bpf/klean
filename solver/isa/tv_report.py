"""Replay both translation scopes and reconcile disjoint identity sets.

A prefix names the candidate snapshots and receipt streams for one image.
Use the same image label across revisions. No counts are inferred from
source names alone, and a sampled execution never supplies a proof.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import tempfile

import tv


def replay(image, ir, prefix):
    """Share file binding and common proofs, keeping range proofs separate."""
    elf = tv.Elf(image)
    header, loads, _ = tv.translated.layout(elf.data)
    pop = {}
    rows = list(tv.body_candidates(elf, ir, loads, pop))
    Path(prefix + ".projection").write_text(json.dumps(rows))
    Path(prefix + ".pop").write_text(json.dumps(pop))
    with (tempfile.TemporaryDirectory(dir=tv.ROOT / ".lake") as tmp,
          open(prefix + ".strict.jsonl", "w") as strict,
          open(prefix + ".body.jsonl", "w") as body):
        work = Path(tmp)
        tv.prepare(image, work, header, loads)
        attempts = []
        for row in rows:
            attempts.append(row)
            if row["body_only"] and row["result_range"]:
                attempts.append(dict(row, body_only=False, bounds=row["result_range"]))
        for batch in tv.cache.shards(sorted(attempts, key=lambda r: (r["fuel"], r["size"])), 30):
            for proofs in tv.cache.shards(tv.propose(batch, work), 16):
                for receipt in tv.replay(proofs, work):
                    if "bounds" not in receipt:
                        print(json.dumps(receipt), file=body)
                    if not receipt["body_only"]:
                        print(json.dumps(receipt), file=strict)


def reconcile(image, prefixes):
    """Compare archived strict/body streams, including the early triple format."""
    sets, totals, names = {}, {}, {}
    pop = None

    def identity(row):
        pc, name = row["pc"], row["name"]
        if names.setdefault(pc, name) != name:
            raise ValueError(f"{image} conflicting symbols at {pc}")
        return image, pc, name

    for index, prefix in enumerate(prefixes):
        label = str(index)
        here = json.loads(Path(prefix + ".pop").read_text())
        here.pop("eligible_candidates", None)
        if pop is not None and pop != here:
            raise ValueError(f"{image} population changed")
        pop = here
        before = Path(prefix + ".before")
        if before.exists():
            for name, pc, status in json.loads(before.read_text()):
                key = identity(dict(name=name, pc=pc))
                sets.setdefault(label + ".prior.eligible", set()).add(key)
                if status == "universal":
                    sets.setdefault(label + ".prior.proved", set()).add(key)
        projection = Path(prefix + ".projection")
        if not projection.exists():
            projection = Path(prefix + ".final")
        rows = json.loads(projection.read_text())
        for scope in ("strict", "body"):
            tag = label + "." + scope
            candidates = rows
            if scope == "strict":
                snapshot = Path(prefix + ".last")
                candidates = (json.loads(snapshot.read_text()) if snapshot.exists() else
                              [r for r in rows if not r["body_only"] or r.get("result_range")])
            eligible = {identity(r) for r in candidates}
            if len(eligible) != len(candidates):
                raise ValueError(f"{image} {tag} duplicate candidate")
            with open(prefix + "." + scope + ".jsonl") as source:
                receipts = list(map(json.loads, source))
            if any(identity(r) not in eligible or (scope == "strict" and r.get("body_only"))
                   for r in receipts):
                raise ValueError(f"{image} out-of-scope receipt in {tag}")
            proved = {identity(r) for r in receipts if r["kind"] != "specific_input"}
            totals[tag] = tv._scoped_report(receipts, dict(pop, eligible_candidates=len(eligible)))
            if totals[tag]["universal_total"] != len(proved):
                raise ValueError(f"{image} unknown proof kind in {tag}")
            sets[tag + ".eligible"] = eligible
            sets[tag + ".proved"] = proved
    return sets, totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--replay", nargs=3, metavar=("ELF", "IR", "PREFIX"))
    modes.add_argument("--compare", nargs="+", action="append",
                       help="image label followed by chronological prefixes, repeat per image")
    parser.add_argument("--identities", type=Path, help="write every identity and its membership mask")
    args = parser.parse_args()
    if args.replay:
        image, ir, prefix = args.replay
        replay(Path(image).resolve(), Path(ir).resolve(), prefix)
        return
    sets, results, overall = {}, {}, {}
    for image, *prefixes in args.compare:
        if not prefixes or image in results:
            parser.error("each image needs a unique label and at least one prefix")
        groups, results[image] = reconcile(image, prefixes)
        if sets and groups.keys() != sets.keys():
            parser.error("snapshots must cover the same revisions")
        for label, group in groups.items():
            sets.setdefault(label, set()).update(group)
        for label, counts in results[image].items():
            overall.setdefault(label, Counter()).update(counts)
    masks = Counter()
    identities = []
    for key in sorted(set().union(*sets.values())):
        mask = "".join("1" if key in group else "0" for group in sets.values())
        masks[mask] += 1
        identities.append([*key, mask])
    if args.identities:
        args.identities.write_text(json.dumps(identities, indent=2))
    changes = {}
    for scope in ("strict", "body"):
        history = [s for s in sets if s.endswith("." + scope + ".proved")]
        for left, right in zip(history, history[1:]):
            a, b = sets[left], sets[right]
            changes[left + " -> " + right] = dict(kept=len(a & b), gained=len(b - a), lost=sorted(a - b))
    print(json.dumps(dict(images=results, total=overall, membership=list(sets), disjoint=masks,
                          changes=changes), indent=2))


if __name__ == "__main__":
    main()
