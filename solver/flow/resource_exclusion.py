"""Find calls a pack forbids while a counter is held, across direct calls.

A rule with `forbid_while` on the counter marks a forbidden call. Starting from
the counter summaries of resource_tx.py, Lean checks the complemented counter
`OFFSET - held`: acquisitions and releases swap and a forbidden call releases
and reacquires OFFSET, which cannot underflow only if nothing is held.

A function is reported when some path of its control flow graph reaches a
forbidden call while holding more than it held on entry. An accepted root,
entered with the counter at zero, reaches none while holding it. Both rest on
the premises of resource_tx.py, on the complement translation done here and,
for `requires` rules, on the separate counter analysis. Functions without a
summary are not checked.

  python3 solver/flow/resource_exclusion.py --work-dir ir --pack pack.toml \\
      --resource spinlock --out-dir out --json report.json
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys

import resource_tx
import summary

# Larger than any amount a 64-bit counter can gain.
OFFSET = 1 << 64


def effects_of(rule, resource):
    """Counter actions of one pack rule, with its exclusion of the counter."""
    ban = "ban:" + resource
    found = resource_tx.effects_of([e for e in rule if e != ban], resource)
    if found is None:
        return None
    return (["ban"] if ban in rule else []) + found


def complement(acts):
    """Actions on `OFFSET - held`. Entry requirements of the counter are dropped."""
    for kind, value in acts:
        if kind == "ban":
            yield from (("rel", OFFSET), ("acq", OFFSET))
        elif kind != "need":
            yield {"acq": "rel", "rel": "acq"}.get(kind, kind), value


def analyze(paths, rules, resource, limit, flags=0):
    rows = [r for unit, path in paths
            for r in resource_tx.scan(unit, path, rules, resource, flags, effects_of)]
    for row in rows:
        for block in row["blocks"] or []:
            block["acts"] = list(complement(block["acts"]))
    resource_tx.infer(rows, resource_tx.resolve(rows), limit)
    keys = {}
    for i, row in enumerate(rows):
        if "summary" in row:
            keys[i] = len(keys)
    return rows, keys


def held(row):
    """Most held beyond the entry value at a forbidden call, or None if there
    is no such call or every one follows a release of at least OFFSET / 2."""
    req = row["summary"][0]
    return req - OFFSET if req > OFFSET // 2 else None


def render(rows, keys):
    return ("import Solver.Resource.Exclusion\n" + resource_tx.render(rows, keys)
            + """
theorem excluded {f : Nat} {F : Fn} {B : Block} (hf : graph.lookup f = some F)
    (hb : F.blocks[0]? = some B) {K : Nat} (req : F.sum.req ≤ K)
    {c n g b : Nat} {rest : List Act} {k : List Frame}
    (run : Steps graph (initial f B K) ⟨c, false, ⟨g, b, .rel n :: rest⟩ :: k⟩) : n ≤ c :=
  release_enabled checked hf hb req run
""")


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    inputs = ap.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--work-dir", type=Path, help="snapshot of .ll translation units")
    inputs.add_argument("--ir", type=Path, help="one .ll translation unit")
    ap.add_argument("--pack", type=Path, required=True)
    ap.add_argument("--resource", required=True, help="counter named by forbid_while rules")
    ap.add_argument("--root", action="append", default=[], metavar="NAME",
                    help="entered with the counter at zero; fail unless it is accepted")
    ap.add_argument("--limit", type=int, default=16, help="most heights per block")
    ap.add_argument("--flag-mask", type=lambda s: int(s, 0), default=0,
                    help="counter bits that are flags; and/or confined to them is no change")
    ap.add_argument("--out-dir", type=Path, required=True)
    ap.add_argument("--json", type=Path)
    ap.add_argument("--propose-only", action="store_true", help="skip Lean replay")
    args = ap.parse_args()
    rules = summary.load_pack(args.pack)
    if not any("ban:" + args.resource in rule for key, rule in rules.items()
               if key[0] in ("calls", "asm")):
        ap.error(f"no rule has forbid_while {args.resource}")
    paths = ([(args.ir.name, args.ir)] if args.ir else
             [(p.relative_to(args.work_dir).as_posix(), p)
              for p in sorted(args.work_dir.rglob("*.ll"))])
    rows, keys = analyze(paths, rules, args.resource, args.limit, args.flag_mask)
    if not keys:
        ap.error("no function has a summary")
    args.out_dir.mkdir(parents=True, exist_ok=True)
    source = args.out_dir / "ExclusionReplay.lean"
    source.write_text(render(rows, keys))
    if not args.propose_only:
        subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true",
                        str(source.resolve())], cwd=resource_tx.ROOT, check=True)
    defined = [r for r in rows if r["unit"] != "*"]
    checked = [r for r in defined if "summary" in r]
    findings = [dict(unit=r["unit"], name=r["name"], held=held(r))
                for r in checked if (held(r) or 0) > 0]
    rejected = []
    for name in args.root:
        matches = [r for r in defined if r["name"] == name]
        if not matches or any("summary" not in r or (held(r) or 0) > 0 for r in matches):
            rejected.append(name)
    stats = dict(
        resource=args.resource, functions=len(defined), checked=len(checked),
        findings=len(findings),
        unchecked=dict(Counter(r["reason"] for r in defined if "summary" not in r)),
        rejected_roots=sorted(rejected), replayed=not args.propose_only)
    if args.json:
        args.json.write_text(json.dumps(dict(stats=stats, findings=findings), indent=1))
    print(json.dumps(stats))
    return 1 if rejected else 0


if __name__ == "__main__":
    sys.exit(main())
