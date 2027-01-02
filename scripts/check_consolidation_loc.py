"""Measure #1015 from committed Git blobs, including moved checker hosts."""
import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BASE = "ddef730c5d702aca8f286152733aeb0ab91156fa"
SHARING = "3a2c62e9b81686f4632f7ce5b4f1860be7151dbe"
SOLVER = "solver/Solver/"
END = SOLVER + "EndToEnd/"
VENDOR = SOLVER + "ThirdParty/EDSL"
# The eight original checkers and the hosts of their shared execution rules.
CHECKERS = ("Block", "Graph", "Bound", "Range", "Exit", "Interleave", "Writes", "WritesBound")
HOSTS = {END + "Linked" + name + ".lean" for name in CHECKERS} | {
    SOLVER + path + ".lean" for path in (
        "Certificate/LinkedBlock", "Certificate/LinkedGraph",
        "Binary/LinkedCfg", "Binary/Control", "EndToEnd/LinkedAllocation")}
BRIDGES = {"solver/isa/Linked.lean", "solver/isa/linked.py"}


def git(*args, data=None, root=None):
    return subprocess.check_output(["git", *args], cwd=root or ROOT, input=data)


def physical_lines(data):
    return data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))


def snapshot(rev, root=None):
    tree = git("ls-tree", "-rz", rev, "--", "solver", root=root)
    paths = {}
    for record in tree.split(b"\0")[:-1]:
        meta, path = record.split(b"\t", 1)
        if path.endswith((b".lean", b".py")):
            paths[path.decode()] = meta.split()[2]
    blobs = git("cat-file", "--batch",
                data=b"".join(oid + b"\n" for oid in paths.values()), root=root)
    result = {}
    pos = 0
    for path, oid in paths.items():
        end = blobs.index(b"\n", pos)
        name, kind, size = blobs[pos:end].split()
        if name != oid or kind != b"blob":
            raise ValueError(f"unexpected Git object for {path}")
        pos = end + 1
        data = blobs[pos:pos + int(size)]
        result[path] = physical_lines(data)
        pos += len(data) + 1
    return result


def groups(paths):
    lean = {p for p in paths if p.startswith(SOLVER) and p.endswith(".lean")}
    linked = {p for p in lean if Path(p).name.startswith("Linked")}
    edsl = {p for p in lean if p.startswith(VENDOR + "/") or
            p in {VENDOR + ".lean", VENDOR + "Source.lean"}}
    cohort = paths & (HOSTS | BRIDGES)
    return {
        "end_to_end": {p for p in lean if Path(p).parent == Path(END)},
        "linked_lean": linked,
        "solver_lean": lean,
        "edsl": edsl,
        "solver_ex_edsl": lean - edsl,
        "linked_with_python": linked | {p for p in paths if p.startswith("solver/") and
                                       Path(p).match("linked*.py")} | (paths & BRIDGES),
        "original_eight_lean_with_hosts": {p for p in cohort if p.endswith(".lean")},
        "original_eight_with_hosts": cohort,
    }


def compare(old, new):
    before, after = groups(set(old)), groups(set(new))
    report = {}
    for key, left in before.items():
        right = after[key]
        a, b = sum(old[p] for p in left), sum(new[p] for p in right)
        report[key] = dict(files=[len(left), len(right)], loc=[a, b], delta=b-a,
                           reduction_pct=round(100 * (a-b) / a, 6) if a else None,
                           meets_25_pct=bool(a and 4 * (a-b) >= a))
    # A dependency changing distribution form earns no deletion credit.
    report["edsl"]["meets_25_pct"] = None
    return report


def relocations(old, new):
    """Record known moves even if later edits defeat similarity detection."""
    moves = {}
    for dest, names in (
        ("Isa", ("Instruction",)),
        ("Certificate", ("LinkedBlock", "LinkedGraph", "LinkedPointer")),
        ("Binary", ("LinkedTable",)),
        ("Core", ("Order", "Projection", "Semantic", "Simulation")),
        ("Flow", ("AccessOrder", "Flow", "CallFrame", "DefinedStores", "Dispatch", "ReadOnly", "SSA")),
    ):
        for name in names:
            src = END + name + ".lean"
            target = SOLVER + dest + "/" + ("Balance" if name == "Flow" else name) + ".lean"
            if src in old and src not in new and target in new:
                moves[src] = dict(destination=target, source_loc=old[src],
                                  host_loc=[old.get(target, 0), new[target]])
    return moves


def audit(base_rev, head_rev, root=None):
    """Measure `base_rev` -> `head_rev` in `root` (default: this repo).

    Returns the `compare` report over both snapshots, plus a
    ``"relocated"`` entry: the `relocations` records for the two
    snapshots, keyed by source path with ``destination``,
    ``source_loc`` and ``host_loc`` (``[baseline, head]`` host
    physical lines). Callers that publish a relocation subtotal can
    derive it from these records instead of re-measuring the moves.
    Raises `subprocess.CalledProcessError` when a revision does not
    resolve or `base_rev` is not an ancestor of `head_rev`.
    """
    base, head = (git("rev-parse", "--verify", "--end-of-options",
                      rev + "^{commit}", root=root).decode().strip()
                  for rev in (base_rev, head_rev))
    git("merge-base", "--is-ancestor", base, head, root=root)
    old, new = snapshot(base, root=root), snapshot(head, root=root)
    return {**compare(old, new), "relocated": relocations(old, new)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default=BASE)
    parser.add_argument("--head", default="HEAD")
    args = parser.parse_args()
    base, head = (git("rev-parse", "--verify", "--end-of-options", rev + "^{commit}").decode().strip()
                  for rev in (args.base, args.head))
    git("merge-base", "--is-ancestor", base, head)
    old, new = snapshot(base), snapshot(head)
    result = compare(old, new)
    moves = relocations(old, new)
    shared = compare(snapshot(SHARING + "^"), snapshot(SHARING))
    sharing = {k: v for k, v in shared.items() if k.startswith("original_eight")}
    print(json.dumps(dict(base=base, head=head, measures=result, relocated=moves,
                          shared_cfg_commit=SHARING, shared_cfg_diff=sharing),
                     indent=2, sort_keys=True))
    if result["end_to_end"]["files"][1] > 18 or result["linked_lean"]["files"][1] > 22:
        raise SystemExit("module count exceeds the consolidation ceiling")


if __name__ == "__main__":
    main()
