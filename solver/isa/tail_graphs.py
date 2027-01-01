"""Check direct jumps that resume execution in a conditional graph."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

if __package__:
    from . import pointers
else:
    import pointers

ROOT = Path(__file__).resolve().parents[2]


def replay(elf, work, ranges, blocks, digest):
    raw = elf.read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError("ELF changed before graph replay")
    loads, header = pointers.load_map(raw, elf)
    lines = ["import Solver.EndToEnd.LinkedGraphTail", "import Solver.AxiomGate",
             "open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd.LinkedGraphTail",
             "noncomputable section", "set_option maxHeartbeats 0", "set_option maxRecDepth 8192",
             *header]
    extents = Counter(pc for pc, _ in ranges)
    graphs = {int(r["pc"], 16): r for r in blocks if r["exit"] == "conditional_graph"
              and extents[int(r["pc"], 16)] == 1}
    _, symbols = pointers.inventory(raw, set())
    groups = defaultdict(list)
    jumps = [r for r in blocks if r["exit"] == "direct_jump"]

    def checked(row):
        pc, n = int(row["pc"], 16), row["size"]
        idx, _, flags = pointers.locate(loads, pc, n)
        if not flags & 1:
            raise ValueError("expected executable segment")
        table, symbol = symbols[pc, n]
        return idx, f"⟨{pc}, {pointers.body(row)}, {table}, {symbol}⟩"

    for src in jumps:
        parts = pointers.body(src)
        # Only a proposal. Lean decodes the jump and proves the final RIP.
        disp = int.from_bytes(bytes(parts[-1][1:]), "little", signed=True)
        dst = graphs.get((int(src["pc"], 16) + src["size"] + disp) % (1 << 64))
        if dst is None:
            continue
        a, left = checked(src)
        b, right = checked(dst)
        groups[a, b].append((src, dst, f"({left}, {right})"))

    receipts = []
    for (a, b), group in sorted(groups.items()):
        for j in range(0, len(group), 8):
            batch = group[j:j+8]
            name = f"graphs{len(receipts)}"
            vals = ", ".join(item for _, _, item in batch)
            lines.extend([f"def {name} : List (Range × Range) := [{vals}]",
                          f"theorem {name}_ok : ∀ r ∈ {name}, Receipt binary image r.1 r.2 :=",
                          f"  batch parsed ok{a} mem{a} ok{b} mem{b} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name}_ok do "
                          'throwError "graph transfer audit failed"'])
            receipts.extend(dict(pc=s["pc"], target=d["pc"], source=s["theorem"],
                                 destination=d["theorem"], theorem=f"{name}_ok", residual=[])
                            for s, d, _ in batch)
    proof = work / "TailGraphs.lean"
    code = "\n".join(lines) + "\n"
    proof.write_text(code)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    if proof.read_text() != code or elf.read_bytes() != raw:
        raise ValueError("graph transfer replay input changed")
    ledger = work / "tail-graphs.jsonl"
    ledger.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in receipts))
    count = len(receipts)
    return dict(unit="straight-line range ending in a direct jump",
                property="Memory preservation through every finite prefix of a conditional target",
                targets=len({r["target"] for r in receipts}),
                tiers=dict(Extracted=len(jumps), LocallyCertified=count,
                           ConditionallyMachineVerified=count, ClosedForProperty=count),
                proof_sha256=sha256(code.encode()).hexdigest(),
                receipts_sha256=sha256(ledger.read_bytes()).hexdigest())
