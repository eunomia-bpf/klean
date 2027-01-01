"""Compare audited memory effects with the earlier scalar SSA checkers."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
import forward
import reduced_product as rp
import ssa


def baseline(files):
    header = "".join(f"import Solver.EndToEnd.{name}\n" for name in rp.MEMORY)
    header += "open Klean.Llvm\nset_option maxRecDepth 100000\n"
    pending = []

    def flush():
        if pending:
            rp.cache.run_lean(header + "".join(pending), len(pending), rp.cache.MEMORY_MIB)
            pending.clear()

    for path in files:
        for fn in rp.extract.iter_functions(path.read_text()):
            code = rp.declaration(fn)
            closed = []
            for key, plan in ssa.plans(fn).items():
                prop = ssa.PROPERTIES[key][0]
                if prop not in rp.MEMORY or plan.get("residual") or "Instr.extram " in code:
                    continue
                if key == "access_order" and "Val.undef" in code:
                    continue
                i = len(pending)
                name = f"Before{i}.fn_{rp.extract.lean_symbol(fn['name'])}"
                pending.append(f"namespace Before{i}\n{code}end Before{i}\n" +
                               ssa.certificate(i, name, key, plan))
                if len(pending) == 16:
                    flush()
                closed.append(prop)
            external = any(ins["op"] == "call" and "checked" not in ins and not forward.intrinsic(ins)
                           for _, _, ins in rp.extract.instructions(fn))
            yield str(path), fn["name"], sha256(code.encode()).hexdigest(), closed, external
    flush()


def compare(directory, report):
    data = json.loads(report.read_text())
    assert data["theorem"] == "Klean.Llvm.Reduced.certifyEffects"
    files = sorted(directory.rglob("*.ll"))
    assert data["ir_sha256"] == {str(f): sha256(f.read_bytes()).hexdigest() for f in files}
    old, new, lost, added = Counter(), Counter(), Counter(), Counter()
    local_old, local_new, summaries = Counter(), Counter(), Counter()
    for result, row in zip(baseline(files), data["functions"], strict=True):
        path, name, digest, before, external = result
        assert (path, name) == (row["file"], row["name"])
        after = row["properties"]
        if after:
            assert row["status"] == "closed" and digest == row["ssa_sha256"]
        if not external:
            local_old.update(before)
            local_new.update(after)
        if row.get("uses_summary"):
            summaries.update(after)
        old.update(before)
        new.update(after)
        added.update(set(after) - set(before))
        lost.update(set(before) - set(after))
    for key in rp.MEMORY:
        assert data["tiers"][key]["ClosedForProperty"] == new[key]
        print(key, dict(before=old[key], after=new[key], added=added[key], lost=lost[key],
                        without_external_calls=[local_old[key], local_new[key]],
                        with_return_summaries=summaries[key]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    compare(args.directory, args.report)
