"""Bind direct sequential instruction receipts to machine contracts."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "solver/isa"))
import discharge


def direct(site, row):
    """Re-lower the entire site. Never select one edge of a template."""
    if row["category"] != "x86lean" or row.get("cfg"):
        return None
    case = discharge.lower(site)
    if (not isinstance(case, discharge.Case) or case.arch != "x86_64"
            or case.kind or case.reason or not row["instruction"]):
        raise ValueError("inconsistent direct instruction mapping")
    return case


def certificate(i, case, data):
    """Reuse the local law and require its precise right side in the contract."""
    name = f"op_{i}"
    local = discharge.certificate(case, data, name)
    law = case.law or "dataOf (X86.step INSTR u) = dataOf (u.setRip nr) := rfl"
    bindings, eq, result = law.partition("dataOf (X86.step INSTR u) = ")
    rhs, proof, _ = result.partition(" := ")
    if not eq or not proof:
        raise ValueError("unrecognized sequential instruction equation")
    return local + f"""
def entry_{i} : Entry where
  op := {name}Instr
  effect u :=
    let nr := u.rip + {len(data)}
    {bindings}{rhs}
theorem cert_{i} (selectKey : EnvSpec.Asm.Key → Bool) :
    Verified (occurrences selectKey entry_{i}) :=
  replay (e := entry_{i}) {name}Effect selectKey
"""


def replay(cases, counts, instructions, lock, cache):
    """Only return counts once all distinct effects pass the kernel and audit."""
    if cases.keys() != counts.keys():
        raise ValueError("instruction proof set differs from site references")
    hashes = []
    for batch in cache.shards(cases.items(), 32):
        code = "import Solver.EndToEnd.Instruction\n" + discharge.PRELUDE
        code += "\nopen Solver.EndToEnd.Instruction\n"
        for i, (name, case) in enumerate(batch):
            data = discharge.encode(case, "llvm-mc")
            record = instructions[name]
            if (record["bytes"] != data.hex() or record["arch"] != case.arch
                    or record["asm"] != case.asm or
                    record["instr"] != f"X86.Instr.mk ({case.op}) {len(data)}"):
                raise ValueError("canonical instruction binding mismatch")
            code += certificate(i, case, data)
        code += cache.AUDIT.format(len(batch))
        subprocess.run(["flock", lock, "lake", "env", "lean", "-j2", "-DwarningAsError=true",
                        "--stdin"], cwd=ROOT, input=code, text=True, check=True)
        hashes.append(sha256(code.encode()).hexdigest())
    return dict(theorem="Solver.EndToEnd.Instruction.replay", residual=["binaryBinding"],
                sites=counts.total(), by_instruction=counts, shard_sha256=hashes)
