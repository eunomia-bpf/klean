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
    category = row["category"]
    if category == discharge.BARRIER:
        if row["instruction"] or row.get("cfg") or not row.get("machine_effect"):
            raise ValueError("inconsistent barrier mapping")
        return row["machine_effect"], discharge.barrier_shape(site)
    if category not in discharge.BACKEND.values() or row.get("cfg"):
        if "machine_effect" in row:
            raise ValueError("unexpected direct machine receipt")
        return None
    case = discharge.lower(site)
    name = row["instruction"]
    if (not isinstance(case, discharge.Case) or discharge.BACKEND[case.arch] != category
            or case.kind or case.reason or not name or row.get("machine_effect") != name + "Machine"):
        raise ValueError("inconsistent direct instruction mapping")
    return name, case


def replay(cases, counts, asm, lock, cache):
    """Only return counts once all distinct effects pass the kernel and audit."""
    if cases.keys() != counts.keys():
        raise ValueError("instruction proof set differs from site references")
    direct, barriers = {}, {}
    hashes = []
    for batch in cache.shards(cases.items(), 32):
        code = "import Solver.Isa.Instruction\n" + discharge.PRELUDE
        for i, (name, case) in enumerate(batch):
            if not isinstance(case, discharge.Case):
                barriers[name] = counts[name]
                code += discharge.barrier_certificate(case, f"cert_{i}")
                continue
            data = discharge.encode(case, "llvm-mc")
            record = asm["instructions"][name]
            if (record["bytes"] != data.hex() or record["arch"] != case.arch
                    or record["asm"] != case.asm or record["direct_sites"] != counts[name]
                    or record["machine_effect"] != name + "Machine"):
                raise ValueError("canonical instruction binding mismatch")
            if case.arch == "x86_64":
                if record["instr"] != f"X86.Instr.mk ({case.op}) {len(data)}":
                    raise ValueError("instruction mismatch")
                if case.test_byte and record.get("condition") != case.test_byte[1]:
                    raise ValueError("TEST condition mismatch")
                if case.cmpxchg_size and record.get("machine_lemma") != "Solver.Certificate.LockCmpxchg.replay":
                    raise ValueError("CMPXCHG receipt mismatch")
            elif record["word"] != f"0x{int.from_bytes(data, 'little'):08x}":
                raise ValueError("instruction word mismatch")
            direct[name] = counts[name]
            code += discharge.certificate(case, data, f"op_{i}")
            code += discharge.machine_certificate(case, data, f"op_{i}", f"cert_{i}")
        code += cache.AUDIT.format(len(batch))
        guard = ["flock", lock] if lock is not None else []
        subprocess.run([*guard, "lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true",
                        "--stdin"], cwd=ROOT, input=code, text=True, check=True)
        hashes.append(sha256(code.encode()).hexdigest())
    machine = asm["machine"]
    if (direct != machine["by_instruction"] or barriers != machine["barriers"]
            or machine["residual"] != ["binaryBinding"]):
        raise ValueError("machine proof counts disagree")
    return dict(machine, theorem="Solver.EndToEnd.Instruction.replay",
                sites=counts.total(), shard_sha256=hashes)
