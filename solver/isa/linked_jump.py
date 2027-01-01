"""Replay RIP-relative ELF64 jump stubs against the dynamic relocation table."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
KINDS = {"R_X86_64_GLOB_DAT": 6, "R_X86_64_JUMP_SLOT": 7}

# Only numeric proposals enter the proof. Lean reads the program headers,
# dynamic relocations and executable bytes directly from the input file.
DRIVER = r"""
import Solver.Certificate.LinkedJump
import Solver.AxiomGate
open Lean Elab Command Solver.Certificate.LinkedImage Solver.Certificate.LinkedJump
set_option maxRecDepth 8192
run_cmd do
  let some path ← IO.getEnv "KLEAN_ELF" | throwError "missing ELF"
  let file ← IO.FS.readBinFile path
  let bias : Nat := BIAS
  let some l := layout file bias | throwError "unsupported layout"
  unless valid l (fun _ => 0) do throwError "invalid relocation footprint"
  let proposals : Array (Nat × Nat × Nat × List Nat) := ROWS
  for (addr, site, kind, data) in proposals, i in [:proposals.size] do
    unless l.slots.any (fun r => r.site == site + bias && r.kind == kind) do
      throwError "missing dynamic relocation at {site}"
    let some bs := project l (addr + bias) data.length | throwError "unmapped stub at {addr}"
    unless bs.map UInt8.toNat == data do throwError "incorrect jump bytes at {addr}"
    let name := Name.mkSimple s!"jump_{i}"
    let id := mkIdent name
    elabCommand (← `(theorem $id : Verified $(quote addr) $(quote bias) $(quote site)
      $(quote kind) ($(quote data).map UInt8.ofNat) := verified (by decide +kernel)))
    unless Klean.constantOk (← getEnv) name do throwError "jump audit failed"
  IO.println s!"checked {proposals.size}"
"""


def propose(path, imports):
    """Use section labels only for discovery. Names are inventory metadata."""
    def lines(*cmd):
        return subprocess.check_output([*cmd, path], text=True,
                                       env=dict(os.environ, LC_ALL="C")).splitlines()

    slots = {}
    for line in lines("readelf", "-Wr"):
        fields = line.split()
        if len(fields) >= 5 and fields[2] in KINDS and fields[4] in imports:
            site = int(fields[0], 16)
            if site in slots:
                raise ValueError("duplicate relocation site")
            slots[site] = fields[4], fields[2]

    rows = []
    in_plt = False
    for line in lines("objdump", "-dw"):
        if line.startswith("Disassembly of section "):
            in_plt = line.split()[-1] in {".plt:", ".plt.got:", ".plt.sec:"}
        if not in_plt:
            continue
        fields = line.split("\t")
        if len(fields) < 3 or not fields[0].endswith(":"):
            continue
        bs = bytes.fromhex(fields[1])
        if len(bs) != 6 or bs[:2] != b"\xff\x25":
            continue
        pc = int(fields[0][:-1], 16)
        site = pc + len(bs) + int.from_bytes(bs[2:], "little", signed=True)
        if site in slots:
            symbol, kind = slots[site]
            rows.append(dict(symbol=symbol, kind=kind, site=site, address=pc, text=bs.hex()))
    return rows


def verify(path, bias, rows):
    proposals = ", ".join(
        f"({int(r['address'])}, {int(r['site'])}, {KINDS[r['kind']]}, {list(bytes.fromhex(r['text']))})"
        for r in rows)
    code = DRIVER.replace("BIAS", str(int(bias))).replace("ROWS", f"#[{proposals}]")
    run = subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                         input=code, text=True, cwd=ROOT, stdout=subprocess.PIPE,
                         env=dict(os.environ, KLEAN_ELF=str(path.resolve())))
    if run.returncode or run.stdout.splitlines()[-1:] != [f"checked {len(rows)}"]:
        raise ValueError(f"jump replay failed: {run.stdout[-2000:]}")


def replay(path, imports, bias=0):
    digest = sha256(path.read_bytes()).hexdigest()
    imports = set(imports)
    rows = propose(path, imports)
    verify(path, bias, rows)
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError("ELF changed during jump replay")
    covered = {r["symbol"] for r in rows}
    count = len(covered)
    return dict(sha256=digest, load_bias=bias, unit="distinct imported function name",
                theorem="Solver.Certificate.LinkedJump.verified",
                property="one indirect jump to the canonical value installed in the relocation slot",
                tiers=dict(Extracted=len(imports), LocallyCertified=count,
                           ConditionallyMachineVerified=count, ClosedForProperty=count),
                missing=sorted(imports - covered), entries=rows)
