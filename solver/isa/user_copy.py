"""Propose forward byte-copy sites from a packed relative exception table."""
import argparse
from collections import Counter
import json
import os
import re
from pathlib import Path
import struct
import subprocess
import tomllib

from linked import ROOT, digest, translated


def propose(elf, raw, loads, policy):
    sections = subprocess.check_output(["readelf", "-SW", elf], text=True)
    pattern = (r"^\s*\[\s*(\d+)\]\s+" + re.escape(policy["section"]) +
               r"\s+PROGBITS\s+(\w+)\s+(\w+)\s+(\w+)")
    matches = re.findall(pattern, sections, re.MULTILINE)
    if len(matches) != 1:
        raise ValueError("expected one exception table")
    table = int(matches[0][0])
    base, off, size = (int(x, 16) for x in matches[0][1:])
    if off + size > len(raw) or size % 12:
        raise ValueError("truncated relative exception table")
    entries = struct.iter_unpack("<iiI", raw[off:off+size])
    seen = set()
    rows, rejected = [], Counter()
    for index, (insn, fix, kind) in enumerate(entries):
        slot = base + 12 * index
        pc, target = slot + insn, slot + 4 + fix
        if pc in seen:
            raise ValueError("ambiguous fault PC")
        seen.add(pc)
        if kind != policy["kind"]:
            rejected["other_policy"] += 1
            continue
        for j, (start, va, pa, span, _, flags) in enumerate(loads):
            if not (flags & 1 and va <= pc and pc + 2 <= va + span):
                continue
            pos = start + pc - va
            if raw[pos:pos+2] != b"\xf3\xa4":
                rejected["other_instruction"] += 1
            elif not (va <= slot and slot + 12 <= va + span and
                      start + slot - va == off + 12 * index and va <= target < va + span
                      and target != pc):
                rejected["unsupported_layout"] += 1
            else:
                rows.append(dict(pc=pc, text=pa+pc-va, slot=slot, record=pa+slot-va,
                                 kind=kind, target=target, segment=j, table=table,
                                 index=index, offset=off+12*index))
            break
        else:
            rejected["no_executable_mapping"] += 1
    return rows, rejected


def replay(elf, pack, work):
    work.mkdir(parents=True, exist_ok=False)
    original, config = digest(elf), digest(pack)
    policy = tomllib.loads(pack.read_text())["fixup"]
    raw = elf.read_bytes()
    maps = translated.layout(raw)
    if maps is None:
        raise ValueError("invalid physical layout")
    header, loads, _ = maps
    rows, rejected = propose(elf, raw, loads, policy)
    source = work / "ElfData.lean"
    with source.open("w") as out:
        translated.emit(out, header, loads)
    proof = work / "UserCopyReplay.lean"
    with proof.open("w") as out:
        print("import ElfData\nimport Solver.EndToEnd.UserCopy\nimport Solver.AxiomGate",
              file=out)
        print("open Solver.EndToEnd.UserCopy", file=out)
        for row in rows:
            j = row["segment"]
            name = row["theorem"] = f'copySite{row["index"]}'
            fields = ("pc", "text", "slot", "record", "kind", "target", "table", "index", "offset")
            args = ", ".join(str(row[k]) for k in fields)
            print(f"theorem {name} : Receipt binary ⟨{args}⟩ :=", file=out)
            print(f"  replay virtParsed physParsed virt{j}Valid virt{j}Mem phys{j}Valid phys{j}Mem",
                  file=out)
            print("    " + " ".join(["(by decide +kernel)"] * 4), file=out)
            print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                  'throwError "copy replay audit failed"', file=out)
    env = dict(os.environ, LEANCC_ELF=str(elf))
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    subprocess.run([*lean, f"--root={work}", "-o", source.with_suffix(".olean"), source],
                   cwd=ROOT, env=env, check=True)
    env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(work), env.get("LEAN_PATH"))))
    subprocess.run([*lean, proof], cwd=ROOT, env=env, check=True)
    if (digest(elf), digest(pack)) != (original, config):
        raise ValueError("input changed during replay")
    path = work / "user_copy.jsonl"
    path.write_text("".join(json.dumps(row, sort_keys=True) + "\n" for row in rows))
    count = len(rows)
    report = dict(elf_sha256=original, pack_sha256=config, proof_sha256=digest(proof),
                  image_proof_sha256=digest(source), receipts_sha256=digest(path),
                  property="Forward byte-copy prefix and physical frame with relative fault fixup",
                  unit="exception table record", rejected=rejected,
                  scope="SC, fixed effective translations, ordered non-aliasing, protected text and "
                        "record. Table selection and handler implementation remain external.",
                  tiers=dict(Extracted=count+sum(rejected.values()), LocallyCertified=count,
                             ConditionallyMachineVerified=count, ClosedForProperty=0))
    # A record proves a static binding even though executing the handler is open.
    report["binding"] = dict(
        property="Loaded REP MOVSB and matching relative fixup in an allocated ELF section",
        unit="exception table record",
        tiers=dict(Extracted=count+sum(rejected.values()), LocallyCertified=count,
                   ConditionallyMachineVerified=count, ClosedForProperty=count))
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--pack", required=True, type=Path)
    parser.add_argument("--work-dir", required=True, type=Path)
    args = parser.parse_args()
    print(json.dumps(replay(args.elf.resolve(), args.pack.resolve(), args.work_dir.resolve())))
