#!/usr/bin/env python3
"""Replay structural LLVM equivalence and both worlds' declared Flow contracts.

Equality of the extracted typed functions proves Equiv for all arguments,
initial runtimes and fuel bounds. This is deliberately incomplete: changed SSA
names or algebraically different bodies may remain unproved. It proves return
observations, including equal traps, under the existing call-return oracle; it
does not prove absolute UB freedom, memory effects or callback interleavings.
Only scalar integer instructions, direct calls and ordinary control flow are
supported. Each pair also needs a Flow certificate under its external pack.
Generated proof input is ephemeral and every certificate passes AxiomGate.
"""

import argparse
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor/llvm"))
sys.path.insert(0, str(ROOT / "solver/flow"))
import extract
import summary
import cache
import protocol

OPS = frozenset(("add sub mul and or xor shl lshr ashr udiv sdiv urem srem "
                 "icmp select zext sext trunc phi call br cbr switch ret unreachable").split())


def scalar(ty):
    return isinstance(ty, str) and re.fullmatch(r"i[1-9][0-9]*", ty) is not None


def definition(fn, name):
    if not scalar(fn["ret"]) or not all(map(scalar, fn["ptypes"])):
        raise ValueError("only integer function signatures are supported")
    for _, block in fn["blocks"]:
        for ins in block:
            if ins["op"] not in OPS or "site" in ins or ins.get("indirect"):
                raise ValueError(f"unsupported relational instruction: {ins['op']}")
            for key in ("ty", "from", "to"):
                if key in ins and not scalar(ins[key]):
                    raise ValueError(f"unsupported relational type: {ins[key]}")
    out = io.StringIO()
    extract.emit_lean_fn(out, dict(fn, name=name))
    return out.getvalue().partition("\ndef asmSites_")[0] + "\n"


def certificate(pairs, functions, rules):
    pieces = ["import Solver.Llvm.Equiv\n", cache.SCAN_HEADER,
              "open Klean.Llvm\n"]
    verdicts = []
    for i, ((old_name, new_name), (a, b)) in enumerate(zip(pairs, functions, strict=True)):
        # Keep both independent extracted definitions; only their display names
        # are changed. Register names, flags, operands and block labels survive.
        pieces.extend([f"namespace Before{i}\n", definition(a, "body"), "end Before" + str(i) + "\n",
                       f"namespace After{i}\n", definition(b, "body"), "end After" + str(i) + "\n"])
        pieces.append(f"theorem cert_{4*i} : Equiv Before{i}.fn_body After{i}.fn_body :=\n"
                      f"  equiv_of_eq (by rfl)\n")
        boundaries = []
        for side, fn in enumerate((a, b), 1):
            projection = summary.project(fn, rules, set())
            # Explicit empty boundaries prevent inferred entry/exit assumptions
            # when the pair has no named function contract.
            if projection[1] is None:
                projection = (projection[0], [[], []])
            status, proof = summary.obligation(fn, projection)
            if status != "candidate":
                raise ValueError(f"{fn['name']}: Flow {status}")
            boundaries.append(proof[2:])
            pieces.append(summary.render_scan(4*i + side, proof))
        if boundaries[0] != boundaries[1]:
            raise ValueError("Flow boundary mismatch between paired functions")
        left, right = (json.dumps(boundary) for boundary in boundaries)
        pieces.append(f"theorem cert_{4*i+3} :\n"
                      f"    ({left} : List (List String)) = {right} := by rfl\n")
        verdicts.append(dict(old=old_name, new=new_name))
    return "".join(pieces), verdicts


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("old", type=Path)
    ap.add_argument("new", type=Path)
    ap.add_argument("--fn", help="same symbol in both worlds")
    ap.add_argument("--pack", type=Path, required=True,
                    help="TOML with [equiv].pairs and flow_pack (relative to this file)")
    ap.add_argument("--json", type=Path)
    args = ap.parse_args(argv)
    try:
        spec = tomllib.loads(args.pack.read_text())
        config = spec.get("equiv")
        if (set(spec) != {"equiv"} or not isinstance(config, dict) or
                set(config) - {"pairs", "flow_pack", "protocol_pack"} or
                not isinstance(config.get("flow_pack"), str) or not config["flow_pack"]):
            raise ValueError("expected [equiv] with pairs and a flow_pack path")
        pairs = [[args.fn, args.fn]] if args.fn else config.get("pairs")
        if not isinstance(pairs, list) or not pairs or any(
                not isinstance(p, list) or len(p) != 2 or
                any(not isinstance(n, str) or not n for n in p) for p in pairs):
            raise ValueError("expected nonempty pairs of function names")
        if len({tuple(p) for p in pairs}) != len(pairs):
            raise ValueError("duplicate relational pair")
        rules = summary.load_pack(args.pack.parent / config["flow_pack"])
        names, contracts = set(), None
        if "protocol_pack" in config:
            if not isinstance(config["protocol_pack"], str):
                raise ValueError("expected a protocol pack path")
            names, contracts = protocol.load(args.pack.parent / config["protocol_pack"])
        before = protocol.select(args.old, names | {p[0] for p in pairs})
        after = protocol.select(args.new, names | {p[1] for p in pairs})
        code, verdicts = certificate(pairs, [(before[a], after[b]) for a, b in pairs], rules)
        count = 4 * len(verdicts)
        worlds = {}
        if contracts:
            code = protocol.IMPORTS + code
            for side, functions in (("old", before), ("new", after)):
                extra, worlds[side] = protocol.obligations(functions, contracts, count)
                count += worlds[side]["certificates"]
                code += extra
        cache.run_lean(code, count, cache.MEMORY_MIB)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as err:
        print(f"equivalence unproved: {err}", file=sys.stderr)
        if args.json:
            args.json.write_text(json.dumps(dict(status="unproved", method="structural")) + "\n")
        return 1
    report = dict(status="proved", method="structural", pairs=verdicts,
                  flow_certificates=2 * len(verdicts), flow_relation="equal-entry-exit",
                  observation="return-or-trap")
    if worlds:
        report["protocol"] = worlds
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
