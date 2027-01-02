#!/usr/bin/env python3
"""Run `klean-solve flow calls` on direct chains, linked calls and their counterexamples.
Run from the repository root after `lake build` and `lake build klean-solve`."""
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]

def run(*flags):
    with tempfile.TemporaryDirectory() as out:
        report = Path(out) / "calls.json"
        subprocess.run([ROOT / ".lake/build/bin/klean-solve", "flow", "calls",
                        "--work-dir", ROOT / "tests/calls/ir", "--json", report, *flags],
                       cwd=ROOT, check=True)
        data = json.loads(report.read_text())
    return data, {(row["unit"], row["name"]): row["status"] for row in data["functions"]}


def named(unit, **rows):
    return {(unit + ".ll", name): status.replace("_", "-") for name, status in rows.items()}


local = {
    **named("chains", mix="closed", clamp="closed", chain="closed", forward="closed",
            relay="closed", pick="closed", ratio="not_closed", uses_ratio="not_closed",
            flagged="not_closed", uses_flagged="not_closed", even="not_closed",
            odd="not_closed", pick_open="not_closed", replaceable="replaceable_definition",
            uses_replaceable="call_abi", external="external_call", dispatch="indirect_call",
            wrong_width="call_abi", indirect="indirect_call"),
    **named("provider", twice="closed", step="closed", via_step="closed", shared="closed",
            soft="replaceable_definition"),
    **named("user", uses_twice="external_call", outer="not_closed", uses_via="external_call",
            uses_soft="external_call"),
    **named("collide", step="closed", collides="external_call", uses_shared="external_call"),
    **named("twin", shared="closed"),
    **named("scalars", bounds="closed", bits="closed", same="closed", frozen="closed",
            zero_poison="not_closed", min_poison="not_closed", flag_open="not_closed",
            frozen_undef="unsupported_instruction", assumes="closed"),
    **named("lifetime", marked="closed", bad_marked="unsupported_instruction"),
    **named("bits", low_sum="closed", open_sum="not_closed", join="closed",
            overlap="not_closed", upper="closed", upper_signed="not_closed",
            halved="closed", widened="not_closed", bit="closed", bit_signed="not_closed",
            bit_wide="not_closed"),
}

data, status = run()
assert status == local, status
coverage = data["coverage"]
assert coverage["ClosedForProperty"] == coverage["ConditionallyMachineVerified"] == 23, coverage
assert data["closed_over_linked_definitions"] == 0, data

# Linking closes the unit-crossing chains, but only conditionally.
data, status = run("--link")
assert status == {**local,
                  **named("user", uses_twice="closed", outer="closed", uses_via="closed"),
                  **named("collide", collides="link_name_collision")}, status
coverage = data["coverage"]
assert coverage["ClosedForProperty"] == 23, coverage
assert coverage["ConditionallyMachineVerified"] == 26, coverage
assert {row["name"] for row in data["functions"] if row.get("linked")} == \
    {"uses_twice", "outer", "uses_via"}, data["functions"]

# A raw `.ll` entry rejects a return whose operand disagrees with the declared
# return type, in both directions, without losing valid controls.
returns = """target triple = "x86_64-unknown-linux-gnu"
define void @void_ok() {
entry:
  ret void
}
define i32 @int_ok() {
entry:
  ret i32 3
}
define i32 @void_in_int() {
entry:
  ret void
}
define void @value_in_void() {
entry:
  ret i32 3
}
define i32 @mixed_return(i1 %c) {
entry:
  br i1 %c, label %some, label %none
some:
  ret i32 1
none:
  ret void
}
define i32 @calls_bad() {
entry:
  %x = call i32 @void_in_int()
  ret i32 %x
}
"""
with tempfile.TemporaryDirectory() as tmp:
    src, report = Path(tmp) / "returns.ll", Path(tmp) / "calls.json"
    src.write_text(returns)
    subprocess.run([ROOT / ".lake/build/bin/klean-solve", "flow", "calls",
                    "--ir", src, "--json", report], cwd=ROOT, check=True)
    raw = json.loads(report.read_text())
raw_status = {row["name"]: row["status"] for row in raw["functions"]}
assert raw_status == {"void_ok": "closed", "int_ok": "closed",
                      "void_in_int": "return-shape", "value_in_void": "return-shape",
                      "mixed_return": "return-shape", "calls_bad": "not-closed"}, raw_status
assert raw["coverage"]["ClosedForProperty"] == 2, raw["coverage"]
print("call closure ok")
