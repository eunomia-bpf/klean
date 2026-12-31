"""Bind both Flow projections to the named Kconfig samples."""

import json
from pathlib import Path

# Field order of LinuxProfiles.Profile after the profile name.
FLAGS = ("CONFIG_PREEMPT_RT", "CONFIG_SMP", "CONFIG_BPF_SYSCALL", "CONFIG_BPF",
         "CONFIG_NET", "CONFIG_SECCOMP_FILTER", "CONFIG_EXT4_FS", "CONFIG_DEBUG_VM",
         "CONFIG_DEBUG_SPINLOCK")
CPUS = "CONFIG_NR_CPUS"


def selectors(options):
    result = {}
    for key in FLAGS:
        value = options.get(key, "n")
        if value not in ("y", "n"):
            raise ValueError(f"expected a boolean setting for {key}")
        result[key] = value == "y"
    if CPUS not in options:
        raise ValueError(f"missing {CPUS} in resolved configuration")
    result[CPUS] = int(options[CPUS])
    return result


def header(work, selected):
    """Check the macros after Kbuild's forced includes in each invocation."""
    lines = []
    for key in (*FLAGS, CPUS):
        value = selected[key]
        mismatch = f"defined({key})" if value is False else (
            f"!defined({key}) || {key} != {int(value)}")
        lines.extend([f"#if defined({key}_MODULE) || {mismatch}",
                      f'#error "unexpected {key} in sampled configuration"', "#endif"])
    path = work / "check-config.h"
    path.write_text("\n".join(lines) + "\n")
    return path


def theorem(reports, expected):
    definitions = Path(__file__).with_name("Profiles.lean").read_text()
    rows = []
    for i, report in enumerate(reports):
        values = [report["profile"], *(report["selectors"][k] for k in (*FLAGS, CPUS))]
        fields = ", ".join(map(json.dumps, values))
        rows.append(f"(⟨{fields}⟩, row_{i})")
    equalities = ", ".join(f"extracted_{i}" for i in range(len(rows)))
    return f"""
{definitions}
theorem extracted_profiles :
    ([{", ".join(rows)}] : List (LinuxProfiles.Profile × Sample)) =
      LinuxProfiles.samples ({expected}) := by
  simp only [{equalities}]
  rfl

open Lean in
#eval show CoreM Unit from do
  unless Klean.constantOk (← getEnv) ``extracted_profiles do
    throwError "AxiomGate failed on extracted_profiles"
"""
