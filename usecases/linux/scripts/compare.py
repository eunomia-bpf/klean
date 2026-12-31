"""Compare Kconfig profile fragments and build flags using the generic extractor."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parent
ROOT = PACKAGE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(PACKAGE))
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))

import verify
from cross_config import profiles

ORDER = [
    "minimal-boot",
    "up",
    "smp",
    "preempt-rt",
    "bpf-seccomp-net",
    "no-bpf",
    "fs-mm-debug",
]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--json", type=Path, help="Write profile metadata JSON")
    args = ap.parse_args(argv)
    rows = []
    for name in ORDER:
        opts = {}
        for frag in verify.profile_fragments(name):
            opts.update(verify.settings(frag))
        opts.setdefault("CONFIG_NR_CPUS", "1" if opts.get("CONFIG_SMP") == "n" else "2")
        if opts.get("CONFIG_NET") != "y":
            opts.pop("CONFIG_SECCOMP_FILTER", None)
        rows.append({"profile": name, "selectors": profiles.selectors(opts)})
    out = json.dumps(rows, indent=2)
    if args.json:
        args.json.write_text(out + "\n")
    else:
        print(out)


if __name__ == "__main__":
    main()
