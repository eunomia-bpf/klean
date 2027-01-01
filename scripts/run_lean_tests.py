"""Check every Lean file under tests/ so a new one cannot be left out of CI.

Build the libraries first. Each file is elaborated with warnings as errors.
"""
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# The flow check replays generated certificates that have linter warnings.
WARNINGS_ALLOWED = {"tests/flow/check.lean"}


def check(path):
    strict = [] if path in WARNINGS_ALLOWED else ["-DwarningAsError=true"]
    result = subprocess.run(["lake", "env", "lean", *strict, path], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return path, result.returncode, result.stdout


def main():
    files = sorted(str(p.relative_to(ROOT)) for p in (ROOT / "tests").rglob("*.lean"))
    if not files:
        sys.exit("no Lean tests found")
    failed = []
    with ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        for path, code, output in pool.map(check, files):
            print(f"{'ok  ' if code == 0 else 'FAIL'} {path}", flush=True)
            if code:
                failed.append(path)
                print(output, flush=True)
    print(f"{len(files) - len(failed)}/{len(files)} Lean test files passed")
    sys.exit(bool(failed))


if __name__ == "__main__":
    main()
