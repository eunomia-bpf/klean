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
CGROUP_MEMORY = Path("/sys/fs/cgroup/memory.max")
# The largest test file peaks near 5 GiB and every other one stays under 2 GiB.
LARGEST_TEST = 5 * 2**30
OTHER_TEST = 2 * 2**30


def workers(cpus, memory):
    """At most 4 jobs, fitting the largest test beside the others in memory."""
    return max(1, min(4, cpus, 1 + (memory - LARGEST_TEST) // OTHER_TEST))


def available_memory():
    memory = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    limit = CGROUP_MEMORY.read_text().strip() if CGROUP_MEMORY.exists() else "max"
    return min(memory, int(limit)) if limit.isdigit() else memory


def check(path):
    strict = [] if path in WARNINGS_ALLOWED else ["-DwarningAsError=true"]
    result = subprocess.run(["lake", "env", "lean", "-j1", *strict, path], cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return path, result.returncode, result.stdout


def main():
    files = sorted(str(p.relative_to(ROOT)) for p in (ROOT / "tests").rglob("*.lean"))
    if not files:
        sys.exit("no Lean tests found")
    failed = []
    # os.cpu_count() reports the whole host, even inside a restricted runner.
    jobs = workers(len(os.sched_getaffinity(0)), available_memory())
    print(f"running {len(files)} Lean test files with {jobs} jobs", flush=True)
    with ThreadPoolExecutor(jobs) as pool:
        for path, code, output in pool.map(check, files):
            print(f"{'ok  ' if code == 0 else 'FAIL'} {path}", flush=True)
            if code:
                failed.append(path)
                print(output, flush=True)
    print(f"{len(files) - len(failed)}/{len(files)} Lean test files passed")
    sys.exit(bool(failed))


if __name__ == "__main__":
    main()
