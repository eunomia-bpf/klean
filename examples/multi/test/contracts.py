"""Exercise contract selection against the same C extraction and proof store."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[3]
cli = root / ".lake/build/bin/klean"


def check(project):
    (project / "entry.c").write_text("""
extern int bounds_check(int, int);
extern void free(void *);
extern void spin_lock(void *);
extern int __compcert_project(int);

int caller(void *p, void *lock, int x) {
    free(p);
    spin_lock(lock);
    return __compcert_project(bounds_check(x, 10));
}
""")
    (project / "proofs").mkdir()
    (project / "proofs/EntrySpec.lean").write_text("""
import VerifyBundle.Entry.EntryProg
theorem caller_arity : VerifyBundle.Entry.EntrySrc.fn_caller.fnParams.length = 3 := rfl
""")

    def verify(setting, *args, failure=None):
        config = 'targets = ["entry.c"]\n' + setting + "\n"
        (project / ".klean.toml").write_text(config)
        result = subprocess.run([cli, "verify", "--config", ".klean.toml", *args],
                                cwd=project, env=dict(os.environ, KLEAN_ROOT=str(root)),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(result.stdout.strip(), flush=True)
        if failure:
            assert result.returncode != 0 and failure in result.stdout, result.stdout
            return
        assert result.returncode == 0 and "100% covered" in result.stdout, result.stdout
        summary = (project / "klean-summary.md").read_text()
        assert "| `__compcert_project` | — | assumed (no selected contract) |" in summary, summary
        assert "__builtin" not in summary and "__compcert_va" not in summary, summary
        totals = next(line for line in summary.splitlines() if line.startswith("Verified contracts:"))
        assert f"envspec: {totals}" in result.stdout
        assert "__compcert_project: no selected contract" in result.stdout
        return summary

    posix = verify('env_packs = ["posix"]', "--update-store")
    assert "Selected packs: posix" in posix
    assert "Verified contracts: 1, assumed: 3" in posix
    assert "| `bounds_check` | posix | verified |" in posix
    assert "| `free` | posix | assumed (libc reference behaviour" in posix
    assert "| `spin_lock` | — | assumed (no selected contract) |" in posix
    store = project / "proofs/ast-hashes.json"
    saved = store.read_bytes()

    both = verify('env_packs = ["linux-kernel", "posix"]')
    assert "Selected packs: linux-kernel, posix" in both
    assert "Verified contracts: 2, assumed: 2" in both
    assert "| `spin_lock` | linux-kernel | verified |" in both
    assert "| `free` | posix | assumed" in both

    for setting in ("", "env_packs = []"):
        none = verify(setting)
        assert "Selected packs: none" in none
        assert "Verified contracts: 0, assumed: 4" in none
        assert none.count("no selected contract") == 4

    # A configuration error takes precedence over extraction and store updates.
    (project / "entry.c").write_text("#error unexpected extraction\n")
    verify('env_packs = ["posix", "typo"]', "--update-store",
           failure="unknown env_packs entry 'typo'")
    verify('env_packs = ["posix", "posix"]', "--update-store",
           failure="duplicate env_packs entry 'posix'")
    assert store.read_bytes() == saved


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
