"""Exercise translation unit hashes independently of function bodies."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[3]
cli = root / ".lake/build/bin/klean"


def check(project):
    def verify(*args, failure=None):
        result = subprocess.run(
            [cli, "verify", "--config", ".klean.toml", *args],
            cwd=project, env=dict(os.environ, KLEAN_ROOT=str(root)),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        if failure is None:
            assert result.returncode == 0 and "100% covered" in result.stdout, result.stdout
        else:
            assert result.returncode != 0 and failure in result.stdout, result.stdout
        print(failure or result.stdout.strip(), flush=True)

    config = project / ".klean.toml"
    config.write_text('targets = ["entry.c", "data.c"]\n')
    entry = project / "entry.c"
    data = project / "data.c"
    source = """struct record { int tag; int value; };
extern int offset;
int read_value(struct record *p) { return p->value + offset; }
"""
    entry.write_text(source)
    data.write_text("int offset = 1;\n")
    proofs = project / "proofs"
    proofs.mkdir()
    (proofs / "Specs.lean").write_text("""import VerifyBundle.Entry.EntryProg
theorem read_arity : VerifyBundle.Entry.EntrySrc.fn_read_value.fnParams.length = 1 := rfl
""")
    verify("--update-store")
    store = proofs / "ast-hashes.json"
    saved = store.read_bytes()
    baseline = json.loads(saved)
    assert len(baseline["functions"]) == 1
    contexts = baseline["contexts"]
    assert [c["target"] for c in contexts] == ["entry.c", "data.c"]

    # Target order and C formatting do not affect the typed declarations.
    config.write_text('targets = ["data.c", "entry.c"]\n')
    data.write_text("/* initial value */ int offset=1;\n")
    verify()
    data.write_text("int offset = 2;\n")
    verify(failure="stale translation unit context for data.c")
    data.write_text("int offset = 1;\n")
    entry.write_text(source.replace("int tag; int value;", "int value; int tag;"))
    verify(failure="stale translation unit context for entry.c")
    entry.write_text(source)
    assert store.read_bytes() == saved

    store.write_text(json.dumps({"functions": baseline["functions"]}))
    verify(failure="lacks translation unit hashes")
    store.write_text(json.dumps(dict(baseline, contexts=contexts[:1])))
    verify(failure="missing translation unit hash for data.c")
    store.write_text(json.dumps(dict(baseline, contexts=contexts + contexts[:1])))
    verify(failure="extra or duplicate translation unit hashes")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
