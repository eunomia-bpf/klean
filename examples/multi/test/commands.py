"""Check that a change to the compilation database alone can invalidate a proof."""
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

root = Path(__file__).resolve().parents[3]
cli = root / ".lake/build/bin/klean"


def check(project):
    def verify(*args, failure=None):
        result = subprocess.run([cli, "verify", "--config", ".klean.toml", *args],
                                cwd=project, env=dict(os.environ, KLEAN_ROOT=str(root)),
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if failure is None:
            assert result.returncode == 0 and "100% covered" in result.stdout, result.stdout
        else:
            assert result.returncode != 0 and failure in result.stdout, result.stdout
        print(failure or result.stdout.strip())

    build = project / "build dir"
    build.mkdir()
    headers = build / "include dir"
    headers.mkdir()
    (headers / "value.h").write_text("""
#if defined(DISABLED) || !defined(READY)
#error Incorrect compilation flags
#endif
#define RESULT (VALUE)
""")
    (build / "forced header.h").write_text("#define READY 1\n")
    (project / "entry.c").write_text("#include <value.h>\nint main(void) { return RESULT; }\n")
    (build / "entry.c").write_text("int main(void) { return 42; }\n")
    (project / "proofs").mkdir()
    (project / "proofs/Specs.lean").write_text("""
import VerifyBundle.Entry.EntryProg
theorem entry : VerifyBundle.Entry.EntrySrc.fn_main.fnParams.length = 0 := rfl
""")
    config = 'compile_commands = "commands.json"\nproofs = "proofs"\n'
    (project / ".klean.toml").write_text(config)
    db = project / "commands.json"
    argv = ["cc", "-I", "include dir", "-DDISABLED", "-U", "DISABLED",
            "-include", "forced header.h", "-D", "VALUE=1 + 2", "-O2", "-g",
            "-MMD", "-MF", "entry.d", "-c", "../entry.c", "-o", "entry.o"]
    entry = {"directory": build.name, "file": "../entry.c", "arguments": argv}
    db.write_text(json.dumps([entry]))
    verify("--update-store")
    store = project / "proofs/ast-hashes.json"
    saved = store.read_bytes()
    assert json.loads(saved)["functions"][0]["target"] == "entry.c"

    (project / ".klean.toml").write_text(config + 'targets = ["entry.c"]\n')
    other = {"directory": str(build), "file": "entry.c", "command": "cc -c entry.c"}
    quoted = {"directory": str(build), "file": str(project / "entry.c"),
              "command": shlex.join(argv)}
    db.write_text(json.dumps([other, quoted]))
    verify()
    argv[argv.index("VALUE=1 + 2")] = "VALUE=1 + 3"
    db.write_text(json.dumps([entry]))
    verify(failure="stale/mismatched AST for main")
    assert not (build / "entry.d").exists() and not (build / "entry.o").exists()

    db.write_text(json.dumps([quoted, entry]))
    verify("--update-store", failure="ambiguous compile commands")
    db.write_text(json.dumps([other]))
    verify("--update-store", failure="no compile command")
    db.write_text(json.dumps([dict(quoted, command='cc -D"oops')]))
    verify("--update-store", failure="unterminated quote")
    db.write_text(json.dumps([dict(entry, arguments=["cc", "-D"])]))
    verify("--update-store", failure="missing argument for -D")
    db.unlink()
    verify("--update-store", failure="missing compilation database")
    (project / ".klean.toml").write_text(config + 'compile_commands = "other.json"\n')
    verify("--update-store", failure="duplicate key compile_commands")
    assert saved == store.read_bytes()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
