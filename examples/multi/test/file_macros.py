"""Compare Csyntax file macros against GCC across checkout moves."""
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

root = Path(__file__).resolve().parents[3]
cli = root / ".lake/build/bin/klean"


def verify(project, *args, failure=None):
    result = subprocess.run(
        [cli, "verify", "--config", ".klean.toml", *args], cwd=project,
        env=dict(os.environ, KLEAN_ROOT=str(root)),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    print(result.stdout, end="", flush=True)
    if failure is None:
        assert result.returncode == 0 and "100% covered" in result.stdout
    else:
        assert result.returncode != 0 and failure in result.stdout


def check(tmp):
    project = tmp / "first"
    target = "source dir/entry.c"
    operand = "../" + target
    build = project / "build"
    build.mkdir(parents=True)
    (project / target).parent.mkdir()
    (project / ".klean.toml").write_text(f'targets = ["{target}"]\n')
    (project / "proofs").mkdir()
    (project / "proofs/Specs.lean").write_text("""import VerifyBundle.Entry.EntryProg
theorem entry : VerifyBundle.Entry.EntrySrc.fn_main.fnParams.length = 0 := rfl
""")
    source = """#include "origin.h"
const char *unit = __FILE__;
int main(void) { return sizeof(__FILE__); }
"""
    (project / "source dir/origin.h").write_text("""
const char *base = __BASE_FILE__;
const char *header = __FILE__;
""")
    (project / target).write_text(source)
    # Establish the expected store with GCC's literal strings and no macros.
    expanded = subprocess.check_output(["gcc", "-E", "-P", operand], cwd=build, text=True)
    assert expanded.count(f'"{operand}"') == 3 and '"../source dir/origin.h"' in expanded
    (project / target).write_text(expanded)
    verify(project, "--update-store")
    saved = (project / "proofs/ast-hashes.json").read_bytes()

    (project / target).write_text(source)
    entry = dict(directory="build", file=operand, command=shlex.join(["gcc", "-c", operand]))
    (project / "compile_commands.json").write_text(json.dumps([entry]))
    verify(project)
    project = project.rename(tmp / "a longer checkout path")
    verify(project)

    # Preserve absolute operands and let explicit prefix maps control their spelling.
    absolute = str(project / target)
    db = project / "compile_commands.json"
    for flag in ("-fmacro-prefix-map", "-ffile-prefix-map"):
        args = ["gcc", f"{flag}={project}=..", "-c", absolute]
        db.write_text(json.dumps([dict(directory="build", file=operand, arguments=args)]))
        verify(project)
    db.write_text(json.dumps([dict(directory="build", file=operand,
                                   arguments=["gcc", "-c", absolute])]))
    verify(project, failure="stale/mismatched AST for main")

    # Without a database the configured target is the source operand.
    db.unlink()
    verify(project, failure="stale/mismatched AST for main")
    assert saved == (project / "proofs/ast-hashes.json").read_bytes()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
