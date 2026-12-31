"""Exercise LLVM compilation database selection through the built CLI."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
cli = root / ".lake/build/bin/klean"


def verify(project, entries, targets, error=None):
    (project / "compile_commands.json").write_text(json.dumps(entries))
    config = 'backend = "llvm"\ntargets = ' + json.dumps(targets) + '\n'
    (project / ".klean.toml").write_text(config)
    env = dict(os.environ, KLEAN_ROOT=str(root))
    env.pop("KLEAN_LLVM_BUILD_DIR", None)
    result = subprocess.run([cli, "verify"], cwd=project, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    if error:
        assert result.returncode == 1 and error in result.stdout
        return
    assert result.returncode == 0
    report = project / ".klean/work/verify/flow.jsonl"
    return [(Path(row["source"]).relative_to(project), row["function"])
            for row in map(json.loads, report.read_text().splitlines())]


def check(project):
    # As a primary input this file leaks a resource. A forced include of the
    # same name only contributes declarations to the other translation unit.
    (project / "requested.c").write_text("""\
extern void spin_lock(void *), spin_unlock(void *);
#if __INCLUDE_LEVEL__ == 0
void leak(void *p) { spin_lock(p); }
#endif
""")
    (project / "other.c").write_text(
        "void other(void *p) { spin_lock(p); spin_unlock(p); }\n")
    wrong = dict(directory=".", file="requested.c", command="clang -include requested.c -c other.c")
    verify(project, [wrong], ["requested.c"], "expected primary input")
    verify(project, [wrong], [], "expected primary input")

    # The same spelling can identify distinct files even if both are
    # symlinks to one source. Quoted headers depend on the named directory.
    (project / "shared.c").write_text("""\
#include "local.h"
extern void spin_lock(void *), spin_unlock(void *);
void NAME(void *p) { spin_lock(p); spin_unlock(p); }
""")
    entries = []
    for directory in ("left", "right"):
        folder = project / directory
        folder.mkdir()
        (folder / "local.h").write_text(f"#define NAME {directory}\n")
        (folder / "unit.c").symlink_to("../shared.c")
        entries.append(dict(directory=directory, file="unit.c", command="clang -c ./unit.c"))
    left = (Path("left/unit.c"), "left")
    right = (Path("right/unit.c"), "right")
    verify(project, entries, ["unit.c"], "ambiguous compile commands")
    assert verify(project, entries, ["left/unit.c"]) == [left]
    assert verify(project, entries, []) == [left, right]
    assert verify(project, entries[:1], ["unit.c"]) == [left]

    # A real project path takes priority over file spellings in other folders.
    (project / "unit.c").symlink_to("shared.c")
    (project / "local.h").write_text("#define NAME top\n")
    verify(project, entries[:1], ["unit.c"], "missing compile commands")
    entries.append(dict(directory=".", file="unit.c", command="clang -c unit.c"))
    assert verify(project, entries, ["unit.c"]) == [(Path("unit.c"), "top")]

    # LLVM escapes quotes, backslashes and UTF-8 bytes in source_filename.
    name = 'quoted "é" \\22.c'
    (project / name).symlink_to("shared.c")
    builds = [dict(directory=".", file=name, arguments=["clang", opt, "-c", name])
              for opt in ("-O0", "-O1")]
    assert verify(project, builds, []) == [(Path(name), "top")] * 2


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory).resolve())
    print("LLVM target checks passed")
