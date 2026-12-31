"""Exercise pack selection, guard ordering and local contracts through the CLI."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
queue = root / "examples/flow/queue"
cli = root / ".lake/build/bin/klean"


def verify(project, status=0, *, report=False, error=None):
    args = [cli, "verify", "--config", ".klean.toml"]
    if report:
        args.append("--flow-report")
    env = dict(os.environ, KLEAN_ROOT=str(root))
    env.pop("KLEAN_LLVM_BUILD_DIR", None)
    result = subprocess.run(args, cwd=project, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    assert result.returncode == status
    work = project / ".klean/work/verify"
    if error:
        assert error in result.stdout
        assert not (work / "flow.jsonl").exists()
        assert not (work / "asm.jsonl").exists()
        return
    rows = [json.loads(line) for line in (work / "flow.jsonl").read_text().splitlines()]
    return {row["function"]: row for row in rows}


def check(project):
    config = project / ".klean.toml"
    source = project / "queue.c"
    pack = project / "slots.toml"
    original = (queue / source.name).read_text()
    rules = (queue / pack.name).read_text()
    settings = (queue / config.name).read_text()
    (project / "compile_commands.json").symlink_to(queue / "compile_commands.json")
    config.write_text(settings)
    source.write_text(original)
    pack.write_text(rules)

    rows = verify(project)
    assert set(rows) == {"enqueue", "begin_write", "finish_write"}
    assert all(row["flow_pack"] == pack.name for row in rows.values())
    assert rows["enqueue"]["verdict"] == "balanced"
    # Two required guards, one from a call and one from the compiler barrier.
    assert [a for _, a in rows["enqueue"]["actions"]] == [
        "ban:slot", "acq:slot", "req:slot", "req:slot", "rel:slot", "ban:slot", "ret"]
    assert rows["begin_write"]["exit"] == rows["finish_write"]["entry"] == ["slot"]
    assert rows["begin_write"]["verdict"] == rows["finish_write"]["verdict"] == "contract-satisfied"

    # Both mutations preserve acquire/release balance. Only the guards fail.
    source.write_text(original + """
void too_early(void) { notify_reader(); reserve_slot(); notify_reader(); publish_slot(); }
void too_late(void) { reserve_slot(); publish_slot(); __asm__ volatile ("" ::: "memory"); }
""")
    rows = verify(project, 1)
    assert rows["too_early"]["verdict"].startswith("forbidden-held")
    assert rows["too_late"]["verdict"].startswith("missing-required")
    assert verify(project, report=True) == rows

    # Hold the IR fixed while changing the local interfaces in a separate file.
    subprocess.run(["clang", "-O1", "-S", "-emit-llvm", queue / "queue.c", "-o", "queue.ll"],
                   cwd=project, check=True)
    config.write_text(settings.replace("queue.c", "queue.ll").replace("slots.toml", "slot rules.toml"))
    pack = project / "slot rules.toml"
    pack.write_text(rules.replace('"slot"', '"slot #1"'))
    assert verify(project)["finish_write"]["entry"] == ["slot #1"]
    changed = rules.replace('exit = ["slot"]', 'exit = ["other"]')
    pack.write_text(changed.replace('entry = ["slot"]', 'entry = []'))
    rows = verify(project, 1)
    assert rows["begin_write"]["verdict"].startswith("exit-conflict")
    assert rows["finish_write"]["verdict"].startswith("release-unheld")

    # A function contract alone is an obligation. Other projections are disabled.
    pack.write_text('[functions.enqueue]\nentry = ["ready"]\nexit = ["ready"]\n')
    rows = verify(project)
    assert list(rows) == ["enqueue"] and rows["enqueue"]["actions"] == [[0, "ret"]]
    pack.write_text('[calls.absent]\nacquire = "unused"\n')
    assert verify(project, 1, report=True) == {}

    # The assembly inventory and projected guards must use the same binding.
    (project / "queue.ll").write_text('''target triple = "x86_64-linux-gnu"
@depth = external global i32
define void @bump() {
  call void asm sideeffect "incl %gs:$0", "=*m,*m"(ptr elementtype(i32) @depth, ptr elementtype(i32) @depth)
  ret void
}
''')
    guards = '[asm.preemptInc]\nforbid_while = ["busy"]\n[asm.unknown]\nrequires = ["other"]\n'
    inventory = project / ".klean/work/verify/asm.jsonl"
    pack.write_text('[asm_globals]\ndepth = "preempt"\n' + guards)
    assert verify(project)["bump"]["actions"][0] == [0, "ban:busy"]
    assert json.loads(inventory.read_text())["site"]["kind"] == "preemptInc"
    pack.write_text(guards)
    assert verify(project, 1)["bump"]["actions"][0] == [0, "req:other"]
    assert json.loads(inventory.read_text())["site"]["kind"] == "unknown"

    pack.write_text('[calls.write_slot]\nrequire = ["slot"]\n')
    verify(project, 1, error="invalid action for calls.write_slot")
    pack.unlink()
    verify(project, 1, error="flow_pack 'slot rules.toml'")
    config.write_text(settings.replace("llvm", "csyntax"))
    verify(project, 1, error="flow_pack requires the LLVM backend")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory).resolve())
    print("Flow pack checks passed")
