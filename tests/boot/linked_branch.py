"""Check both Jcc widths and reject stale edges and writes before the branch."""
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        elf, source, out = work / "image", work / "entries.S", work / "out"
        cases = {
            "backward": "endbr64; 1: dec %ecx; jne 1b; ret",
            "forward": "mov (%rdi),%eax; test %eax,%eax; je 1f; mov %eax,(%rdi); .space 160; 1: ret",
            "stack_change": "mov %rdi,%rsp; jne backward; ret",
            "store_first": "mov %eax,(%rdi); jne backward; ret",
            "call_first": "call backward; jne backward; ret",
            "no_branch": "test %eax,%eax; ret",
        }
        source.write_text(".text\n.globl backward\n" + "".join(
            f".type {name},@function\n{name}: {body}\n.size {name},.-{name}\n"
            for name, body in cases.items()) + ".globl alias_entry\n.set alias_entry,backward\n")
        subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,backward", source, "-o", elf],
                       check=True)
        report = json.loads(subprocess.check_output(
            [ROOT / ".lake/build/bin/klean-solve", "linked", "--branches", elf, "--work-dir", out],
            cwd=ROOT, text=True))
        assert report["tiers"] == dict(Extracted=len(cases), LocallyCertified=2,
                                       ConditionallyMachineVerified=2, ClosedForProperty=2)
        back, front = map(json.loads, (out / "branches.jsonl").read_text().splitlines())
        assert back["symbols"] == ["alias_entry", "backward"] and front["symbols"] == ["forward"]
        assert back["widths"][-1] == 2 and front["widths"][-1] == 6
        assert int(back["taken"], 16) == int(back["pc"], 16) + 4
        assert int(front["taken"], 16) == int(front["pc"], 16) + front["extent"] - 1
        for row in back, front:
            assert int(row["fallthrough"], 16) == int(row["pc"], 16) + row["size"]
            assert row["size"] < row["extent"] and row["residual"] == []

        proof = (out / "Branches.lean").read_text()
        fall, taken = (int(back[k], 16) for k in ("fallthrough", "taken"))
        for wrong in ((fall + 1, taken), (fall, taken + 1)):
            stale = work / "Stale.lean"
            stale.write_text(proof.replace(str((fall, taken)), str(wrong)))
            result = subprocess.run(["lake", "env", "lean", stale], cwd=ROOT,
                                    stdout=subprocess.PIPE, text=True)
            assert result.returncode and "decide" in result.stdout, result.stdout


if __name__ == "__main__":
    main()
