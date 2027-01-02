"""Replay musl 1.2.5 and Linux 7.4, then submit six altered proofs to Lean.

Set MUSL_BUILD to the configured musl build directory beside src/ and the
release tarball. Set SEQ_FILE_IR to the extracted fs/seq_file.c LLVM module.
The default search uses the workspace IR cache. Missing inputs fail replay.
"""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import unittest
from contextlib import ExitStack

ROOT = Path(__file__).resolve().parents[2]
BENCH = Path(__file__).with_name("UnboundedBench.lean")
sys.path.insert(0, str(ROOT / "extractor/llvm"))
from extract import emit_lean_fn, iter_functions

ENV = dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1")
LEAN = ["lake", "env", "lean", "-j1", "-M4096", "-DwarningAsError=true", "--stdin"]


def artifact(key, pattern):
    if key in os.environ:
        return Path(os.environ[key]).resolve(strict=True)
    paths = sorted(Path("/tmp").glob(pattern))
    if len(paths) != 1:
        raise FileNotFoundError(f"Set {key} to select the replay input ({len(paths)} found)")
    return paths[0]


def extracted(ir, names):
    """Kernel equality of entire Fn values, including block labels and operands."""
    functions = {f["name"]: f for f in iter_functions(ir) if f["name"] in names}
    for name in names:
        out = io.StringIO()
        emit_lean_fn(out, functions[name])
        body = out.getvalue().splitlines()[0].split(" := ", 1)[1]
        yield f"example : fn_{name} = ({body} : Fn) := rfl"


def linux():
    path = artifact("SEQ_FILE_IR", "*/ir/linux/fs_seq_file.c.ll")
    ir = path.read_text()
    pin = json.loads((ROOT / "usecases/linux/linux-pin.json").read_text())
    source = Path(re.search(r'^source_filename = "([^"]+)"', ir, re.M)[1])
    pristine = subprocess.check_output(
        ["git", "show", pin["commit"] + ":fs/seq_file.c"], cwd=source.parent.parent)
    if source.read_bytes() != pristine:
        raise ValueError("seq_file.c differs from pinned Linux source")
    # Match Clang's DIFile record to the checked-out translation unit.
    digest = hashlib.md5(pristine, usedforsecurity=False).hexdigest()
    if not any(str(source) in line and "DIFile(" in line and digest in line
               for line in ir.splitlines()):
        raise ValueError("seq_file.c debug provenance mismatch")
    yield from extracted(ir, ["seq_hlist_start"])


def musl():
    build = artifact("MUSL_BUILD", "*/musl/build")
    pin = json.loads((ROOT / "usecases/musl/musl-pin.json").read_text())
    archive = "musl-" + pin["version"]
    commands = json.loads((build / "compile_commands.json").read_text())
    with ExitStack() as stack:
        tar = stack.enter_context(tarfile.open(build.parent / (archive + ".tar.gz")))

        def allocate(name):
            fd = os.memfd_create(name)
            stack.callback(os.close, fd)
            return fd

        objects = []
        for name in ("isblank", "iswblank"):
            suffix = f"src/ctype/{name}.c"
            row = next(c for c in commands if c["file"].endswith("/" + suffix))
            if (build / row["file"]).read_bytes() != tar.extractfile(f"{archive}/{suffix}").read():
                raise ValueError(f"{suffix} differs from musl release")
            # Keep both actual call instructions and their continuations.
            args = row["arguments"] + ["-fno-inline", "-fno-optimize-sibling-calls",
                                       "-fno-discard-value-names", "-o", "-"]
            ir = subprocess.check_output(args + ["-S", "-emit-llvm"], cwd=build, text=True)
            yield from extracted(ir, [name] if name == "isblank" else [name, "__iswblank_l"])
            obj = allocate(name)
            objects.append(obj)
            subprocess.run(args, cwd=build, stdout=obj, check=True)

        image = allocate("libc")
        fds = [f"/dev/fd/{fd}" for fd in [image, *objects]]
        subprocess.run(["ld", "-shared", "-Bsymbolic", "-o", *fds],
                       pass_fds=[image, *objects], check=True)
        asm = subprocess.check_output(["objdump", "-d", fds[0]], pass_fds=[image], text=True)
        rows = []
        for name in ("isblank", "iswblank", "__iswblank_l"):
            body = asm.split(f"<{name}>:\n", 1)[1].split("\n\n", 1)[0]
            for line in body.splitlines():
                addr, raw, instruction = line.strip().split("\t", 2)
                rows.append(f"({int(addr[:-1], 16)}, {list(bytes.fromhex(raw))})")
                if instruction.strip() == "ret":
                    break
        yield "example : code.map (fun row => (row.1.1, row.2)) = [" + ", ".join(rows) + "] := rfl"


# Each negative case reuses a certified proof against a changed proposition.
# Also refute each new proposition, so rejection cannot just be a difference
# between two true statements that are not definitionally equal.
CONTROLS = """
open Solver.Certificate Solver.CallGraph Lean
namespace UnboundedBench

def returnedState := (libc 0 77 witness).getD witness
private theorem goodFrame : CallFrame (sysVAMD64 _) ABIState.frame witness returnedState 77 :=
  by
    obtain ⟨_, t, exec, ok, _⟩ := (b3 0 77 witness rfl (by decide)).2
    unfold returnedState
    rw [exec]
    exact ok

def clobber := { returnedState with regs := fun r =>
  if r = AMD64.rbx then 0 else returnedState.regs r }
def badSaved := CallFrame (sysVAMD64 _) ABIState.frame witness clobber 77
def badStack := CallFrame (sysVAMD64 _) ABIState.frame witness { returnedState with sp := 4095 } 77
def badPC := CallFrame (sysVAMD64 _) ABIState.frame witness returnedState 78
example : ¬ badSaved := fun h => absurd (h.saved .rbx (by decide)) (by decide)
example : ¬ badStack := fun h => absurd h.exit (by change ¬ 4095 % 16 = 0; decide)
example : ¬ badPC := fun h => absurd h.linked (by decide)

private theorem goodList : ListRep node live 8 2 :=
  .cons (r := 0) (by decide) rfl rfl (.cons (r := 0) (by decide) rfl rfl .nil)
def cycle := { live with fields := fun _ => some (8, 0) }
def retired := { live with phase := fun _ => ObjectPhase.retired }
def badCycle := ListRep node cycle 8 2
def badRead := ListRep node retired 8 2
private theorem noCycle : ¬ badCycle := by
  intro rep
  cases rep with
  | cons _ load _ tail =>
    simp [cycle, Heap.load, live, withTail, firstHead, install] at load
    obtain ⟨rfl, _⟩ := load
    cases tail with
    | cons _ _ rank => exact absurd rank (by decide)
example : ¬ badRead := by
  intro rep
  cases rep with
  | cons _ load => simp [retired, Heap.load] at load

def corrupt : Writer := fun h k => h = live ∧ k = cycle
def badWriter := CheckedImage chains (corrupt :: image)
example : ¬ badWriter := by
  intro cert
  have init : chains.Holds emptyHeap := by intro _ hp; cases hp.2.2
  have old := heap_invariant_reachable checked init reachable
  have broken := cert.preserve (k := cycle) old ⟨corrupt, .head _, rfl, rfl⟩
  have rep : badCycle := invariant_iff.mp broken 8 ⟨by decide, rfl, rfl⟩
  exact noCycle rep
end UnboundedBench
"""

CASES = {
    "badSaved": "goodFrame", "badStack": "goodFrame", "badPC": "goodFrame",
    "badCycle": "goodList", "badWriter": "checked", "badRead": "goodList",
}


def replay(source):
    return subprocess.run(LEAN, input=source, text=True, cwd=ROOT, env=ENV,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


class Unbounded(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = "import Solver.AxiomGate\n" + BENCH.read_text() + CONTROLS
        mutations = ["namespace UnboundedBench"]
        for claim, proof in CASES.items():
            mutations.append(f"""
run_meta do
  addDecl (.thmDecl {{
    name := `reject_{claim}
    levelParams := []
    type := mkConst ``{claim}
    value := mkConst ``{proof} }})
""")
        cls.rejected = replay(cls.source + "\n".join(mutations) + "\nend UnboundedBench\n")

    def test_b3_b5_extracted(self):
        bindings = "\n".join([*musl(), *linux()])
        result = replay(self.source + """
namespace UnboundedBench
open Klean.Llvm
""" + bindings + """
run_meta do
  let bad := Klean.badAxiomsOf (← getEnv)
    [``b3, ``b3_nested, ``arm_nested, ``Machine.machine_b3, ``Machine.mapped,
     ``b5, ``all_lengths, ``reachable, ``backed, ``checked]
  unless bad.isEmpty do throwError "unexpected axioms: {bad}"
end UnboundedBench
""")
        self.assertEqual(result.returncode, 0, result.stdout)

    def rejection(self, claim):
        log = self.rejected.stdout
        self.assertEqual(self.rejected.returncode, 1, log)
        self.assertNotRegex(log.lower(), r"out of memory|oom|killed|heartbeat|stack overflow|panic")
        errors = [line for line in log.splitlines() if "error:" in line]
        self.assertEqual(len(errors), len(CASES), log)
        self.assertIn(f"error: (kernel) declaration type mismatch, 'reject_{claim}'", log)

    def test_clobbered_callee_saved(self):
        self.rejection("badSaved")

    def test_broken_stack_alignment(self):
        self.rejection("badStack")

    def test_mismatched_return_pc(self):
        self.rejection("badPC")

    def test_cyclic_next_rank(self):
        self.rejection("badCycle")

    def test_missing_published_writer_preservation(self):
        self.rejection("badWriter")

    def test_retired_dereference(self):
        self.rejection("badRead")


if __name__ == "__main__":
    unittest.main()
