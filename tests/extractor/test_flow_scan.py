"""Sequential certificate replay against the original Flow obligations."""
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import kernel_cache as cache
import kernel_summary as summary


def replay(code):
    return subprocess.run(
        ["lean", "-j1", "-M3328", "--stdin"], cwd=ROOT,
        env=dict(os.environ, LEAN_PATH=str(cache.LIB)), text=True,
        input="import Klean.AxiomGate\n" + cache.SCAN_HEADER + code,
        capture_output=True)


class FlowScanTest(unittest.TestCase):
    def test_original_certificate(self):
        # Nonzero entry, loop, multiple outgoing edges and an unreachable block.
        cfg = dict(n=7, entry=1, edges=[(1, 2), (2, 2), (2, 3), (2, 5), (3, 4), (5, 6)],
                   actions=[(0, "rel:x"), (1, "acq:x"), (3, "rel:x"), (4, "ret"),
                            (5, "rel:x"), (5, "acq:y"), (5, "rel:y"), (6, "ret")])
        states = [None, [], ["x"], ["x"], [], ["x"], []]
        code = summary.render_scan(0, [cfg, states, [], []]) + """
example : inv_0 = #[none, some [], some ["x"], some ["x"], some [], some ["x"], some []] :=
  by decide +kernel
example : checkInvE cfg_f0 inv_0 [] [] = true := cert_0

#eval show Lean.CoreM Unit from do
  let bad := Klean.badAxiomsOf (← Lean.getEnv) [``EnvSpec.FlowScan.sound, ``cert_0]
  unless bad.isEmpty do throwError "unexpected dependencies {bad}"
"""
        result = replay(code)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        with self.assertRaisesRegex(ValueError, "one invariant state"):
            summary.render_scan(1, [cfg, states[:-1], [], []])

    def test_extended_actions_keep_their_renderer(self):
        cfg = dict(n=1, entry=0, edges=[], actions=[(0, "extension:x"), (0, "ret")])
        proof = [cfg, [[]], [], []]
        self.assertEqual(summary.render_scan(0, proof), summary.render(0, proof))

    def test_invalid_certificates(self):
        result = replay("""
open EnvSpec.FlowScan
def emptyState : State := fun _ => some []
def graph : Cfg := ⟨2, 0, [(0, 1)], [(1, "ret")]⟩
#guard check graph emptyState [] []
#guard !check graph emptyState ["x"] []
#guard !check graph emptyState [] ["x"]
#guard !check { graph with entry := 2 } emptyState [] []
#guard !check graph (fun b => if b == 0 then some [] else none) [] []
#guard !check { graph with actions := [(0, "acq:x")] } emptyState [] []
#guard !check { graph with actions := [(0, "rel:x"), (0, "acq:x")] } emptyState [] []
#guard !check { graph with actions := [(0, "ret")] } emptyState [] []
#guard !check { graph with edges := [(0, 2)] } emptyState [] []
#guard !check { graph with edges := [(1, 2)] } (fun b => if b == 0 then some [] else none) [] []
#guard !check { graph with edges := [(2, 1)] } emptyState [] []
#guard !check { graph with actions := [(2, "ret")] } emptyState [] []
#guard !check { graph with actions := [(1, "ret"), (0, "rel:x")] } emptyState [] []
#guard !check ⟨2, 0, [(1, 0), (0, 1)], []⟩ emptyState [] []
""")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_bad_exit_fails_in_kernel(self):
        cfg = dict(n=1, entry=0, edges=[], actions=[(0, "ret")])
        result = replay(summary.render_scan(0, [cfg, [[]], [], ["x"]]))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("decide", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
