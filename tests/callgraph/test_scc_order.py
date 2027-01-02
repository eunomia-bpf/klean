"""Offline tests for the iterative Tarjan routine in scc_summary."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver" / "flow"))

import scc_summary  # noqa: E402


def components(graph):
    return [set(c) for c in scc_summary.tarjan(graph)]


def position(components_list):
    return {node: i for i, comp in enumerate(components_list) for node in comp}


class TarjanOrderTest(unittest.TestCase):
    def test_kernel_rejects_cyclic_field_and_block_orders(self):
        head = "import Solver.CallGraph.SccSummary\nopen Solver.CallGraph.Structural\n"
        for good, bad in [
            ("ordered [(2, 8, 1), (1, 8, 0)] [0, 1, 2]",
             "ordered [(2, 8, 1), (1, 8, 2)] [0, 1, 2]"),
            ('check [⟨"entry", [8], ["done"], []⟩] ["done", "entry"]',
             'check [⟨"entry", [8], ["entry"], []⟩] ["done", "entry"]'),
        ]:
            for term, status in [(good, 0), (bad, 1)]:
                result = subprocess.run(
                    ["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--stdin"],
                    input=head + f"example : {term} = true := by decide +kernel\n",
                    text=True, capture_output=True, cwd=ROOT)
                log = result.stdout + result.stderr
                self.assertEqual(result.returncode, status, log)
                if status:
                    self.assertIn("Tactic `decide` proved that the proposition", log)
                    self.assertIn("is false", log)
                    self.assertNotRegex(log.lower(), "out of memory|killed|stack overflow|unknown identifier|timeout")

    def test_empty_and_isolated(self):
        self.assertEqual(components({}), [])
        self.assertEqual(components({"a": []}), [{"a"}])

    def test_chain_is_callee_first_and_exact(self):
        graph = {"a": ["b"], "b": ["c"], "c": ["d"], "d": []}
        comps = components(graph)
        self.assertEqual(sorted(map(sorted, comps)), [["a"], ["b"], ["c"], ["d"]])
        pos = position(comps)
        for caller, callee in [("a", "b"), ("b", "c"), ("c", "d")]:
            self.assertLess(pos[callee], pos[caller])

    def test_self_loop_is_singleton(self):
        comps = components({"a": ["a"], "b": []})
        self.assertEqual(sorted(map(sorted, comps)), [["a"], ["b"]])

    def test_mutual_recursion_with_shared_dependency(self):
        graph = {"a": ["b", "c"], "b": ["a", "c"], "c": []}
        comps = components(graph)
        self.assertEqual(sorted(map(sorted, comps)), [["a", "b"], ["c"]])
        pos = position(comps)
        self.assertLess(pos["c"], pos["a"])
        self.assertLess(pos["c"], pos["b"])
        self.assertEqual(pos["a"], pos["b"])

    def test_diamond_shared_callee_precedes_both_callers(self):
        graph = {"top": ["left", "right"], "left": ["base"], "right": ["base"], "base": []}
        comps = components(graph)
        self.assertEqual(sorted(map(sorted, comps)), [["base"], ["left"], ["right"], ["top"]])
        pos = position(comps)
        self.assertLess(pos["base"], pos["left"])
        self.assertLess(pos["base"], pos["right"])
        self.assertLess(pos["left"], pos["top"])
        self.assertLess(pos["right"], pos["top"])

    def test_unrelated_roots_have_no_imposed_relative_order(self):
        # Two independent chains: only intra-chain callee-first order is checked.
        graph = {
            "a1": ["a2"], "a2": [],
            "b1": ["b2"], "b2": ["b3"], "b3": [],
        }
        comps = components(graph)
        self.assertEqual(sorted(map(sorted, comps)), [["a1"], ["a2"], ["b1"], ["b2"], ["b3"]])
        pos = position(comps)
        self.assertLess(pos["a2"], pos["a1"])
        self.assertLess(pos["b3"], pos["b2"])
        self.assertLess(pos["b2"], pos["b1"])
        # Partition covers every node exactly once.
        self.assertEqual(sorted(n for c in comps for n in c), sorted(graph))

    def test_duplicate_edges_do_not_change_components(self):
        graph = {"a": ["b", "b"], "b": ["a", "a"]}
        self.assertEqual(components(graph), [{"a", "b"}])

    def test_chain_deeper_than_recursion_limit(self):
        depth = sys.getrecursionlimit() + 200
        graph = {f"f{i}": ([f"f{i + 1}"] if i + 1 < depth else []) for i in range(depth)}
        comps = components(graph)
        self.assertEqual(len(comps), depth)
        self.assertTrue(all(len(c) == 1 for c in comps))
        self.assertEqual(sorted(n for c in comps for n in c), sorted(graph))
        pos = position(comps)
        for i in range(depth - 1):
            self.assertLess(pos[f"f{i + 1}"], pos[f"f{i}"])


if __name__ == "__main__":
    unittest.main()
