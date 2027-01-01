"""Selector proposals of the whole-build sweep, checked by the Lean kernel."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
import dispatch

llvm = dispatch.flow_summary.extract

IR = """
declare void @external()
declare i32 @status()

define void @guarded(i32 %mode) {
entry:
  call void @external()
  %c = icmp eq i32 %mode, 0
  br i1 %c, label %out, label %out
out:
  ret void
}

define void @leaf(i1 %c) {
entry:
  br i1 %c, label %out, label %out
out:
  ret void
}

define void @unguarded() {
entry:
  %r = call i32 @status()
  %c = icmp eq i32 %r, 0
  br i1 %c, label %out, label %out
out:
  ret void
}
"""


class SweepProposals(unittest.TestCase):
    def setUp(self):
        self.functions = {fn["name"]: fn for fn in llvm.iter_functions(IR, asm_rules={})}

    def proposal(self, name, returns_twice=False):
        return dispatch.candidate("unit.c", self.functions[name], returns_twice)

    def test_selects_the_machine_and_kernel_accepts(self):
        batch = [self.proposal("guarded"), self.proposal("leaf")]
        self.assertEqual([row["returning"] for _, row in batch], [True, False])
        dispatch.flow_cache.run_lean(dispatch.certificates(batch), len(batch),
                                     dispatch.flow_cache.MEMORY_MIB)

    def test_rejects_a_selector_on_a_call_result(self):
        self.assertIsNone(self.proposal("unguarded"))

    def test_rejects_calls_beside_returns_twice(self):
        self.assertIsNone(self.proposal("guarded", returns_twice=True))
        self.assertIsNotNone(self.proposal("leaf", returns_twice=True))


if __name__ == "__main__":
    unittest.main()
