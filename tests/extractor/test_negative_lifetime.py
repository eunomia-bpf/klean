"""Negative soundness tests for the lifetime-marker gate that the other
suites do not pin: `tests/extractor/test_negative_void.py` checks only
that markers stay calls, and `tests/extractor/test_forward.py` only the
real names. The Python gate mirrors `Klean.Llvm.lifetimeMarker`, so a
prefix look-alike (`llvm.lifetime.begin`, `llvm.lifetimex`) must stay
external, an indirect marker must not be treated as local, and the
character-prefix shape (`llvm.lifetime.startx`) must stay a marker.
Each rejection is paired with the untampered name."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver" / "flow"))
import forward


def call(callee, **extra):
    return dict(op="call", callee=callee, **extra)


class NegativeLifetimeGate(unittest.TestCase):
    def test_prefix_lookalikes_are_not_markers(self):
        # `begin` and `lifetimex` share the `llvm.lifetime.` stem but
        # name no marker: the flow checkers must not treat them as local.
        self.assertFalse(forward.lifetime_marker(call("llvm.lifetime.begin.p0")))
        self.assertFalse(forward.lifetime_marker(call("llvm.lifetimex.p0")))
        self.assertFalse(forward.intrinsic(call("llvm.lifetime.begin.p0")))
        self.assertFalse(forward.intrinsic(call("llvm.lifetimex.p0")))

    def test_start_and_end_are_markers(self):
        self.assertTrue(forward.lifetime_marker(call("llvm.lifetime.start.p0")))
        self.assertTrue(forward.lifetime_marker(call("llvm.lifetime.end.p0")))
        self.assertTrue(forward.intrinsic(call("llvm.lifetime.start.p0.i64")))

    def test_prefix_is_character_based(self):
        # Like the Lean `isPrefixOf` gate, anything after `start`/`end`
        # still matches; only the stem itself decides.
        self.assertTrue(forward.lifetime_marker(call("llvm.lifetime.startx.p0")))
        self.assertTrue(forward.lifetime_marker(call("llvm.lifetime.endless.p0")))
        self.assertFalse(forward.lifetime_marker(call("llvm.lifetime.star.p0")))
        self.assertFalse(forward.lifetime_marker(call("llvm.lifetime.en.p0")))

    def test_indirect_and_non_call_markers_are_not_local(self):
        self.assertFalse(forward.lifetime_marker(
            call("llvm.lifetime.end.p0", indirect=True)))
        self.assertFalse(forward.lifetime_marker(
            dict(op="invoke", callee="llvm.lifetime.end.p0")))
        self.assertFalse(forward.lifetime_marker(
            dict(op="call", callee="llvm.lifetime.end.p0", checked=True)))
        self.assertFalse(forward.intrinsic(
            call("llvm.lifetime.end.p0", indirect=True)))


if __name__ == "__main__":
    unittest.main()
