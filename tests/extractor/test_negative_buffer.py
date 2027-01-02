"""Negative soundness tests for fixed-offset byte-buffer contracts, which
the other negative suites do not pin: `solver/flow/buffer.py` lowers
loads/stores over a declared `[size, initialized, exported]` object into a
`Klean.Llvm.Buffer.Safe` certificate. A read of an uninitialized byte, a
read wider than the stored prefix, an access at or past the declared
size, and an exported byte that was never written must make the Lean
`Buffer.check` reject the certificate that `buffer.certificates` would
emit for the tampered function — while the untampered function accepts.
Each rejection is a kernel-checked `= false` witness, so a process
failure cannot pass as a rejection. The access mapping itself is checked
against the same expectations before the witness runs."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import buffer
import cache
import extract as K

SIZE, INITIAL, EXPORTED = 4, 0, 1


def parse(body):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"define void @f(ptr %p) {{\nentry:\n{body}\n}}\n")[0]


def check_witness(fn, expect):
    """Run the emitted certificate through the kernel-checked checker,
    expecting `expect` for the underlying `Buffer.check`.     Accepts by
    elaborating the emitted `cert_0` theorem itself; a rejection is a
    kernel-checked `check = false` theorem on the same parameters, so
    a process failure cannot pass as a rejection of the tamper."""
    parts, _ = buffer.certificates(fn, {"arg:0": [SIZE, INITIAL, EXPORTED]}, 0)
    (part,) = parts
    if expect == "true":
        cache.run_lean("import Solver.Llvm.Buffer\n" + part, 1, cache.MEMORY_MIB)
        return
    decl = part.split(": ", 1)[1].split(" :=\n", 1)[0]
    size, output = decl.split()[1:3]
    init = decl.split("(fun i => decide (i < ")[1].split("))", 1)[0]
    ops = decl.split(") [", 1)[1].rsplit("]", 1)[0]
    code = ("import Solver.Llvm.Buffer\n"
            f"theorem cert_0 : Klean.Llvm.Buffer.check {size} {output} "
            f"(fun i => decide (i < {init})) [{ops}] = false := by decide +kernel\n")
    try:
        cache.run_lean(code, 1, cache.MEMORY_MIB)
    except subprocess.CalledProcessError:
        raise AssertionError("tampered buffer certificate was not rejected") from None
    # Elaboration succeeded: the kernel proved `check = false`, so the
    # tamper is rejected by the checker itself.


class NegativeBufferMapping(unittest.TestCase):
    def test_honest_store_then_load_maps_and_accepts(self):
        fn = parse("  store i8 1, ptr %p\n  %v = load i8, ptr %p\n  ret void")
        _, uses = buffer.accesses(fn, {"arg:0": [SIZE, INITIAL, EXPORTED]})
        self.assertEqual(uses, {"arg:0": [(True, 0, 1), (False, 0, 1)]})
        check_witness(fn, "true")

    def test_read_before_store_is_rejected(self):
        fn = parse("  %v = load i8, ptr %p\n  store i8 1, ptr %p\n  ret void")
        _, uses = buffer.accesses(fn, {"arg:0": [SIZE, INITIAL, EXPORTED]})
        self.assertEqual(uses, {"arg:0": [(False, 0, 1), (True, 0, 1)]})
        check_witness(fn, "false")

    def test_load_wider_than_stored_prefix_is_rejected(self):
        fn = parse("  store i8 1, ptr %p\n  %v = load i16, ptr %p\n  ret void")
        _, uses = buffer.accesses(fn, {"arg:0": [SIZE, INITIAL, EXPORTED]})
        self.assertEqual(uses, {"arg:0": [(True, 0, 1), (False, 0, 2)]})
        check_witness(fn, "false")

    def test_access_at_declared_size_is_rejected(self):
        fn = parse("  %q = getelementptr inbounds i8, ptr %p, i32 4\n"
                   "  store i8 1, ptr %q\n  ret void")
        _, uses = buffer.accesses(fn, {"arg:0": [SIZE, INITIAL, EXPORTED]})
        self.assertEqual(uses, {"arg:0": [(True, 4, 1)]})
        check_witness(fn, "false")

    def test_exported_unwritten_byte_is_rejected(self):
        # Store byte 1 only; the contract exports byte 0.
        fn = parse("  %q = getelementptr inbounds i8, ptr %p, i32 1\n"
                   "  store i8 1, ptr %q\n  ret void")
        _, uses = buffer.accesses(fn, {"arg:0": [SIZE, INITIAL, EXPORTED]})
        self.assertEqual(uses, {"arg:0": [(True, 1, 1)]})
        check_witness(fn, "false")


if __name__ == "__main__":
    unittest.main()
