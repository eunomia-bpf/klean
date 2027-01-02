"""Translated output certificate and optional replay of the upstream images."""
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import console


class ConsoleTest(unittest.TestCase):
    def test_fragment_resume(self):
        listing = ("  100:\t90\tnop\n"
                   "  101:\t48 89 f0\tmov %rsi,%rax\n"
                   "  104:\t4c 8b 44 24 08\tmov 0x8(%rsp),%r8\n"
                   "  109:\t0f 05\tsyscall\n")
        with patch.object(console, "run") as run:
            run.return_value.stdout = listing
            out = console.fragment("provider", "entry", 0x210B)
            self.assertEqual(out["pc"], 0x101)
            self.assertEqual(out["bias"], 0x2000)
            self.assertEqual(out["resume"], 0x210B)
            self.assertEqual(out["chunks"], [[72, 137, 240], [76, 139, 68, 36, 8], [15, 5]])
            with self.assertRaises(ValueError):
                console.fragment("provider", "entry", 0x10A)
            run.return_value.stdout = listing.replace("mov", "add")
            with self.assertRaises(ValueError):
                console.fragment("provider", "entry", 0x210B)

    def test_upstream_console(self):
        names = ("BUSYBOX", "MUSL_LIBC", "VMLINUX", "BUSYBOX_IR")
        if not all(os.environ.get(name) for name in names):
            self.skipTest("set " + ", ".join(names) + " to replay the three images")
        inputs = [Path(os.environ[name]).resolve() for name in names]
        with tempfile.TemporaryDirectory() as tmp:
            report = console.replay(*inputs, Path(tmp))
        evidence = report["evidence"]
        self.assertEqual(report["host"]["stdout"], "hello world\n")
        self.assertEqual(report["tiers"]["ClosedForProperty"], 0)
        self.assertEqual(evidence["output"]["bias"], evidence["finish"]["bias"])
        for name, ip in zip(("output", "finish"), report["host"]["resume_ips"], strict=True):
            fragment = evidence[name]
            self.assertEqual(fragment["resume"], ip)
            self.assertEqual(fragment["bias"] + fragment["pc"] +
                             sum(map(len, fragment["chunks"])), ip)
