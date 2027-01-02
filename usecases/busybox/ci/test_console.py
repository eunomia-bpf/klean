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

    def test_return_edges(self):
        listing = ("  100:\tc3\tret\n"
                   "  101:\t90\tnop\n"
                   "  110:\te8 eb 00 00 00\tcall 200 <finish>\n"
                   "  1fe:\t89 ff\tmov %edi,%edi\n")
        with patch.object(console, "run") as run:
            run.return_value.stdout = listing
            code = console.instructions("provider")
        caller = {0x110: code[0x110]}
        callee = {0x1fe: code[0x1fe]}
        self.assertEqual(console.return_edges(code, caller, callee, 0x2100, 0x200, 0x2000),
                         [(0x2100, [195]), (0x2110, [232, 235, 0, 0, 0])])
        # RET is not a fallthrough. A direct search cannot recover stack data.
        with self.assertRaisesRegex(ValueError, "no direct route"):
            console.route(code, 0x100, 0x101, 0x2000)
        with self.assertRaisesRegex(ValueError, "missing resumed"):
            console.return_edges(code, caller, callee, 0x2102, 0x200, 0x2000)
        with self.assertRaisesRegex(ValueError, "missing transfer"):
            console.return_edges(code, caller, callee, 0x2100, 0x101, 0x2000)
        with self.assertRaisesRegex(ValueError, "missing transfer"):
            console.return_edges(code, {}, {}, 0x2100, 0x200, 0x2000)
        self.assertEqual(console.return_edges(code, {}, callee, 0x2100, 0x200, 0x2000)[1],
                         (0x21fe, [137, 255]))

    def test_client_path(self):
        app = ("  100:\t6a 01\tpush $0x1\n"
               "  102:\t5f\tpop %rdi\n"
               "  103:\te8 f8 00 00 00\tcall 200 <wrap>\n")
        code = app + ("  200:\te8 fb 00 00 00\tcall 300 <write@plt>\n"
                      "  300:\tff 25 00 00 00 00\tjmp *0x0(%rip)\n")
        with patch.object(console, "run") as run:
            run.return_value.stdout = code
            whole = console.instructions("client")
            run.return_value.stdout = app
            main = console.instructions("client", "echo_main")
        self.assertEqual([pc for pc, _ in console.client_path(whole, main)],
                         [0x100, 0x102, 0x103, 0x200, 0x300])
        # The descriptor must be set by an adjacent push and pop.
        with self.assertRaises(ValueError):
            console.client_path(whole, {pc: main[pc] for pc in (0x102, 0x103)})

    def test_handler_frame(self):
        names = (["endbr64", "swapgs", "mov", "mov", "push", "push", "xor", "call", "test", "je",
                  "pop", "pop", "mov", "mov", "push", "push", "pop", "pop"])
        code = {0x100 + i: (bytes([i]), [name]) for i, name in enumerate(names)}
        frame = console.handler_frame(code)
        self.assertEqual([frame["store"], frame["load"]], [(0x102, [2]), (0x103, [3])])
        self.assertEqual([pc for pc, _ in frame["pushes"]], [0x104, 0x105])
        self.assertEqual([frame["test"][0], frame["branch"][0]], [0x108, 0x109])
        self.assertEqual([pc for pc, _ in frame["pops"]], [0x10a, 0x10b])
        self.assertEqual([pc for pc, _ in frame["tail"]], list(range(0x10c, 0x112)))
        for bad in ({**code, 0x101: (b"\x90", ["nop"])},
                    {pc: row for pc, row in code.items() if pc != 0x111},
                    {**code, 0x108: (b"\x90", ["nop"])},
                    {**code, 0x10a: (b"\x90", ["nop"]), 0x10b: (b"\x90", ["nop"])}):
            with self.assertRaises(ValueError):
                console.handler_frame(bad)

    def test_handler_layout(self):
        # The last segment has zero-filled space beyond its file bytes.
        loads = [(1, 0x8000, 0x1000, 9, 9, 5), (10, 0x9000, 0x2000, 1, 0x100, 6)]
        raw = bytes.fromhex("00 90 f3 0f 1e fa 90 48 0f 07 00")
        self.assertEqual(console.handler_layout(raw, loads, 0x8001, 8, 12),
                         dict(segment=0, va=0x8000, pa=0x1000, limit=0x210c,
                              scratch=0x2100, entry=0x8001, leave=0x8006))
        for entry, size in ((0x8000, 9), (0x8001, 7), (0x8001, 9), (0x9000, 1)):
            with self.subTest(entry=entry, size=size), self.assertRaises(ValueError):
                console.handler_layout(raw, loads, entry, size, 12)

    def test_handler_rejects_ambiguous_return_and_wrap(self):
        raw = bytes.fromhex("f3 0f 1e fa 48 0f 07 48 0f 07")
        loads = [(0, 2**64 - len(raw), 0x1000, len(raw), len(raw), 5)]
        with self.assertRaisesRegex(ValueError, "one SYSRETQ"):
            console.handler_layout(raw, loads, loads[0][1], len(raw), 12)
        with self.assertRaisesRegex(ValueError, "wraps"):
            console.handler_layout(raw, loads, loads[0][1], 7, 12)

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
        self.assertEqual(report["tiers"]["ConditionallyMachineVerified"], 1)
        setup = evidence["setup_cuts"]
        self.assertEqual(report["client"]["instructions"], len(setup))
        self.assertEqual(report["client"]["descriptor"], "kernel checked")
        self.assertEqual(report["client"]["runtime_path"], "conditional")
        cuts = evidence["wrapper_cuts"]
        self.assertEqual(cuts[0][0], evidence["output"]["bias"] + evidence["relocation"]["pc"])
        self.assertEqual(report["wrapper"]["instructions"], len(cuts))
        self.assertEqual(report["wrapper"]["runtime_path"], "conditional")
        resumed, transfer = evidence["return_edges"]
        self.assertEqual(resumed[0], evidence["output"]["resume"])
        self.assertTrue(resumed[1] and transfer[1])
        self.assertEqual(report["continuation"]["middle"], "conditional")
        self.assertEqual(report["continuation"]["status"], "conditional")
        handler = evidence["handler"]
        self.assertEqual(report["handler"], dict(saved=len(handler["pushes"]),
                                                restored=len(handler["pops"]) + 2,
                                                registers="kernel checked", body="conditional"))
        layout = evidence["layout"]
        self.assertEqual(layout["limit"] - layout["scratch"], len(report["host"]["stdout"]))
        self.assertLessEqual(layout["va"], layout["entry"])
        self.assertLessEqual(layout["entry"] + 4, layout["leave"])
        self.assertLessEqual(layout["pa"] + layout["leave"] - layout["va"] + 3, layout["scratch"])
        self.assertEqual(evidence["output"]["bias"], evidence["finish"]["bias"])
        for name, ip in zip(("output", "finish"), report["host"]["resume_ips"], strict=True):
            fragment = evidence[name]
            self.assertEqual(fragment["resume"], ip)
            self.assertEqual(fragment["bias"] + fragment["pc"] +
                             sum(map(len, fragment["chunks"])), ip)
