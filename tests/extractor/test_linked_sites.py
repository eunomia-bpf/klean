"""Executable-window selection and kernel rejection of stale proposals."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
import linked_sites


class LinkedSites(unittest.TestCase):
    def setUp(self):
        self.body = [
            (4096, [243, 15, 30, 250], "endbr64"),
            (4100, [101, 72, 255, 5, 244, 15, 0, 0], "incq %gs:0xff4(%rip) # 2000 <cell>"),
            (4108, [101, 72, 255, 13, 236, 15, 0, 0], "decq %gs:0xfec(%rip) # 2000 <cell>"),
            (4116, [116, 1], "je 1017 <example+0x17>"),
            (4118, [195], "ret"),
        ]
        common = dict(block="entry", callbr=False, successors=[],
                      operands=["ptr nonnull elementtype(i64) @cell"] * 2)
        self.sites = [
            dict(common, kind="preemptInc", index=0, text="incq %gs:$0", flags=[],
                 constraints="=*m,*m,~{dirflag},~{fpsr},~{flags}", result=None, signature="void"),
            dict(common, kind="preemptDec", index=2, text="decq %gs:$0", flags=["sideeffect"],
                 constraints="=*m,={@cce},*m,~{memory},~{dirflag},~{fpsr},~{flags}",
                 result="%1", signature="i8"),
        ]
        self.row = dict(status="candidate", local=True, contract=dict(entry=[], exit=[]),
                        flow_actions=[[0, "ban:pinned"], [0, "acq:pinned"], [0, "rel:pinned"]])

    def pair(self):
        return linked_sites.counter(self.sites, self.body, {"cell": 8192}, {"cell": "preempt"}, self.row)

    def test_mismatched_key_and_flow(self):
        self.assertIsNotNone(self.pair())
        self.row["flow_actions"].pop()
        self.assertIsNone(self.pair())
        self.row["flow_actions"].append([0, "rel:pinned"])
        self.sites[1]["operands"] = ["ptr nonnull elementtype(i64) @other"] * 2
        self.assertIsNone(self.pair())

    def test_unique_segment_and_fence(self):
        site = dict(text="movq %fs:8192, $0", triple="x86_64-unknown-linux-gnu", operands=[],
                    flags=[], constraints="=r,~{flags}", signature="i64", clobbers=["flags"],
                    result="%1", kind="unknown", callbr=False, successors=[])
        load = [(4096, [100, 72, 139, 4, 37, 0, 32, 0, 0], "mov %fs:0x2000,%rax")]
        fence = dict(site, text=".byte 0xf, 0x1, 0xe8", flags=["sideeffect"], signature="void",
                     constraints="~{memory}", result=None, clobbers=["memory"])
        serial = [(4096, [15, 1, 232], "serialize")]
        for key, body in ((site, load), (fence, serial)):
            self.assertEqual(len(list(linked_sites.singles([key], body, {}))), 1)
            self.assertFalse(list(linked_sites.singles([key], body * 2, {})))
            self.assertFalse(list(linked_sites.singles([key] * 2, body, {})))
            self.assertFalse(list(linked_sites.singles([dict(key, callbr=True)], body, {})))

    def test_kernel_rechecks_operands_and_branch(self):
        def check():
            code = ("import Solver.EndToEnd.LinkedCounter\nopen Solver.EndToEnd\n"
                    "example : " + self.pair()[2])
            return subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                  input=code, text=True, cwd=ROOT, capture_output=True)

        good = check()
        self.assertEqual(good.returncode, 0, good.stdout)
        for index, byte in ((2, 4), (3, 0)):
            self.body[index][1][byte] ^= 1
            # The disassembly proposal stays unchanged. The bytes no longer agree.
            bad = check()
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("decide", bad.stdout)
            self.body[index][1][byte] ^= 1


if __name__ == "__main__":
    unittest.main()
