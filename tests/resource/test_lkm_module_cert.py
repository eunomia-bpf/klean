"""Replay live .ll/.o pairs or the same extracted IR and ELF facts offline."""
import json
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from solver.flow import module_cert as mc


def target_dir():
    if path := os.getenv("LKM_TARGET_DIR"):
        return Path(path)
    if not os.getenv("CI"):
        candidates = list(Path("/workspaces").glob(".*/*/targets/lkm-7.4"))
        if len(candidates) == 1:
            return candidates[0]


class LkmCertificate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        ledger = json.loads(mc.LEDGER.read_text())
        cls.modules = ledger["modules"]
        cls.cfg = mc.rules(ledger["contract"])
        cls.data = {}
        directory = target_dir()
        for name, entry in cls.modules.items():
            if directory:
                cls.data[name] = mc.extract_pair(directory / (name + ".ll"),
                                                 directory / (name + ".o"), cls.cfg)
            else:
                cls.data[name] = entry["artifact"]
        print("Inputs:", "live LLVM IR and ELF" if directory else "committed IR and ELF facts",
              flush=True)

    def projection(self, name):
        return mc.Projection(self.data[name], self.cfg)

    def receipt(self, name):
        actual = mc.verify(self.data[name], self.cfg)
        self.assertEqual(json.loads(json.dumps(actual)), self.modules[name]["replay"])
        if name != "snapshot-sleep":
            self.assertEqual(actual["verdict"], "LocallyCertified")
            self.assertEqual(set(actual["properties"]),
                             {"memory", "termination", "context", "balance", "authority"})
        return actual

    def test_snapshot(self):
        result = self.receipt("snapshot")
        self.assertEqual(result["paths"]["init_module"], 5)
        self.assertEqual(result["callbacks"]["reset_count"], "softirq")
        slots = self.data["snapshot"]["slots"]
        self.assertEqual({(s["table"], s["field"]) for s in slots},
                         {("snapshot_ops", "proc_lseek"), ("snapshot_ops", "proc_ioctl_buf"),
                          ("reboot_hook", "notifier_call")})
        self.assertTrue({"label", "dev", "timer", "hook", "proc"} <= set(result["resources"]))

    def test_dummy_irq(self):
        result = self.receipt("dummy-irq")
        self.assertEqual(result["paths"]["init_module"], 3)
        self.assertEqual(result["callbacks"], {"dummy_interrupt": "hardirq"})
        self.assertIn("request_threaded_irq", result["calls"]["init_module"])
        self.assertIn("free_irq", result["calls"]["cleanup_module"])

    def test_kobject(self):
        result = self.receipt("kobject-example")
        self.assertEqual(result["paths"]["init_module"], 3)
        self.assertEqual(set(result["callbacks"]), {"foo_show", "foo_store", "b_show", "b_store"})
        self.assertEqual(len(self.data["kobject-example"]["slots"]), 6)
        self.assertEqual(result["cells"]["foo_show/arg:2"], (4096, True))
        stores = self.projection("kobject-example").runs["foo_store"][0]
        self.assertTrue(any(event[1:] == ("store", "@foo", 0, 4) for event in stores))
        self.assertEqual(set(result["resources"]), {"object/*@example_kobj", "group/*@example_kobj"})

    def test_concrete_violation(self):
        result = self.receipt("snapshot-sleep")
        self.assertEqual(result["verdict"], "VIOLATION")
        w = result["counterexample"]
        self.assertEqual((w["entry"], w["function"], w["call"], w["arguments"]),
                         ("snapshot_ioctl", "settle", "msleep", ["1"]))
        self.assertEqual({k.split(":")[0] for k in w["held"]}, {"spinlock", "irq", "rcu"})

    def test_relocation_sites_are_counted_once(self):
        """Every imported call needs its own PLT32 site in the caller."""
        data = self.data["dummy-irq"]
        obj = data["elf"]
        section, start, size = obj["symbols"]["init_module"][:3]
        inside = lambda r: r[0] == section and start <= r[1] < start + size
        printk = [r for r in obj["relocations"]
                  if inside(r) and r[2] == 4 and r[3] == "_printk"]
        self.assertEqual(len(printk), 3)
        taken = {r[1] for r in obj["relocations"] if r[0] == section}
        spare = next(p for p in range(start, start + size - 3) if p not in taken)

        def project(relocations):
            mc.Projection(dict(data, elf=dict(obj, relocations=relocations)), self.cfg)

        project(obj["relocations"])
        missing = [r for r in obj["relocations"] if r != printk[0]]
        with self.assertRaisesRegex(ValueError, "unbound import _printk"):
            project(missing)
        with self.assertRaisesRegex(ValueError, "unaccounted PLT call _printk"):
            project(obj["relocations"] + [[section, spare, *printk[0][2:]]])
        # Repeating one fact must not stand in for the site that is gone.
        with self.assertRaisesRegex(ValueError, "duplicate relocation site"):
            project(missing + [printk[1]])

    def test_inline_assembly_call_accounts_for_one_site(self):
        data = self.data["snapshot"]
        obj = data["elf"]
        thunk, = [r for r in obj["relocations"] if r[3] == "preempt_schedule_thunk"]
        taken = {r[1] for r in obj["relocations"] if r[0] == thunk[0]}
        spare = next(p for p in range(thunk[1] + 1, thunk[1] + 64) if p not in taken)
        relocations = obj["relocations"] + [[thunk[0], spare, *thunk[2:]]]
        with self.assertRaisesRegex(ValueError, "unaccounted PLT call preempt_schedule_thunk"):
            mc.Projection(dict(data, elf=dict(obj, relocations=relocations)), self.cfg)

    def test_crossed_artifacts(self):
        for name, other in (("snapshot", "snapshot-sleep"), ("snapshot-sleep", "snapshot")):
            with self.assertRaisesRegex(ValueError, "call order mismatch"):
                mc.Projection(dict(self.data[name], elf=self.data[other]["elf"]), self.cfg)

    def test_unknown_effect(self):
        data = self.data["snapshot"]
        changed = [line.replace("incq %gs", "incq %fs") for line in data["ir"]]
        with self.assertRaisesRegex(KeyError, "incq %fs"):
            mc.Projection(dict(data, ir=changed), self.cfg)

    def reject(self, g, claim="(cert false).check = true", extra=""):
        result = mc.lean(mc.declarations(g) + extra + f"\nexample : {claim} := by decide +kernel\n")
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 1, output)
        self.assertNotRegex(output.lower(), r"memory|killed|timeout|heartbeat|stack overflow")
        self.assertEqual(output.count(": error"), 1, output)
        self.assertIn("Tactic `decide` proved that the proposition", output)
        self.assertIn("is false", output)

    def test_reject_sleeping_module(self):
        self.reject(mc.Graph(self.projection("snapshot-sleep")))

    def test_reject_sleep_in_hardirq(self):
        p = self.projection("dummy-irq")
        p.runs["dummy_interrupt"][0].append(("dummy_interrupt", "call", "msleep", ("1",), 0))
        self.reject(mc.Graph(p))

    def test_reject_missing_unlock(self):
        p = self.projection("snapshot")
        trace = p.runs["snapshot_ioctl"][0]
        trace[:] = [e for e in trace if e[2] != "_raw_spin_unlock_irqrestore"
                    and not (e[1] == "rel" and e[2].startswith(("spinlock:", "irq:")))]
        self.reject(mc.Graph(p))

    def test_reject_error_path_leak(self):
        p = self.projection("snapshot")
        # Drop only the release on the device allocation failure path.
        trace, = [t for t in p.runs[p.init] if [e[2] for e in t if e[1] == "acq"] == ["label"]]
        trace[:] = [e for e in trace if e[2] != "kfree" and e[1:3] != ("rel", "label")]
        self.reject(mc.Graph(p))

    def test_reject_unauthorized_write(self):
        g = mc.Graph(self.projection("dummy-irq"))
        g.denied.add("@dummy_interrupt.count")
        self.reject(g)

    def test_reject_torn_slot_write(self):
        g = mc.Graph(self.projection("snapshot"))
        slot = next(s for s in g.p.artifact["slots"] if s["field"] == "proc_ioctl_buf")
        delta = mc.field_proofs(g).split("theorem oldFields")[0]
        pos = slot["byte_offset"]
        delta += f"""
def torn : Write String := ⟨.store, 0, some ⟨"{slot["record"]}", {pos-1}⟩, 2, none⟩
def affected (ws : List (Write String)) :=
  ws.filter (Write.touches ⟨"{slot["record"]}", {pos}⟩ 8)
"""
        self.reject(g, "(affected (torn :: changes)).length = (affected changes).length",
                    "\nopen Solver.CallGraph.Field\n" + delta)

    def test_reject_unaligned_read(self):
        p = self.projection("dummy-irq")
        trace = p.runs["dummy_interrupt"][0]
        fn, op, key, _, size = trace[0]
        self.assertEqual((op, size), ("load", 4))
        trace[0] = (fn, op, key, 1, size)
        self.reject(mc.Graph(p))

    def test_reject_non_decreasing_callback(self):
        g = mc.Graph(self.projection("dummy-irq"))
        pc = g.entry["dummy_interrupt"]
        g.edges[pc].append((("dummy_interrupt", "enter", "dummy_interrupt", 0, 0), pc))
        self.reject(g)

    def test_reject_unreachable_witness(self):
        g = mc.Graph(self.projection("snapshot-sleep"))
        route = [len(g.edges[0]), *g.witness["route"][1:]]
        self.reject(g, f"checkCounterexample (image false) ⟨{route}, some 0⟩ = true")


if __name__ == "__main__":
    unittest.main()
