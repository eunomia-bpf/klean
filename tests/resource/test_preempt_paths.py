"""Negative proposal tests. Concrete execution is checked by guarded_atomic.lean."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_linked_counter import IR, ROOT, linked_counter as linked

sys.path.insert(0, str(ROOT / "scripts"))
import preempt_paths as paths


class GuardedPathsTest(unittest.TestCase):
    def route(self, predicate, events, extra="", before_release=""):
        text = IR.replace("invoke_pair()", "invoke_pair(i1 %a, i1 %b, i64 %n, ptr %p)")
        text = text.replace("entry:", f"""entry:
  {predicate}
  br i1 %cond, label %done, label %take
take:
  {extra}""").replace("  %valid =", before_release + "  %valid =")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "test.ll").write_text(text)
            pack = root / "pack.toml"
            pack.write_text((ROOT / "tests/extractor/preempt.toml").read_text().replace(
                "__preempt_count", "depth"))
            _, [(row, (obj, key, fn))] = linked.candidates(root, linked.summary.load_pack(pack))
        return paths.match_route(linked.boolean_branches(fn), row, obj, key, events, 0, 0)

    def test_short_circuit_keeps_update_and_call_boundaries(self):
        for expr in ("and i1 %a, %b", "or i1 %a, %b", "select i1 %a, i1 true, i1 %b"):
            pred = "%cond = " + expr
            self.assertEqual(self.route(pred, ["jne", "je", "inc", "dec"]), ([0, 1], [3]))
            for bad in (["jne", "je", "je", "inc", "dec"],
                        ["jne", ("call", "foreign"), "je", "inc", "dec"],
                        ["jne", "inc", "je", "dec"], ["jne", "je", "dec", "inc"],
                        ["jne", "je", "inc"], ["jne", "je"]):
                self.assertIsNone(self.route(pred, bad))
        self.assertIsNone(self.route("%cond = icmp eq i64 %n, 0", ["jne", "jne", "inc", "dec"]))

    def test_mask_and_loaded_bit(self):
        pred = "%cond = icmp ugt i64 %n, 4294967295"
        self.assertTrue(self.route(pred, ["je", "inc", "dec"]))
        self.assertIsNone(self.route(pred, ["jne", "inc", "dec"]))
        self.assertIsNone(self.route(pred[:-1] + "4", ["je", "inc", "dec"]))
        bit = "%cond = load i1, ptr %p"
        self.assertTrue(self.route(bit, ["jne", "inc", "dec"]))
        self.assertIsNone(self.route(bit, ["inc", "dec"]))
        self.assertIsNone(self.route(bit, ["jne", "inc", "dec"],
                                     extra="store i64 0, ptr @depth"))

    def test_register_annotations_and_release_suffix(self):
        pred = "%cond = icmp eq i64 %n, 0"
        events = ["jne", "inc", "dec"]
        xor = '%%z0 = call i32 asm "%s", "=r,~{cc},~{dirflag},~{fpsr},~{flags}"()'
        clean = xor % "xor ${0:k},${0:k}"
        self.assertTrue(self.route(pred, events, extra=clean))
        self.assertIsNone(self.route(pred, events, before_release="  " + clean + "\n"))
        for op in ("xor ${0:k},${0:k}", r"cmp $2,$1\0A\09cmove $3,$0",
                   r"mov $1,$0\0A1:\0A.pushsection data,\22a\22\0A\09.long 1b - ${2:c} - .\0A.popsection",
                   r"shrl $$12,${0:k}\0A1:\0A.pushsection data,\22a\22\0A\09.long 1b - 1 - .\0A.popsection"):
            site = dict(text=op, constraints="=r,i", flags=[], callbr=False)
            self.assertTrue(paths.register_only(site))
            for change in (dict(text=op + "; movq $0,(%rax)"), dict(callbr=True),
                           dict(constraints="=*m,i"), dict(flags=["sideeffect"])):
                self.assertFalse(paths.register_only(dict(site, **change)))

    def test_zero_store_fusion_requires_contiguous_same_base(self):
        def pair(offset, name):
            ptr = dict(op="gep", elem="i8", base="%p", result=name, steps=[("i64", str(offset))])
            return [ptr, dict(op="store", raw=f"store i32 0, ptr {name}, align 4")]

        first, second = pair(8, "%x"), pair(12, "%y")
        self.assertEqual(paths.fused_offset(first + second), 8)
        for bad in (pair(10, "%y"), pair(16, "%y"),
                    [dict(second[0], base="%other"), second[1]],
                    [dict(second[0], base="@depth"), second[1]],
                    [second[0], dict(op="store", raw="store i32 1, ptr %y, align 4")],
                    [second[0], dict(op="store", raw="store volatile i32 0, ptr %y, align 4")]):
            self.assertIsNone(paths.fused_offset(first + bad))

    def test_both_alternative_arms_and_metadata(self):
        lines = ["# ALT: oldinstr", "1:", "", "2:", "# ALT: padding",
                 ".skip (2b-1b),0x90", "3:", r".pushsection .altinstructions, \22aM\22, @progbits, 14",
                 ".long 1b - .", ".long 4f - .", ".4byte (1)", ".byte 3b-1b", ".byte 5f-4f",
                 ".popsection", r".pushsection .altinstr_replacement, \22ax\22",
                 r"6: .pushsection .discard.annotate_data, \22M\22, @progbits, 8; .long 6b - ., 1; .popsection",
                 "# ALT: replacement", "4:", "lfence", "5:", ".popsection", ""]
        site = dict(callbr=False, flags=["sideeffect"], operands=[], constraints="~{memory},~{flags}")
        for old, new, constraint in (("", "lfence", "~{memory},"), ("movq $2,$0", "movq $3,$0", "=r,i,i,i,")):
            lines[2], lines[18] = old, new
            site["constraints"] = constraint + "~{flags}"
            self.assertTrue(paths.alternative(dict(site, text=r"\0A".join(lines))))
            for i in (2, 8, 18):
                bad = lines.copy()
                bad[i] += "; incq %gs:$0"
                self.assertFalse(paths.alternative(dict(site, text=r"\0A".join(bad))))

    def test_overflow_and_spill_require_context(self):
        rows = [(0, "4889e5", "mov %rsp,%rbp"), (3, "897df8", "mov %edi,-0x8(%rbp)"),
                (6, "66f7d9", "neg %cx"), (9, "7101", "jno c"),
                (11, "6548ff056d000000", "incq %gs:109(%rip)"),
                (19, "6548ff0d65000000", "decq %gs:101(%rip)"),
                (27, "7401", "je 1e"), (29, "c3", "ret")]
        table = {pc: (bytes.fromhex(raw), text.split()) for pc, raw, text in rows}

        def match():
            return paths.caller_events(table, list(table), {"addr": 0, "size": 30}, {}, 128)

        self.assertEqual(match(), ([4, 5], ["je", "inc", "dec"], 1, [], 1, set()))
        table[0] = bytes.fromhex("0f1f00"), ["nopl", "(%rax)"]
        self.assertEqual(match()[4], 0)
        for raw, words in (("48f7d9", "neg %rcx"), ("6601c1", "add %ax,%cx")):
            table[6] = bytes.fromhex(raw), words.split()
            self.assertIsNone(match())
        self.assertEqual(list(paths.grouped(["inc", "jne"], 0, 2)), [])
        self.assertEqual(list(paths.grouped(["jne", ("call", "x"), "je"], 0, 3)), [])
        self.assertEqual(list(paths.grouped(["jne", "inc", "je"], 0, 3)), [])

    def test_no_bypass_or_unbalanced_callee(self):
        def traces(raw):
            table = {p: (bytes.fromhex(code), text.split()) for p, code, text in raw}
            symbols = {0: {"size": 24}, 32: {"size": 16}}
            # Even a witness accepting every candidate cannot skip a required event.
            with patch.object(paths, "witness", return_value=True):
                return list(paths.walker(table, symbols, 128)(0))

        inc = (0, "6548ff0578000000", "incq %gs:120(%rip)")
        dec = (8, "6548ff0d70000000", "decq %gs:112(%rip)")
        self.assertFalse(traces([(0, "c3", "ret")]))
        self.assertFalse(traces([inc, dec, (16, "c3", "ret")]))
        caller = [inc, (8, "e813000000", "call 20"),
                  (13, "6548ff0d6b000000", "decq %gs:107(%rip)"),
                  (21, "7401", "je 18"), (23, "c3", "ret")]
        self.assertEqual(traces(caller + [(32, "c3", "ret")]),
                         [((0, 8, 32, 13, 21, 23), True)])
        for op in ("05", "0d"):
            self.assertFalse(traces(caller + [
                (32, "6548ff" + op + "58000000", "update %gs:88(%rip)"), (40, "c3", "ret")]))
        self.assertFalse(traces(caller + [(8, "ffd0", "call *%rax"), (10, "eb01", "jmp d")]))
        self.assertFalse(traces(caller + [(32, "c3", "ret"), (21, "7501", "jne 18")]))

    def test_scheduled_tail_keeps_continuation(self):
        rows = [(0, "6548ff0578000000", "incq %gs:120(%rip)"),
                (8, "e813000000", "call 20"),
                (13, "6548ff0d6b000000", "decq %gs:107(%rip)"),
                (21, "7401", "je 18"), (23, "c3", "ret"),
                (32, "eb0e", "jmp 30"), (48, "c3", "ret")]
        table = {p: (bytes.fromhex(code), text.split()) for p, code, text in rows}
        syms = {p: dict(addr=p, size=n, name=str(p)) for p, n in [(0, 24), (32, 2), (48, 1)]}
        pcs = (0, 8, 32, 48, 13, 21, 23)

        def match(path):
            return paths.scheduled_events(table, path, syms[0], syms, 128)

        with patch.object(paths, "witness", return_value=True):
            self.assertEqual(list(paths.walker(table, syms, 128, scheduled=True)(0)), [(pcs, True)])
        cuts, targets, calls, nested, events = match(pcs)
        self.assertEqual(cuts, [0, 4])
        self.assertEqual(targets, [syms[32], syms[48]])
        self.assertEqual([c["tail"] for c in calls], [False, True])
        self.assertEqual(events[0], ["inc", ("call", "32"), "dec"])
        self.assertFalse(nested)
        self.assertIsNone(match((0, 8, 32, 13, 21, 23)))
        self.assertIsNone(match(pcs[:-1]))
        self.assertIsNone(match(pcs[:-2] + (23,)))
        del syms[48]
        self.assertIsNone(match(pcs))

    def test_interrupt_templates_require_exact_effects(self):
        common = "~{memory},~{dirflag},~{fpsr},~{flags}"
        for op in ("pushf", "cli", "sti"):
            save = op == "pushf"
            site = dict(callbr=False, flags=["sideeffect"], operands=[],
                        signature="i64" if save else "void",
                        constraints=("=r," if save else "") + common,
                        text=r"# save\0A\09pushf ; pop $0" if save else op)
            self.assertEqual(paths.interrupt_site(site), op)
            for change in (dict(text=site["text"] + "; sti"), dict(operands=["ptr @depth"]),
                           dict(constraints="=r"), dict(callbr=True), dict(flags=[])):
                self.assertIsNone(paths.interrupt_site(dict(site, **change)))

    def test_prior_rejects_replacement_and_witness_drift(self):
        from preempt_sweep import compare_prior
        old = dict(pc="0x10", symbol="f", ir_hash="a", domain="Fast.domain plan0",
                   bytes="c3", witness=[1, []])
        live = dict(old, contract="sequential", witness=(1, []))
        compare_prior([old], [live])
        for change in (dict(pc="0x12"), dict(symbol="g"), dict(ir_hash="b"), dict(bytes="90"),
                       dict(witness=[2, []]), dict(contract="preempted")):
            with self.assertRaises(ValueError):
                compare_prior([old], [dict(live, **change)])
        with self.assertRaises(ValueError):
            compare_prior([old, old], [live, live])


if __name__ == "__main__":
    unittest.main()
