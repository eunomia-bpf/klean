"""Read-only assembly templates reach the kernel with a binding residual."""

from pathlib import Path
from io import StringIO
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def parse(template):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     'target triple = "x86_64-unknown-linux-gnu"\n'
                     "define i64 @run(i64 %a) {\nentry:\n"
                     f'  %v = call i64 asm "{template}", "=r,r"(i64 %a)\n'
                     "  ret i64 %v\n}\n")
    return fn


class ReadTemplates(unittest.TestCase):
    def test_read_template_checks(self):
        for template in ("movq %gs:$1, $0", "movl %gs:${1:a}, $0", "tzcnt $1,$0",
                         "bsrq $1,${0:q}"):
            fn = parse(template)
            plans = ssa.returning_plans(fn)
            self.assertIn("returning_step_bounds", plans)
            self.assertEqual(plans[ssa.TEMPLATES], {"residual": ["binaryBinding"]})
            out = StringIO()
            K.emit_lean_fn(out, fn)
            definition = out.getvalue().partition("\ndef asmSites_")[0]
            ssa.check([(dict(name=fn["name"]), definition, plans)])

    def test_register_and_flag_sequences(self):
        for text in (" btq  $2,$1", "lea 0(%rip), $0", "movzbl $1, $0", "testq %rax,%rax",
                     "negq %rax; addq %rax,%rbx; sete %al", "cmp $2,$1\\0A\\09cmove $3,$0",
                     "endbr64; nop; cdq; cqo; ud2"):
            self.assertTrue(ssa.read_template(dict(op="call_asm", text=text)), text)

    def test_barrier_with_read_template_checks(self):
        fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                         'target triple = "x86_64-unknown-linux-gnu"\n'
                         "define i64 @run(i64 %a) {\nentry:\n"
                         '  call void asm sideeffect "", "~{memory}"()\n'
                         '  %v = call i64 asm "tzcnt $1,$0", "=r,r"(i64 %a)\n'
                         "  ret i64 %v\n}\n")
        plans = ssa.returning_plans(fn)
        self.assertEqual(plans[ssa.TEMPLATES], {"residual": ["binaryBinding"]})
        self.assertIn("returning_step_bounds", plans)
        out = StringIO()
        K.emit_lean_fn(out, fn)
        definition = out.getvalue().partition("\ndef asmSites_")[0]
        ssa.check([(dict(name=fn["name"]), definition, plans)])

    def test_linked_barrier_requires_clobbers_only(self):
        site = dict(triple="x86_64-unknown-linux-gnu", kind="emptyMemoryClobber",
                    text="", flags=["sideeffect"], constraints="~{memory}", clobbers=["memory"],
                    result=None, signature="void", operands=[], callbr=False, successors=[])
        self.assertTrue(ssa.linked_barrier(site))
        for bad in (dict(site, flags=[]), dict(site, operands=["ptr %p"]), dict(site, callbr=True),
                    dict(site, text="movb %al,(%rdi)"), dict(site, text="nop"),
                    dict(site, constraints="=*m,~{memory}"), dict(site, result="%1")):
            self.assertFalse(ssa.linked_barrier(bad))

    def test_other_templates_are_rejected(self):
        for template in ("movq $1, %gs:$0", "incq %gs:$0", "lock xaddl $0, $1",
                         "movq %gs:$1, $0; mfence", "rdtsc", "movq %rax,(%rdi)",
                         "pushq %rax", "stosq", "xchgq %rax,(%rdi)", "lock addq %rax,(%rdi)",
                         "btsq $2,$1", "addq $1,$0", "notq $0", "setne $0", "nop;;pause",
                         "pause\\0A\\09movq %rax,(%rdi)"):
            self.assertNotIn(ssa.TEMPLATES, ssa.returning_plans(parse(template)))
            self.assertIn("returning_step_bounds", ssa.returning_plans(parse(template)))


if __name__ == "__main__":
    unittest.main()
