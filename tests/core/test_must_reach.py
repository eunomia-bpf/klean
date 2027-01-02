"""Replay the portable musl 1.2.5 loops from the recorded SSA. To repeat
extraction, set MUSL_ROOT to the directory containing musl-1.2.5.tar.gz,
src/ (release tree) and build/ (configured out of tree), with clang-19 on PATH.
`--emit` prints the proof subject and fails if the input differs.
"""
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BENCH = ROOT / "tests/core/MustReachBench.lean"
sys.path.insert(0, str(ROOT / "extractor/llvm"))


# The small LLVM input keeps the Lean test independent of network and local
# paths. Only source path and compiler identification metadata are omitted.
SSA = r"""
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@strchrnul = weak dso_local alias ptr (ptr, i32), ptr @__strchrnul

; Function Attrs: nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
define dso_local noundef i64 @strlen(ptr noundef %s) local_unnamed_addr #0 {
entry:
  br label %for.cond

for.cond:                                         ; preds = %for.cond, %entry
  %s.addr.0 = phi ptr [ %s, %entry ], [ %incdec.ptr, %for.cond ]
  %0 = load i8, ptr %s.addr.0, align 1, !tbaa !4
  %tobool.not = icmp eq i8 %0, 0
  %incdec.ptr = getelementptr inbounds i8, ptr %s.addr.0, i64 1
  br i1 %tobool.not, label %for.end, label %for.cond, !llvm.loop !7

for.end:                                          ; preds = %for.cond
  %sub.ptr.lhs.cast = ptrtoint ptr %s.addr.0 to i64
  %sub.ptr.rhs.cast = ptrtoint ptr %s to i64
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast
  ret i64 %sub.ptr.sub
}

; Function Attrs: nofree norecurse nosync nounwind memory(read, inaccessiblemem: none)
define hidden ptr @__strchrnul(ptr noundef %s, i32 noundef %c) #0 {
entry:
  %conv1 = and i32 %c, 255
  %tobool.not = icmp eq i32 %conv1, 0
  br i1 %tobool.not, label %for.cond.i, label %for.cond.preheader

for.cond.preheader:                               ; preds = %entry
  %0 = trunc i32 %c to i8
  br label %for.cond

for.cond.i:                                       ; preds = %entry, %for.cond.i
  %s.addr.0.i = phi ptr [ %incdec.ptr.i, %for.cond.i ], [ %s, %entry ]
  %1 = load i8, ptr %s.addr.0.i, align 1, !tbaa !4
  %tobool.not.i = icmp eq i8 %1, 0
  %incdec.ptr.i = getelementptr inbounds i8, ptr %s.addr.0.i, i64 1
  br i1 %tobool.not.i, label %strlen.exit, label %for.cond.i, !llvm.loop !7

strlen.exit:                                      ; preds = %for.cond.i
  %sub.ptr.lhs.cast.i = ptrtoint ptr %s.addr.0.i to i64
  %sub.ptr.rhs.cast.i = ptrtoint ptr %s to i64
  %sub.ptr.sub.i = sub i64 %sub.ptr.lhs.cast.i, %sub.ptr.rhs.cast.i
  %add.ptr = getelementptr inbounds i8, ptr %s, i64 %sub.ptr.sub.i
  br label %return

for.cond:                                         ; preds = %for.cond, %for.cond.preheader
  %s.addr.0 = phi ptr [ %incdec.ptr, %for.cond ], [ %s, %for.cond.preheader ]
  %2 = load i8, ptr %s.addr.0, align 1, !tbaa !4
  %tobool3.not = icmp eq i8 %2, 0
  %cmp.not = icmp eq i8 %2, %0
  %or.cond = or i1 %tobool3.not, %cmp.not
  %incdec.ptr = getelementptr inbounds i8, ptr %s.addr.0, i64 1
  br i1 %or.cond, label %return, label %for.cond, !llvm.loop !9

return:                                           ; preds = %for.cond, %strlen.exit
  %retval.0 = phi ptr [ %add.ptr, %strlen.exit ], [ %s.addr.0, %for.cond ]
  ret ptr %retval.0
}

attributes #0 = { nofree norecurse nosync nounwind memory(read, inaccessiblemem: none) "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.module.flags = !{!0, !1, !2}

!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!4 = !{!5, !5, i64 0}
!5 = !{!"omnipotent char", !6, i64 0}
!6 = !{!"Simple C/C++ TBAA"}
!7 = distinct !{!7, !8}
!8 = !{!"llvm.loop.unroll.disable"}
!9 = distinct !{!9, !8}
"""


def compile_release():
    root = Path(os.environ["MUSL_ROOT"]).resolve()
    src = root / "src"
    if (src / "VERSION").read_text().strip() != "1.2.5":
        raise ValueError("expected musl 1.2.5")
    sources = ["src/string/strlen.c", "src/string/strchrnul.c"]
    with tarfile.open(root / "musl-1.2.5.tar.gz") as archive:
        for name in sources:
            original = archive.extractfile("musl-1.2.5/" + name).read()
            if (src / name).read_bytes() != original:
                raise ValueError(f"modified release source: {name}")
    # Use musl's own non-GNU branch. The GNU word scan needs a stronger
    # readable-padding precondition. Include both units so the c == 0 call
    # is inlined and checked, with no external return assumption.
    cmd = [
        "clang-19", "-std=c99", "-nostdinc", "-ffreestanding", "-D_XOPEN_SOURCE=700",
        "-I../src/arch/x86_64", "-I../src/arch/generic", "-Iobj/src/internal",
        "-I../src/src/include", "-I../src/src/internal", "-Iobj/include", "-I../src/include",
        "-O1", "-U__GNUC__", "-S", "-emit-llvm", "-fno-discard-value-names",
        "-include", str(src / sources[0]), str(src / sources[1]), "-o", "-",
    ]
    ir = subprocess.check_output(cmd, cwd=root / "build", text=True)
    return ir


# The lowered functions do not record these, and the byte-load rule assumes them.
DATALAYOUT = ('target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-'
              'i128:128-f80:128-n8:16:32:64-S128"')
TRIPLE = 'target triple = "x86_64-pc-linux-gnu"'
ALIAS = "@strchrnul = weak dso_local alias ptr (ptr, i32), ptr @__strchrnul"
PLAIN_BYTE_LOAD = re.compile(r"%[\w.]+ = load i8, ptr %[\w.]+, align 1")
ATTR_TOKEN = re.compile(
    r'"(?:\\.|[^"\\])*"\s*=\s*"(?:\\.|[^"\\])*"|\w+\([^)]*\)|"(?:\\.|[^"\\])*"|\S+')


def source_subject(ir):
    """Check the modeled premises on the input text and return the function
    bodies, without comments or alias and loop metadata. Each attribute group
    reference is replaced by the group's sorted contents, so numbering and
    token order are irrelevant. Group identity is numeric: `#0` and `#00`
    name the same group. Attribute definitions must be single-line, at module
    scope, with exactly the supported spelling; anything else is rejected."""
    import extract

    lines = [line.strip() for line in extract.strip_comment(ir).splitlines()]
    lines = [line for line in lines if line]
    attrs, module, bodies, inside = {}, [], [], False
    for line in lines:
        if line.startswith("attributes ") or line == "attributes":
            group = re.fullmatch(r"attributes #(\d+) = \{ (.+) \}", line)
            if not group or inside:
                raise ValueError(f"bad attribute group: {line}")
            number, body = int(group[1]), group[2]
            tokens = [re.sub(r"\s+", " ", t).strip() for t in ATTR_TOKEN.findall(body)]
            if number in attrs or not tokens or " ".join(ATTR_TOKEN.findall(body)) != body.strip():
                raise ValueError(f"bad attribute group: {line}")
            attrs[number] = " ".join(sorted(tokens))
            continue
        inside = inside or line.startswith("define ")
        (bodies if inside else module).append(line)
        inside = inside and line != "}"

    def canonical(match):
        number = int(match.group(1))
        if number not in attrs:
            raise ValueError(f"undefined attribute group #{number}")
        return f"#{attrs[number]}"
    def expand(line):
        # Strip `!N` metadata first so its hashes/numbers are not mistaken
        # for group references; then expand only bare `#N` group references.
        line = re.sub(r",? !(?:tbaa|llvm\.loop) !\d+", "", line)
        line = re.sub(r'(?<![\w"#])#(\d+)(?!\d)', canonical, line)
        if re.search(r'(?<![\w"#])#\d+', line):
            raise ValueError(f"unresolved attribute reference: {line}")
        return line.strip()

    bodies = [line for line in (expand(line) for line in bodies) if line]
    module = [expand(line) for line in module]
    for kind, expected in (("target datalayout", DATALAYOUT), ("target triple", TRIPLE),
                           ("@strchrnul ", ALIAS)):
        found = [line for line in module if line.startswith(kind)]
        if found != [expected]:
            raise ValueError(f"expected {expected!r}, found {found}")
    for line in bodies:
        if re.search(r"\b(?:load|store)\b", line) and not PLAIN_BYTE_LOAD.fullmatch(line):
            raise ValueError(f"unmodeled memory access: {line}")
    return bodies


def emit(ir):
    """Lower `ir` to the proof subject after checking it against the record."""
    import extract

    if source_subject(ir) != source_subject(SSA):
        raise ValueError("SSA differs from the recorded functions")
    functions = extract.parse_ll(ir)
    if [f["name"] for f in functions] != ["strlen", "__strchrnul"]:
        raise ValueError("unexpected functions")
    out = io.StringIO()
    for f in functions:
        extract.emit_lean_fn(out, f)
    return "\n".join(s for s in out.getvalue().splitlines() if s.startswith("def fn_"))


def extract_ssa():
    return emit(compile_release() if "MUSL_ROOT" in os.environ else SSA)


# Reuse an accepted proof as a term at a proposed new statement. Ask the
# kernel itself about both declarations. Only declTypeMismatch is evidence.
KERNEL = """
import MustReachBench
open Lean Solver.Core Solver.Certificate Klean.Llvm B1

{mutation}

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let name := {name}
  let .thmInfo thm ← getConstInfo name | throwError "expected theorem"
  let changed := thm.type.replace fun e =>
    if e.isConstOf `{old} then some (mkConst `{new}) else none
  if changed == thm.type then throwError "no substitution"
  let check := fun type => env.addDeclCore (Core.getMaxHeartbeats opts).toUSize
    (maxRecDepth.get opts).toUSize (.thmDecl {{ thm with
      name := `Replay, type, value := mkConst name }}) none
  match check thm.type with
  | .error e => throwKernelException e
  | .ok _ => pure ()
  match check changed with
  | .error e@(.declTypeMismatch ..) =>
    IO.println "REJECTED: Kernel.Exception.declTypeMismatch"
    throwKernelException e
  | .error e => throwKernelException e
  | .ok _ => pure ()
"""


class MustReachTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        env = dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1")
        path = str(ROOT / ".lake/build/lib/lean")
        cls.env = dict(env, LEAN_PATH=temp.name + os.pathsep + path)
        cls.lean = ["lean", "-j1", "-M4096", "-DwarningAsError=true"]
        obj = Path(temp.name) / "MustReachBench.olean"
        run = subprocess.run([*cls.lean, "-R", str(BENCH.parent), "-o", str(obj), str(BENCH)],
                             cwd=ROOT, env=cls.env, text=True, capture_output=True)
        if run.returncode:
            raise AssertionError(run.stdout + run.stderr)
        cls.audit = run.stdout

    def test_universal_benchmark(self):
        for name in ("loaded", "strlen_total", "strchrnul_total"):
            row, = [s for s in self.audit.splitlines() if f".B1.{name}' depends on axioms:" in s]
            self.assertLessEqual(set(row.split("[")[1].rstrip("]").split(", ")),
                                 {"propext", "Classical.choice", "Quot.sound"})

    def reject(self, theorem, old, new, mutation):
        name = ("`" + theorem if "." in theorem else
                "mkPrivateNameCore `MustReachBench `B1." + theorem)
        source = KERNEL.format(name=name, old=old, new=new, mutation=mutation)
        run = subprocess.run([*self.lean, "--stdin"], cwd=ROOT, env=self.env,
                             text=True, input=source, capture_output=True)
        out = run.stdout + run.stderr
        self.assertEqual(run.returncode, 1, out)
        self.assertNotRegex(out.lower(), "out of memory|bad_alloc|killed|stack overflow|timeout")
        self.assertIn("REJECTED: Kernel.Exception.declTypeMismatch", out)

    def test_input_mutations(self):
        """Each mutation is refused before it can name the proof subject."""
        subject = emit(SSA)
        self.assertEqual(emit("; recompiled\n" + SSA), subject)
        self.assertEqual(emit(SSA.replace("#0", "#7")), subject)
        load = "%0 = load i8, ptr %s.addr.0, align 1"
        cases = {
            "commented alias": (ALIAS, "; " + ALIAS),
            "strong alias": ("= weak dso_local alias", "= dso_local alias"),
            "layout": ("-i64:64-", "-i64:32-"),
            "triple": ("x86_64-pc", "aarch64-pc"),
            "alignment": (load, load[:-1] + "8"),
            "volatile": (load, load.replace("load", "load volatile")),
            "ordering": (load, load.replace("load", "load atomic").replace(
                ", align", " seq_cst, align")),
            "body": ("%conv1 = and i32 %c, 255", "%conv1 = and i32 %c, 127"),
            "flag": ("getelementptr inbounds i8", "getelementptr i8"),
            "null is valid": ("attributes #0 = { ", "attributes #0 = { null_pointer_is_valid "),
            "noreturn": ("attributes #0 = { ", "attributes #0 = { noreturn "),
            "extra-whitespace group": ("attributes #0 = { nofree", "attributes #0  =  {  nofree"),
            "duplicate group": ("attributes #0 = { nofree", "attributes #0 = { nofree }\nattributes #0 = { nofree"),
            "inline attribute": (") #0 {", ") noreturn #0 {"),
            "undefined group": (") #0 {", ") #1 {"),
            "missing group": ("attributes #0 =", "; attributes #0 ="),
        }
        for name, (old, new) in cases.items():
            with self.subTest(name):
                self.assertIn(old, SSA)
                with self.assertRaises(ValueError):
                    emit(SSA.replace(old, new, 1))
        # Positive controls: numeric identity, renumbering, token reorder.
        self.assertEqual(emit(SSA.replace("#0", "#00")), subject)
        line, = [l for l in SSA.splitlines() if l.startswith("attributes #0")]
        body = line.split("{ ", 1)[1].rsplit(" }", 1)[0]
        tokens = ATTR_TOKEN.findall(body)
        self.assertGreater(len(tokens), 2)
        self.assertEqual(emit(SSA.replace(line, line.replace(body, " ".join(reversed(tokens))), 1)), subject)
        # Appended copies must be rejected, whatever spelling: duplicate,
        # zero-padded duplicate with noreturn, extra-whitespace duplicate,
        # and a split (two-line) definition.
        bad_appends = [
            line,
            line.replace("#0", "#00").replace(" }", " noreturn }"),
            line.replace(" = { ", "  =  {  "),
            line.rsplit(" }", 1)[0] + "\n}",
        ]
        for bad in bad_appends:
            with self.subTest(bad=bad[:40]):
                with self.assertRaises(ValueError):
                    emit(SSA + "\n" + bad + "\n")

    def test_missing_nul(self):
        self.reject("strlen_total", "B1.LoadedInput", "Unterminated", """
def Unterminated (buf : Array UInt8) (len : Nat) : Prop :=
  ∀ j, j < len → buf[j]? ≠ some 0
""")

    def test_increasing_rank(self):
        self.reject("scanBlock", "B1.rank", "Increasing",
                    "def Increasing (_len i : Nat) := i")

    def test_reversed_guard(self):
        self.reject("strlen_total", "B1.fn_strlen", "Flipped", """
def Flipped : Fn := { fn_strlen with blocks := fn_strlen.blocks.map fun b =>
  match b.term with
  | .cbr c t f => { b with term := .cbr c f t }
  | _ => b }
""")

    def test_clobbered_frame(self):
        self.reject("strchrnul_total", "B1.rule", "Clobber", """
def Clobber (a : Image) (f : Fn) : CpuRule platform :=
  fun i c l d => rule a f i c l d ∨ (i = 1 ∧ l = .tau ∧ d.control = (.jump "", blank))
""")

    def test_wrong_return(self):
        self.reject("strlen_total", "B1.Returned", "OffByOne",
                    "def OffByOne (n : Nat) (s : State) := Returned (n + 1) s")

    def test_later_match(self):
        self.reject("strchrnul_total", "B1.FirstHit", "LastHit", """
def LastHit (b : Array UInt8) (n : Nat) (c : UInt8) (i : Nat) : Prop :=
  i ≤ n ∧ (i = n ∨ b[i]? = some c) ∧ ∀ j, i < j → j < n → b[j]? ≠ some c
""")

    def test_no_progress(self):
        self.reject("Solver.Core.MustReach.of_step", "Solver.Core.MustReach₁", "Stuck", """
def Stuck {S : Type} (step : S → S → Prop) (Q : S → Prop) (s : S) :=
  ∀ t, step s t → MustReach step Q t
""")


if __name__ == "__main__":
    if sys.argv[1:] == ["--emit"]:
        print(extract_ssa())
    else:
        unittest.main()
