"""Replay private outputs, conditional readers and scalar closure separately."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
import call_closure

IR = """
define internal i32 @widen(i16 %x) {
entry:
  %y = zext i16 %x to i32
  ret i32 %y
}

define i32 @read_pair(ptr %p) {
entry:
  %a = load i16, ptr %p
  %x = call i32 @widen(i16 %a)
  %q = getelementptr i8, ptr %p, i64 2
  %b = load i16, ptr %q
  %y = zext i16 %b to i32
  %sum = add i32 %x, %y
  ret i32 %sum
}

define i32 @use_pair(ptr %p) {
entry:
  %v = call i32 @read_pair(ptr %p)
  ret i32 %v
}

define internal i32 @modify(ptr %p) {
entry:
  store i32 0, ptr %p
  ret i32 0
}

define i32 @escape(ptr %p) {
entry:
  %x = load i32, ptr %p
  %r = call i32 @modify(ptr %p)
  ret i32 %x
}

define i32 @flagged(ptr %p) {
entry:
  %x = load i32, ptr %p
  %y = add nuw i32 %x, 1
  ret i32 %y
}

define i32 @update(ptr %dst, ptr %src, i1 %choice) {
entry:
  %q = getelementptr i8, ptr %dst, i64 2
  %a = load i16, ptr %src
  br i1 %choice, label %left, label %right
left:
  %r = getelementptr i8, ptr %q, i64 2
  store i16 7, ptr %r
  br label %join
right:
  %t = getelementptr i8, ptr %dst, i64 4
  store i16 3, ptr %t
  br label %join
join:
  %extra = phi i16 [ %a, %left ], [ 0, %right ]
  %u = getelementptr i8, ptr %dst, i64 4
  %b = load i16, ptr %u
  %inc = add nuw i16 %b, 1
  %sum = add i16 %inc, %extra
  %answer = call i32 @widen(i16 %sum)
  ret i32 %answer
}

define void @clear(ptr %p) {
entry:
  store i16 0, ptr %p
  ret void
}

define i32 @use_update(ptr %p, ptr %q) {
entry:
  call void @clear(ptr %q)
  %v = call i32 @update(ptr %p, ptr %q, i1 true)
  ret i32 %v
}

define i32 @alias_update(ptr %p) {
entry:
  %v = call i32 @update(ptr %p, ptr %p, i1 false)
  ret i32 %v
}

define i32 @null_update(ptr %p) {
entry:
  %v = call i32 @update(ptr null, ptr %p, i1 true)
  ret i32 %v
}

define i16 @overlap(ptr %p) {
entry:
  store i32 1, ptr %p
  %q = getelementptr i8, ptr %p, i64 1
  %x = load i16, ptr %q
  ret i16 %x
}

define i8 @stale(ptr %p) {
entry:
  store i8 1, ptr %p
  store i8 -1, ptr %p
  %x = load i8, ptr %p
  %y = add nuw i8 %x, 1
  ret i8 %y
}
"""

with TemporaryDirectory() as tmp:
    path = Path(tmp) / "fields.ll"
    path.write_text(IR)
    report = call_closure.solve([(path.name, path)])
    assert report["coverage"]["ClosedForProperty"] == 1
    assert report["private_readers"]["conditional"] == 4
    assert report["private_readers"]["conditional_sites"] == 4
    assert report["private_readers"]["with_writes"] == 3
    outputs = {r["name"]: r["private_output"] for r in report["functions"] if "private_output" in r}
    assert report["mutable_memory_whole_certs"] == report["private_outputs"]["ClosedForProperty"] == 3
    assert set(outputs) == {"modify", "clear", "update"}, outputs
    assert outputs["update"] == dict(forwarded_loads=1, framed_sites=1)
    assert report["private_outputs"]["with_forwarded_loads"] == 1
    assert report["private_outputs"]["framed_sites"] == 3
    proofs = {row["name"]: row["private_reader"] for row in report["functions"]
              if "private_reader" in row}
    assert set(proofs) == {"read_pair", "modify", "update", "clear"}, proofs
    assert proofs["read_pair"] == dict(base="%p", fields=[(0, 16), (2, 16)], calls=1,
                                       sites=[dict(caller="use_pair", block="entry", index=0)])
    assert proofs["modify"]["sites"] == [dict(caller="escape", block="entry", index=1)]
    assert proofs["clear"]["sites"] == [dict(caller="use_update", block="entry", index=0)]
    assert proofs["update"] == dict(roots=["%dst", "%src"], inputs=[("%src", 0, 16)],
                                    writes=[("%dst", 4, 16)], offsets=[("%dst", 2), ("%dst", 4)],
                                    calls=1, sites=[dict(caller="use_update", block="entry", index=1)])
    for bad in ("store volatile i16 7", "store i16 poison", "store atomic i16 7"):
        fn = dict(call_closure.definitions(IR.replace("store i16 7", bad)))["update"]["fn"]
        assert call_closure.field_plan(fn) is None, bad
    one_arm = IR.replace("  store i16 3, ptr %t", "")
    fn = dict(call_closure.definitions(one_arm))["update"]["fn"]
    assert ("%dst", 4, 16) in call_closure.field_plan(fn)["inputs"]
    for old, new in (("load i16", "load volatile i16"), ("i64 2", "i64 -1"),
                     ("ptr %q", "ptr %p"), ("load i16", "load ptr")):
        fn = dict(call_closure.definitions(IR.replace(old, new)))["read_pair"]["fn"]
        assert call_closure.reader_plan(fn) is None, new
        if new != "ptr %p":
            assert call_closure.field_plan(fn) is None, new

    # A conditional write is a valid field path. An overlapping write is
    # neither a field path nor evidence of a fresh defined output.
    path.write_text("""
define void @conditional(ptr %p, i1 %cond) {
entry:
  br i1 %cond, label %left, label %end
left:
  store i16 0, ptr %p
  br label %end
end:
  ret void
}
define void @clobber(ptr %p) {
entry:
  store i16 0, ptr %p
  %q = getelementptr i8, ptr %p, i64 1
  store i16 7, ptr %q
  ret void
}
""")
    rejected = call_closure.solve([(path.name, path)])
    assert rejected["mutable_memory_whole_certs"] == 0
    assert [r["name"] for r in rejected["functions"] if "private_reader" in r] == ["conditional"]
print("private reader closure ok")

# A result promise is withheld unless the theorem covers it.
PROMISES = """
define ptr @plain() {
entry:
  ret ptr null
}
define noundef nonnull ptr @attributed() {
entry:
  ret ptr null
}
define ptr @uses_plain() {
entry:
  %p = call ptr @plain()
  ret ptr %p
}
define ptr @promises_plain() {
entry:
  %p = call noundef nonnull ptr @plain()
  ret ptr %p
}
define i32 @ranged_metadata() {
entry:
  %x = call i32 @zero(), !range !0
  ret i32 %x
}
define noundef i32 @zero() {
entry:
  ret i32 0
}
define i32 @declared(i32 %x) {
entry:
  %n = call i32 @llvm.ctpop.i32(i32 %x)
  ret i32 %n
}
define i32 @narrowed(i32 %x) {
entry:
  %n = call range(i32 0, 5) i32 @llvm.ctpop.i32(i32 %x)
  ret i32 %n
}
declare range(i32 0, 33) i32 @llvm.ctpop.i32(i32)
!0 = !{i32 1, i32 2}
"""
with TemporaryDirectory() as tmp:
    path = Path(tmp) / "promises.ll"
    path.write_text(PROMISES)
    report = call_closure.solve([(path.name, path)])
    status = {r["name"]: r["status"] for r in report["functions"]}
    assert {n for n, s in status.items() if s == "closed"} == {
        "plain", "uses_plain", "zero", "declared"}, status
    assert {n for n, s in status.items() if s == "result-promise"} == {
        "attributed", "promises_plain", "ranged_metadata", "narrowed"}, status
    assert report["coverage"]["ClosedForProperty"] == 4, report["coverage"]
    # A declaration's promise reaches the calls in its unit.
    declared = call_closure.definitions(
        "declare nonnull ptr @g()\ndefine ptr @f() {\nentry:\n"
        "  %p = call ptr @g()\n  ret ptr %p\n}\n")
    assert dict(declared)["f"]["fn"]["blocks"][0][1][0]["ret_promises"] == ["nonnull"]
    # The promise is part of replay identity.
    texts = [call_closure.extract.canon_fn(dict(call_closure.definitions(
        f"define {attr}ptr @f() {{\nentry:\n  ret ptr null\n}}\n"))["f"]["fn"])
        for attr in ("", "nonnull ")]
    assert texts[0] != texts[1]
print("result promise admission ok")
