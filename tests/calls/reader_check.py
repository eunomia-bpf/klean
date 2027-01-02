"""Replay conditional private readers alongside the scalar closure."""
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
"""

with TemporaryDirectory() as tmp:
    path = Path(tmp) / "fields.ll"
    path.write_text(IR)
    report = call_closure.solve([(path.name, path)])
    assert report["coverage"]["ClosedForProperty"] == 1
    assert report["private_readers"]["conditional"] == 1
    proofs = {row["name"]: row["private_reader"] for row in report["functions"]
              if "private_reader" in row}
    assert proofs == {"read_pair": dict(base="%p", fields=[(0, 16), (2, 16)], calls=1,
                                        sites=[dict(caller="use_pair", block="entry", index=0)])}, proofs
    for old, new in (("load i16", "load volatile i16"), ("i64 2", "i64 -1"),
                     ("ptr %q", "ptr %p"), ("load i16", "load ptr")):
        fn = dict(call_closure.definitions(IR.replace(old, new)))["read_pair"]["fn"]
        assert call_closure.reader_plan(fn) is None, new
print("private reader closure ok")
