"""Exercise conditional initialization, callback storage and asynchronous teardown."""

import json
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
IR = """
declare ptr @create()
declare void @detach()
declare void @wait_idle()
declare void @destroy()

define i32 @setup() {
entry:
  %p = call ptr @create()
  %null = icmp eq ptr %p, null
  %err = icmp ugt ptr %p, inttoptr (i64 -21 to ptr)
  %bad = or i1 %null, %err
  br i1 %bad, label %fail, label %ok
ok:
  ret i32 0
fail:
  ret i32 -1
}

define void @copy(ptr %out, i32 %x) {
entry:
  %s = alloca i32, align 4
  store i32 %x, ptr %s, align 4
  %y = load i32, ptr %s, align 4
  store i32 %y, ptr %out, align 4
  ret void
}

define void @finish() {
entry:
  call void @detach()
  call void @wait_idle()
  call void @destroy()
  ret void
}
"""

PACK = """
flow_pack = "flow.toml"
[setup]
function = "setup"
acquire = { create = { on = "valid", resource = "live" } }
[teardown]
function = "finish"
free = ["destroy"]
[readers]
source = { close = ["detach"], drain = ["wait_idle"] }
[callbacks]
finish = ["rel:live"]
copy = []
[buffers.copy]
"arg:0" = [4, 0, 4]
"""

FLOW = """
[target]
err_ptr_range = [-20, -1]
[calls.destroy]
release = "live"
[functions.finish]
entry = ["live"]
[functions.copy]
entry = []
"""


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "flow.toml").write_text(FLOW)
        pack = root / "protocol.toml"
        pack.write_text(PACK)
        ir = root / "input.ll"

        def run(text):
            ir.write_text(text)
            return subprocess.run([ROOT / ".lake/build/bin/klean-solve", "protocol", pack,
                                   "--ir", ir], cwd=ROOT, capture_output=True, text=True)

        result = run(IR)
        assert result.returncode == 0, result.stderr
        report = json.loads(result.stdout)
        assert report["setup"] == {"success": 1, "failure": 1}
        assert report["buffers"]["copy"]["%s"] == [[True, 0, 4], [False, 0, 4]]
        for before, after in (
                ("i64 -21", "i64 -19"),
                ("store i32 %x, ptr %s, align 4", ""),
                ("store i32 %y", "store i64 0"),
                ("store i32 %y", "store i8 0"),
                ("call void @wait_idle()", ""),
                ("call void @detach()\n  call void @wait_idle()",
                 "call void @wait_idle()\n  call void @detach()")):
            rejected = run(IR.replace(before, after))
            assert rejected.returncode and "is false" in rejected.stderr, rejected.stderr
        for before, after in (("label %fail, label %ok", "label %ok, label %fail"),
                              ("br i1 %bad", "br i1 %null"),
                              ("ret i32 0", "br label %ok")):
            rejected = run(IR.replace(before, after))
            assert rejected.returncode and "protocol unproved" in rejected.stderr, rejected.stderr
    print("protocol checks passed")


if __name__ == "__main__":
    main()
