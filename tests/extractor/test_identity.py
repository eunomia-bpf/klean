"""Object-aware resource identities, saved-flag pairing and contract provenance."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
import summary


PACK = '''
[calls.lock]
forbid_while = ["lock:{arg:0}"]
acquire = "lock:{arg:0}"
[calls.unlock]
requires = ["lock:{arg:0}"]
release = "lock:{arg:0}"
[calls.save]
acquire = "flags:{arg:0}:{ret}"
[calls.restore]
requires = ["flags:{arg:0}:{arg:1}"]
release = "flags:{arg:0}:{arg:1}"
[calls.inspect]
forbid_while = ["lock:{arg:0}"]
[functions.hold]
exit = ["lock:%a"]
'''

IR = '''define void @two(ptr %a, ptr %b) {
  call void @lock(ptr %a)
  call void @lock(ptr %b)
  call void @unlock(ptr %a)
  call void @unlock(ptr %b)
  ret void
}
define void @alias(ptr %a) {
  call void @lock(ptr %a)
  call void @lock(ptr %a)
  call void @unlock(ptr %a)
  ret void
}
define void @wrong_unlock(ptr %a, ptr %b) {
  call void @lock(ptr %a)
  call void @unlock(ptr %b)
  ret void
}
define void @inspect_own(ptr %a) {
  call void @lock(ptr %a)
  call void @inspect(ptr %a)
  call void @unlock(ptr %a)
  ret void
}
define void @round(ptr %a) {
  %f = call ptr @save(ptr %a)
  call void @lock(ptr %a)
  call void @inspect(ptr %b)
  call void @unlock(ptr %a)
  call void @restore(ptr %a, ptr %f)
  ret void
}
define void @bad_restore(ptr %a, ptr %b) {
  %f = call ptr @save(ptr %a)
  call void @restore(ptr %b, ptr %f)
  ret void
}
define void @missing_save(ptr %a) {
  call void @restore(ptr %a, ptr %f)
  ret void
}
define void @hold(ptr %a) {
  call void @lock(ptr %a)
  ret void
}
'''


class Identity(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.pack = self.work / "rules.toml"
        self.pack.write_text(PACK)
        self.rules = summary.load_pack(self.pack)

    def rows(self, text=IR):
        return {row["name"]: row for row in summary.summarize(text, self.rules)}

    def test_object_identity(self):
        rows = self.rows()
        self.assertEqual(rows["two"]["status"], "candidate")
        self.assertEqual(rows["two"]["flow_actions"], [
            (0, "ban:lock:%a"), (0, "acq:lock:%a"),
            (0, "ban:lock:%b"), (0, "acq:lock:%b"),
            (0, "req:lock:%a"), (0, "rel:lock:%a"),
            (0, "req:lock:%b"), (0, "rel:lock:%b")])
        # The same object cannot be re-acquired; releasing another object fails.
        self.assertEqual(rows["alias"]["status"], "forbidden-held")
        self.assertEqual(rows["wrong_unlock"]["status"], "missing-required")
        self.assertEqual(rows["inspect_own"]["status"], "forbidden-held")

    def test_saved_flag_restore(self):
        rows = self.rows()
        # Restoring the saved flag value matches the saved resource identity.
        self.assertEqual(rows["round"]["status"], "candidate")
        # A different object or an unsaved value cannot discharge the saved flag.
        self.assertEqual(rows["bad_restore"]["status"], "missing-required")
        self.assertEqual(rows["missing_save"]["status"], "missing-required")

    def test_ret_placeholder_without_result(self):
        text = '''define void @voidsave() {
  call void @save()
  ret void
}
define void @voiduse() {
  call void @restore(ptr null, ptr null)
  ret void
}
'''
        pack = '''[calls.save]
acquire = "flags:{arg:0}:{ret}"
[calls.restore]
requires = ["flags:{arg:0}:{arg:1}"]
release = "flags:{arg:0}:{arg:1}"
'''
        self.pack.write_text(pack)
        rules = summary.load_pack(self.pack)
        rows = {r["name"]: r for r in summary.summarize(text, rules)}
        self.assertEqual(rows["voidsave"]["status"], "unresolved-identity")
        self.assertEqual(rows["voidsave"]["contract_origin"], "assumed")
        self.assertIsNone(rows["voidsave"]["proof"])

    def test_conditional_identity(self):
        pack = '''[target]
err_ptr_range = [-31, -1]
[calls.take]
cond_acquire = { on = "zero", resource = "lock:{arg:0}" }
[calls.drop]
requires = ["lock:{arg:0}"]
release = "lock:{arg:0}"
'''
        self.pack.write_text(pack)
        rules = summary.load_pack(self.pack)
        text = '''define void @ok(ptr %a, ptr %b) {
  %r = call i32 @take(ptr %a)
  %z = icmp eq i32 %r, 0
  br i1 %z, label %second, label %no
second:
  %t = call i32 @take(ptr %b)
  %w = icmp eq i32 %t, 0
  br i1 %w, label %both, label %first
both:
  call void @drop(ptr %b)
  call void @drop(ptr %a)
  ret void
first:
  call void @drop(ptr %a)
  ret void
no:
  ret void
}
define void @wrong(ptr %a, ptr %b) {
  %r = call i32 @take(ptr %a)
  %z = icmp eq i32 %r, 0
  br i1 %z, label %yes, label %no
yes:
  call void @drop(ptr %b)
  ret void
no:
  ret void
}
'''
        rows = {r["name"]: r for r in summary.summarize(text, rules)}
        self.assertEqual(rows["ok"]["status"], "candidate")
        self.assertIn((6, "acq:lock:%b"), rows["ok"]["proof"][0]["actions"])
        self.assertEqual(rows["wrong"]["status"], "missing-required")
        self.assertEqual(rows["wrong"]["contract_origin"], "assumed")

    def test_pack_validation(self):
        bad = [
            '[asm.cli]\nacquire = "mask:{arg:0}"\n',
            '[functions.hold]\nexit = ["lock:{arg:0}"]\n',
            '[calls.lock]\nacquire = "lock:{arg:x}"\n',
        ]
        for text in bad:
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.pack.write_text(text)
                summary.load_pack(self.pack)

    def test_contract_provenance(self):
        rows = self.rows()
        # A declared contract is proved only by its own checked CFG.
        self.assertEqual(rows["hold"]["status"], "candidate")
        self.assertEqual(rows["hold"]["contract_origin"], "proved")
        # Without a declared contract the local interface is assumed.
        self.assertEqual(rows["two"]["contract_origin"], "assumed")
        # Failed or absent obligations never claim a proved interface.
        self.assertEqual(rows["alias"]["contract_origin"], "assumed")
        # An explicit but unreleased target contract is not discharged.
        self.pack.write_text(PACK.replace('exit = ["lock:%a"]', 'exit = ["other"]'))
        self.rules = summary.load_pack(self.pack)
        rows = self.rows()
        self.assertEqual(rows["hold"]["status"], "exit-conflict")
        self.assertEqual(rows["hold"]["contract_origin"], "assumed")
        # A missing definition target is never promoted across the pack.
        rows = self.rows('define void @caller() {\n  call void @absent()\n  ret void\n}\n')
        caller = rows["caller"]
        self.assertEqual(caller["contract_origin"], "assumed")


if __name__ == "__main__":
    unittest.main()
