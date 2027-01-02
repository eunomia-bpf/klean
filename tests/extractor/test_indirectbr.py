"""An `indirectbr` stays unsupported, but its address and destinations
enter the function fingerprint, as do `blockaddress` select arms."""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def canon(text):
    fn, = K.parse_ll(text)
    return K.canon_fn(fn)


BASE = """define void @f(ptr %p) {
entry:
  %addr = select i1 true, ptr blockaddress(@f, %a), ptr blockaddress(@f, %b)
  indirectbr ptr %addr, [label %a, label %b]
a:
  ret void
b:
  ret void
c:
  ret void
}
"""


class IndirectbrFingerprint(unittest.TestCase):
    def test_destination_list_and_address_are_fingerprinted(self):
        self.assertNotEqual(canon(BASE),
                            canon(BASE.replace("[label %a, label %b]",
                                               "[label %a, label %b, label %c]")))
        self.assertNotEqual(canon(BASE),
                            canon(BASE.replace("[label %a, label %b]",
                                               "[label %b, label %a]")))
        self.assertNotEqual(canon(BASE),
                            canon(BASE.replace("indirectbr ptr %addr",
                                               "indirectbr ptr %p")))

    def test_blockaddress_arms_are_fingerprinted(self):
        both_a = BASE.replace("ptr blockaddress(@f, %a), ptr blockaddress(@f, %b)",
                              "ptr blockaddress(@f, %a), ptr blockaddress(@f, %a)")
        self.assertNotEqual(canon(BASE), canon(both_a))
        both_b = BASE.replace("ptr blockaddress(@f, %a), ptr blockaddress(@f, %b)",
                              "ptr blockaddress(@f, %b), ptr blockaddress(@f, %b)")
        self.assertNotEqual(canon(BASE), canon(both_b))

    def test_constant_and_quoted_addresses_are_fingerprinted(self):
        def jump(address):
            return canon(BASE.replace("ptr %addr,", f"ptr {address},"))

        for first, second in (("blockaddress(@f, %a)", "blockaddress(@f, %b)"),
                              ('%"to a"', '%"to b"')):
            self.assertIn(f"indirectbr {first} [", jump(first))
            self.assertNotEqual(jump(first), jump(second))

    def test_long_destination_list_is_not_truncated(self):
        labels = ", ".join(["label %a"] * 40)
        longer = BASE.replace("[label %a, label %b]", f"[{labels}, label %b]")
        self.assertNotEqual(canon(longer),
                            canon(longer.replace(", label %b]", ", label %c]")))

    def test_empty_destination_list_keeps_address_identity(self):
        def jump(address):
            text = f"""define void @f(ptr %p, ptr %q) {{
entry:
  indirectbr ptr {address}, []
a:
  ret void
}}
"""
            fn, = K.parse_ll(text)
            self.assertEqual(fn["blocks"][0][1][-1]["targets"], [])
            return K.canon_fn(fn)

        self.assertNotEqual(jump("%p"), jump("%q"))
        self.assertIn("indirectbr %p []", jump("%p"))

    def test_extra_whitespace_after_label_is_canonicalized(self):
        spaced = BASE.replace("[label %a, label %b]", "[label   %a, label\t%b]")
        fn, = K.parse_ll(spaced)
        self.assertEqual(fn["blocks"][0][1][-1]["targets"], ["%a", "%b"])
        self.assertEqual(canon(spaced), canon(BASE))

    def test_malformed_nonempty_destination_list_has_no_targets(self):
        for bad in ("[label]", "[foo %a]", "[label %a, label]", "[label %a, ]"):
            fn, = K.parse_ll(BASE.replace("[label %a, label %b]", bad))
            self.assertNotIn("targets", fn["blocks"][0][1][-1])

    def test_unmodeled_indirectbr_stays_unsupported(self):
        fn, = K.parse_ll(BASE)
        term = fn["blocks"][0][1][-1]
        self.assertEqual(term["op"], "extram")
        self.assertEqual(term["targets"], ["%a", "%b"])


if __name__ == "__main__":
    unittest.main()
