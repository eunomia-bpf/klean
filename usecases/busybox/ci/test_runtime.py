#!/usr/bin/env python3
"""Offline tests for release inputs and host syscall observations."""
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))
from build import MUSL, PIN, digest, source
from sweep import check_echo_trace


class RuntimeTest(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()

    def test_archives(self):
        # Simulate a download without the network, then replay the cached archive.
        upstream = self.work / "release.tar"
        with tarfile.open(upstream, "w") as tar:
            member = tarfile.TarInfo("fixture-1/data")
            member.size = 2
            tar.addfile(member, io.BytesIO(b"ok"))
        root = self.work / "target"
        root.mkdir()
        archive = root / upstream.name
        pin = dict(upstream=upstream.as_uri(), version="1", sha256=digest(upstream))
        for release in (PIN, MUSL):
            # A digest mismatch is provenance only: extraction still succeeds
            # and the recorded provenance preserves pinned vs. actual values.
            src = source(root, pin | {"sha256": release["sha256"]}, "fixture")
            self.assertEqual((src / "data").read_bytes(), b"ok")
            provenance = json.loads((root / "fixture-provenance.json").read_text())
            self.assertEqual(provenance["pinned_sha256"], release["sha256"])
            self.assertEqual(provenance["actual_sha256"], pin["sha256"])
            self.assertNotEqual(provenance["pinned_sha256"], provenance["actual_sha256"])
            # The matching pin records agreeing digests.
            source(root, pin, "fixture")
            provenance = json.loads((root / "fixture-provenance.json").read_text())
            self.assertEqual(provenance["pinned_sha256"], provenance["actual_sha256"])
            self.assertEqual(provenance["pinned_sha256"], pin["sha256"])
        self.assertTrue(archive.exists())
        src = source(root, pin, "fixture")
        self.assertEqual((src / "data").read_bytes(), b"ok")
        self.assertEqual(source(root, pin, "fixture"), src)
        # Extra trailing bytes do not block: the tree still matches the
        # archive as stored, and provenance records the changed actual digest.
        with archive.open("ab") as stream:
            stream.write(b"changed")
        self.assertEqual(source(root, pin, "fixture"), src)
        provenance = json.loads((root / "fixture-provenance.json").read_text())
        self.assertEqual(provenance["pinned_sha256"], pin["sha256"])
        self.assertNotEqual(provenance["actual_sha256"], pin["sha256"])

    def test_echo_trace(self):
        trace = self.work / "echo.strace"
        write = r'write(1, "\x61\x0a", 2) = 2'
        exit_ok = "exit_group(0) = ?"
        trace.write_text(f"{write}\n{exit_ok}\n")
        self.assertEqual(check_echo_trace(trace, b"a\n"), [write, exit_ok])
        for calls in ([write], [exit_ok, write], [write, "exit_group(1) = ?"],
                      [write.replace("= 2", "= 1"), exit_ok],
                      [write.replace("61", "62"), exit_ok]):
            with self.subTest(calls=calls):
                trace.write_text("\n".join(calls) + "\n")
                with self.assertRaisesRegex(ValueError, "unexpected echo syscall trace"):
                    check_echo_trace(trace, b"a\n")


if __name__ == "__main__":
    unittest.main()
