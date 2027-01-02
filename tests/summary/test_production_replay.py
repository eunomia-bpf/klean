"""Offline checks of the production reuse archive and its expected subjects."""
import copy
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
PRODUCTION = HERE / "production"
sys.path.insert(0, str(PRODUCTION))
import replay


def published():
    stats = json.loads((PRODUCTION / "summary.json").read_text())
    rows = json.loads((PRODUCTION / "reuse.json").read_text())
    return stats, rows


class ProductionReuse(unittest.TestCase):
    def test_published_archive_validates_without_lean(self):
        stats, rows = published()
        original = replay.cycles.rp.cache.run_lean

        def forbidden(*args, **kwargs):
            raise AssertionError("archive validation invoked Lean")

        replay.cycles.rp.cache.run_lean = forbidden
        try:
            self.assertEqual(replay.validate(stats, rows), rows)
        finally:
            replay.cycles.rp.cache.run_lean = original

    def test_empty_archive_is_rejected(self):
        stats, _ = published()
        with self.assertRaises(AssertionError):
            replay.validate(stats, [])

    def test_duplicate_substitution_is_rejected(self):
        stats, rows = published()
        rows = copy.deepcopy(rows)
        rows[1] = copy.deepcopy(rows[0])
        with self.assertRaises(AssertionError):
            replay.validate(stats, rows)

    def test_omitted_positive_batches_are_rejected(self):
        stats, rows = published()
        for index in range(len(rows)):
            with self.subTest(subject=rows[index]["name"]):
                altered = copy.deepcopy(rows)
                altered[index]["replay"] = []
                with self.assertRaises(AssertionError):
                    replay.validate(stats, altered)
        altered = copy.deepcopy(rows)
        for row in altered:
            row["replay"] = []
        with self.assertRaises(AssertionError):
            replay.validate(stats, altered)

    def test_weakened_negative_or_summary_is_rejected(self):
        stats, rows = published()
        altered = copy.deepcopy(rows)
        row = altered[0]
        row["mutation"]["lean"] = row["mutation"]["lean"].replace(
            row["mutation"]["cut"], row["cuts"][0]["cut"])
        with self.assertRaises(AssertionError):
            replay.validate(stats, altered)
        altered = copy.deepcopy(rows)
        altered[0]["mutation"]["lean"] = altered[0]["mutation"]["lean"].replace(
            " = false ∧", " = true ∧", 1)
        with self.assertRaises(AssertionError):
            replay.validate(stats, altered)
        weak = copy.deepcopy(stats)
        weak["sharedLoopRows"] += 1
        with self.assertRaises(AssertionError):
            replay.validate(weak, rows)

    def assert_rejected(self, alter):
        stats, rows = published()
        for index in (0, 3):  # one loop subject, one acyclic subject
            altered = copy.deepcopy(rows)
            alter(altered[index])
            self.assertNotEqual(altered[index], rows[index])
            with self.subTest(subject=rows[index]["name"]):
                with self.assertRaises(AssertionError):
                    replay.validate(stats, altered)

    def test_commented_sources_with_vacuous_certificates_are_rejected(self):
        def hide(code, count):
            return f"/-\n{code}\n-/\n" + "".join(
                f"  theorem cert_{i} : True := by trivial\n" for i in range(count))

        def positive(row):
            for batch in row["replay"]:
                batch["lean"] = hide(batch["lean"], batch["certificates"])

        def negative(row):
            row["mutation"]["lean"] = hide(row["mutation"]["lean"], 1)

        self.assert_rejected(positive)
        self.assert_rejected(negative)

    def test_altered_statement_text_is_rejected(self):
        def redefine(row):
            batch = row["replay"][-1]
            batch["lean"] = batch["lean"].replace(
                "set_option maxRecDepth 100000\n",
                "set_option maxRecDepth 100000\nmacro_rules | `(False) => `(True)\n", 1)

        def inject(row):
            row["step"]["rows"] += " "

        self.assert_rejected(redefine)
        self.assert_rejected(inject)


if __name__ == "__main__":
    unittest.main()
