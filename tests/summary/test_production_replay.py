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


if __name__ == "__main__":
    unittest.main()
