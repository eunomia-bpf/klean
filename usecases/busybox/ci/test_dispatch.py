#!/usr/bin/env python3
"""Offline tests for the Python inventory join in sweep.match_dispatch.

Synthetic dictionaries only: no binary is built, replayed, or read.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
from sweep import match_dispatch


def table(*names):
    return {
        "sha256": "synthetic",
        "destinations": [{"name": name, "address": 0x1000 + i}
                         for i, name in enumerate(names)],
    }


def site(caller, targets, **extra):
    return {"caller": caller, "targets": list(targets), **extra}


class MatchDispatchTests(unittest.TestCase):
    def test_repeated_destinations_collapse_to_target_set(self):
        # Duplicate destination rows do not change the expected target set.
        result = match_dispatch(
            table("send_byte", "skip_byte", "send_byte"),
            {"indirect_sites": [site("dispatch", ["skip_byte", "send_byte"])]},
        )
        self.assertEqual(len(result["matching_scc_sites"]), 1)
        self.assertEqual(result["matching_scc_sites"][0]["caller"], "dispatch")

    def test_exact_target_set_preserves_table_and_site_metadata(self):
        site_row = site("dispatch", ["a", "b"], scc=3, function="dispatch")
        result = match_dispatch(
            table("b", "a"),
            {"indirect_sites": [site_row, site("other", ["a"])]},
        )
        # The table record is carried through unchanged...
        self.assertEqual(result["destinations"], table("b", "a")["destinations"])
        self.assertEqual(result["sha256"], "synthetic")
        # ...and only the site whose target set matches exactly is recorded,
        # with its metadata intact.
        self.assertEqual(result["matching_scc_sites"], [site_row])

    def test_multiple_exact_sites_are_all_recorded(self):
        first = site("dispatch", ["a", "b"])
        second = site("relay", ["b", "a"])
        result = match_dispatch(
            table("a", "b"),
            {"indirect_sites": [first, site("partial", ["a"]), second]},
        )
        self.assertEqual(result["matching_scc_sites"], [first, second])

    def test_missing_target_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "no SCC site"):
            match_dispatch(
                table("a", "b"),
                {"indirect_sites": [site("dispatch", ["a"])]},
            )

    def test_extra_target_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "no SCC site"):
            match_dispatch(
                table("a", "b"),
                {"indirect_sites": [site("dispatch", ["a", "b", "c"])]},
            )

    def test_no_indirect_sites_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "no SCC site"):
            match_dispatch(table("a", "b"), {"indirect_sites": []})


if __name__ == "__main__":
    unittest.main()
