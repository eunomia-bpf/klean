"""Validate the checked-in preemption identity ledger and its prior gate.

The ledger must describe a unique identity set: the baseline and
additional receipt lists are disjoint by (pc, theorem), ``closed`` is the
size of that union, and no string may be a local absolute generation
path.  A full emitted report must round-trip through ``--prior``.
"""
import copy
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from preempt_sweep import compare_prior, validate_preemption_ledger

LEDGER = ROOT / "tests/resource/preemption-identities.json"


def valid_ledger():
    return {
        "property": "Guarded SSA counter balance on the nonzero, nonwrapping return",
        "elf_sha256": "a" * 64,
        "pack_sha256": "b" * 64,
        "baseline_proof": "c" * 64,
        "extension_proof": "d" * 64,
        "statuses": {"inactive": 9, "candidate": 3, "release-unheld": 1,
                     "exit-conflict": 1, "forbidden-held": 1, "state-conflict": 1},
        "extracted": 16,
        "active_functions": 7,
        "active_certificates": 3,
        "baseline": 2,
        "added": 1,
        "closed": 3,
        "total": 3,
        "classes": {"direct_calls": 2, "calls_while_held": 1, "balanced_nested": 0,
                    "locked": 1, "switch": 0, "repeated_condition": 0,
                    "over_two_blocks": 2},
        "baseline_classes": {"direct_calls": 1, "calls_while_held": 1, "balanced_nested": 0,
                             "locked": 1, "switch": 0, "repeated_condition": 0,
                             "over_two_blocks": 1},
        "additional_classes": {"direct_calls": 1, "calls_while_held": 0, "balanced_nested": 0,
                               "locked": 0, "switch": 0, "repeated_condition": 0,
                               "over_two_blocks": 1},
        "baseline_receipts": [
            {"symbol": "f0", "theorem": "counter0", "pc": "0x10", "size": 1,
             "counter": "__preempt_count", "slot": "0x20", "resource": "pinned",
             "ir_hash": "e" * 64, "residual": []},
            {"symbol": "f1", "theorem": "counter1", "pc": "0x11", "size": 2,
             "counter": "__preempt_count", "slot": "0x20", "resource": "pinned",
             "ir_hash": "f" * 64, "residual": []},
        ],
        "additional_receipts": [
            {"theorem": "counter2", "index": 2, "symbol": "f2", "pc": "0x12",
             "size": 3, "counter_symbol": "__preempt_count",
             "counter_pc": "0x20", "plan": "plan2", "source": "extension replay"},
        ],
        "interleaved_examples": [
            {"symbol": "bp_constraints_unlock", "examples": 5,
             "file": "tests/resource/CounterReplay.lean"},
        ],
        "sources": {"baseline": "baseline replay", "additional": "extension replay",
                    "interleaved": "tests/resource/CounterReplay.lean"},
    }


class PreemptionLedgerTest(unittest.TestCase):
    def test_checked_in_ledger_is_valid(self):
        self.assertTrue(validate_preemption_ledger(json.loads(LEDGER.read_text())))

    def test_valid_ledger_passes(self):
        self.assertTrue(validate_preemption_ledger(valid_ledger()))

    def test_duplicate_within_baseline_rejected(self):
        data = valid_ledger()
        data["baseline_receipts"].append(dict(data["baseline_receipts"][0]))
        with self.assertRaises(ValueError):
            validate_preemption_ledger(data)

    def test_receipt_in_both_lists_rejected(self):
        # The published defect: the 81 extension receipts were also
        # present in baseline_receipts, so closed counted them twice.
        data = valid_ledger()
        data["baseline_receipts"].append(dict(data["additional_receipts"][0],
                                              counter="__preempt_count", slot="0x20",
                                              resource="pinned", ir_hash="1" * 64,
                                              residual=[]))
        data["baseline"] = 3
        with self.assertRaises(ValueError):
            validate_preemption_ledger(data)

    def test_inflated_closed_rejected(self):
        data = valid_ledger()
        data["closed"] = 4
        with self.assertRaises(ValueError):
            validate_preemption_ledger(data)

    def test_count_fields_must_match_lists(self):
        for field in ("baseline", "added"):
            data = valid_ledger()
            data[field] += 1
            with self.assertRaises(ValueError):
                validate_preemption_ledger(data)

    def test_absolute_generation_paths_rejected(self):
        for mutate in (
                lambda d: d["sources"].update(additional="/tmp/work/Extended.lean"),
                lambda d: d["additional_receipts"][0].update(
                    source="/tmp/bteam-33h-p03b/sweep/Extended.lean"),
                lambda d: d["interleaved_examples"][0].update(
                    file="/home/user/CounterReplay.lean")):
            data = valid_ledger()
            mutate(data)
            with self.assertRaises(ValueError):
                validate_preemption_ledger(data)

    def test_class_totals_must_add(self):
        data = valid_ledger()
        data["classes"]["direct_calls"] = 3
        with self.assertRaises(ValueError):
            validate_preemption_ledger(data)

    def test_prior_round_trip_unchanged(self):
        # A full emitted report fed back through --prior must not change
        # the receipt set: compare_prior accepts identical receipts and
        # rejects a receipt that moves.
        previous = [
            {"pc": "0x10", "symbol": "f0", "theorem": "counter0", "ir_hash": "a",
             "bytes": "c3", "witness": [1, []], "domain": "Fast.domain plan0"},
            {"pc": "0x11", "symbol": "f1", "theorem": "counter1", "ir_hash": "b",
             "bytes": "c3", "witness": [2, []], "domain": "Fast.domain plan1"},
        ]
        live = [dict(r, contract="sequential", witness=tuple(r["witness"]))
                for r in previous]
        compare_prior(previous, live)
        moved = copy.deepcopy(live)
        moved[0] = dict(moved[0], pc="0x12")
        with self.assertRaises(ValueError):
            compare_prior(previous, moved)


if __name__ == "__main__":
    unittest.main()
