"""Reject a reachable cycle in the initialization projection instead of looping."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "solver/flow"))
import initialize

CONFIG = {"acquire": {"create": {"resource": "live", "on": "valid"}}}
RULES = {("functions", "teardown"): (["live"], [])}


def fn(blocks):
    return {"name": "setup", "entry_slot": "%entry", "blocks": blocks}


def assert_rejects(blocks):
    try:
        initialize.project(fn(blocks), CONFIG, RULES, "teardown")
    except ValueError:
        return
    raise AssertionError("expected ValueError for a cyclic initialization CFG")


def test_self_loop():
    assert_rejects([("entry", [{"op": "br", "target": "%loop"}]),
                    ("loop", [{"op": "br", "target": "%loop"}])])


def test_two_block_cycle():
    assert_rejects([("entry", [{"op": "br", "target": "%loop"}]),
                    ("loop", [{"op": "br", "target": "%other"}]),
                    ("other", [{"op": "br", "target": "%loop"}])])


def test_unreachable_cycle_is_allowed_past_the_check():
    # Only reachable cycles hang the worklist; an unreachable cycle is not
    # reported by the cycle check itself (it may still fail later checks).
    blocks = [("entry", [{"op": "ret", "v": "0"}]),
              ("loop", [{"op": "br", "target": "%loop"}])]
    try:
        initialize.project(fn(blocks), CONFIG, RULES, "teardown")
    except ValueError as err:
        assert "cyclic initialization CFG" not in str(err), err
    else:
        raise AssertionError("expected a later ValueError (no acquisitions seen)")


if __name__ == "__main__":
    test_self_loop()
    test_two_block_cycle()
    test_unreachable_cycle_is_allowed_past_the_check()
    print("initialize cycle checks passed")
