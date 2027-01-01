#!/usr/bin/env python3
"""Deterministic PrivAsmTCB category audit over sweep JSON receipts.

Reads one or more receipt files (any build directory: kernel, musl, or
userland) produced by the assembly sweep / discharge pipeline and prints
a deterministic category breakdown of remaining PrivAsmTCB sites and
templates. Exits non-zero if the total exceeds --baseline.

Receipt shapes (all fields optional except a PrivAsmTCB count):

  * discharge receipts (solver/isa/discharge.py): ``counts.PrivAsmTCB``
    with category breakdowns in ``residual_debt`` (by debt kind) and
    ``tcb_reasons`` (by reason), plus per-instruction ``instructions``.
  * sweep ledgers (usecases/*/scripts/sweep.py): ``counts.PrivAsmTCB``
    with ``unresolved_templates`` (template text -> count) and
    ``residual_debt`` / ``tcb_reasons`` when merged from a discharge
    receipt.
  * bare ``{"PrivAsmTCB": n}`` or ``{"counts": {"PrivAsmTCB": n}}``.

Categories whose sum disagrees with the receipt's PrivAsmTCB total are
reported, not silently dropped. Output is sorted by category name, so
identical inputs always produce identical output.
"""
import argparse
import json
import sys
from collections import Counter
from pathlib import Path


def _as_counter(value):
    if isinstance(value, dict):
        return Counter({str(k): int(v) for k, v in value.items()})
    return Counter()


def audit_receipt(path):
    """Return (total, by_category, by_template, warnings) for one receipt."""
    try:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"{path}: unreadable receipt: {exc}") from exc
    if not isinstance(data, dict):
        raise ValueError(f"{path}: receipt is not a JSON object")
    counts = data.get("counts") if isinstance(data.get("counts"), dict) else {}
    total = counts.get("PrivAsmTCB", data.get("PrivAsmTCB"))
    if total is None:
        raise ValueError(f"{path}: no PrivAsmTCB count")
    total = int(total)
    categories = Counter()
    warnings = []
    for key in ("residual_debt", "tcb_reasons"):
        if isinstance(data.get(key), dict):
            breakdown = _as_counter(data[key])
            categories.update(breakdown)
            if breakdown and sum(breakdown.values()) != total:
                warnings.append(
                    f"{path}: {key} counts sum to {sum(breakdown.values())}, "
                    f"not PrivAsmTCB total {total}")
    templates = _as_counter(data.get("unresolved_templates"))
    if templates and sum(templates.values()) != total:
        warnings.append(
            f"{path}: template counts sum to {sum(templates.values())}, "
            f"not PrivAsmTCB total {total}")
    return total, categories, templates, warnings


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("receipts", nargs="+", type=Path,
                        help="sweep/discharge JSON receipts")
    parser.add_argument("--baseline", type=int, default=None,
                        help="fail if total PrivAsmTCB sites exceed this")
    parser.add_argument("--json", action="store_true",
                        help="emit a JSON report instead of text")
    args = parser.parse_args(argv)

    total, categories, templates = 0, Counter(), Counter()
    warnings = []
    per_file = []
    for path in args.receipts:
        try:
            t, c, tp, w = audit_receipt(path)
        except ValueError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
        total += t
        categories.update(c)
        templates.update(tp)
        warnings.extend(w)
        per_file.append({"file": str(path), "PrivAsmTCB": t,
                         "categories": dict(sorted(c.items())),
                         "templates": dict(sorted(tp.items()))})

    if args.json:
        report = {"total": total,
                  "categories": dict(sorted(categories.items())),
                  "templates": dict(sorted(templates.items())),
                  "files": per_file, "warnings": warnings}
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print(f"PrivAsmTCB total: {total}")
        for name in ("categories", "templates"):
            counter = categories if name == "categories" else templates
            print(f"{name}:")
            for key in sorted(counter):
                print(f"  {key}: {counter[key]}")
            if not counter:
                print("  (none)")
        for entry in per_file:
            print(f"  file {entry['file']}: {entry['PrivAsmTCB']}")
        for warning in warnings:
            print(f"warning: {warning}", file=sys.stderr)

    if args.baseline is not None and total > args.baseline:
        print(f"error: PrivAsmTCB total {total} exceeds baseline {args.baseline}",
              file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
