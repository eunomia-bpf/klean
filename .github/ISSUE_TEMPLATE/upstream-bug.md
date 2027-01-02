---
name: Upstream Bug
about: A verified upstream bug report to fix as a patch under patches/
title: ""
labels: "status:ready"
assignees: ""
---

## Upstream Bug

- Upstream project / repository:
- Affected version or commit:
- Upstream issue / report link (if any):

## Reproduction

<!-- Minimal, reproducible trigger. Include the exact command or input. -->

## Evidence of Verification

<!-- How Leancc verified it: extraction, certificate, and the check that
demonstrates the bug (before) and the fix (after). -->

## Proposed Patch

<!-- Target path, e.g. patches/linux/<NNN>-<slug>.patch. Unified diff only;
no .lean files under patches/. -->

## Verification

```bash
python3 scripts/check_generic_only.py
python3 scripts/check_scoreboard.py --check-git --require-git-ok
```
