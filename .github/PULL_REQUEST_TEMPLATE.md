## Summary

<!-- What changed, and why. Keep to the vertical slice in one PR. -->

## Related Issue

<!-- Use `Fixes #N` to close on merge, or `Refs #N` for related work only. -->

Fixes #

## Verification Commands & Reproducible Metrics

<!-- Paste the exact commands run and their results. -->

```bash
LAKE_JOBS=1 LEAN_NUM_THREADS=1 lake build <ChangedModule>
python3 scripts/check_generic_only.py
lake env lean -j1 .klean/AxiomCheck.lean
python3 scripts/check_scoreboard.py --check-git --require-git-ok
```

- Scoreboard / test result before → after:

## Pre-Merge Checklist

- [ ] `python3 scripts/check_generic_only.py` passes
- [ ] Targeted `lake build` and `lake env lean -j1 .klean/AxiomCheck.lean` pass
- [ ] Zero `sorry` / `admit` / `native_decide` / custom `axiom` added
- [ ] Zero `.lean` files under `usecases/` or `patches/`
- [ ] No lower-layer → `Solver.EndToEnd` import; layering rules in `AGENTS.md` §2 respected
- [ ] Apache-2.0 / third-party notice compliance (headers, `NOTICE`, `THIRD_PARTY_NOTICES.md` if vendoring)
