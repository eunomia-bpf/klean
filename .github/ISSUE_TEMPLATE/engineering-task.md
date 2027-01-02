---
name: Engineering Task
about: A vertical-slice solver or extractor task (feature, proof, and tests together)
title: ""
labels: "status:ready"
assignees: ""
---

## Goal

<!-- One cohesive vertical slice: what should exist when this is done? -->

## Scope

<!-- Modules / files in scope, and what is explicitly out of scope. Respect the
layering in AGENTS.md §2: no lower layer imports Solver.EndToEnd; Core /
Machine / Isa import neither Llvm nor Extractor; Llvm imports not Isa. -->

## Acceptance Criteria

- [ ]
- [ ]
- [ ]

## Verification

<!-- Targeted commands, e.g. LAKE_JOBS=1 LEAN_NUM_THREADS=1 lake build <Module>,
python3 scripts/check_generic_only.py, lake env lean -j1 .klean/AxiomCheck.lean,
python3 scripts/check_scoreboard.py --check-git --require-git-ok, plus the
focused test for the area touched. -->

## References

<!-- Links to docs/architecture.md, docs/whole-kernel-scoreboard.md, related
issues / PRs. -->
