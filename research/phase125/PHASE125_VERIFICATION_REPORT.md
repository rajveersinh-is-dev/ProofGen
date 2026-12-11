# Phase 125 — Verification Report (evidence-only phase)

**Date:** 2026-12-11
**Branch:** `erdos-479-phase9` at `2352c02` plus uncommitted
Phase 125 evidence at verification time. **No Lean changes**
(build/audit unchanged from Phase 124: 8986 jobs, 19590
declarations, verified there).

## Computational verification

- `phase125_verify_suite.py`: exit 0 PASS (13 checks; chains to
  Phase 124 suite; validates JSON structure, included/excluded
  counts, ratio consistency νSum/main per k, INCONCLUSIVE labelling).
- Evidence run: `python -u research/phase125/computational/signed_equid_evidence.py --xmax-p 800 --per-k-budget 235 --ecm-r1-slice 12 --ecm-r2-slice 30` → exit 0, 478.8s, 0 inconsistencies.

## Honest scope

Numerical evidence only; verdict INCONCLUSIVE for
SignedEquidHypFour at k=6,10. Nothing proved.
