# Phase 16 — Verification Report

**Date:** 2026-12-08
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1b954d1` plus uncommitted Phases 10–16.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8272 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.
- **Warnings:** pre-existing style lints only, plus deprecation/info lints in new code.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase16/computational/axiom_audit_phase16.txt`
- **Audited declarations:** `433` (`427` pre-Phase-16 + `6` Phase 16 entries).
- **Non-standard axioms:** `0`.
- Phase 16 entries: `admissibleTwoPrimes_infinite`,
  `admissibleTwoPrimes_infinite_iff`, `exists_discreteLog_two_of_orderOf_dvd`,
  `mainTermTwo_sub_errTwo_le`, `hdPrimeHalfTwo_reciprocalTwoPrimeSupply`,
  `hdPrimeHalfTwo_solutionSet_infinite`, all on
  `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan over all `ProofGen/Erdos479/*.lean`: **0 code hits**.

## 4. Computational verification

- **Command:** `python research/phase16/computational/phase16_verify_suite.py`
- **Exit code:** `0`, `PASS`
- It re-runs the Phase 15 suite, re-validates nested-tower seeds/descendants and the
  Phase 15 `k=-3` census records, and checks monotonicity of the HD′ checkpoint series.
  Latest run: **94 Phase 16 records checked, 0 failures**.
- Programme probes:
  - nested tower: `python research/phase16/computational/phase16_nested_tower.py`, exit `0`.
  - HD′ divergence: `python -u research/phase16/computational/phase16_hd_divergence.py`,
    exit `0` (109.7 s; see `PHASE16_HD_DIVERGENCE.md`).

## 5. Lean modules

- `Phase16OddInfinitude.lean`: 3 theorems.
- `Phase16HDBridgeTwo.lean`: 24 theorems (incl. helpers), with
  `hdPrimeHalfTwo_unbounded` renamed to avoid collision with the base-4 file.

## 6. Honest scope

The build and audit certify the listed theorems with standard axioms. `HDPrimeHalfTwo`
remains an assumed analytic hypothesis; no fixed `k ∈ K_remaining` is proved infinite.
See `PHASE16_FINAL_REPORT.md`.
