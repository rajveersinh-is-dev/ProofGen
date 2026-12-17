# Phase 14 — Verification Report

**Date:** 2026-12-08
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1b954d1` plus uncommitted Phases 10–14.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8262 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.
- **Warnings:** pre-existing style lints only.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase14/computational/axiom_audit_phase14.txt`
- **Audited declarations:** `410` (`406` pre-Phase-14 + `4` Phase 14).
- **Non-standard axioms:** `0`.
- Phase 14 entries: `coherent_pool_mem_A`, `finite_pool_of_ne_two_pow`,
  `dvd_c_mul_c_sub_one_of_mem_sq`, `dvd_c_mul_c_add_one_of_mem_sq`, all on
  `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan over all `ProofGen/Erdos479/*.lean`: **0 code hits**.

## 4. Computational verification

- **Command:** `python research/phase14/computational/phase14_verify_suite.py`
- **Exit code:** `0`, `PASS`
- It re-runs the Phase 13 suite and re-validates the four maximum coherent witnesses
  (`k = −3, 18, 36, 5`) exactly.
- Coherent search: `python research/phase14/computational/phase14_coherent_search.py`,
  exit `0`, JSON saved at `research/phase14/computational/phase14_coherent_search.json`.

## 5. Lean module

`ProofGen/Erdos479/Phase14CoherentPool.lean`: 4 theorems, integrated in `ProofGen.lean`,
`Main.lean`, and `AxiomAudit.lean`.

## 6. Honest scope

The build and audit certify the four theorems with standard axioms. They do not certify
Erdős 479. G1–G4 were not achieved; see `PHASE14_FINAL_REPORT.md`.
