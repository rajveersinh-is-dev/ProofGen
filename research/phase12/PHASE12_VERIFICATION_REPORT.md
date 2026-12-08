# Phase 12 — Verification Report

**Date:** 2026-12-08
**Lean toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1b954d1` plus uncommitted Phases 10–12.

---

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8258 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`
- **Warnings:** pre-existing style lints only (copyright-header length across many modules, >100-character lines in `Main.lean`, `Phase9PrimePairConstruction.lean`, etc.). The new Phase 12 module has the same project-wide header lint and no other warning.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase12/computational/axiom_audit_phase12.txt`
- **Audited declarations:** `391` (`386` pre-Phase-12 + `5` Phase 12).
- **Non-standard axioms:** `0` (no `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, no custom axioms).
- Phase 12 entries:
  - `orderOf_four_dvd_half`
  - `four_pow_sub_dvd_iff_modEq_discreteLog`
  - `gcd_pow_discreteLog_orderOf`
  - `prime_dvd_four_pow_sub_dichotomy`
  - `selfLogSupplyOdd_implies_infinite`
  each on `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan over `ProofGen/Erdos479/*.lean` for `sorry|admit|Admitted|axiom|native_decide|ofReduceBool|trustCompiler`: **0 code hits** (prose mentions only).

## 4. Computational verification

- **Command:** `python research/phase12/computational/phase12_verify_suite.py`
- **Exit code:** `0`, `PASS`
- **Witnesses re-validated exactly:** `191` (`0` failures): Phase 11 probes at 5k/50k/150k (`35 + 39 + 42`), Phase 12 composite spectrum (`58`), Phase 12 pre-seed chain endpoints (`17`).
- Supporting probes: `phase12_preseed_chains.py` exit `0`; `phase12_spectrum_subgroup.py` exit `0` (40.1 s, `p ≤ 20000`).

## 5. Phase 12 Lean module

`ProofGen/Erdos479/Phase12SupplyEquivalence.lean`: `5` theorems + `1` definition.
- `orderOf_four_dvd_half`
- `four_pow_sub_dvd_iff_modEq_discreteLog`
- `gcd_pow_discreteLog_orderOf`
- `prime_dvd_four_pow_sub_dichotomy`
- `SelfLogSupplyOdd` (def)
- `selfLogSupplyOdd_implies_infinite`

Integrated in `ProofGen.lean`, `Main.lean`, and audited in `AxiomAudit.lean`.

## 6. Honest scope

The build and audit certify that the listed declarations are true with standard axioms; they do not certify Erdős 479. No G1–G4 milestone was reached: no fixed `k ∈ K_remaining` was proved infinite, no new infinite class was reached, no named-conjecture equivalence was proved, and no disproof was found. See `PHASE12_FINAL_REPORT.md`.
