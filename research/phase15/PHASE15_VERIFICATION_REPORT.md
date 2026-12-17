# Phase 15 — Verification Report

**Date:** 2026-12-08
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `1b954d1` plus uncommitted Phases 10–15.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8268 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.
- **Warnings:** pre-existing style lints only, plus deprecation/info lints in new code
  (`dif_pos`, an unused-variable hint, a setter-style `haveI` hint). No errors.

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase15/computational/axiom_audit_phase15.txt`
- **Audited declarations:** `427` (`410` pre-Phase-15 + `17` Phase 15 entries).
- **Non-standard axioms:** `0`.
- Phase 15 entries include `two_pow_sub_dvd_iff_modEq_discreteLog`,
  `reciprocalTwoPrimeSupply_iff_trackF`, `nested_two_pow_order_adjoin_mem_A`,
  `mainTermFour_sub_errFour_le`, `hdPerPrimeBound_all`,
  `hdPrimeHalf_reciprocalFourPrimeSupply`,
  `hdPrimeHalf_solutionSet_infinite`, and
  `eventually_errSumFour_le_half_of_isLittleO`, all on
  `[propext, Classical.choice, Quot.sound]`.

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan over all `ProofGen/Erdos479/*.lean`: **0 code hits** (prose only).

## 4. Computational verification

- **Command:** `python research/phase15/computational/phase15_verify_suite.py`
- **Exit code:** `0`, `PASS`
- It re-runs the Phase 14 suite, re-validates every distinct coherent-pool witness
  (12 records), and re-checks every `k = −3` census record (11 records, including the
  sharp ⇒ exact consistency where `gcd(p,M)=1`): **23 Phase 15 records, 0 failures**.
- Programme probes:
  - `python research/phase15/computational/phase15_coherent_search.py`, exit `0`
    (`E ≤ 500`; see `PHASE15_COHERENT_POOL_SEARCH.md`).
  - `python research/phase15/computational/phase15_k_neg_three_census.py`, exit `0`
    (`p ≤ 250`; see `PHASE15_K_NEG_THREE_CENSUS_EXTENSION.md`).

## 5. Lean modules

- `Phase15OddSupply.lean`: 8 theorems.
- `Phase15NestedTower.lean`: 3 theorems.
- `Phase15HDBridge.lean`: 22 theorems (definitions and helpers included).

## 6. Honest scope

The build and audit certify the listed theorems with standard axioms. `HDPrimeHalf`
is an assumed analytic hypothesis in the conditional bridge; neither it nor any
fixed `k ∈ K_remaining` infinitude is proved. See `PHASE15_FINAL_REPORT.md`.
