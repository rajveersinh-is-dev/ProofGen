# Phase 17 — Baseline Audit

**Date:** 2026-12-08
**Branch:** `erdos-479-phase9`, **HEAD** `1b954d1` (Phases 10–17 uncommitted).
**Mandate:** Phase 17 "Smoothness Dichotomy".

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8272` jobs |
| Axiom audit | exit 0, `441` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-17 baseline was 8272 jobs / 433 declarations; Phase 17 added 8 audited entries.

## 2. New Lean theorems (both tracks; 4 per track)

Base 4 (`Phase15HDBridge.lean`):
- `not_dvd_ordFour_of_gt`
- `omegaFour_eq_zero_iff_smooth`
- `mainTermFour_le_errFour_of_nuFour_eq_zero`
- `bounded_mainFour_of_bounded_hits` (+ summed helper)

Base 2 (`Phase16HDBridgeTwo.lean`, scripted port with adapted order bound):
- `not_dvd_ordTwo_of_gt`
- `omegaTwo_eq_zero_iff_smooth`
- `mainTermTwo_le_errTwo_of_nuTwo_eq_zero`
- `bounded_mainTwo_of_bounded_hits` (+ summed helper)

## 3. New mathematical content

1. The `q ∤ d_p` filter in `bigPrimeDivs*` is redundant for `q > p` (since
   `d_p ≤ p−1 < q` resp. `d_p ∣ (p−1)/2`).
2. `ω(p) = 0` iff `4^p − k` (resp. `2^p − k`) is `p`-smooth.
3. Dichotomy packaging: bounded hits + half-error ⟹ bounded main sum; hence the
   divergence clause of `HDPrimeHalf` is *necessary* for unbounded hits under the
   error clause (contrapositive of the Phase 15/16 unbounded-hits theorems).

## 4. Scope

Touched `Phase15HDBridge.lean`, `Phase16HDBridgeTwo.lean`, `AxiomAudit.lean`,
`research/phase17/`, `README.md`, `STATUS.md`, `reports/README.md`.
Subagent computational tracks write only under `research/phase17/`.
