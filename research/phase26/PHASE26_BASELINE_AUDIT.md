# Phase 26 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `86a06a5`.
**Mandate:** formalize an explicit large-sieve-strength averaged mean-value
hypothesis over admLe primes and derive MVHyp/HT-AD from it (honest layer).

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8330` jobs |
| Axiom audit | exit 0, `535` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-26 baseline was 8328 jobs / 524 declarations; Phase 26 added
11 audited theorems.

## 2. New Lean module `ProofGen/Erdos479/Phase26LSQ.lean`

- `parseval_sum_norm_sq_four/two`: `Σ_χ‖T_χ‖² = φ·pairs_p` (extracted).
- `sum_norm_sq_erase_*`: `Σ_{χ≠1}‖T_χ‖² = φ·pairs − ω²`.
- `pairsCard*`, `OffDiagFour/Two`, `LSQHypFour/Two` (OffDiag = o(Main)).
- `norm_sum_sq_le_card_mul_sum_norm_sq`: generic complex Cauchy–Schwarz.
- `defectSq*_term_le`: `‖ν_p−main_p‖² ≤ pairs_p` (corrected (φ−1) form
  per S1/S3: the sharper `≤ pairs/φ` is FALSE, counterexample on record).
- `defectSq*_le`: `Σ‖ν−main‖² ≤ Σ pairs_p`.
- `norm_AvgCharSum*_sq_le`: `‖AvgCharSum‖² ≤ N_X·PairsSum` — CS barrier.

**Key negative content (S1/S3, proved):** LSQHyp does NOT imply HT-AD:
(1) W vs class-averaged W̄ conflation kills the naive identity;
(2) √N Cauchy–Schwarz loss; (3) abstract countermodels (ν≡0 gives
OffDiag=0, ΣD=−Main). LSQ is plausibly true (S1: E[OffDiag]/Main →
main-weighted (ω−1)/φ → 0 given Poisson ω) but insufficient.

## 3. Scope

Touched `Phase26LSQ.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase26/`, indexes. `Statement.lean` untouched.
