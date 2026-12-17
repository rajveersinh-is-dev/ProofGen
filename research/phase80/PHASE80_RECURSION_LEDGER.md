# Phase 80 — Self-Recursion Ledger (Averaged UB)

Labels: [PROVED-LEAN | OPEN-HYP].

## Step R0 — Stale check + scout verdict

[DATA] Clean at open. Scout: pointwise UB not derivable from
∀-PIT (quantifier order, no rates, wrong predicate, no Mathlib
BT/sieve/Chebotarev); averaged form is weakest sufficient.

## Step R1 — Averaged def + monotonicity

[PROVED-LEAN] UBAveragedHypFour (∀ε ∃y₀ X₀ form matching
finPass sum shape); badFourSum_le_of_le; witness_mono.

## Step R2 — Pointwise ⟹ averaged

[PROVED-LEAN] cutoff max y₀u (⌈C/ε⌉₊+1), Σ C/ℓ² ≤ C/y₀ ≤ ε.

## Step R3 — Density rewiring

[PROVED-LEAN] SectorDensityHypFour_of_SectorSplitHypFour_UBAvg
(FinPass δ/2 − bad δ/8 − large δ/8; Phase42 tail reused);
SectorChebAvgHypFour package.

## Step R4 — Capstone variants

[PROVED-LEAN] counting⟹∀-PIT bridge (Phase79 KMN form) +
SectorSplitHypFour 6/10 (Phase76) + R3 + Phase40/21 chain:
A_six/ten_infinite_of_idealCountingHyp_UBAvg_abc.

## Fixpoint

Capstones under weakest known sufficient hyps. Remaining:
counting estimate, averaged UB, abc/error, non-squarefree.
No unconditional claim; Erdős 479 open.
