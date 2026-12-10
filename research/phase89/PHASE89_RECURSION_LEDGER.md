# Phase 89 — Self-Recursion Ledger (Tube Bound)

Labels: [PROVED-LEAN].

## Step R0 — Stale check

[DATA] Clean at open.

## Step R1 — Scaling reduction

[PROVED-LEAN] frontier_smul_set + Haar scaling:
one-scale (ε∈(0,1]) tube ⟹ t-form C·t^{d−1}, same constant.

## Step R2 — Grid tube lemma

[PROVED-LEAN] Lipschitz box-face images have O(δ) tube volume
(explicit η-grid + ball volumes); C¹⟹Lipschitz on compact convex.

## Step R3 — Frontier decomposition

[PROVED-LEAN] Φ''frontier(normLeOne) ⊆ Σ ∪ cone faces ∪ {0}
(Mathlib closure_paramSet/compactSet machinery); radial
coneParam Lipschitz across apex (avoids expMapBasis singularity).

## Step R4 — Assembly

[PROVED-LEAN] normLeOneFrontierTubeHyp_of_isBounded;
normLeOne_frontier_tube_bound (unconditional, arbitrary bounded B).

## Fixpoint

Ingredient 2 done. Remaining: Phase 90 assembly into
IdealCountingHyp; averaged UB, abc. No unconditional claim.
