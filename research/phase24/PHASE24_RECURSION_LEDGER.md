# Phase 24 — Self-Recursion Ledger

Labels: [PROVED-LEAN | PROVED-INFORMAL | CONDITIONAL | COMPUTED | HEURISTIC | OPEN].

## Step R1 — Identity extraction

Phase 15/16 orthogonality proofs proved the identity internally (hdiffC)
but exported only inequalities. Extracted per-prime identities
[PROVED-LEAN] in both tracks; summed identities [PROVED-LEAN].

## Step R2 — HT-AD ⟺ AvgCharHyp

[S2 paper + PROVED-LEAN iff] via `isLittleO_iff` + cast norms both sides.
AvgCharHyp is strictly weaker than err=o as an input form (abstract
countermodel separates; in situ err=o heuristically false by Parseval,
AvgCharHyp at Poisson scale √Main). Pointwise GRH bounds summed over χ
give ≍X√(log X) vs Main ~polyloglog — useless; χ-cancellation (~√φ gain)
and p-cancellation (~√π gain) both essential. Minimal sufficient form is
HT-AD/AvgCharHyp itself. [OPEN as mathematics; no Mathlib API]

## Step R3 — k=36 census (S1)

Exactly 2 certified seeds in box p≤10⁶,q≤10⁷: 1738=2·11·79, 21338=2·47·227
[COMPUTED, direct powmod, 21M-test completeness sub-box 0 mismatches].
Density 2/31267 admissible. Formalized [PROVED-LEAN]: 1738 = Phase 11
witness; 21338 new via selfLog_two_mul_mem_A (direct decide hits kernel
recursion limits at n=21338 — documented, route switched).

## Step R4 — Red team (S3)

Sign/direction CONFIRMED (χ(a⁻¹); wrong-direction χ(a) refuted by toy
discriminator); ℝ↔ℂ transfer CONFIRMED; AvgChar weaker than err=o
abstractly but repackaging of HT-AD (top risk: content-free equivalence);
k=36 pair route CONFIRMED and adopted. All implementation choices match.

## Fixpoint

HT-AD now has a character-form equivalent with complete chains; the
analytic content is pinpointed as averaged first-moment cancellation
across χ and p — strictly weaker than err=o, still open, no API.
k=36 census exhausted at 2 seeds. No G1–G4 milestone claimed.
