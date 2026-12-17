# Phase 75 — Self-Recursion Ledger (δ-Positivity)

Labels: [PROVED-LEAN | VERIFIED-BOUND | OPEN].

## Step R0 — Stale check

[DATA] Clean at open.

## Step R1 — Arithmetic specialization

[PROVED-LEAN] finC = arithC on positive squarefree pairs
under HrAll (Phase73 finrank); arithC bounds (d2arith ≥ 1).

## Step R2 — d₂ prime-invariance

[PROVED-LEAN] For odd r ∤ k: d2arith invariant under prime
multiplication (disc-test transfer: r ∤ disc(sqfInt X);
sqfInt exponent invariance; quarticArith stability).

## Step R3 — Local factor + tail

[PROVED-LEAN] L_r spec, 1−L_r ≤ 3/r², ∏_{q>Y}L_q ≥ 1/2 (Y≥6)
via ∏(1−a) ≥ 1−Σa and telescoping Σ_{q≤Y}3/q² bound.

## Step R4 — Assembly

[PROVED-LEAN] deltaPosFour_of_deltaTailHypFour;
sectorSplitHypFour_of_hrOne_deltaBasePosFour
(SectorSplitHypFour from HrOne + ∀-PIT + DeltaBasePosFour).

## Step R5 — Numeric gate (parallel explorer)

[VERIFIED-BOUND] S_k(y₁)>0, S∞≈0.15–0.34 for hr-valid tested k;
factorization route matches R2/R3. [HEURISTIC trend only.]

## Fixpoint

δ modulo finite base check. Remaining: DeltaBasePosFour for
concrete k (Phase 76), UB, PIT. No G1–G4 claim; Erdős 479 open.
