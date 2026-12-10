# Phase 84 — Self-Recursion Ledger (NegSq Closure)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale check

[DATA] Clean at open.

## Step R1 — Conjugation reduction

[PROVED-LEAN] σ(x)/x (Phase83 gal pattern) forces
x² ∈ ℚ(ζ₈) when |sqfRat B|∈{1,2} (cycloAdj, N=8m, m odd).

## Step R2 — Coefficient contradiction

[PROVED-LEAN] x² = y₀+y₁ρ₀ over ℚ(i): |sqf|=1 forces y₀=0
then ρ₀∈ℚ(ζ_{4m}) contradicting (T-sq) (√2, m odd);
|sqf|=2 forces descent (a²+b²)²=2t² in ℚ(ζ_m), again √2∈ℚ(ζ_m).

## Step R3 — Assembly

[PROVED-LEAN] powThreeNegSq83_iff_false84;
exists_pow_eight_rat_iff_powThreeArith84 (complete);
d2arithThree84; finrank_KMN_eq_arithComplete_general_s2three.

## Fixpoint

s₂=3 arithmetic closed. Remaining: s₂≥4 criterion (Phase 85),
counting, UB, abc. No unconditional claim; Erdős 479 open.
