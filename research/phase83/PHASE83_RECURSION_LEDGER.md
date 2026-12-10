# Phase 83 — Self-Recursion Ledger (2-Part General)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale check

[DATA] Clean at open.

## Step R1 — Rational (T-sq) + recursion

[PROVED-LEAN] sqfRat API; exists_sq_fcyc_iff_sqfRat;
exists_pow_two_pow_succ_eq_sq_iff (general j).

## Step R2 — Fourth powers classified

[PROVED-LEAN] exists_pow_four_rat_iff_pow2Arith (d∉{±1}
impossible via Phase72; d=1: ±s (T-sq); d=−1: 4∣2l + (1±i) trick).

## Step R3 — Eighth powers at s₂=3

[PROVED-LEAN] exists_pow_eight_rat_iff_powThreeArith83;
|sqfRat B|∉{1,2} impossible (σx/x degree forcing).
[OPEN] powThreeNegSq83: k<0, |sqfRat B|∈{1,2} subcase named.

## Step R4 — Orders + headline

[PROVED-LEAN] ord₁ formula; ord₂rel via powThreeCond83;
d2arithGeneral + finrank_KMN_eq_arithComplete_general;
regression to Phase73 at s₂≤2. [OPEN] s₂≥4 sInf form retained.

## Fixpoint

Degree arithmetic complete through s₂=3 modulo one named
subcase. Remaining: that subcase (Phase 84), s₂≥4, counting.
No unconditional claim; Erdős 479 open.
