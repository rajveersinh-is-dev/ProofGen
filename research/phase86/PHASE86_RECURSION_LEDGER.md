# Phase 86 — Self-Recursion Ledger (Level Residuals)

Labels: [PROVED-LEAN].

## Step R0 — Stale check

[DATA] Clean at open.

## Step R1 — Prim-root maximality (T1)

[PROVED-LEAN] two_pow_dvd_of_isPrimitiveRoot_mem_cycloAdj86:
primitive 2^t-th root (t≥2) in ℚ(ζ_N) ⟹ 2^t∣N
(ramification index tower divisibility).

## Step R2 — Tower descent (T3 core)

[PROVED-LEAN] coeffPair86 recursion: x^{2^L}=−r⁴ impossible
all L≥2 in ℚ(ζ_{2^L}m) (early vanish ⟹ IH, late vanish ⟹ ξ∈E).

## Step R3 — |sqf|=2 impossibility (T2)

[PROVED-LEAN] y⁸=−B², |sqfRat B|=2 impossible all levels ≥3
(coefficient comparison + descent + Phase72 boundary).

## Step R4 — Classification + headline

[PROVED-LEAN] exists_pow_two_pow_rat_iff_powTwoArith86
(residual-free, all j); finrank_KMN_eq_arithComplete_final
(all m,n, hr; regressions Phase73/84/85).

## Fixpoint

Degree formula COMPLETE arithmetic. Remaining: counting
estimate, averaged UB, abc/error (analytic walls only).
No unconditional claim; Erdős 479 open.
