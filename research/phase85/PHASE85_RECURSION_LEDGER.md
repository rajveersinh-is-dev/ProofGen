# Phase 85 — Self-Recursion Ledger (General-j)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale check

[DATA] Clean at open.

## Step R1 — Recursion criterion

[PROVED-LEAN] PowTwoArith85 by induction on j; d=1 branch
complete all j (rational recursion + (T-sq) base);
d∉{±1} impossible j≥2 (Phase83 obstruction).

## Step R2 — d=−1 branch levels 2–3

[PROVED-LEAN] level 2 = Phase83 pow2Arith; level 3 explicit
iff modulo powNegResidual85₃ (|sqfRat s|=2 ∧ 16∣2l ∧ ∃x,x⁸=−s²);
8∣N necessity via σx/x (eight_dvd...85).

## Step R3 — Levels ≥4

[PROVED-LEAN] sufficient explicit condition (∃r, s=±r² ∧
2^{L+1}∣2l ∧ P_{L−2} r via x=u·ζ_{2^{L+1}}).
[OPEN] necessity residual: prim-root maximality +
|sqfRat s|=2 impossibility at level ≥3, s₂≥4.

## Step R4 — Assembly + regressions

[PROVED-LEAN] finrank_KMN_eq_arithComplete_all (uniform
d2arithAll); regressions to Phase73 (s₂≤2) and Phase84 (s₂=3).

## Fixpoint

Degree formula uniform all m,n; residuals isolated to
|sqfRat s|=2 higher-level configurations. Remaining: those
(Phase 86), counting, UB, abc. No unconditional claim.
