# Phase 66 — Self-Recursion Ledger (Odd Evaluation Bridge)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — Nat root from factorization

[PROVED-LEAN] `∏ p^(f_p/q)` root via `Nat.eq_of_factorization_eq`
(single-term sums via `Prime.factorization`).

## Step R2 — Rational criterion

[PROVED-LEAN] `padicValRat` = factorization difference; num/den
coprimality separates divisibility; sign absorbed (`q` odd).

## Step R3 — G6 descents

[PROVED-LEAN] Powers/dependence in `ℚ(ζ_N)` ⟺ in `ℚ` (Phase 62).

## Fixpoint

Bridge in Lean. Remaining: odd product, 2-part (G7–G8), closed
form, PIT. No G1–G4 claim; Erdős 479 open.
