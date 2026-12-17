# Phase 64 — Self-Recursion Ledger (G5 Descent)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — Galois conjugate `σ`

[PROVED-LEAN] `minpoly F αE = X^q - a₁` (degree `q` divides it);
`σ := PowerBasis.lift` with `σ(αE) = ζq·αE`, `σ|_F = id`.

## Step R2 — Eigenvalue equation

[PROVED-LEAN] `σ(y)/y` is a `q`-th root of unity, hence
`σ(y) = ζq^i·y` (`eq_pow_of_pow_eq_one`).

## Step R3 — Coefficient comparison

[PROVED-LEAN] `Basis.repr` of `σ(y)` computed two ways
(`ζq^j·cⱼ` vs `ζq^i·cⱼ`); vanishing forces `y = c·α^i`; raise to
`q` and injectivity of `algebraMap` give `a₂ = c^q·a₁^i`.

## Fixpoint

Descent in Lean. Remaining: pairing assembly, odd evaluation,
2-part (G7–G8), closed form, PIT. No G1–G4 claim; Erdős 479 open.
