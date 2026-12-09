# Phase 65 — Self-Recursion Ledger (Pairing Assembly)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — Symmetry of dependence

[PROVED-LEAN] `depends_symm`: `a₁ = c^q·a₂^i` with `i ≢ 0 (mod q)`
gives `a₂ = C^q·a₁^j` (`j` inverse of `i` mod `q`, via
`ZMod.unitOfCoprime`); `i = 0` gives a power.

## Step R2 — Prime order dichotomy

[PROVED-LEAN] `finrank_adjoin_prime_pow_order`: D1 `sInf` divides
`q` (Euclidean descent), hence `1` or `q`.

## Step R3 — Assembly

[PROVED-LEAN] Case `a₁` power: `F⟮α,β⟯ = F⟮β⟯`, order dichotomy.
Case `¬a₁` power: step-2 order over `F⟮α⟯`; descent (Phase 64)
gives dependence from a power in `F⟮α⟯`; independence gives
`q·q` by tower (`finrank_mul_finrank`).

## Fixpoint

Pairing assembly in Lean. Remaining: odd evaluation, 2-part
(G7–G8), closed form, PIT. No G1–G4 claim; Erdős 479 open.
