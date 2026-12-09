# Phase 61 — Self-Recursion Ledger (Lemma D1)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — Identification `∃x, x^N=a^t ⟹ α^t ∈ F`

[PROVED-LEAN] `(α^t/x̄)^N = 1`, so `α^t/x̄ = η̄^i` by
`IsPrimitiveRoot.eq_pow_of_pow_eq_one`; adjust by `η^i ∈ F`.

## Step R2 — `α^d ∈ F` for `d = deg minpoly`

[PROVED-LEAN] `minpoly ∣ X^N - a` splits in `F⟮α⟯`
(`X_pow_sub_C_splits_of_isPrimitiveRoot` + `Splits.of_dvd`); roots
are `α·η^i` (multiset induction for the product);
`coeff₀ = (-1)^d ∏roots` gives `α^d ∈ F`.

## Step R3 — D1 assembly

[PROVED-LEAN] `adjoin.finrank` + `sInf` antisymmetry; minimality
by `minpoly ∣ X^t - Cy` degree bound.

## Fixpoint

D1 in Lean. Remaining: G5 pairing, G6 injectivity, G7–G8 2-part,
degree closed form, PIT. No G1–G4 claim; Erdős 479 open.
