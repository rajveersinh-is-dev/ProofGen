# Phase 46 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — Multiplicativity of ideal counts

[PROVED-LEAN] idealCount_mul: a(mn)=a(m)a(n) coprime via Equiv
{subtype absNorm=mn} ≃ {absNorm=m}×{absNorm=n}: split factors by
rational prime below (S 𝔭∣m vs ∣n); absNorm(partM)∣m by prime
factorization exponents (absNorm_part_dvd: factorization_le_iff_dvd +
multiset sum transport); right inverse via Associates factors_mul
(FactorSet equality transported through factors'/map_subtype_coe).

## Step R2 — Summability Re s>1

[PROVED-LEAN] card_le_eq_one_add_sum (fiberwise card);
summable_norm_idealCount_term via LSeriesSummable_of_sum_norm_bigO_and_nonneg
with r=1: partial sums = card{≤n}−1 = O(n) from
NumberField.Ideal.tendsto_norm_le_div_atTop. Norm transfer via
summable_norm_iff + term congr (cpow_neg).

## Step R3 — Rational Euler product

[PROVED-LEAN] dedekindZeta_eq_eulerProduct via
EulerProduct.eulerProduct_tprod (hf₁ from card{absNorm=1}=1 (⊤ unique);
hmul from R1 + natCast_mul_natCast_cpow).

## Step R4 — Audits

S1 (K_{m,n}): ℂ-adjoin construction scratch-verified (NumberField,
integrality, root power laws); Galois via splitting-field normality;
splitting characterization = cyclotomic Mathlib API + ℤ/p power
criterion (scratch-proved) + ONE new relative Kummer–Dedekind lemma
(~250–400 lines, Phase 47); exceptions must enlarge to conductor
primes (discr insufficient, e.g. ℤ[√5] at 2); degree closed form NOT
in Mathlib (gaps G4–G8, 1–2 phases, squarefree/five-k scope).
S2: local factor identity + multiplicativity verified numerically
(ℚ(i), ℚ(√−3)); partial products converge to ζ_K(s).
S3: did not complete (provider usage limit reached) — lead-only
formalization this phase, numerics independent check.

## Fixpoint

ζ_K Euler product over rational primes proved; remaining for PIT:
prime-ideal local factors, continuation (blocked, Phase 44 S1),
nonvanishing, Λ_K+Wiener–Ikehara; K_{m,n} construction Phase 47+.
No G1–G4 claimed.
