# Phase 53 — Self-Recursion Ledger (Prime-Ideal Euler Product)

Labels: [PROVED-LEAN | OPEN].

## Step R0 — Stale process check

[DATA] No `python`/`lean` processes running at phase start.

## Step R1 — Support lemma

[PROVED-LEAN] `mem_primesOverFinset_of_factorization_ne_zero`:
prime factors of norm-`p^e` ideals lie over `p`
(via `exists_prime_and_absNorm_eq_pow` + `mem_liesOver_span_iff`
+ `pow_inertiaDeg`), so `N𝔭 = p^{inertiaDeg 𝔭}`.

## Step R2 — Counting equiv

[PROVED-LEAN] `idealEquivExp`: `{I ≠ ⊥, N I = p^e} ≃ {g : primes∣p → ℕ,
Σ g·inertiaDeg = e}` (forward = factorization restricted to primes
over `p`; backward = product of prime powers; inverses via
`prod_factorization_support` and `factorization_prod_finset` +
singleton evaluation). Corollary `idealCount_prime_pow`.

## Step R3 — Pi-type geometric series

[PROVED-LEAN] `summable_norm_pi_pow` (via `summable_prod_of_nonneg`
+ manual insert equiv `piInsertEquiv` + `prod_pi_insert`) and
`hasSum_pi_pow` (Finset induction; `HasSum.mul` with norm-summability
transport). No pi-HasSum lemma exists in Mathlib — proved here.

## Step R4 — Local factor identity

[PROVED-LEAN] `localFactor_eq`: regroup the `e`-series by
exponent functions (`Summable.tsum_sigma'` over fibers,
`Equiv.sigmaFiberEquiv` to the pi type), evaluate each geometric
factor (`hasSum_geometric_of_norm_lt_one`).

## Step R5 — Global assembly

[PROVED-LEAN] `dedekindZeta_eq_eulerProduct_primeIdeals`:
rational Euler product (Phase 46) + local identity +
`Multipliable.tprod_sigma'` (fiber multipliability from finiteness;
sigma multipliability from `multipliable_one_add_of_summable` with
norm comparison to Phase 46's ideal-count series) +
`primeIdealsEquiv` (sigma type ≃ height-one spectrum via
`primeBelow` = norm of contraction; `Subtype.heq_iff_coe_eq` for
the dependent equality).

## Fixpoint

`ζ_K(s) = ∏'_{𝔭}(1−N𝔭^{−s})^{−1}` for `Re s > 1` is now formalized.
Remaining for PIT: analytic continuation + nonvanishing
(Phase 44 roadmap items (ii)–(v), still blocked), then
`SectorSplitHypFour` discharge. No G1–G4 claim; Erdős 479 open.
