# Phase 292 — Final Report

**Module:** [`Phase292DedekindZetaCompare.lean`](../../ProofGen/Erdos479/Phase292DedekindZetaCompare.lean)
**Plan:** ζ_K continuation/PIT scout Move 2 (Dedekind-vs-Riemann comparison).

## What was done

```lean
theorem norm_dedekindZeta_le_riemannZeta_pow {σ : ℝ} (hσ : 1 < σ) :
    ‖NumberField.dedekindZeta K (σ : ℂ)‖ ≤ ‖riemannZeta (σ : ℂ)‖ ^ Module.finrank ℚ K

theorem norm_dedekindZeta_two_le_two_pow :
    ‖NumberField.dedekindZeta K (2 : ℂ)‖ ≤ (2 : ℝ) ^ Module.finrank ℚ K

theorem zetaKContinuationHyp_all : ZetaKContinuationHyp K

theorem zetaKNonvanishingHyp_all : ZetaKNonvanishingHyp K
```

Supporting lemmas: `localFactorC`, `localFactorR`, `primeFactorR`,
`nat_rpow_neg_le_half`, `absNorm_ge_two_of_isPrime`,
`absNorm_rpow_neg_le_half`, `primesOver_ne_bot`, `localFactorR_nonneg`,
`norm_localFactorC`, `card_primesOverFinsetP_le_finrank`,
`norm_riemannLocalFactor`, `one_le_primeFactorR`.

The comparison regroups the Dedekind Euler product over rational primes
(`primeIdealsEquiv`), bounds the at most `d = [K : ℚ]` local factors by the
Riemann local factor (each `N𝔭 = p^{f}` with `f ≥ 1`), and multiplies.  At
`σ = 2` this gives `ζ_K(2) ≤ 2^{d}`, the comparison flagged as missing at
`Phase223UniformDedekind.lean:56` (class-number bound).  The last two targets
are glue: `PrimeIdealTheoremHyp K` was already unconditional for every
number field (`primeIdealTheoremHyp_all220`, `Phase220SmallL.lean:151`), so
the continuation and nonvanishing hypotheses are derivable pointwise.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase292DedekindZetaCompare.lean` → exit 0 (two style-only `haveI` linter warnings).
- Full gate: `lake build` → exit 0, 19322 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27765 declarations, 0 non-standard; all four headline theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Remaining obligations

The ζ_K continuation/PIT wall is crossed **pointwise** for every fixed
number field; the genuine remaining KMN wall is uniform-in-`ℓ` control
(`UniformSplitPrimeUpperHypFour k`), which is effective-Chebotarev strength
and strictly stronger than PIT.  Erdős 479 remains OPEN.
