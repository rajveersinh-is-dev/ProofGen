# Phase 274 — Final Report

**Module:** [`Phase274KummerOrderDescent.lean`](../../ProofGen/Erdos479/Phase274KummerOrderDescent.lean)
**Plan:** `research/wave21/SIGNED_BUDGET_NEXT.md` §M1 (the provable core M1.1–M1.4).

## What was done

The memo's four statements were checked before proving. One is true,
three are **false as stated**; the file keeps the exact memo statements
in its header with counterexamples and proves the true halves and the
corrected forms with the missing hypotheses named.

Proved (all kernel-checked, standard axioms):

- `kummerIndicatorTwo_four_eq_two` (M1.2, verbatim true).
- `pow_div_eq_one_iff_mul_orderOf_dvd`: the correct criterion
  `4^((p-1)/ℓ) = 1 ↔ ℓ · ord_q(4) ∣ p - 1`.
- `prime_dvd_orderOf_of_pow_div_ne_one`: the true half of M1.1.
- `prime_dvd_orderOf_iff_pow_div_ne_one_of_not_sq`: M1.1 under the
  honest extra hypothesis `¬ ℓ^2 ∣ p - 1`.
- `pow_div_eq_one_iff_mul_orderOf_dvd_zmod` and
  `prime_dvd_orderOf_iff_kummerIndicator_eq_neg_one_of_not_sq`: M1.3
  under `¬ ℓ^2 ∣ q - 1`.
- `card_filter_dvd_orderOf_eq_of_not_sq`: M1.4 under `ℓ ∣ q - 1` and
  `¬ ℓ^2 ∣ q - 1` at every retained prime.

Refutations (documented, not weakened):

- M1.1: `p = 17`, `q = 257`, `ℓ = 2` (`ord_257(4) = 8`, `2 ∣ 8`, yet
  `4^8 = 1`).
- M1.3: `q = 109`, `ℓ = 3` (`ord_109(4) = 18`, `3 ∣ 18`, yet `2^36 = 1`).
- M1.4: `p = 37`, `ℓ = 3`, `q = 241` (`ord_241(4) = 12`, `4^12 = 1`).

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase274KummerOrderDescent.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19288 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27730 declarations, 0 non-standard.

## Remaining obligations

The Hecke prime-ideal theorem / uniform Hecke inputs
(`HeckePrimeIdealTheoremHyp224`, `UniformHeckeHyp224`) remain open, and
the divisor-to-AP gap is unchanged. Erdős 479 remains OPEN.
