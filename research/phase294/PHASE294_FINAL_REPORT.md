# Phase 294 — Final Report

**Module:** [`Phase294ClassNumberBound.lean`](../../ProofGen/Erdos479/Phase294ClassNumberBound.lean)
**Plan:** uniform-split wall scout Move 1 (class-number consequence of `ζ_K(2) ≤ 2^d`).

## What was done

An unconditional, degree/discriminant-explicit class-number bound:

```lean
theorem natCard_absNorm_le_eq_idealSummatory223 {x : ℝ} (hx : 0 ≤ x) :
    (Nat.card {I : (Ideal (𝓞 K))⁰ //
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} : ℝ) = idealSummatory K x

theorem idealSummatory_le_sq_mul_zeta_two223 {B : ℝ} (hB : 1 ≤ B) :
    idealSummatory K B ≤ B ^ 2 * ‖NumberField.dedekindZeta K (2 : ℂ)‖

theorem classNumber_le_zeta_two_pow223 :
    (NumberField.classNumber K : ℝ) ≤
      ((4 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)|) ^ 2 *
        (2 : ℝ) ^ Module.finrank ℚ K
```

Proof chain:
1. `natCard_absNorm_le_eq_idealSummatory223` isolates the norm step of the
   Phase 90 counting proof (`natCard_eq_sum_fiber`, `Phase90IdealCounting.lean:72`
   and `idealSummatory_eq_sum_class`, `:87`).
2. `idealSummatory_le_sq_mul_zeta_two223`: from `A(B) = Σ_{n≤B} a_n`, using
   `a_n ≤ a_n·(B/n)²`, `Finset.sum_le_tsum` with `summable_norm_idealCount_term`
   (`Phase46Euler.lean:594`), and `Σ' a_n/n² = (Σ' f_n).re ≤ ‖Σ' f_n‖ = ‖ζ_K(2)‖`
   (`dedekindZeta_eq_tsum`, `Phase46Euler.lean:41`).
3. `classNumber_le_zeta_two_pow223`: Minkowski
   (`classNumber_le_card_ideals_norm_le_minkowski223`, `Phase223UniformDedekind.lean:381`)
   with `B = 4^d·√|disc|`, then `ζ_K(2) ≤ 2^d`
   (`norm_dedekindZeta_two_le_two_pow`, Phase 292).

This closes the `ζ_K(2)` gap flagged at `Phase223UniformDedekind.lean:56`.

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase294ClassNumberBound.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19324 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27768 declarations, 0 non-standard; all three theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- Marker scan on the file: 0 hits.

## Remaining obligations

The bound is exponential in `d` and `disc K`; it does not bound the regulator
`R_K` or the Phase 89 tube constant, so it does **not** move the uniform-in-`ℓ`
split control wall (`UniformSplitPrimeUpperHypFour k`), which is effective
Chebotarev strength. Erdős 479 remains OPEN.
