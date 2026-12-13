module

public import ProofGen.Erdos479.Phase199LocalCountAudit

/-!
# Phase 203: sharpening the local zero count with the affine factorization

## Context

Phase 194 proved the affine Hadamard factorization
`Ξ = e^{a z + b} · P_w` of the entire extension of `ξ`, and Phase 192 proved the
local factorization `P_w = (z - ρ₀)^{w₀} · U` at a nontrivial zero `ρ₀`, with
`U(ρ₀) = ((-1/ρ₀) e)^{w₀} · tail(ρ₀)`.  Phase 199 applied Jensen to `U` and
obtained a local count bound whose error is `O (T² K)`, `T = ‖ρ₀‖`,
`K = Σ_ρ w(ρ)/‖ρ‖²`; it also observed that this error is far larger than the
`h log T` budget of `LocalZeroCountHyp184`.

Two defects of the Phase 199 chain are repaired and sharpened here.

* **The distance factor is absent at the centre.**  In the entire-product lower
  bound the factor at the evaluation point `ρ₀` is the distinguished one; the
  remaining factors are exactly the tail, and the sharp Phase 193 tail bound is
  available for them.  We prove
  `‖tail(ρ₀)‖ ≥ exp (-C (T+2) log (T+2))` and hence
  `‖U(ρ₀)‖ ≥ (1/T)^{w₀} e^{w₀} exp (-C (T+2) log (T+2))`
  (`norm_localUnit192_self_ge_sharp`), improving the `exp (-(15/2) T² K)` of
  Phase 199 to `exp (-O (T log T))`.
* **The upper side uses the affine factorization.**  Since `P_w = Ξ · e^{-az-b}`,
  the growth of `P_w` on a circle is the growth of `Ξ` (`O (r log r)`,
  Phase 194) plus the linear factor `e^{‖a‖ r + ‖b‖}`; this replaces the
  `exp ((15/2) (T+R)² K)` of Phase 199 by `exp (O (T log T))`
  (`norm_localUnit192_le_affine`).

## Verdict

The exact R-optimized Jensen bound is sandwiched in `jensenScale203_lower` /
`jensenScale203_upper`: for the sharpened numerator `N(R) = c₀ + c₁ R + w log (1/R)`
one has, uniformly over the Jensen radius `R ∈ (h, 1]`,

`h (c₀ + c₁) ≤ N(R)/log (R/h)`,

and at `R = e h` the value is at most `c₀ + c₁ e h + w log (1/h)`.
Since `c₀ ≥ log T` (the factor `w₀ ≥ 1` contributes `w₀ log T - w₀` and `T ≥ 3`),
the optimized bound is at least `h log T`, so it cannot imply
`C' h log T` for any `C' < 1/2` (`not_localForm203`).  The obstruction is not the
radius but the height `T`: the bound is linear in `T`, the target logarithmic.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Metric
open scoped Topology

noncomputable section

/-! ## 1. The sharp tail at a zero: no distance factor

At `z = ρ₀` the excluded factor is the distinguished one, and every remaining
factor is a tail factor.  Under the separation `2‖ρ₀‖ ≤ ‖ρ‖` for the other
zeros, the sharp Phase 193 tail bound applies to the tail. -/

/-- The `if`-product of Phase 193 with the singleton `{ρ₀}` removed is the tail
product of Phase 192. -/
theorem tprod_ite_singleton_eq_norm_tailProduct (ρ₀ : Zero191) (z : ℂ) :
    (∏' ρ : Zero190, if ρ ∈ ({ρ₀} : Finset Zero190) then 1 else
        ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖) =
      ‖tailProduct192 ρ₀ z‖ := by
  have hmult : Multipliable fun i : {ρ : Zero191 // ρ ≠ ρ₀} => weightedFactor191 z i := by
    have hne : Summable fun i : {ρ : Zero191 // ρ ≠ ρ₀} =>
        ‖weightedFactor191 z i - 1‖ :=
      (summable_norm_weightedFactor191_sub_one z).subtype (fun ρ : Zero191 => ρ ≠ ρ₀)
    have h := multipliable_one_add_of_summable
      (f := fun i : {ρ : Zero191 // ρ ≠ ρ₀} => weightedFactor191 z i - 1) hne
    simpa [add_sub_cancel] using h
  have hnorm : ‖tailProduct192 ρ₀ z‖ =
      ∏' i : {ρ : Zero191 // ρ ≠ ρ₀}, ‖weightedFactor191 z i‖ := hmult.norm_tprod
  rw [hnorm]
  have h1 : (∏' ρ : Zero190, if ρ ∈ ({ρ₀} : Finset Zero190) then 1 else
        ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖) =
      ∏' ρ : {ρ : Zero190 // ρ ∉ ({ρ₀} : Finset Zero190)},
        ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖ := by
    have hif : (∏' ρ : Zero190, if ρ ∈ ({ρ₀} : Finset Zero190) then 1 else
          ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖) =
        ∏' ρ : Zero190, ({ρ : Zero190 | ρ ∉ ({ρ₀} : Finset Zero190)}).mulIndicator
          (fun ρ => ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖) ρ := by
      apply tprod_congr
      intro ρ
      rw [Set.mulIndicator_apply]
      by_cases h : ρ ∈ ({ρ₀} : Finset Zero190)
      · rw [ite_eq_left h, ite_eq_right (by simpa using h)]
      · rw [ite_eq_right h, ite_eq_left (by simpa using h)]
    rw [hif, ← tprod_subtype (s := {ρ : Zero190 | ρ ∉ ({ρ₀} : Finset Zero190)})
      (f := fun ρ => ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖)]
    rfl
  rw [h1]
  refine (tprod_congr_subtype (f := fun ρ : Zero190 =>
      ‖((1 - z / (ρ : ℂ)) * Complex.exp (z / (ρ : ℂ))) ^ weight190 ρ‖)
    (P := fun ρ => ρ ∉ ({ρ₀} : Finset Zero190)) (Q := fun ρ => ρ ≠ ρ₀)
    (fun ρ => by simp)).trans ?_
  exact tprod_congr fun ρ => by simp only [weightedFactor191, canonicalFactor191]

/-- **Sharp tail lower bound at a zero (tier C, no distance factor).**

If every zero other than `ρ₀` has modulus at least `2‖ρ₀‖`, then

`‖tail(ρ₀)‖ ≥ exp (-C (T+2) log (T+2))`, `T = ‖ρ₀‖`,

with the explicit constant `tailExpConst194` of the sharp Phase 193 tail bound.

The factor at `ρ₀` is the distinguished one and is absent from the tail, so no
distance factor enters.  The separation hypothesis is a named input: it is the
middle-range distance obstruction, not available unconditionally. -/
theorem tailProduct192_lower_bound_sharp {ρ₀ : Zero191}
    (hsep : ∀ ρ : Zero191, ρ ≠ ρ₀ → 2 * ‖(ρ₀ : ℂ)‖ ≤ ‖(ρ : ℂ)‖) :
    Real.exp (-(tailExpConst194 * (‖(ρ₀ : ℂ)‖ + 2) * Real.log (‖(ρ₀ : ℂ)‖ + 2))) ≤
      ‖tailProduct192 ρ₀ (ρ₀ : ℂ)‖ := by
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hmain := exp_neg_tailExpConst194_le (ρ₀ : ℂ) ({ρ₀} : Finset Zero190) ‖(ρ₀ : ℂ)‖
    le_rfl
    (by
      intro ρ hρ
      rw [Finset.mem_singleton] at hρ
      subst hρ
      linarith)
    (by
      intro ρ hρ
      exact hsep ρ (by simpa using hρ))
  rwa [tprod_ite_singleton_eq_norm_tailProduct] at hmain

/-- **Sharpened lower bound for the local unit at its centre (tier C).**

Under separation from the other zeros,

`‖U(ρ₀)‖ ≥ (1/T)^{w₀} e^{w₀} exp (-C (T+2) log (T+2))`.

This improves Phase 199's `exp (-(15/2) T² K)` to `exp (-O (T log T))`. -/
theorem norm_localUnit192_self_ge_sharp {ρ₀ : Zero191}
    (hsep : ∀ ρ : Zero191, ρ ≠ ρ₀ → 2 * ‖(ρ₀ : ℂ)‖ ≤ ‖(ρ : ℂ)‖) :
    (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ * Real.exp ((weight190 ρ₀ : ℝ)) *
      Real.exp (-(tailExpConst194 * (‖(ρ₀ : ℂ)‖ + 2) * Real.log (‖(ρ₀ : ℂ)‖ + 2))) ≤
      ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ := by
  have hρ0 : (ρ₀ : ℂ) ≠ 0 := zero190_ne_zero ρ₀
  have htail := tailProduct192_lower_bound_sharp (ρ₀ := ρ₀) hsep
  have hfac : ‖(-(1 / (ρ₀ : ℂ)) * Complex.exp ((ρ₀ : ℂ) / (ρ₀ : ℂ))) ^ weight190 ρ₀‖ =
      (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ * Real.exp ((weight190 ρ₀ : ℝ)) := by
    rw [norm_localUnitFactor192, div_self hρ0, Complex.one_re, mul_one]
  have h1 : ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ =
      ‖(-(1 / (ρ₀ : ℂ)) * Complex.exp ((ρ₀ : ℂ) / (ρ₀ : ℂ))) ^ weight190 ρ₀‖ *
        ‖tailProduct192 ρ₀ (ρ₀ : ℂ)‖ := by
    rw [localUnit192, norm_mul]
  rw [h1, hfac]
  exact mul_le_mul_of_nonneg_left htail (by positivity)

/-- **Logarithmic form of the sharpened centre bound (tier C).**

`-w₀ log T + w₀ - C (T+2) log (T+2) ≤ log ‖U(ρ₀)‖`. -/
theorem log_norm_localUnit192_self_ge_sharp {ρ₀ : Zero191}
    (hsep : ∀ ρ : Zero191, ρ ≠ ρ₀ → 2 * ‖(ρ₀ : ℂ)‖ ≤ ‖(ρ : ℂ)‖) :
    -((weight190 ρ₀ : ℝ)) * Real.log ‖(ρ₀ : ℂ)‖ + (weight190 ρ₀ : ℝ)
        - tailExpConst194 * (‖(ρ₀ : ℂ)‖ + 2) * Real.log (‖(ρ₀ : ℂ)‖ + 2) ≤
      Real.log ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ := by
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hpos : 0 < ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ :=
    norm_pos_iff.mpr (localUnit192_ne_zero ρ₀)
  have h := norm_localUnit192_self_ge_sharp (ρ₀ := ρ₀) hsep
  have hApos : 0 < (1 / ‖(ρ₀ : ℂ)‖) ^ weight190 ρ₀ * Real.exp ((weight190 ρ₀ : ℝ)) *
      Real.exp (-(tailExpConst194 * (‖(ρ₀ : ℂ)‖ + 2) * Real.log (‖(ρ₀ : ℂ)‖ + 2))) := by
    positivity
  have hlog := Real.log_le_log hApos h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp, Real.log_exp, Real.log_div one_ne_zero hT.ne',
    Real.log_one] at hlog
  have hw : ((weight190 ρ₀ : ℝ)) * (0 - Real.log ‖(ρ₀ : ℂ)‖) =
      -((weight190 ρ₀ : ℝ)) * Real.log ‖(ρ₀ : ℂ)‖ := by ring
  linarith [hlog]

/-! ## 2. The affine upper bound for the local unit

`P_w = Ξ · e^{-az-b}` by Phase 194, so on a circle `‖P_w‖` is bounded by the
circle growth of `Ξ` (Phase 194, `O (r log r)`) times the linear factor
`e^{‖a‖ r + ‖b‖}`.  Dividing by `(z - ρ₀)^{w₀}` with `‖z - ρ₀‖ = R` gives the
bound for `U`. -/

/-- The constants of the affine factorization together with the circle growth
of `Ξ`: there are `a b : ℂ` and `A B : ℝ` with `1 ≤ A`, `0 ≤ B` such that

`‖P_w z‖ ≤ exp (A + B (r+7) log (r+7) + ‖a‖ r + ‖b‖)` for `‖z‖ = r ≥ 3`. -/
theorem exists_affine_xi_bound203 :
    ∃ a b : ℂ, ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧ ∀ r : ℝ, 3 ≤ r → ∀ z : ℂ, ‖z‖ = r →
      ‖riemannProductWeighted191 z‖ ≤
        Real.exp (A + B * (r + 7) * Real.log (r + 7) + ‖a‖ * r + ‖b‖) := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨A, B, hA, hB, hXi⟩ := exists_riemannXi181_bound_on_circle
  refine ⟨a, b, A, B, hA, hB, fun r hr z hz => ?_⟩
  have h := hXi r hr z hz
  have hnorm : ‖riemannProductWeighted191 z‖ =
      ‖riemannXi181 z‖ / Real.exp ((a * z + b).re) := by
    rw [hab z, norm_mul, Complex.norm_exp]
    field_simp
  rw [hnorm, div_eq_mul_inv, ← Real.exp_neg]
  have hlin : -((a * z + b).re) ≤ ‖a‖ * r + ‖b‖ := by
    have h1 : -((a * z + b).re) ≤ ‖a * z + b‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h2 : ‖a * z + b‖ ≤ ‖a‖ * r + ‖b‖ := by
      calc ‖a * z + b‖ ≤ ‖a * z‖ + ‖b‖ := norm_add_le _ _
        _ = ‖a‖ * r + ‖b‖ := by rw [norm_mul, hz]
    linarith
  calc ‖riemannXi181 z‖ * Real.exp (-((a * z + b).re))
      ≤ Real.exp (A + B * (r + 7) * Real.log (r + 7)) * Real.exp (‖a‖ * r + ‖b‖) :=
        mul_le_mul h (Real.exp_le_exp.mpr hlin) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (A + B * (r + 7) * Real.log (r + 7) + ‖a‖ * r + ‖b‖) := by
        rw [← Real.exp_add]
        ring_nf

/-- **Upper bound for the local unit on a Jensen circle (affine route).**

For `R > 0`, `3 + R ≤ T = ‖ρ₀‖` and `‖z - ρ₀‖ = R`,

`‖U z‖ ≤ exp (A + B (T+R+7) log (T+R+7) + ‖a‖ (T+R) + ‖b‖) / R^{w₀}`.

Compared with Phase 199's `exp ((15/2) (T+R)² K)` this is `exp (O (T log T))`
for fixed `R`. -/
theorem norm_localUnit192_le_affine {a b : ℂ} {A B : ℝ} (hB0 : 0 ≤ B)
    (hbound : ∀ r : ℝ, 3 ≤ r → ∀ z : ℂ, ‖z‖ = r →
      ‖riemannProductWeighted191 z‖ ≤
        Real.exp (A + B * (r + 7) * Real.log (r + 7) + ‖a‖ * r + ‖b‖))
    {ρ₀ : Zero191} {R : ℝ} (hR : 0 < R) (hTR : 3 + R ≤ ‖(ρ₀ : ℂ)‖) {z : ℂ}
    (hz : ‖z - (ρ₀ : ℂ)‖ = R) :
    ‖localUnit192 ρ₀ z‖ ≤
      Real.exp (A + B * (‖(ρ₀ : ℂ)‖ + R + 7) * Real.log (‖(ρ₀ : ℂ)‖ + R + 7) +
        ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖) / R ^ weight190 ρ₀ := by
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hzn : ‖z‖ ≤ ‖(ρ₀ : ℂ)‖ + R := by
    calc ‖z‖ = ‖(ρ₀ : ℂ) + (z - (ρ₀ : ℂ))‖ := by rw [add_sub_cancel]
      _ ≤ ‖(ρ₀ : ℂ)‖ + ‖z - (ρ₀ : ℂ)‖ := norm_add_le _ _
      _ = ‖(ρ₀ : ℂ)‖ + R := by rw [hz]
  have hz3 : 3 ≤ ‖z‖ := by
    have h1 : ‖(ρ₀ : ℂ)‖ - ‖z‖ ≤ R := by
      have h := norm_sub_norm_le (ρ₀ : ℂ) z
      rw [show (ρ₀ : ℂ) - z = -(z - (ρ₀ : ℂ)) by ring, norm_neg, hz] at h
      exact h
    linarith
  have hP := hbound ‖z‖ hz3 z rfl
  have hU : ‖localUnit192 ρ₀ z‖ = ‖riemannProductWeighted191 z‖ / R ^ weight190 ρ₀ := by
    have hfac := riemannProductWeighted191_eq_pow_mul_localUnit ρ₀ z
    have h := congrArg norm hfac
    rw [norm_mul, norm_pow, hz] at h
    rw [h, mul_comm (R ^ weight190 ρ₀) ‖localUnit192 ρ₀ z‖,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hR.ne')]
  rw [hU]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine hP.trans ?_
  have hTR' : ‖z‖ + 7 ≤ ‖(ρ₀ : ℂ)‖ + R + 7 := by linarith
  have hlog : Real.log (‖z‖ + 7) ≤ Real.log (‖(ρ₀ : ℂ)‖ + R + 7) :=
    Real.log_le_log (by linarith) hTR'
  have h1 : B * (‖z‖ + 7) * Real.log (‖z‖ + 7) ≤
      B * (‖(ρ₀ : ℂ)‖ + R + 7) * Real.log (‖(ρ₀ : ℂ)‖ + R + 7) := by
    have h7 : (0 : ℝ) ≤ ‖z‖ + 7 := by positivity
    have h7' : (0 : ℝ) ≤ Real.log (‖z‖ + 7) := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul hTR' hlog h7' (by linarith : (0 : ℝ) ≤ ‖(ρ₀ : ℂ)‖ + R + 7)]
  have h2 : ‖a‖ * ‖z‖ + ‖b‖ ≤ ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖ := by
    have ha : (0 : ℝ) ≤ ‖a‖ := norm_nonneg a
    nlinarith
  apply Real.exp_le_exp.mpr
  linarith

/-! ## 3. Jensen on the local unit: the exact optimized bound

The two analytic bounds above are now fed to Jensen's inequality
(`jensen_localUnit192`).  With `T = ‖ρ₀‖`, `h = R/2` the radius of the disc and
`w₀ = weight ρ₀`, the numerator of the Jensen bound is

`N(R) = A + B (T+R+7) log (T+R+7) + ‖a‖ (T+R) + ‖b‖ + w₀ log (1/R)`

`      + w₀ log T - w₀ + tailExpConst194 (T+2) log (T+2)`.

The two arithmetic lemmas `jensenScale203_lower` / `jensenScale203_upper` sandwich
`N(R)/log (R/h)` uniformly in `R`: the height term `T log T` (and `w₀ log T`)
survives every choice of the Jensen radius. -/

/-- The numerator `N(R)` of the sharpened Jensen bound at radius `R`. -/
noncomputable def jensenNum203 (a b : ℂ) (A B : ℝ) (ρ₀ : Zero191) (R : ℝ) : ℝ :=
  A + B * (‖(ρ₀ : ℂ)‖ + R + 7) * Real.log (‖(ρ₀ : ℂ)‖ + R + 7) +
    ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖ + (weight190 ρ₀ : ℝ) * Real.log (1 / R) +
    (weight190 ρ₀ : ℝ) * Real.log ‖(ρ₀ : ℂ)‖ - (weight190 ρ₀ : ℝ) +
    tailExpConst194 * (‖(ρ₀ : ℂ)‖ + 2) * Real.log (‖(ρ₀ : ℂ)‖ + 2)

/-- The height-dependent part of `jensenNum203`, at the lower radius `R = 0`. -/
noncomputable def jensenModel203 (a b : ℂ) (A B : ℝ) (ρ₀ : Zero191) : ℝ :=
  A + B * (‖(ρ₀ : ℂ)‖ + 7) * Real.log (‖(ρ₀ : ℂ)‖ + 7) + ‖a‖ * ‖(ρ₀ : ℂ)‖ + ‖b‖ +
    (weight190 ρ₀ : ℝ) * Real.log ‖(ρ₀ : ℂ)‖ - (weight190 ρ₀ : ℝ) +
    tailExpConst194 * (‖(ρ₀ : ℂ)‖ + 2) * Real.log (‖(ρ₀ : ℂ)‖ + 2)

/-- **The sharpened local count from affine growth and the sharp tail (tier A/B).**

Let `ρ₀` be a nontrivial zero, `0 < R ≤ 1`, `3 + R ≤ ‖ρ₀‖`, and suppose the
circle bound `‖P_w z‖ ≤ exp (A + B (r+7) log (r+7) + ‖a‖ r + ‖b‖)` holds for
`‖z‖ = r ≥ 3` (`B ≥ 0`), and that the other zeros have modulus at least
`2‖ρ₀‖`.  Then

`count (ρ₀, R/2) ≤ w₀ + N(R) / log 2`.

This is the exact Jensen bound of the sharpened route: for every admissible
radius `R`, and with error `O (T log T)` instead of the `O (T² K)` of Phase 199. -/
theorem localCount203_sharp {a b : ℂ} {A B : ℝ} (hA : 1 ≤ A) (hB0 : 0 ≤ B)
    (hbound : ∀ r : ℝ, 3 ≤ r → ∀ z : ℂ, ‖z‖ = r →
      ‖riemannProductWeighted191 z‖ ≤
        Real.exp (A + B * (r + 7) * Real.log (r + 7) + ‖a‖ * r + ‖b‖))
    {ρ₀ : Zero191} {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hTR : 3 + R ≤ ‖(ρ₀ : ℂ)‖)
    (hsep : ∀ ρ : Zero191, ρ ≠ ρ₀ → 2 * ‖(ρ₀ : ℂ)‖ ≤ ‖(ρ : ℂ)‖) :
    (localZeroCount182 (ρ₀ : ℂ) (R / 2) : ℝ) ≤
      (weight190 ρ₀ : ℝ) + jensenNum203 a b A B ρ₀ R / Real.log 2 := by
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw0 : (0 : ℝ) ≤ (weight190 ρ₀ : ℝ) := by positivity
  have hRM1 : R ^ weight190 ρ₀ ≤ 1 := pow_le_one₀ hR.le hR1
  have hE1 : 1 ≤ Real.exp (A + B * (‖(ρ₀ : ℂ)‖ + R + 7) * Real.log (‖(ρ₀ : ℂ)‖ + R + 7) +
        ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖) := by
    apply Real.one_le_exp
    have h1 : (0 : ℝ) ≤ B * (‖(ρ₀ : ℂ)‖ + R + 7) * Real.log (‖(ρ₀ : ℂ)‖ + R + 7) :=
      mul_nonneg (mul_nonneg hB0 (by positivity)) (Real.log_nonneg (by linarith))
    have h2 : (0 : ℝ) ≤ ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) :=
      mul_nonneg (norm_nonneg a) (by linarith)
    have h3 : (0 : ℝ) ≤ ‖b‖ := norm_nonneg b
    nlinarith
  have hM1 : 1 ≤ Real.exp (A + B * (‖(ρ₀ : ℂ)‖ + R + 7) * Real.log (‖(ρ₀ : ℂ)‖ + R + 7) +
        ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖) / R ^ weight190 ρ₀ := by
    rw [le_div_iff₀ (pow_pos hR _)]
    simpa using hRM1.trans hE1
  have hbound' : ∀ z ∈ Metric.sphere (ρ₀ : ℂ) R,
      ‖localUnit192 ρ₀ z‖ ≤ Real.exp (A + B * (‖(ρ₀ : ℂ)‖ + R + 7) *
          Real.log (‖(ρ₀ : ℂ)‖ + R + 7) + ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖) /
        R ^ weight190 ρ₀ := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    exact norm_localUnit192_le_affine hB0 hbound hR hTR hz
  have hjensen := jensen_localUnit192 (ρ₀ := ρ₀) (r := R / 2) (R := R)
    (M := Real.exp (A + B * (‖(ρ₀ : ℂ)‖ + R + 7) * Real.log (‖(ρ₀ : ℂ)‖ + R + 7) +
      ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖) / R ^ weight190 ρ₀)
    (by linarith) (by linarith) hM1 hbound'
  have hRR : R / (R / 2) = 2 := by field_simp
  rw [hRR] at hjensen
  have hlogM : Real.log (Real.exp (A + B * (‖(ρ₀ : ℂ)‖ + R + 7) *
        Real.log (‖(ρ₀ : ℂ)‖ + R + 7) + ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖) /
        R ^ weight190 ρ₀) =
      A + B * (‖(ρ₀ : ℂ)‖ + R + 7) * Real.log (‖(ρ₀ : ℂ)‖ + R + 7) +
        ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖ - (weight190 ρ₀ : ℝ) * Real.log R := by
    rw [Real.log_div (Real.exp_ne_zero _) (pow_ne_zero _ hR.ne'), Real.log_exp,
      Real.log_pow]
  have hlogU : -((weight190 ρ₀ : ℝ)) * Real.log ‖(ρ₀ : ℂ)‖ + (weight190 ρ₀ : ℝ)
      - tailExpConst194 * (‖(ρ₀ : ℂ)‖ + 2) * Real.log (‖(ρ₀ : ℂ)‖ + 2) ≤
      Real.log ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ := log_norm_localUnit192_self_ge_sharp hsep
  have hlogUpos : 0 < ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ :=
    norm_pos_iff.mpr (localUnit192_ne_zero ρ₀)
  have hlogdiv : Real.log (Real.exp (A + B * (‖(ρ₀ : ℂ)‖ + R + 7) *
        Real.log (‖(ρ₀ : ℂ)‖ + R + 7) + ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖) /
        R ^ weight190 ρ₀ / ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖) =
      Real.log (Real.exp (A + B * (‖(ρ₀ : ℂ)‖ + R + 7) *
        Real.log (‖(ρ₀ : ℂ)‖ + R + 7) + ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖) /
        R ^ weight190 ρ₀) - Real.log ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ :=
    Real.log_div (div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ hR.ne')) hlogUpos.ne'
  have hcount := localZeroCount182_eq_weight_add_divisor_localUnit ρ₀
    (by linarith : (0 : ℝ) < R / 2)
  have hnum : Real.log (Real.exp (A + B * (‖(ρ₀ : ℂ)‖ + R + 7) *
        Real.log (‖(ρ₀ : ℂ)‖ + R + 7) + ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) + ‖b‖) /
        R ^ weight190 ρ₀) - Real.log ‖localUnit192 ρ₀ (ρ₀ : ℂ)‖ ≤
      jensenNum203 a b A B ρ₀ R := by
    rw [hlogM]
    unfold jensenNum203
    rw [show (weight190 ρ₀ : ℝ) * Real.log (1 / R) =
        -((weight190 ρ₀ : ℝ) * Real.log R) by
      rw [one_div, Real.log_inv]
      ring]
    linarith
  rw [hcount]
  push_cast
  have h1 : ((∑ᶠ u, MeromorphicOn.divisor (localUnit192 ρ₀)
      (Metric.closedBall (ρ₀ : ℂ) (R / 2)) u : ℤ) : ℝ) ≤
      jensenNum203 a b A B ρ₀ R / Real.log 2 := by
    refine hjensen.trans ?_
    rw [hlogdiv]
    exact div_le_div_of_nonneg_right hnum hlog2.le
  linarith

/-- **Lower sandwich for the `R`-optimized Jensen bound.**

For `N(R) = c₀ + c₁ R + w log (1/R)` with `c₀, c₁, w ≥ 0` and `0 < h < R ≤ 1`,

`h (c₀ + c₁) ≤ N(R) / log (R/h)`.

The height term `c₀` is not improved by any choice of `R`: the denominator
`log (R/h) ≤ R/h` at most cancels one power of `R`. -/
theorem jensenScale203_lower {c0 c1 w h R : ℝ} (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hw : 0 ≤ w) (hh : 0 < h) (hhR : h < R) (hR1 : R ≤ 1) :
    h * (c0 + c1) ≤ (c0 + c1 * R + w * Real.log (1 / R)) / Real.log (R / h) := by
  have hR : 0 < R := hh.trans hhR
  have hratio : 1 < R / h := by
    rw [lt_div_iff₀ hh]
    linarith
  have hlogpos : 0 < Real.log (R / h) := Real.log_pos hratio
  have hlogle : Real.log (R / h) ≤ R / h :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlogone : 0 ≤ Real.log (1 / R) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hR]
    linarith
  have hnum0 : 0 ≤ c0 + c1 * R + w * Real.log (1 / R) := by
    have := mul_nonneg hc1 hR.le
    have := mul_nonneg hw hlogone
    linarith
  rw [le_div_iff₀ hlogpos]
  have hstep1 : h * (c0 + c1) * Real.log (R / h) ≤ h * (c0 + c1) * (R / h) := by
    apply mul_le_mul_of_nonneg_left hlogle
    positivity
  have hstep2 : h * (c0 + c1) * (R / h) = (c0 + c1) * R := by
    field_simp
  have hstep3 : (c0 + c1) * R ≤ c0 + c1 * R + w * Real.log (1 / R) := by
    have h1 : c0 * R ≤ c0 := by nlinarith
    have h2 : 0 ≤ w * Real.log (1 / R) := mul_nonneg hw hlogone
    nlinarith
  linarith

/-- **Upper sandwich: the value at `R = e h`.**  When `e h ≤ 1`,

`N(e h) / log e ≤ c₀ + c₁ e h + w log (1/h)`.

Together with `jensenScale203_lower` this pins the exact `R`-optimum to the
window `[h (c₀+c₁), c₀ + c₁ e h + w log (1/h)]`. -/
theorem jensenScale203_upper {c0 c1 w h : ℝ} (hw : 0 ≤ w) (hh : 0 < h)
    (_heh : Real.exp 1 * h ≤ 1) :
    (c0 + c1 * (Real.exp 1 * h) + w * Real.log (1 / (Real.exp 1 * h))) /
        Real.log ((Real.exp 1 * h) / h) ≤
      c0 + c1 * (Real.exp 1 * h) + w * Real.log (1 / h) := by
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have harg : (Real.exp 1 * h) / h = Real.exp 1 := by field_simp
  rw [harg, Real.log_exp, div_one]
  have hlog : Real.log (1 / (Real.exp 1 * h)) = Real.log (1 / h) - 1 := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul he.ne' hh.ne',
      Real.log_exp]
    ring
  rw [hlog]
  have hmono : w * (Real.log (1 / h) - 1) ≤ w * Real.log (1 / h) := by
    have : Real.log (1 / h) - 1 ≤ Real.log (1 / h) := by linarith
    exact mul_le_mul_of_nonneg_left this hw
  linarith

/-- `jensenNum203` dominates the linear lower model: for `R ≤ 1` and `T ≥ 3`,

`A + B (T+7) log (T+7) + ‖a‖ T + ‖b‖ + w₀ log T - w₀ + C (T+2) log (T+2) + ‖a‖ R + w₀ log (1/R)
 ≤ jensenNum203 a b A B ρ₀ R`. -/
theorem jensenNum203_ge {a b : ℂ} {A B : ℝ} (hB0 : 0 ≤ B) {ρ₀ : Zero191} {R : ℝ}
    (hR : 0 < R) (_hR1 : R ≤ 1) :
    A + B * (‖(ρ₀ : ℂ)‖ + 7) * Real.log (‖(ρ₀ : ℂ)‖ + 7) + ‖a‖ * ‖(ρ₀ : ℂ)‖ + ‖b‖ +
        (weight190 ρ₀ : ℝ) * Real.log ‖(ρ₀ : ℂ)‖ - (weight190 ρ₀ : ℝ) +
        tailExpConst194 * (‖(ρ₀ : ℂ)‖ + 2) * Real.log (‖(ρ₀ : ℂ)‖ + 2) + ‖a‖ * R +
        (weight190 ρ₀ : ℝ) * Real.log (1 / R) ≤ jensenNum203 a b A B ρ₀ R := by
  unfold jensenNum203
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hlogmono : Real.log (‖(ρ₀ : ℂ)‖ + 7) ≤ Real.log (‖(ρ₀ : ℂ)‖ + R + 7) :=
    Real.log_le_log (by linarith) (by linarith)
  have h1 : B * (‖(ρ₀ : ℂ)‖ + 7) * Real.log (‖(ρ₀ : ℂ)‖ + 7) ≤
      B * (‖(ρ₀ : ℂ)‖ + R + 7) * Real.log (‖(ρ₀ : ℂ)‖ + R + 7) := by
    have h7 : (0 : ℝ) ≤ ‖(ρ₀ : ℂ)‖ + 7 := by positivity
    have h7' : (0 : ℝ) ≤ Real.log (‖(ρ₀ : ℂ)‖ + 7) := Real.log_nonneg (by linarith)
    have hTR : ‖(ρ₀ : ℂ)‖ + 7 ≤ ‖(ρ₀ : ℂ)‖ + R + 7 := by linarith
    nlinarith [mul_le_mul hTR hlogmono h7' (by linarith : (0 : ℝ) ≤ ‖(ρ₀ : ℂ)‖ + R + 7)]
  have h2 : ‖a‖ * ‖(ρ₀ : ℂ)‖ ≤ ‖a‖ * (‖(ρ₀ : ℂ)‖ + R) := by
    have := norm_nonneg a
    nlinarith
  linarith

/-- **The `R`-optimized sharpened bound is still linear in the height (tier A).**

For every Jensen radius `R` with `h < R ≤ 1` (and `T ≥ 3`), the sharpened Jensen
bound dominates `h · log T`:

`h * log T ≤ N(R) / log (R/h)`.

Indeed the factor `w₀ ≥ 1` alone contributes `w₀ log T - w₀ ≥ log T - 1 ≥ log T / 2`,
and `A ≥ 1`, so the numerator is at least `log T`. -/
theorem jensenNum203_ge_log {a b : ℂ} {A B : ℝ} (hB0 : 0 ≤ B) (hA : 1 ≤ A)
    {ρ₀ : Zero191} {h R : ℝ} (hh : 0 < h) (hhR : h < R) (hR1 : R ≤ 1)
    (hT3 : 3 ≤ ‖(ρ₀ : ℂ)‖) :
    h * Real.log ‖(ρ₀ : ℂ)‖ ≤ jensenNum203 a b A B ρ₀ R / Real.log (R / h) := by
  have hR : 0 < R := hh.trans hhR
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hT1 : 1 ≤ Real.log ‖(ρ₀ : ℂ)‖ := by
    rw [Real.le_log_iff_exp_le hT]
    linarith [Real.exp_one_lt_three]
  have hw1 : (1 : ℝ) ≤ (weight190 ρ₀ : ℝ) := by exact_mod_cast one_le_weight190 ρ₀
  have hc0 : 0 ≤ jensenModel203 a b A B ρ₀ := by
    unfold jensenModel203
    have h1 : (0 : ℝ) ≤ B * (‖(ρ₀ : ℂ)‖ + 7) * Real.log (‖(ρ₀ : ℂ)‖ + 7) :=
      mul_nonneg (mul_nonneg hB0 (by positivity)) (Real.log_nonneg (by linarith))
    have h2 : (0 : ℝ) ≤ ‖a‖ * ‖(ρ₀ : ℂ)‖ := mul_nonneg (norm_nonneg a) hT.le
    have h3 : (0 : ℝ) ≤ ‖b‖ := norm_nonneg b
    have h4 : (0 : ℝ) ≤ (weight190 ρ₀ : ℝ) * Real.log ‖(ρ₀ : ℂ)‖ :=
      mul_nonneg (by positivity) (by linarith)
    have h5 : (weight190 ρ₀ : ℝ) ≤ (weight190 ρ₀ : ℝ) * Real.log ‖(ρ₀ : ℂ)‖ := by
      nlinarith
    have h6 : (0 : ℝ) ≤ tailExpConst194 * (‖(ρ₀ : ℂ)‖ + 2) * Real.log (‖(ρ₀ : ℂ)‖ + 2) :=
      mul_nonneg (mul_nonneg tailExpConst194_nonneg (by linarith))
        (Real.log_nonneg (by linarith))
    linarith
  have hc1 : 0 ≤ ‖a‖ := norm_nonneg a
  have hmodel := jensenScale203_lower (c0 := jensenModel203 a b A B ρ₀)
    (c1 := ‖a‖) (w := (weight190 ρ₀ : ℝ)) hc0 hc1 (by positivity) hh hhR hR1
  have hc0log : Real.log ‖(ρ₀ : ℂ)‖ ≤ jensenModel203 a b A B ρ₀ + ‖a‖ := by
    have h7 : Real.log ‖(ρ₀ : ℂ)‖ ≤
        (weight190 ρ₀ : ℝ) * Real.log ‖(ρ₀ : ℂ)‖ - (weight190 ρ₀ : ℝ) + A := by
      have h1 : (0 : ℝ) ≤ ((weight190 ρ₀ : ℝ) - 1) * (Real.log ‖(ρ₀ : ℂ)‖ - 1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have h1 : (0 : ℝ) ≤ B * (‖(ρ₀ : ℂ)‖ + 7) * Real.log (‖(ρ₀ : ℂ)‖ + 7) :=
      mul_nonneg (mul_nonneg hB0 (by positivity)) (Real.log_nonneg (by linarith))
    have h2 : (0 : ℝ) ≤ ‖a‖ * ‖(ρ₀ : ℂ)‖ := mul_nonneg (norm_nonneg a) hT.le
    have h3 : (0 : ℝ) ≤ ‖b‖ := norm_nonneg b
    have h4 : (0 : ℝ) ≤ ‖a‖ := norm_nonneg a
    have h6 : (0 : ℝ) ≤ tailExpConst194 * (‖(ρ₀ : ℂ)‖ + 2) * Real.log (‖(ρ₀ : ℂ)‖ + 2) :=
      mul_nonneg (mul_nonneg tailExpConst194_nonneg (by linarith))
        (Real.log_nonneg (by linarith))
    unfold jensenModel203
    linarith
  exact (mul_le_mul_of_nonneg_left hc0log hh.le).trans
    (hmodel.trans (div_le_div_of_nonneg_right (jensenNum203_ge hB0 hR hR1)
      (Real.log_nonneg ((one_le_div hh).mpr hhR.le))))

/-- **Verdict (tier A): the sharpened Jensen bound still cannot reach the
`h log T` target.**  For every admissible radius `R` (`h < R ≤ 1`) and every
constant `C' < 1/2`, the sharpened Jensen bound exceeds `C' h log (|Im ρ₀| + h + 2)`,
the error budget of `LocalZeroCountHyp184`:

`C' h log (|Im ρ₀| + h + 2) < N(R) / log (R/h)`.

So no choice of the Jensen radius, and no constant below `1/2`, can extract the
named input from this route: the obstruction is the factor `log T` in the
numerator, not the radius. -/
theorem not_localForm203 {a b : ℂ} {A B : ℝ} (hB0 : 0 ≤ B) (hA : 1 ≤ A)
    {ρ₀ : Zero191} {h R C' : ℝ} (hC' : C' < 1 / 2) (hh : 0 < h) (hhR : h < R)
    (hR1 : R ≤ 1) (hT3 : 3 ≤ ‖(ρ₀ : ℂ)‖) :
    C' * h * Real.log (|(ρ₀ : ℂ).im| + h + 2) <
      jensenNum203 a b A B ρ₀ R / Real.log (R / h) := by
  have hT : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  have hTlog : 1 ≤ Real.log ‖(ρ₀ : ℂ)‖ := by
    rw [Real.le_log_iff_exp_le hT]
    linarith [Real.exp_one_lt_three]
  have him : |(ρ₀ : ℂ).im| ≤ ‖(ρ₀ : ℂ)‖ := Complex.abs_im_le_norm _
  have harg2 : |(ρ₀ : ℂ).im| + h + 2 ≤ 2 * ‖(ρ₀ : ℂ)‖ := by
    have : h ≤ 1 := by linarith
    nlinarith
  have hlogarg : Real.log (|(ρ₀ : ℂ).im| + h + 2) ≤ 2 * Real.log ‖(ρ₀ : ℂ)‖ := by
    have h0 : (0 : ℝ) < |(ρ₀ : ℂ).im| + h + 2 := by positivity
    have h1 : Real.log (|(ρ₀ : ℂ).im| + h + 2) ≤ Real.log (2 * ‖(ρ₀ : ℂ)‖) :=
      Real.log_le_log h0 harg2
    rw [Real.log_mul (by norm_num) hT.ne'] at h1
    have h2 : Real.log 2 ≤ Real.log ‖(ρ₀ : ℂ)‖ :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogpos : 0 < Real.log ‖(ρ₀ : ℂ)‖ := by linarith
  have hmain := jensenNum203_ge_log (a := a) (b := b) (ρ₀ := ρ₀) hB0 hA hh hhR hR1 hT3
  by_cases hC'nonneg : 0 ≤ C'
  · have hstep : C' * h * Real.log (|(ρ₀ : ℂ).im| + h + 2) < h * Real.log ‖(ρ₀ : ℂ)‖ := by
      have h1 : C' * h * (2 * Real.log ‖(ρ₀ : ℂ)‖) <
          (1 / 2) * h * (2 * Real.log ‖(ρ₀ : ℂ)‖) := by
        have hpos : (0 : ℝ) < h * (2 * Real.log ‖(ρ₀ : ℂ)‖) := by
          have h2 : (0 : ℝ) < 2 * Real.log ‖(ρ₀ : ℂ)‖ := by linarith
          exact mul_pos hh h2
        have hlt := mul_lt_mul_of_pos_right hC' hpos
        calc C' * h * (2 * Real.log ‖(ρ₀ : ℂ)‖) =
              C' * (h * (2 * Real.log ‖(ρ₀ : ℂ)‖)) := by ring
          _ < (1 / 2) * (h * (2 * Real.log ‖(ρ₀ : ℂ)‖)) := hlt
          _ = (1 / 2) * h * (2 * Real.log ‖(ρ₀ : ℂ)‖) := by ring
      have h2 : C' * h * Real.log (|(ρ₀ : ℂ).im| + h + 2) ≤
          C' * h * (2 * Real.log ‖(ρ₀ : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hlogarg (mul_nonneg hC'nonneg hh.le)
      linarith
    exact hstep.trans_le hmain
  · have h1 : C' * h * Real.log (|(ρ₀ : ℂ).im| + h + 2) < 0 := by
      have h0 : (0 : ℝ) < h * Real.log (|(ρ₀ : ℂ).im| + h + 2) := by
        have h1 : 0 < Real.log (|(ρ₀ : ℂ).im| + h + 2) := by
          apply Real.log_pos
          have : (0 : ℝ) ≤ |(ρ₀ : ℂ).im| := abs_nonneg _
          linarith
        exact mul_pos hh h1
      nlinarith
    have h2 : 0 < h * Real.log ‖(ρ₀ : ℂ)‖ := mul_pos hh hlogpos
    linarith

/-- **The centre separation used by Phase 199 over all zeros is unsatisfiable.**
At `ρ = ρ₀` the condition `2‖ρ₀‖ ≤ ‖ρ‖` reads `2‖ρ₀‖ ≤ ‖ρ₀‖`.  The sharpened
bound only imposes separation on the *other* zeros, which is exactly what the
tail product needs (the factor at `ρ₀` is the distinguished one). -/
theorem not_forall_two_mul_norm_le191 (ρ₀ : Zero191) :
    ¬ ∀ ρ : Zero191, 2 * ‖(ρ₀ : ℂ)‖ ≤ ‖(ρ : ℂ)‖ := by
  intro h
  have h1 := h ρ₀
  have h2 : (0 : ℝ) < ‖(ρ₀ : ℂ)‖ := zero190_norm_pos ρ₀
  linarith

/-- **The sharpened local count with the affine constants extracted (tier B/A).**

There are `a b : ℂ` and `A B : ℝ` with `1 ≤ A`, `0 ≤ B` such that for every zero
`ρ₀`, every `0 < R ≤ 1` with `3 + R ≤ ‖ρ₀‖`, and every separation of the other
zeros (`2‖ρ₀‖ ≤ ‖ρ‖`),

`count (ρ₀, R/2) ≤ w₀ + N(R) / log 2`.

This is `localCount203_sharp` fed by the affine factorization of Phase 194 and
the circle growth of `Ξ`. -/
theorem localCount203_sharp_exists {ρ₀ : Zero191} {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hTR : 3 + R ≤ ‖(ρ₀ : ℂ)‖)
    (hsep : ∀ ρ : Zero191, ρ ≠ ρ₀ → 2 * ‖(ρ₀ : ℂ)‖ ≤ ‖(ρ : ℂ)‖) :
    ∃ a b : ℂ, ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
      (localZeroCount182 (ρ₀ : ℂ) (R / 2) : ℝ) ≤
        (weight190 ρ₀ : ℝ) + jensenNum203 a b A B ρ₀ R / Real.log 2 := by
  obtain ⟨a, b, A, B, hA, hB, hbound⟩ := exists_affine_xi_bound203
  exact ⟨a, b, A, B, hA, hB, localCount203_sharp hA hB hbound hR hR1 hTR hsep⟩

end

end ProofGen.Erdos479
