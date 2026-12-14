module

public import ProofGen.Erdos479.Phase231EtaHalf
public import ProofGen.Erdos479.Phase205Trig

/-!
# Erdős Problem 479: Phase 232 — `PartialReHalf231` on `|t| ≤ 2`

## Outcome (Tier A)

`PartialReHalf231` is **proved** (`partialReHalf232`), hence
`‖η(1/2+it)‖ ≥ 1/10` for `|t| ≤ 2` unconditionally (`eta_half_lower232`,
Phase 231's conditional headline with its hypothesis discharged).

## Strategy

Write `F_t(x) = x^{-1/2} cos(t log x)` for `x ≥ 1`, so by Phase 231
(`etaPair_half_re231`) the real part of the `2048`-pair partial sum at
`s = 1/2 + it` is `S = ∑_{k<2048} (F(2k+1) - F(2k+2))` (`re_etaPair_eq232`,
`sum_re_eq232`, using the FTC `∫ g_t = F(u) - F(v)` for `g_t = -F_t'`).

Pairing with the complementary gaps `F(2k+2) - F(2k+3)` gives the exact
identity (`pair_identity232`)
`2S = (F(1) - F(4097)) + ∑_{k<2048} D_{2k+1}`, where
`D_a = F(a) - 2F(a+1) + F(a+2)` is a second difference.

* **Tail** (`tail_D_abs_sum_le232`): `|∑_{k<2046} D_{2k+5}| ≤ 7/20` via
  `|D_a| ≤ (21/4) a^{-5/2}` (mean-value bound for `g_t`, whose derivative
  is `x^{-5/2}((t²-3/4)cos(t log x) - 2t sin(t log x))`) and the telescoping
  comparison `3a^{-5/2} ≤ (a-2)^{-3/2} - a^{-3/2}`.
* **Initial terms** (`Dsum232_lower`): `D_1 + D_3 ≥ -15/64`. With
  `θ = t log 2`, `D_1 + D_3 = 2 - √2 cos θ - 2cos²θ + (2/√3)cos(t log 3)
  + (1/√5)cos(t log 5)` (`Dsum232_eq`, `-cos 2θ = 1 - 2cos²θ`). Since
  `0 ≤ t ≤ 2` gives `θ² ≤ 2`, `t log 3 ≤ (8/5)θ` and `t log 5 ≤ (7/3)θ`,
  Taylor bounds for `cos` (order 4 above, order 6 below: `cos_upper232`,
  `cos_lower232`, `taylor6_mixed232`) reduce the claim to a polynomial
  inequality in `θ`, closed by `nlinarith`.

Since `F(1) = 1` and `|F(4097)| ≤ 1/64`, this gives
`2S ≥ 63/64 - 15/64 - 7/20 = 2/5`, i.e. `S ≥ 1/5`.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. The real function `F_t(x) = x^{-1/2} cos(t log x)` and its derivatives -/

/-- `F_t(x) = x^{-1/2} cos(t log x)`. -/
def fHalf232 (t x : ℝ) : ℝ :=
  x ^ (-(1 / 2 : ℝ)) * Real.cos (t * Real.log x)

/-- `g_t(x) = x^{-3/2} ((1/2) cos(t log x) + t sin(t log x)) = -F_t'(x)`. -/
def gHalf232 (t x : ℝ) : ℝ :=
  x ^ (-(3 / 2 : ℝ)) * ((1 / 2) * Real.cos (t * Real.log x) +
    t * Real.sin (t * Real.log x))

/-- The derivative of `g_t`: `x^{-5/2} ((t²-3/4) cos(t log x) - 2t sin(t log x))`. -/
def gDeriv232 (t x : ℝ) : ℝ :=
  x ^ (-(5 / 2 : ℝ)) * ((t ^ 2 - 3 / 4) * Real.cos (t * Real.log x) -
    2 * t * Real.sin (t * Real.log x))

/-- `F_t` at a natural argument. -/
def Fnat232 (t : ℝ) (n : ℕ) : ℝ := fHalf232 t (n : ℝ)

/-- The second difference `F(a) - 2F(a+1) + F(a+2)` at a natural `a`. -/
def Dnat232 (t : ℝ) (n : ℕ) : ℝ :=
  Fnat232 t n - 2 * Fnat232 t (n + 1) + Fnat232 t (n + 2)

/-- The two initial second differences `D_1 + D_3`. -/
def Dsum232 (t : ℝ) : ℝ := Dnat232 t 1 + Dnat232 t 3

/-- Relation `x^{-1/2} = x^{-3/2} · x` for `x > 0`. -/
theorem rpow_neg_half_eq232 {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ)) * x := by
  calc x ^ (-(1 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ) + 1) := by
        rw [show (-(1 / 2 : ℝ)) = -(3 / 2 : ℝ) + 1 by norm_num]
    _ = x ^ (-(3 / 2 : ℝ)) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
    _ = x ^ (-(3 / 2 : ℝ)) * x := by rw [Real.rpow_one]

/-- Relation `x^{-3/2} = x^{-5/2} · x` for `x > 0`. -/
theorem rpow_neg_three_half_eq232 {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = x ^ (-(5 / 2 : ℝ)) * x := by
  calc x ^ (-(3 / 2 : ℝ)) = x ^ (-(5 / 2 : ℝ) + 1) := by
        rw [show (-(3 / 2 : ℝ)) = -(5 / 2 : ℝ) + 1 by norm_num]
    _ = x ^ (-(5 / 2 : ℝ)) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
    _ = x ^ (-(5 / 2 : ℝ)) * x := by rw [Real.rpow_one]

/-- **Derivative of `F_t`:** `F_t'(x) = -g_t(x)` for `x > 0`. -/
theorem hasDerivAt_fHalf232 {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (fHalf232 t) (-(gHalf232 t x)) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hr : HasDerivAt (fun y : ℝ => y ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hxne)
  have hlog : HasDerivAt (fun y : ℝ => t * Real.log y) (t / x) x := by
    have h := (Real.hasDerivAt_log hxne).const_mul t
    simpa [div_eq_mul_inv] using h
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (t * Real.log y))
      (-Real.sin (t * Real.log x) * (t / x)) x := by
    have h := (Real.hasDerivAt_cos (t * Real.log x)).comp x hlog
    convert h using 1
    ext y
    simp
  have hmul := hr.mul hcos
  unfold fHalf232
  convert hmul using 1
  rw [rpow_neg_half_eq232 hx]
  simp only [gHalf232]
  have he : (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [he]
  field_simp
  ring

/-- **Derivative of `g_t`:** `g_t'(x) = x^{-5/2}((t²-3/4)cos(t log x) - 2t sin(t log x))`. -/
theorem hasDerivAt_gHalf232 {t x : ℝ} (hx : 0 < x) :
    HasDerivAt (gHalf232 t) (gDeriv232 t x) x := by
  have hxne : x ≠ 0 := hx.ne'
  have hr : HasDerivAt (fun y : ℝ => y ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hxne)
  have hlog : HasDerivAt (fun y : ℝ => t * Real.log y) (t / x) x := by
    have h := (Real.hasDerivAt_log hxne).const_mul t
    simpa [div_eq_mul_inv] using h
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (t * Real.log y))
      (-Real.sin (t * Real.log x) * (t / x)) x := by
    have h := (Real.hasDerivAt_cos (t * Real.log x)).comp x hlog
    convert h using 1
    ext y
    simp
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (t * Real.log y))
      (Real.cos (t * Real.log x) * (t / x)) x := by
    have h := (Real.hasDerivAt_sin (t * Real.log x)).comp x hlog
    convert h using 1
    ext y
    simp
  have hphi : HasDerivAt
      (fun y : ℝ => (1 / 2) * Real.cos (t * Real.log y) +
        t * Real.sin (t * Real.log y))
      ((1 / 2) * (-Real.sin (t * Real.log x) * (t / x)) +
        t * (Real.cos (t * Real.log x) * (t / x))) x :=
    (hcos.const_mul (1 / 2)).add (hsin.const_mul t)
  have hmul := hr.mul hphi
  unfold gHalf232
  convert hmul using 1
  rw [rpow_neg_three_half_eq232 hx]
  simp only [gDeriv232]
  have he : (-(3 / 2 : ℝ)) - 1 = -(5 / 2 : ℝ) := by norm_num
  rw [he]
  field_simp
  ring

/-- **Bound on `g_t'`:** `|g_t'(x)| ≤ (21/4) x^{-5/2}` for `|t| ≤ 2`, `x > 0`,
since `|(t²-3/4)cos θ - 2t sin θ|² ≤ (t²-3/4)² + 4t² ≤ 425/16 ≤ (21/4)²`. -/
theorem abs_gDeriv232_le {t x : ℝ} (ht : |t| ≤ 2) (hx : 0 < x) :
    |gDeriv232 t x| ≤ (21 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) := by
  have ht2 : t ^ 2 ≤ 4 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - t by linarith)
      (show (0 : ℝ) ≤ 2 + t by linarith)]
  have hAB : (t ^ 2 - 3 / 4) ^ 2 + (2 * t) ^ 2 ≤ 425 / 16 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 4 - t ^ 2 by linarith)
      (show (0 : ℝ) ≤ 4 + t ^ 2 by positivity), ht2]
  set θ : ℝ := t * Real.log x with hθ
  have hid : ((t ^ 2 - 3 / 4) * Real.cos θ + (-2 * t) * Real.sin θ) ^ 2 +
        ((t ^ 2 - 3 / 4) * Real.sin θ - (-2 * t) * Real.cos θ) ^ 2 =
      ((t ^ 2 - 3 / 4) ^ 2 + (2 * t) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    ring
  rw [Real.cos_sq_add_sin_sq, mul_one] at hid
  have hsq : ((t ^ 2 - 3 / 4) * Real.cos θ + (-2 * t) * Real.sin θ) ^ 2 ≤
      (21 / 4 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((t ^ 2 - 3 / 4) * Real.sin θ - (-2 * t) * Real.cos θ), hid, hAB]
  have hbr : |(t ^ 2 - 3 / 4) * Real.cos θ + (-2 * t) * Real.sin θ| ≤ 21 / 4 :=
    abs_le_of_sq_le_sq hsq (by norm_num)
  have hpos : (0 : ℝ) < x ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos hx _
  calc |gDeriv232 t x|
      = x ^ (-(5 / 2 : ℝ)) *
          |(t ^ 2 - 3 / 4) * Real.cos θ + (-2 * t) * Real.sin θ| := by
        rw [gDeriv232, abs_mul, abs_of_pos hpos]
        congr 2
        rw [← hθ]
        ring_nf
    _ ≤ x ^ (-(5 / 2 : ℝ)) * (21 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hbr hpos.le
    _ = (21 / 4 : ℝ) * x ^ (-(5 / 2 : ℝ)) := by ring

/-! ## 2. Mean-value bound for `g_t` and for the second differences `D_a` -/

/-- `g_t` is interval-integrable on `[a, b]` for `0 < a ≤ b`. -/
theorem intervalIntegrable_gHalf232 {t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (gHalf232 t) volume a b := by
  have hcont : ContinuousOn (gHalf232 t) (Set.Icc a b) := by
    intro x hx
    exact (hasDerivAt_gHalf232 (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  exact hcont.intervalIntegrable_of_Icc hab

/-- A real power `x^p` is interval-integrable on `[a, b]` for `0 < a ≤ b`. -/
theorem intervalIntegrable_rpow232 {p a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => x ^ p) volume a b := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ p) (Set.Icc a b) := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const
      (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousAt.continuousWithinAt
  exact hcont.intervalIntegrable_of_Icc hab

/-- **Lipschitz bound for `g_t`** on `[a, a+2]` from the bound on `g_t'`. -/
theorem abs_gHalf_sub_le {t a x y : ℝ} (ht : |t| ≤ 2) (ha : 0 < a)
    (hx : x ∈ Set.Icc a (a + 2)) (hy : y ∈ Set.Icc a (a + 2)) :
    |gHalf232 t y - gHalf232 t x| ≤ (21 / 4 : ℝ) * a ^ (-(5 / 2 : ℝ)) * |y - x| := by
  have hbound : ∀ z ∈ Set.Icc a (a + 2), ‖gDeriv232 t z‖ ≤
      (21 / 4 : ℝ) * a ^ (-(5 / 2 : ℝ)) := by
    intro z hz
    rw [Real.norm_eq_abs]
    refine (abs_gDeriv232_le ht (lt_of_lt_of_le ha hz.1)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hz.1 (by norm_num)) (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc a (a + 2)) (f := gHalf232 t) (f' := gDeriv232 t)
    (C := (21 / 4 : ℝ) * a ^ (-(5 / 2 : ℝ)))
    (fun z hz => (hasDerivAt_gHalf232 (lt_of_lt_of_le ha hz.1)).hasDerivWithinAt)
    hbound (convex_Icc a (a + 2)) hx hy
  simpa only [Real.norm_eq_abs] using h

/-- **Second-difference bound:** `|D_a| ≤ (21/4) a^{-5/2}`, from
`D_a = ∫₀¹ (g(a+u) - g(a+1+u)) du` and the Lipschitz bound for `g`. -/
theorem abs_Dnat232_le {t : ℝ} (ht : |t| ≤ 2) {a : ℕ} (ha : 1 ≤ a) :
    |Dnat232 t a| ≤ (21 / 4 : ℝ) * ((a : ℝ)) ^ (-(5 / 2 : ℝ)) := by
  set A : ℝ := (a : ℝ) with hA
  have hApos : 0 < A := by
    rw [hA]
    exact_mod_cast (by omega : 0 < a)
  have hFTC : ∀ u v : ℝ, 0 < u → u ≤ v →
      (∫ x in u..v, gHalf232 t x) = fHalf232 t u - fHalf232 t v := by
    intro u v hu huv
    have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fHalf232 t) (-(gHalf232 t x)) x := by
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      exact hasDerivAt_fHalf232 (lt_of_lt_of_le hu hx.1)
    have hint : IntervalIntegrable (fun x : ℝ => -(gHalf232 t x)) volume u v :=
      (intervalIntegrable_gHalf232 hu huv).neg
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hD : Dnat232 t a = (∫ x in A..A + 1, gHalf232 t x) -
      (∫ x in (A + 1)..(A + 2), gHalf232 t x) := by
    rw [hFTC A (A + 1) hApos (by linarith),
      hFTC (A + 1) (A + 2) (by linarith) (by linarith)]
    unfold Dnat232 Fnat232
    rw [hA]
    push_cast
    ring
  have e1 : (∫ u in (0 : ℝ)..1, gHalf232 t (A + u)) =
      ∫ x in A..A + 1, gHalf232 t x := by
    have h := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := gHalf232 t) A
    simpa only [add_zero] using h
  have e2 : (∫ u in (0 : ℝ)..1, gHalf232 t (A + 1 + u)) =
      ∫ x in (A + 1)..(A + 2), gHalf232 t x := by
    have h := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := gHalf232 t) (A + 1)
    simpa only [add_zero, show A + 1 + 1 = A + 2 by ring] using h
  have hci1 : IntervalIntegrable (fun u : ℝ => gHalf232 t (A + u)) volume 0 1 := by
    have h := (intervalIntegrable_gHalf232 (t := t) hApos
      (show A ≤ A + 1 by linarith)).comp_add_left A
    simpa using h
  have hci2 : IntervalIntegrable (fun u : ℝ => gHalf232 t (A + 1 + u)) volume 0 1 := by
    have h := (intervalIntegrable_gHalf232 (t := t)
      (show (0 : ℝ) < A + 1 by linarith)
      (show A + 1 ≤ A + 2 by linarith)).comp_add_left (A + 1)
    simpa only [show A + 1 - (A + 1) = (0 : ℝ) by ring,
      show A + 2 - (A + 1) = (1 : ℝ) by ring] using h
  have hDint : Dnat232 t a =
      ∫ u in (0 : ℝ)..1, (gHalf232 t (A + u) - gHalf232 t (A + 1 + u)) := by
    rw [hD, ← e1, ← e2, intervalIntegral.integral_sub hci1 hci2]
  rw [hDint]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun u : ℝ => gHalf232 t (A + u) - gHalf232 t (A + 1 + u))
    (C := (21 / 4 : ℝ) * A ^ (-(5 / 2 : ℝ))) (by
      intro u hu
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hmem1 : A + u ∈ Set.Icc A (A + 2) := ⟨by linarith [hu.1.le], by linarith [hu.2]⟩
      have hmem2 : A + 1 + u ∈ Set.Icc A (A + 2) :=
        ⟨by linarith [hu.1.le], by linarith [hu.2]⟩
      have hle := abs_gHalf_sub_le ht hApos hmem1 hmem2
      rw [Real.norm_eq_abs, abs_sub_comm]
      refine hle.trans ?_
      have he : |(A + 1 + u) - (A + u)| = (1 : ℝ) := by
        rw [show (A + 1 + u) - (A + u) = (1 : ℝ) by ring]
        norm_num
      rw [he, mul_one])
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hnorm

/-! ## 3. Telescoping comparison for `a^{-5/2}` and the tail sum bound -/

/-- **Comparison:** `3a^{-5/2} ≤ (a-2)^{-3/2} - a^{-3/2}` for `a > 2`,
from `∫_{a-2}^a x^{-5/2} dx ≥ 2a^{-5/2}`. -/
theorem rpow_diff_ge232 {a : ℝ} (ha : 2 < a) :
    3 * a ^ (-(5 / 2 : ℝ)) ≤ (a - 2) ^ (-(3 / 2 : ℝ)) - a ^ (-(3 / 2 : ℝ)) := by
  have ha2 : (0 : ℝ) < a - 2 := by linarith
  have hcont : IntervalIntegrable (fun x : ℝ => x ^ (-(5 / 2 : ℝ))) volume (a - 2) a :=
    intervalIntegrable_rpow232 ha2 (by linarith)
  have hderiv : ∀ x ∈ Set.uIcc (a - 2) a,
      HasDerivAt (fun y : ℝ => (-(2 / 3 : ℝ)) * y ^ (-(3 / 2 : ℝ)))
        (x ^ (-(5 / 2 : ℝ))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith : a - 2 ≤ a)] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha2 hx.1
    have h := (Real.hasDerivAt_rpow_const (p := (-(3 / 2 : ℝ)))
      (Or.inl hxpos.ne')).const_mul (-(2 / 3 : ℝ))
    rw [show (-(3 / 2 : ℝ)) - 1 = -(5 / 2 : ℝ) by norm_num] at h
    have heq : (-(2 / 3 : ℝ)) * ((-(3 / 2 : ℝ)) * x ^ (-(5 / 2 : ℝ))) =
        x ^ (-(5 / 2 : ℝ)) := by ring
    rw [heq] at h
    exact h
  have hIntEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
  have hge : 2 * a ^ (-(5 / 2 : ℝ)) ≤ ∫ x in (a - 2)..a, x ^ (-(5 / 2 : ℝ)) := by
    have hconst : (∫ x in (a - 2)..a, a ^ (-(5 / 2 : ℝ))) =
        2 * a ^ (-(5 / 2 : ℝ)) := by
      rw [intervalIntegral.integral_const]
      simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hcont ?_
    intro x hx
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha2 hx.1) hx.2 (by norm_num)
  linarith [hIntEq, hge]

/-- `3^{-3/2} ≤ 1/5`, since `3√3 ≥ 5`. -/
theorem rpow_three_neg_three_half_le232 : (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 5 := by
  have hsqrt : (5 / 3 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (show (0 : ℝ) ≤ 5 / 3 by norm_num) (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  have e : (3 : ℝ) ^ (-(3 / 2 : ℝ)) = ((3 : ℝ) * Real.sqrt 3)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [e]
  have h5 : (5 : ℝ) ≤ 3 * Real.sqrt 3 := by linarith [hsqrt]
  calc ((3 : ℝ) * Real.sqrt 3)⁻¹ ≤ (5 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h5
    _ = 1 / 5 := by norm_num

/-- **Tail bound:** `|∑_{k<2046} D_{2k+5}| ≤ 7/20`, by the bound
`|D_a| ≤ (21/4)a^{-5/2}`, the telescoping comparison, and
`∑_{odd a≥5} a^{-5/2} ≤ (1/3)·3^{-3/2} ≤ 1/15`. -/
theorem tail_D_abs_sum_le232 {t : ℝ} (ht : |t| ≤ 2) :
    |∑ k ∈ Finset.range 2046, Dnat232 t (2 * k + 5)| ≤ 7 / 20 := by
  have hstep : ∀ k : ℕ, |Dnat232 t (2 * k + 5)| ≤
      (7 / 4 : ℝ) * ((((2 * k + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) -
        (((2 * (k + 1) + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    intro k
    have h1 := abs_Dnat232_le ht (a := 2 * k + 5) (by omega)
    have hcast : ((2 * (k + 1) + 3 : ℕ) : ℝ) = ((2 * k + 5 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * (k + 1) + 3 = 2 * k + 5 by ring)
    have hcast2 : ((2 * k + 5 : ℕ) : ℝ) - 2 = ((2 * k + 3 : ℕ) : ℝ) := by
      push_cast
      ring
    have h2 := rpow_diff_ge232 (a := ((2 * k + 5 : ℕ) : ℝ))
      (by exact_mod_cast (show 2 < 2 * k + 5 by omega))
    rw [hcast2] at h2
    have hX : ((2 * k + 5 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) ≤
        (1 / 3 : ℝ) * ((((2 * k + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) -
          (((2 * k + 5 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
      linarith [h2]
    rw [hcast]
    refine h1.trans ?_
    calc (21 / 4 : ℝ) * ((2 * k + 5 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))
        ≤ (21 / 4 : ℝ) * ((1 / 3 : ℝ) * ((((2 * k + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) -
            (((2 * k + 5 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))) :=
          mul_le_mul_of_nonneg_left hX (by norm_num)
      _ = (7 / 4 : ℝ) * ((((2 * k + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) -
            (((2 * k + 5 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by ring
  calc |∑ k ∈ Finset.range 2046, Dnat232 t (2 * k + 5)|
      ≤ ∑ k ∈ Finset.range 2046, |Dnat232 t (2 * k + 5)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range 2046, (7 / 4 : ℝ) *
          ((((2 * k + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) -
            (((2 * (k + 1) + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = (7 / 4 : ℝ) * ((3 : ℝ) ^ (-(3 / 2 : ℝ)) -
          ((4095 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']
        norm_num
    _ ≤ 7 / 20 := by
        have h1 : (7 / 4 : ℝ) * ((3 : ℝ) ^ (-(3 / 2 : ℝ)) -
            ((4095 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
            (7 / 4 : ℝ) * (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have hnn : (0 : ℝ) ≤ ((4095 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
            le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
          nlinarith [hnn]
        have h2 : (7 / 4 : ℝ) * (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 7 / 20 := by
          have h := mul_le_mul_of_nonneg_left rpow_three_neg_three_half_le232
            (show (0 : ℝ) ≤ 7 / 4 by norm_num)
          linarith [h]
        linarith [h1, h2]

/-! ## 4. The antiderivative identity and the second-difference decomposition -/

/-- **FTC for `g_t = -F_t'`:** `∫_u^v g_t = F_t(u) - F_t(v)` for `0 < u ≤ v`. -/
theorem integral_gHalf232_eq_sub {t : ℝ} {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ x in u..v, gHalf232 t x = fHalf232 t u - fHalf232 t v := by
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fHalf232 t) (-(gHalf232 t x)) x := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    exact hasDerivAt_fHalf232 (lt_of_lt_of_le hu hx.1)
  have hint : IntervalIntegrable (fun x : ℝ => -(gHalf232 t x)) volume u v :=
    (intervalIntegrable_gHalf232 hu huv).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- **Each pair is a difference of `F_t`:** `Re P_k = F_t(2k+1) - F_t(2k+2)`
(Phase 231's integral form plus the FTC). -/
theorem re_etaPair_eq232 (t : ℝ) (k : ℕ) :
    (etaPair203 (halfLine231 t) k).re =
      fHalf232 t (((2 * k + 1 : ℕ)) : ℝ) - fHalf232 t (((2 * k + 2 : ℕ)) : ℝ) := by
  rw [re_etaPair_half231]
  have hb : (((2 * k + 2 : ℕ)) : ℝ) = (((2 * k + 1 : ℕ)) : ℝ) + 1 := by push_cast; ring
  rw [hb]
  exact integral_gHalf232_eq_sub (by positivity) (by linarith)

/-- **The partial sum is a sum of pair differences:** `Re ∑_{k<2048} P_k` is
`∑_{k<2048} (F_t(2k+1) - F_t(2k+2))`. -/
theorem sum_re_eq232 (t : ℝ) :
    (∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k).re =
      ∑ k ∈ Finset.range 2048,
        (fHalf232 t (((2 * k + 1 : ℕ)) : ℝ) - fHalf232 t (((2 * k + 2 : ℕ)) : ℝ)) := by
  rw [re_sum206]
  exact Finset.sum_congr rfl fun k _ => re_etaPair_eq232 t k

/-- **Second-difference identity:** for every `N`,
`2 ∑_{k<N} (F(2k+1) - F(2k+2)) = (F(1) - F(2N+1)) + ∑_{k<N} D_{2k+1}`, where
`D_a = F(a) - 2F(a+1) + F(a+2)`. -/
theorem pair_identity232 (t : ℝ) (N : ℕ) :
    2 * ∑ k ∈ Finset.range N,
        (Fnat232 t (2 * k + 1) - Fnat232 t (2 * k + 2)) =
      (Fnat232 t 1 - Fnat232 t (2 * N + 1)) +
        ∑ k ∈ Finset.range N, Dnat232 t (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      unfold Dnat232
      ring_nf

/-! ## 5. Assembly: `PartialReHalf231` from the initial second-difference bound -/

/-- `F_t(1) = 1` (since `log 1 = 0`, `cos 0 = 1`, `1^{-1/2} = 1`). -/
theorem Fnat232_one (t : ℝ) : Fnat232 t 1 = 1 := by
  simp only [Fnat232, fHalf232, Nat.cast_one, Real.log_one, mul_zero, Real.cos_zero,
    mul_one, Real.one_rpow]

/-- `|F_t(4097)| ≤ 1/64`, since `4097 ≥ 64²` and `|cos| ≤ 1`. -/
theorem abs_Fnat232_4097_le (t : ℝ) : |Fnat232 t 4097| ≤ 1 / 64 := by
  have hpow : (((4097 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 64 := by
    have h1 : (((4097 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((4096 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((4096 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 64 := by
      rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show ((4096 : ℕ) : ℝ) = 64 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    linarith [h1, h2.le]
  have hcos : |Real.cos (t * Real.log (((4097 : ℕ)) : ℝ))| ≤ 1 := Real.abs_cos_le_one _
  have habs : |Fnat232 t 4097| =
      (((4097 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) * |Real.cos (t * Real.log (((4097 : ℕ)) : ℝ))| := by
    rw [Fnat232, fHalf232, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  rw [habs]
  calc (((4097 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) *
        |Real.cos (t * Real.log (((4097 : ℕ)) : ℝ))|
      ≤ (1 / 64) * 1 :=
        mul_le_mul hpow hcos (abs_nonneg _) (by norm_num)
    _ = 1 / 64 := by ring

/-- **Split of the second-difference sum:** `∑_{k<2048} D_{2k+1}
= (D_1 + D_3) + ∑_{k<2046} D_{2k+5}`. -/
theorem sum_D_split232 (t : ℝ) :
    ∑ k ∈ Finset.range 2048, Dnat232 t (2 * k + 1) =
      (Dnat232 t 1 + Dnat232 t 3) + ∑ k ∈ Finset.range 2046, Dnat232 t (2 * k + 5) := by
  have h2 : (∑ x ∈ Finset.range 2046, Dnat232 t (2 * (2 + x) + 1)) =
      ∑ k ∈ Finset.range 2046, Dnat232 t (2 * k + 5) :=
    Finset.sum_congr rfl fun k _ => by
      rw [show 2 * (2 + k) + 1 = 2 * k + 5 by ring]
  have h1 : (∑ x ∈ Finset.range 2, Dnat232 t (2 * x + 1)) = Dnat232 t 1 + Dnat232 t 3 := by
    simp [Finset.sum_range_succ]
  rw [show 2048 = 2 + 2046 by norm_num, Finset.sum_range_add, h2, h1]

/-- **Conditional assembly:** if `D_1 + D_3 ≥ -15/64` for all `|t| ≤ 2`, then
`PartialReHalf231` holds. Indeed
`2 Re ∑_{k<2048} P_k = (F(1) - F(4097)) + (D_1 + D_3) + ∑_{k<2046} D_{2k+5}
≥ 63/64 - 15/64 - 7/20 = 2/5`. -/
theorem partialReHalf231_of_Dsum
    (hD : ∀ t : ℝ, |t| ≤ 2 → -(15 / 64 : ℝ) ≤ Dsum232 t) : PartialReHalf231 := by
  intro t ht
  have hS : (∑ k ∈ Finset.range 2048, etaPair203 (halfLine231 t) k).re =
      ∑ k ∈ Finset.range 2048,
        (Fnat232 t (2 * k + 1) - Fnat232 t (2 * k + 2)) := by
    rw [sum_re_eq232]
    exact Finset.sum_congr rfl fun k _ => rfl
  have htail : -(7 / 20 : ℝ) ≤ ∑ k ∈ Finset.range 2046, Dnat232 t (2 * k + 5) :=
    (abs_le.mp (tail_D_abs_sum_le232 ht)).1
  have hD' : -(15 / 64 : ℝ) ≤ Dnat232 t 1 + Dnat232 t 3 := hD t ht
  have hf1 : Fnat232 t 1 = 1 := Fnat232_one t
  have hf4097 : |Fnat232 t 4097| ≤ 1 / 64 := abs_Fnat232_4097_le t
  have h2S : (2 / 5 : ℝ) ≤
      2 * ∑ k ∈ Finset.range 2048,
        (Fnat232 t (2 * k + 1) - Fnat232 t (2 * k + 2)) := by
    rw [pair_identity232 t 2048, sum_D_split232 t]
    push_cast at hf1 hf4097 ⊢
    have h1 : (63 / 64 : ℝ) ≤ Fnat232 t 1 - Fnat232 t 4097 := by
      have h := abs_le.mp hf4097
      linarith [h.2, hf1]
    have h2 : (2 / 5 : ℝ) = 63 / 64 + (-(15 / 64) + -(7 / 20)) := by norm_num
    linarith [h1, hD', htail, h2]
  rw [hS]
  linarith [h2S]

/-! ## 6. The initial second-difference bound `D_1 + D_3 ≥ -15/64`

Strategy: `Dsum232 t = h(cos θ) + (2/√3) cos y₃ + (1/√5) cos y₅` with
`θ = t log 2`, `y₃ = t log 3`, `y₅ = t log 5` and `h(c) = 2 - √2 c - 2c²`
(using `-cos 2θ = 1 - 2cos²θ`). On `0 ≤ t ≤ 2` we have `θ ≤ 1.3863`, and
`y₃ ≤ 1.585 θ`, `y₅ ≤ 2.322 θ`. Replacing each cosine by its Taylor bound
(`cos` upper order 4, lower order 6) turns the claim into a polynomial
inequality in `θ` of degree `8`, proved by `nlinarith`. -/

/-- `2^{-1/2} = √2 / 2`. -/
theorem rpow_two_neg_half232 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / 2 := by
  rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
    ← Real.sqrt_eq_rpow]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← pow_two]; exact Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h, Real.sqrt_nonneg 2]

/-- `3^{-1/2} = √3 / 3`. -/
theorem rpow_three_neg_half232 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 3 / 3 := by
  rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
    ← Real.sqrt_eq_rpow]
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := by
    rw [← pow_two]; exact Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h, Real.sqrt_nonneg 3]

/-- `4^{-1/2} = 1/2`. -/
theorem rpow_four_neg_half232 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
  rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
  norm_num

/-- `5^{-1/2} = √5 / 5`. -/
theorem rpow_five_neg_half232 : (5 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 5 / 5 := by
  rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
    ← Real.sqrt_eq_rpow]
  have h : Real.sqrt 5 * Real.sqrt 5 = 5 := by
    rw [← pow_two]; exact Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h, Real.sqrt_nonneg 5]

/-- **Unfolding of `Dsum232`:** with `θ = t log 2`, `y₃ = t log 3`, `y₅ = t log 5`,
`D_1 + D_3 = 1 - √2 cos θ - cos 2θ + (2/3)√3 cos y₃ + (√5/5) cos y₅`. -/
theorem Dsum232_eq (t : ℝ) :
    Dsum232 t = 1 - Real.sqrt 2 * Real.cos (t * Real.log 2) -
        Real.cos (2 * (t * Real.log 2)) + (2 / 3) * Real.sqrt 3 * Real.cos (t * Real.log 3) +
        (Real.sqrt 5 / 5) * Real.cos (t * Real.log 5) := by
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  simp only [Dsum232, Dnat232, Fnat232, fHalf232]
  push_cast
  rw [Real.log_one, mul_zero, Real.cos_zero, rpow_two_neg_half232, rpow_three_neg_half232,
    rpow_four_neg_half232, rpow_five_neg_half232, hlog4]
  have h1 : (1 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := Real.one_rpow _
  rw [h1]
  ring_nf

/-- `Dsum232` is even in `t`. -/
theorem Dsum232_neg (t : ℝ) : Dsum232 (-t) = Dsum232 t := by
  rw [Dsum232_eq, Dsum232_eq]
  have h2 : -t * Real.log 2 = -(t * Real.log 2) := by ring
  have h3 : -t * Real.log 3 = -(t * Real.log 3) := by ring
  have h5 : -t * Real.log 5 = -(t * Real.log 5) := by ring
  rw [h2, h3, h5, Real.cos_neg, Real.cos_neg, Real.cos_neg]
  have h22 : 2 * (-(t * Real.log 2)) = -(2 * (t * Real.log 2)) := by ring
  rw [h22, Real.cos_neg]

/-! ### Taylor bounds for `cos` -/

/-- `cosTaylor x 3 = 1 - x²/2 + x⁴/24`. -/
theorem cosTaylor_three232 (x : ℝ) :
    RatInterval.cosTaylor x 3 = 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  simp [RatInterval.cosTaylor, Finset.sum_range_succ]
  ring

/-- **Upper bound:** `cos θ ≤ 1 - θ²/2 + (2/45)θ⁴` for `θ² ≤ 2`
(the order-4 Taylor upper bound with the remainder `θ⁶/720 ≤ θ⁴/360` absorbed). -/
theorem cos_upper232 {θ : ℝ} (hθ2 : θ ^ 2 ≤ 2) :
    Real.cos θ ≤ 1 - θ ^ 2 / 2 + (2 / 45) * θ ^ 4 := by
  have h := RatInterval.abs_cos_sub_cosTaylor_le θ 3
  rw [cosTaylor_three232] at h
  have hrem : |θ| ^ (2 * 3) / ((2 * 3).factorial : ℝ) = θ ^ 6 / 720 := by
    have h6 : |θ| ^ (2 * 3) = θ ^ 6 := by
      rw [show (2 * 3 : ℕ) = 6 by norm_num, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul,
        sq_abs]
      ring
    rw [h6]
    norm_num
  rw [hrem] at h
  have h1 := (abs_le.mp h : _).2
  have h6 : θ ^ 6 / 720 ≤ θ ^ 4 / 360 := by
    have h0 : (0 : ℝ) ≤ θ ^ 4 := by positivity
    nlinarith [hθ2, h0, sq_nonneg θ]
  linarith

/-- **Lower bound:** `1 - y²/2 + y⁴/24 - y⁶/720 ≤ cos y` (order-6 Taylor). -/
theorem cos_lower232 (y : ℝ) :
    1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y := by
  have h := RatInterval.abs_cos_sub_cosTaylor_le y 3
  rw [cosTaylor_three232] at h
  have hrem : |y| ^ (2 * 3) / ((2 * 3).factorial : ℝ) = y ^ 6 / 720 := by
    have h6 : |y| ^ (2 * 3) = y ^ 6 := by
      rw [show (2 * 3 : ℕ) = 6 by norm_num, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul,
        sq_abs]
      ring
    rw [h6]
    norm_num
  rw [hrem] at h
  have h1 := (abs_le.mp h : _).1
  linarith

/-- **Mixed Taylor bound:** for `0 ≤ A ≤ y ≤ B`,
`1 - B²/2 + A⁴/24 - B⁶/720 ≤ 1 - y²/2 + y⁴/24 - y⁶/720`. -/
theorem taylor6_mixed232 {y A B : ℝ} (hA0 : 0 ≤ A) (hAB : A ≤ y) (hyB : y ≤ B) :
    1 - B ^ 2 / 2 + A ^ 4 / 24 - B ^ 6 / 720 ≤
      1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 := by
  have hy0 : 0 ≤ y := le_trans hA0 hAB
  have hB0 : 0 ≤ B := le_trans hy0 hyB
  have h2 : y ^ 2 ≤ B ^ 2 := by nlinarith
  have h4 : A ^ 4 ≤ y ^ 4 := by nlinarith [pow_le_pow_left₀ hA0 hAB 4]
  have h6 : y ^ 6 ≤ B ^ 6 := by nlinarith [pow_le_pow_left₀ hy0 hyB 6]
  linarith

/-! ### The polynomial chain -/

set_option maxHeartbeats 2000000 in
/-- **Main analytic bound for `0 ≤ t ≤ 2`:** with `θ = t log 2`,
`cU = 1 - θ²/2 + (2/45)θ⁴ ≥ cos θ`, `p3 = 1 - (8θ/5)²/2 + (19θ/12)⁴/24 - (8θ/5)⁶/720
≤ cos (t log 3)` and `p5 = 1 - (7θ/3)²/2 + (58θ/25)⁴/24 - (7θ/3)⁶/720 ≤ cos (t log 5)`,
`Dsum232 t ≥ 2 - (99/70)cU - 2cU² + (8/7)p3 + (2/5)p5 - 1/84 - 17/360 ≥ -15/64`:
the last step is a polynomial inequality in `θ`, proved by `nlinarith`. -/
theorem Dsum232_lower_nonneg (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ 2) :
    -(15 / 64 : ℝ) ≤ Dsum232 t := by
  set θ : ℝ := t * Real.log 2 with hθ
  have hθ0 : 0 ≤ θ := mul_nonneg h0 (Real.log_pos (by norm_num)).le
  have hθu : θ ≤ 1.3863 := by
    rw [hθ]
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0]
  have hθ2 : θ ^ 2 ≤ 2 := by nlinarith [hθ0, hθu]
  have hθpi : θ ≤ Real.pi / 2 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hy3u : t * Real.log 3 ≤ (8 / 5) * θ := by
    have h1 : t * Real.log 3 ≤ t * 1.0986122888 :=
      mul_le_mul_of_nonneg_left Real.log_three_lt_d9.le h0
    have h2 : t * 0.6931471803 ≤ θ := by
      rw [hθ]
      exact mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h0
    nlinarith [h1, h2]
  have hy3l : (19 / 12) * θ ≤ t * Real.log 3 := by
    have h1 : t * 1.0986122885 ≤ t * Real.log 3 :=
      mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le h0
    have h2 : θ ≤ t * 0.6931471808 := by
      rw [hθ]
      exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    nlinarith [h1, h2]
  have hy5u : t * Real.log 5 ≤ (7 / 3) * θ := by
    have h1 : t * Real.log 5 ≤ t * 1.6094379126 :=
      mul_le_mul_of_nonneg_left Real.log_five_lt_d9.le h0
    have h2 : t * 0.6931471803 ≤ θ := by
      rw [hθ]
      exact mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h0
    nlinarith [h1, h2]
  have hy5l : (58 / 25) * θ ≤ t * Real.log 5 := by
    have h1 : t * 1.6094379123 ≤ t * Real.log 5 :=
      mul_le_mul_of_nonneg_left Real.log_five_gt_d9.le h0
    have h2 : θ ≤ t * 0.6931471808 := by
      rw [hθ]
      exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    nlinarith [h1, h2]
  have hcU : Real.cos θ ≤ 1 - θ ^ 2 / 2 + (2 / 45) * θ ^ 4 := cos_upper232 hθ2
  have hcU0 : 0 ≤ 1 - θ ^ 2 / 2 + (2 / 45) * θ ^ 4 := by nlinarith [hθ2]
  have hcosθ0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθpi
  have hp3 : 1 - (8 / 5 * θ) ^ 2 / 2 + (19 / 12 * θ) ^ 4 / 24 - (8 / 5 * θ) ^ 6 / 720 ≤
      Real.cos (t * Real.log 3) :=
    (taylor6_mixed232 (by positivity : (0:ℝ) ≤ 19 / 12 * θ) hy3l hy3u).trans
      (cos_lower232 _)
  have hp5 : 1 - (7 / 3 * θ) ^ 2 / 2 + (58 / 25 * θ) ^ 4 / 24 - (7 / 3 * θ) ^ 6 / 720 ≤
      Real.cos (t * Real.log 5) :=
    (taylor6_mixed232 (by positivity : (0:ℝ) ≤ 58 / 25 * θ) hy5l hy5u).trans
      (cos_lower232 _)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2n : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs3n : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs5n : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hmul2 : Real.sqrt 2 * Real.cos θ ≤ (99 / 70) * (1 - θ ^ 2 / 2 + (2 / 45) * θ ^ 4) := by
    refine mul_le_mul ?_ hcU hcosθ0 (by norm_num)
    nlinarith [hs2, hs2n]
  have hsq : Real.cos θ ^ 2 ≤ (1 - θ ^ 2 / 2 + (2 / 45) * θ ^ 4) ^ 2 :=
    pow_le_pow_left₀ hcosθ0 hcU 2
  have hcos2θ : 1 - 2 * (1 - θ ^ 2 / 2 + (2 / 45) * θ ^ 4) ^ 2 ≤
      -Real.cos (2 * (t * Real.log 2)) := by
    rw [show 2 * (t * Real.log 2) = 2 * θ by rw [hθ], Real.cos_two_mul]
    nlinarith [hsq]
  have h3c : (8 / 7) * Real.cos (t * Real.log 3) - 1 / 84 ≤
      (2 / 3) * Real.sqrt 3 * Real.cos (t * Real.log 3) := by
    have hle : (2 / 3) * Real.sqrt 3 - 8 / 7 ≤ 1 / 84 := by nlinarith [hs3, hs3n]
    have hge : 0 ≤ (2 / 3) * Real.sqrt 3 - 8 / 7 := by nlinarith [hs3, hs3n]
    have hc1 : -1 ≤ Real.cos (t * Real.log 3) := Real.neg_one_le_cos _
    have hprod := mul_le_mul_of_nonneg_left hc1 hge
    linarith
  have h5c : (2 / 5) * Real.cos (t * Real.log 5) - 17 / 360 ≤
      (Real.sqrt 5 / 5) * Real.cos (t * Real.log 5) := by
    have hle : Real.sqrt 5 / 5 - 2 / 5 ≤ 17 / 360 := by nlinarith [hs5, hs5n]
    have hge : 0 ≤ Real.sqrt 5 / 5 - 2 / 5 := by nlinarith [hs5, hs5n]
    have hc1 : -1 ≤ Real.cos (t * Real.log 5) := Real.neg_one_le_cos _
    have hprod := mul_le_mul_of_nonneg_left hc1 hge
    linarith
  have hpoly : -(15 / 64 : ℝ) ≤
      2 - (99 / 70) * (1 - θ ^ 2 / 2 + (2 / 45) * θ ^ 4) -
          2 * (1 - θ ^ 2 / 2 + (2 / 45) * θ ^ 4) ^ 2 +
        (8 / 7) * (1 - (8 / 5 * θ) ^ 2 / 2 + (19 / 12 * θ) ^ 4 / 24 - (8 / 5 * θ) ^ 6 / 720) +
        (2 / 5) * (1 - (7 / 3 * θ) ^ 2 / 2 + (58 / 25 * θ) ^ 4 / 24 - (7 / 3 * θ) ^ 6 / 720) -
        1 / 84 - 17 / 360 := by
    have hu0 : 0 ≤ θ ^ 2 := sq_nonneg θ
    have h5 : (θ ^ 2) ^ 2 ≤ 2 * θ ^ 2 := by nlinarith [hu0, hθ2]
    have h3 : (θ ^ 2) ^ 3 ≤ 2 * (θ ^ 2) ^ 2 := by nlinarith [hu0, hθ2]
    have h4 : (θ ^ 2) ^ 4 ≤ 4 * (θ ^ 2) ^ 2 := by nlinarith [hu0, hθ2]
    nlinarith [hu0, hθ2, h5, h3, h4]
  have hD := Dsum232_eq t
  rw [hD]
  have h7 : (8 / 7) *
      (1 - (8 / 5 * θ) ^ 2 / 2 + (19 / 12 * θ) ^ 4 / 24 - (8 / 5 * θ) ^ 6 / 720) - 1 / 84 ≤
      (2 / 3) * Real.sqrt 3 * Real.cos (t * Real.log 3) := by
    have := mul_le_mul_of_nonneg_left hp3 (by norm_num : (0:ℝ) ≤ 8 / 7)
    linarith
  have h7' : (2 / 5) *
      (1 - (7 / 3 * θ) ^ 2 / 2 + (58 / 25 * θ) ^ 4 / 24 - (7 / 3 * θ) ^ 6 / 720) - 17 / 360 ≤
      (Real.sqrt 5 / 5) * Real.cos (t * Real.log 5) := by
    have := mul_le_mul_of_nonneg_left hp5 (by norm_num : (0:ℝ) ≤ 2 / 5)
    linarith
  linarith [hmul2, hcos2θ, h7, h7', hpoly]

/-- **The initial second-difference bound:** `D_1 + D_3 ≥ -15/64` for `|t| ≤ 2`. -/
theorem Dsum232_lower (t : ℝ) (ht : |t| ≤ 2) : -(15 / 64 : ℝ) ≤ Dsum232 t := by
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  rcases le_or_gt 0 t with h0 | h0
  · exact Dsum232_lower_nonneg t h0 ht2
  · rw [← Dsum232_neg t]
    exact Dsum232_lower_nonneg (-t) (by linarith) (by linarith)

/-! ## 7. The target: `PartialReHalf231` and the eta lower bound -/

/-- **`PartialReHalf231` proved:** the real part of the `2048`-pair partial sum
is at least `1/5` for `|t| ≤ 2`. -/
theorem partialReHalf232 : PartialReHalf231 :=
  partialReHalf231_of_Dsum Dsum232_lower

/-- **Tier A headline:** `‖η(1/2+it)‖ ≥ 1/10` for `|t| ≤ 2`, now unconditional
(Phase 231's conditional headline with `PartialReHalf231` discharged). -/
theorem eta_half_lower232 (t : ℝ) (ht : |t| ≤ 2) :
    (1 / 10 : ℝ) ≤ ‖dirichletEta (halfLine231 t)‖ :=
  eta_half_lower231_of_partialRe231 partialReHalf232 t ht

end

end ProofGen.Erdos479
