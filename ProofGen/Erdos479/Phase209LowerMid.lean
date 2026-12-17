module

public import ProofGen.Erdos479.Phase208PairTaylor

/-!
# Erdős Problem 479: Phase 209 — analytic η lower bound on `[9/16, 1] × [-1/8, 1/8]`

Phase 208 certified `‖η(s)‖ ≥ 1/100` on `[1/2, 9/16] × [-1/8, 1/8]` at
`K = 512` by an analytic real-part argument: per pair,
`Re (etaPair s k) ≥ (7/64)·((2k+1)^{-σ} - (2k+2)^{-σ})/σ`, the odd
consecutive differences dominate half the telescoping sum
`1 - 1025^{-σ}`, and the tail at `K = 512` is `≤ 3/80`. This file extends
the certificate to the adjacent sigma range `[9/16, 1]` with the same
narrow `t` box `|t| ≤ 1/8`, generalizing the constants:

* **Bracket.** For `σ ≥ 9/16`, `|t| ≤ 1/8`, `1 ≤ x ≤ 1024`:
  `σ cos(t log x) + t sin(t log x) ≥ 63/512`. Indeed
  `|t log x| ≤ (1/8)·10 = 5/4`, so `cos ≥ 1 - (5/4)^2/2 = 7/32`,
  `t sin(t log x) ≥ 0`, and `σ·(7/32) ≥ (9/16)·(7/32) = 63/512`
  (`bracket_ge209`).
* **Secant/odd sum.** For `σ ≥ 9/16` the odd consecutive differences sum
  to at least half of `1 - 1025^{-σ} ≥ 1 - 1/48 = 47/48`, i.e. `47/96`,
  using `1025^{-σ} ≤ 1024^{-9/16} ≤ 1/48`
  (`rpow1024_neg_nine_sixteenths_le209`, `odd_rpowDiff_sum_ge209`). The
  bound `1024^{-9/16} ≤ 1/48` is proved by raising to the 16th power and
  the exact integer inequality `48^16 ≤ 1024^9 = 2^90`
  (`48^16 = 2^89.36…`), via `pow_le_pow_iff_left₀`.
* **Pair real part.** `Re (etaPair s k) ≥ (63/512)·((2k+1)^{-σ} -
  (2k+2)^{-σ})/σ` (`re_etaPair_ge209`), copied from Phase 208 with the
  new bracket; no upper bound on `σ` is needed here.
* **Tail.** `‖s‖ ≤ 9/8` on the box, `1/σ ≤ 16/9`, and
  `1024^{-σ} ≤ 1024^{-9/16} ≤ 1/48`, so the `K = 512` tail is
  `≤ (9/8)·(1/48)·(16/9) = 1/24` (`tail_le209_512`).
* **Assembly.** With `1/σ ≥ 1` (for `σ ≤ 1`):
  `Re η(s) ≥ (63/512)·(47/96) - 1/24 = 987/16384 - 1/24 = 913/49152
  ≥ 1/100`, hence `‖η(s)‖ ≥ 1/100` on `[9/16, 1] × [-1/8, 1/8]`
  (`eta_lower_lowermid_box209`).

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. The sharp fractional-power bound `1024^{-9/16} ≤ 1/48` -/

/-- **`1024^{-9/16} ≤ 1/48`:** raise both sides to the 16th power;
the left side becomes `(1024^9)⁻¹` and the right `(48^16)⁻¹`, and
`48^16 ≤ 1024^9` exactly (`1024^{-9/16} ≈ 0.02026 < 1/48 ≈ 0.02083`). -/
theorem rpow1024_neg_nine_sixteenths_le209 :
    (1024 : ℝ) ^ (-(9 / 16 : ℝ)) ≤ 1 / 48 := by
  have hpow : ((1024 : ℝ) ^ (-(9 / 16 : ℝ))) ^ 16 ≤ (1 / 48 : ℝ) ^ 16 := by
    have eL : ((1024 : ℝ) ^ (-(9 / 16 : ℝ))) ^ 16 = ((1024 : ℝ) ^ 9)⁻¹ := by
      rw [← Real.rpow_natCast ((1024 : ℝ) ^ (-(9 / 16 : ℝ))) 16,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1024),
        show (-(9 / 16 : ℝ)) * ((16 : ℕ) : ℝ) = -((9 : ℕ) : ℝ) by
          push_cast
          norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1024), Real.rpow_natCast]
    have eR : (1 / 48 : ℝ) ^ 16 = ((48 : ℝ) ^ 16)⁻¹ := by
      rw [one_div, inv_pow]
    rw [eL, eR]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by norm_num)
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _)
    (by norm_num) (by norm_num)).mp hpow

/-- `1025^{-σ} ≤ 1/48` for `σ ≥ 9/16`, by monotonicity in the exponent
and in the base against `1024^{-9/16} ≤ 1/48`. -/
theorem rpow1025_neg_le209 {σ : ℝ} (hσ : 9 / 16 ≤ σ) :
    (((1025 : ℕ)) : ℝ) ^ (-σ) ≤ 1 / 48 := by
  have hcast : (((1025 : ℕ)) : ℝ) = (1025 : ℝ) := by norm_num
  rw [hcast]
  calc (1025 : ℝ) ^ (-σ) ≤ (1025 : ℝ) ^ (-(9 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ (1024 : ℝ) ^ (-(9 / 16 : ℝ)) :=
        rpow_le_rpow_of_nonpos205 (by norm_num) (by norm_num) (by norm_num)
    _ ≤ 1 / 48 := rpow1024_neg_nine_sixteenths_le209

/-! ## 2. Generalized secant bracket sum for `σ ∈ [9/16, 1]` -/

/-- **Odd secant sum:** for `σ ≥ 9/16`,
`Σ_{k<512} ((2k+1)^{-σ} - (2k+2)^{-σ}) ≥ 47/96`. The full telescope over
`1024` consecutive differences is `1 - 1025^{-σ} ≥ 47/48`, and the even
differences are dominated termwise by the odd ones
(`odd_rpowDiff_ge208`, Phase 208), so the odd sum is at least half. -/
theorem odd_rpowDiff_sum_ge209 {σ : ℝ} (hσ : 9 / 16 ≤ σ) :
    (47 / 96 : ℝ) ≤ ∑ k ∈ Finset.range 512, rpowDiff208 σ (2 * k + 1) := by
  have hσ0 : 0 < σ := by linarith
  have hpart : (∑ m ∈ Finset.range 1024, rpowDiff208 σ (m + 1)) =
      (∑ k ∈ Finset.range 512, rpowDiff208 σ (2 * k + 1)) +
        (∑ k ∈ Finset.range 512, rpowDiff208 σ (2 * k + 2)) :=
    sum_rpowDiff_partition208 σ 512
  have htel : (∑ m ∈ Finset.range 1024, rpowDiff208 σ (m + 1)) =
      1 - (((1025 : ℕ)) : ℝ) ^ (-σ) :=
    sum_rpowDiff_telescope208 σ 1024
  have hle := odd_rpowDiff_ge208 hσ0 512
  have hpow := rpow1025_neg_le209 hσ
  have hsum : (47 / 48 : ℝ) ≤ ∑ m ∈ Finset.range 1024, rpowDiff208 σ (m + 1) := by
    rw [htel]
    linarith [hpow]
  rw [hpart] at hsum
  linarith [hsum, hle]

/-! ## 3. Sharper bracket and per-pair real-part lower bound -/

/-- **Bracket lower bound:** for `σ ≥ 9/16`, `|t| ≤ 1/8`, `1 ≤ x ≤ 1024`,
`σ cos(t log x) + t sin(t log x) ≥ 63/512`. Indeed `|t log x| ≤ 5/4`, so
`cos ≥ 1 - (5/4)^2/2 = 7/32`, and `t sin(t log x) ≥ 0`; then
`σ cos ≥ (9/16)·(7/32) = 63/512`. -/
theorem bracket_ge209 {σ t x : ℝ} (hσ : 9 / 16 ≤ σ) (ht : |t| ≤ 1 / 8)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 1024) :
    (63 / 512 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
  have hxpos : 0 < x := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hlog10 : Real.log x ≤ 10 := by
    have h1024 : ((1024 : ℕ) : ℝ) = (1024 : ℝ) := by norm_num
    have h := log_le_ten207 (n := 1024) (by norm_num) (by norm_num)
    rw [h1024] at h
    exact (Real.log_le_log hxpos hx2).trans h
  set θ : ℝ := t * Real.log x with hθdef
  have hθ : |θ| ≤ 5 / 4 := by
    rw [hθdef, abs_mul, abs_of_nonneg hlog0]
    calc |t| * Real.log x ≤ (1 / 8) * 10 :=
          mul_le_mul ht hlog10 hlog0 (by norm_num)
      _ = 5 / 4 := by norm_num
  have hcos : (7 / 32 : ℝ) ≤ Real.cos θ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 : θ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
    norm_num at h2
    linarith [h1, h2]
  have hsin_nonneg : 0 ≤ t * Real.sin θ := by
    rcases le_total 0 t with ht0 | ht0
    · have hθ0 : 0 ≤ θ := by
        rw [hθdef]
        exact mul_nonneg ht0 hlog0
      have hθπ : θ ≤ Real.pi :=
        (le_trans (le_abs_self θ) hθ).trans (by linarith [Real.pi_gt_three])
      exact mul_nonneg ht0 (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ)
    · have hθ0 : θ ≤ 0 := by
        rw [hθdef]
        exact mul_nonpos_of_nonpos_of_nonneg ht0 hlog0
      have hθπ : -Real.pi ≤ θ := by
        have h5 : -(5 / 4 : ℝ) ≤ θ := by linarith [neg_abs_le θ, hθ]
        linarith [Real.pi_gt_three, h5]
      exact mul_nonneg_of_nonpos_of_nonpos ht0
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ0 hθπ)
  have hσcos : (63 / 512 : ℝ) ≤ σ * Real.cos θ := by
    have hc0 : (0 : ℝ) ≤ Real.cos θ := by linarith [hcos]
    calc (63 / 512 : ℝ) = (9 / 16) * (7 / 32) := by norm_num
      _ ≤ (9 / 16) * Real.cos θ :=
          mul_le_mul_of_nonneg_left hcos (by norm_num)
      _ ≤ σ * Real.cos θ := mul_le_mul_of_nonneg_right hσ hc0
  linarith [hσcos, hsin_nonneg]

/-- **Real-part lower bound per pair:** for `9/16 ≤ Re s` and
`|Im s| ≤ 1/8`, `k < 512`,
`Re (etaPair s k) ≥ (63/512)·((2k+1)^{-σ} - (2k+2)^{-σ})/σ`. -/
theorem re_etaPair_ge209 {s : ℂ} (hσ : (9 / 16 : ℝ) ≤ s.re)
    (ht : |s.im| ≤ 1 / 8) {k : ℕ} (hk : k < 512) :
    (63 / 512) * ((((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re) -
        (((2 * k + 2 : ℕ)) : ℝ) ^ (-s.re)) / s.re ≤ (etaPair203 s k).re := by
  have hspos : 0 < s.re := by linarith
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  set b : ℝ := (((2 * k + 2 : ℕ)) : ℝ) with hb_def
  have ha1 : (1 : ℝ) ≤ a := by
    rw [ha_def]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have hab : a ≤ b := by
    rw [ha_def, hb_def]
    exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hb_eq : b = a + 1 := by
    rw [ha_def, hb_def]
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) (Set.Icc a b) := by
    have h := continuousOn_cpow208 (s := s) (a := a) (by linarith [ha1])
    rw [hb_eq]
    exact h
  have hInt : IntervalIntegrable (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hIntSF : IntervalIntegrable (fun x : ℝ => s * ((x : ℂ)) ^ (-s - 1)) volume a b :=
    (hcont.const_mul s).intervalIntegrable_of_Icc hab
  have hform := etaPair_eq_s_mul_integral208 s hspos k
  have hre_eq : (etaPair203 s k).re =
      ∫ x in a..b, (s * ((x : ℂ)) ^ (-s - 1)).re := by
    calc (etaPair203 s k).re
        = (s * ∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re := by
          rw [hform]
      _ = (∫ x in a..b, s * ((x : ℂ)) ^ (-s - 1)).re := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ x in a..b, (s * ((x : ℂ)) ^ (-s - 1)).re := by
          simpa using (intervalIntegral.intervalIntegral_re hIntSF).symm
  have hIntReSF : IntervalIntegrable (fun x : ℝ => (s * ((x : ℂ)) ^ (-s - 1)).re)
      volume a b :=
    (Complex.continuous_re.comp_continuousOn (hcont.const_mul s)).intervalIntegrable_of_Icc hab
  have hmem209 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro h
    linarith [h.1, ha1]
  have hIntBound : IntervalIntegrable (fun x : ℝ => (63 / 512) * x ^ (-s.re - 1))
      volume a b :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hmem209)).const_mul _
  have hpt : ∀ x ∈ Set.Icc a b,
      (63 / 512) * x ^ (-s.re - 1) ≤ (s * ((x : ℂ)) ^ (-s - 1)).re := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := ha1.trans hx.1
    have hx1024 : x ≤ 1024 := by
      refine hx.2.trans ?_
      rw [hb_def]
      exact_mod_cast (by omega : 2 * k + 2 ≤ 1024)
    have hxpos : 0 < x := by linarith
    rw [mul_cpow_re208 hxpos s]
    have hbracket := bracket_ge209 hσ ht hx1 hx1024
    have hnn : (0 : ℝ) ≤ x ^ (-s.re - 1) := Real.rpow_nonneg hxpos.le _
    calc (63 / 512) * x ^ (-s.re - 1)
        ≤ (s.re * Real.cos (s.im * Real.log x) +
            s.im * Real.sin (s.im * Real.log x)) * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right hbracket hnn
      _ = x ^ (-s.re - 1) * (s.re * Real.cos (s.im * Real.log x) +
            s.im * Real.sin (s.im * Real.log x)) := by ring
  have hIntMono := intervalIntegral.integral_mono_on hab hIntBound hIntReSF hpt
  have hIntVal : (∫ x in a..b, (63 / 512) * x ^ (-s.re - 1)) =
      (63 / 512) * (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
    rw [intervalIntegral.integral_const_mul, hb_eq,
      integral_rpow_eq208 hspos (a := a) (by linarith [ha1])]
    ring
  rw [hre_eq]
  exact hIntVal.ge.trans hIntMono

/-! ## 4. Norm and tail on `[9/16, 1] × [-1/8, 1/8]` -/

/-- `‖s‖ ≤ 9/8` on the box: `‖s‖^2 ≤ 1 + 1/64 = 65/64 ≤ (9/8)^2`. -/
theorem norm_le209 {s : ℂ} (hσ1 : (9 / 16 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht : |s.im| ≤ 1 / 8) : ‖s‖ ≤ 9 / 8 := by
  have hre2 : s.re ^ 2 ≤ (1 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - s.re by linarith)
      (show (0 : ℝ) ≤ 1 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (1 / 8) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 8 - s.im by linarith)
      (show (0 : ℝ) ≤ 1 / 8 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (9 / 8) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg s]

/-- Tail at `K = 512` on the box: `≤ 1/24`. The extremal factors are
`‖s‖ ≤ 9/8`, `1024^{-σ} ≤ 1024^{-9/16} ≤ 1/48` and `1/σ ≤ 16/9`, whose
product is `(9/8)·(1/48)·(16/9) = 1/24`. -/
theorem tail_le209_512 {s : ℂ} (hσ1 : (9 / 16 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 1)
    (ht : |s.im| ≤ 1 / 8) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k‖ ≤ (1 / 24 : ℝ) := by
  have htail := norm_dirichletEta_tail_le205 s (by linarith) (K := 512) (by norm_num)
  rw [show (2 * (512 : ℕ) : ℝ) = 1024 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (1024 : ℝ) ^ (-s.re) ≤ 1 / 48 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith : (-s.re) ≤ -(9 / 16 : ℝ))).trans ?_
    exact rpow1024_neg_nine_sixteenths_le209
  have hinv : 1 / s.re ≤ 16 / 9 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9 / 16) hσ1
    norm_num at h ⊢
    exact h
  have hnorm := norm_le209 hσ1 hσ2 ht
  calc ‖s‖ * (1024 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((1024 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (9 / 8) * ((1 / 48) * (16 / 9)) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 1 / 24 := by norm_num

/-! ## 5. Tier A: certified box on `[9/16, 1] × [-1/8, 1/8]` -/

/-- **Tier A certified box:** for every complex `s` with
`9/16 ≤ Re s ≤ 1` and `|Im s| ≤ 1/8`, `‖η(s)‖ ≥ 1/100`. The proof is
analytic: per-pair real-part lower bound with bracket `63/512`, odd
secant sum `≥ 47/96` with `1/σ ≥ 1`, and tail `≤ 1/24` at `K = 512`,
giving `Re η(s) ≥ 987/16384 - 1/24 = 913/49152 ≥ 1/100`. -/
theorem eta_lower_lowermid_box209 :
    ∀ s : ℂ, (9 / 16 : ℝ) ≤ s.re → s.re ≤ 1 → |s.im| ≤ (1 / 8 : ℝ) →
      (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht
  have hspos : 0 < s.re := by linarith
  have hodd_ge := odd_rpowDiff_sum_ge209 hσ1
  have hpart_re : (987 / 16384 : ℝ) ≤ ∑ k ∈ Finset.range 512, (etaPair203 s k).re := by
    have hterm : ∀ k ∈ Finset.range 512,
        (63 / 512) * (rpowDiff208 s.re (2 * k + 1)) / s.re ≤ (etaPair203 s k).re := by
      intro k hk
      exact re_etaPair_ge209 hσ1 ht (Finset.mem_range.mp hk)
    have hinv : (1 : ℝ) ≤ 1 / s.re := by
      have h := one_div_le_one_div_of_le hspos hσ2
      norm_num at h ⊢
      exact h
    calc (987 / 16384 : ℝ) = (63 / 512) * 1 * (47 / 96) := by norm_num
      _ ≤ (63 / 512) * (1 / s.re) * (∑ k ∈ Finset.range 512, rpowDiff208 s.re (2 * k + 1)) := by
          have hstep1 : (63 / 512) * (1 : ℝ) * (47 / 96) ≤
              (63 / 512) * (1 / s.re) * (47 / 96) := by
            have h := mul_le_mul_of_nonneg_right hinv
              (show (0 : ℝ) ≤ (63 / 512) * (47 / 96) by norm_num)
            linarith [h]
          have hstep2 : (63 / 512) * (1 / s.re) * (47 / 96) ≤
              (63 / 512) * (1 / s.re) *
                (∑ k ∈ Finset.range 512, rpowDiff208 s.re (2 * k + 1)) :=
            mul_le_mul_of_nonneg_left hodd_ge
              (mul_nonneg (by norm_num) (one_div_nonneg.mpr hspos.le))
          linarith [hstep1, hstep2]
      _ = ∑ k ∈ Finset.range 512, (63 / 512) * (rpowDiff208 s.re (2 * k + 1)) / s.re := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ ≤ ∑ k ∈ Finset.range 512, (etaPair203 s k).re :=
          Finset.sum_le_sum hterm
  have htail := tail_le209_512 hσ1 hσ2 ht
  have hre : (dirichletEta s).re =
      (∑ k ∈ Finset.range 512, etaPair203 s k).re +
        (dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k).re := by
    rw [← Complex.add_re]
    congr 1
    ring
  have htail_re : -(1 / 24 : ℝ) ≤
      (dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k).re := by
    have h := Complex.abs_re_le_norm (dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k)
    have h2 := abs_le.mp (h.trans htail)
    exact h2.1
  have hnorm_re : (1 / 100 : ℝ) ≤ (dirichletEta s).re := by
    rw [hre, re_sum206]
    linarith [hpart_re, htail_re]
  calc (1 / 100 : ℝ) ≤ (dirichletEta s).re := hnorm_re
    _ ≤ |(dirichletEta s).re| := le_abs_self _
    _ ≤ ‖dirichletEta s‖ := Complex.abs_re_le_norm _

end

end ProofGen.Erdos479
