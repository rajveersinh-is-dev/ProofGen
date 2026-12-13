module

public import ProofGen.Erdos479.Phase207MiddlePrep
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Erdős Problem 479: Phase 208 — correlated pair enclosure via the integral form

Phase 207 enclosed each summand `(2k+1)^{-s}` and `(2k+2)^{-s}` independently
and subtracted the boxes. Each summand box has width driven by
`(σ-width)·log n`, `(t-width)·log n` and `(log width)·σ`, and summing those
widths over `K` pairs grows with `K`, so the `K = 512` enclosure is valid but
vacuous. This file replaces the independent difference by the exact integral
form

`(2k+1)^{-s} - (2k+2)^{-s} = s · ∫_{2k+1}^{2k+2} x^{-s-1} dx`,

encloses the integrand on the unit interval (the exponent `-(s+1)·log x` is
enclosed using the hull of the Phase 206/207 integer log intervals at
`2k+1` and `2k+2`), integrates over the unit-length interval (the integral
box is the integrand box itself), and multiplies by the `s`-box. The width of
the correlated pair box then carries the factor `(2k+1)^{-σ-1}` instead of
`(2k+2)^{-σ}`: the sum of pair widths over `512` pairs is bounded by an
explicit constant times `(σ-width + t-width)` plus an explicit log-width
slack, against an independent-difference bound larger by a factor growing
like `2k+1`.

## Contents

* `etaPair_eq_s_mul_integral208`: the exact integral form, by FTC-2
  (`intervalIntegral.integral_eq_sub_of_hasDerivAt`) applied to
  `y ↦ (y:ℂ)^{-s}/(-s)`, whose derivative is `y^{-s-1}` by Mathlib's
  `hasDerivAt_ofReal_cpow_const'` on positive reals.
* `cpow_real_eq_exp208`: `x^{-w} = exp(-Re w · log x - i Im w · log x)` for
  real `x > 0`, the pointwise form used for the integrand enclosure.
* `mul_cpow_re208`: real part of the integrand times `s`.
* `logPair208`: hull of the integer log intervals at `2k+1` and `2k+2`,
  containing `log x` for every `x ∈ [2k+1, 2k+2]`.
* `RatInterval.expAll208`: interval `exp` enclosure for arbitrary rational
  endpoints (via `expRatAll` at both ends, no `|a| ≤ 16` restriction), with
  `cexp_mem_cexpAll208`.
* `integrandBox208` / `integralBox208` / `pairBox208` and
  `mem_pairBox208`: the correlated pair enclosure for `k < 512`.
* Width comparison (Section 6): `sum_width_pair208_le` bounds the sum of
  correlated pair widths; `sum_width_indPair208_le` bounds the analogous
  independent-difference widths (built from the same exp/cos boxes applied
  to each summand separately).
* `eta_lower_half_box208` (Section 7, Tier A): the analytic certificate
  `‖η(s)‖ ≥ 1/100` on `[1/2, 9/16] × [-1/8, 1/8]` at `K = 512`, proved from
  the integral form by a real-part lower bound per pair (not by evaluating
  the 512-term interval sum in the kernel).

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory
open scoped Topology Interval

noncomputable section

/-! ## 1. The exact integral form of the paired term -/

/-- Continuity of the integrand `x ↦ (x:ℂ)^{-s-1}` on `[a, a+1]` for `a > 0`:
the base stays in the slit plane since its real part is positive. -/
theorem continuousOn_cpow208 {s : ℂ} {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) (Set.Icc a (a + 1)) := by
  apply ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
  simp [Complex.slitPlane, hxpos]

/-- The integrand is interval integrable on `[a, a+1]` for `a > 0`. -/
theorem intervalIntegrable_cpow208 {s : ℂ} {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) volume a (a + 1) :=
  (continuousOn_cpow208 ha).intervalIntegrable_of_Icc (by linarith)

/-- **Exact integral form:** for `0 < Re s`,
`(2k+1)^{-s} - (2k+2)^{-s} = s · ∫_{2k+1}^{2k+2} x^{-s-1} dx`.

The antiderivative of `y ↦ (y:ℂ)^{-s-1}` on positive reals is
`y ↦ (y:ℂ)^{-s}/(-s)`: this is `hasDerivAt_ofReal_cpow_const'` with
`r = -s - 1`. FTC-2 (`intervalIntegral.integral_eq_sub_of_hasDerivAt`) then
gives `∫ = F(b) - F(a) = (a^{-s} - b^{-s})/s`. -/
theorem etaPair_eq_s_mul_integral208 (s : ℂ) (hs : 0 < s.re) (k : ℕ) :
    etaPair203 s k =
      s * ∫ x in (((2 * k + 1 : ℕ) : ℝ))..(((2 * k + 2 : ℕ) : ℝ)), ((x : ℂ)) ^ (-s - 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  set a : ℝ := ((2 * k + 1 : ℕ) : ℝ) with ha_def
  have ha1 : (1 : ℝ) ≤ a := by
    rw [ha_def]
    exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
  have hb : (((2 * k + 2 : ℕ) : ℝ)) = a + 1 := by
    rw [ha_def]
    push_cast
    ring
  have hderiv : ∀ x ∈ Set.uIcc a (a + 1),
      HasDerivAt (fun y : ℝ => ((y : ℂ)) ^ (-s) / (-s)) (((x : ℂ)) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)] at hx
    have hxpos : 0 < x := lt_of_lt_of_le (by linarith) hx.1
    have h := hasDerivAt_ofReal_cpow_const' hxpos.ne' (r := -s - 1) (by
      intro hrr
      apply hs0
      linear_combination -hrr)
    have e : (-s - 1) + 1 = -s := by ring
    rw [e] at h
    exact h
  have hint : IntervalIntegrable (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) volume a (a + 1) :=
    intervalIntegrable_cpow208 (by linarith)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hb]
  have hcast : (((2 * k + 1 : ℕ) : ℂ)) = ((a : ℂ)) := by
    rw [ha_def]
    push_cast
    ring
  have hcast2 : (((2 * k + 2 : ℕ) : ℂ)) = (((a + 1 : ℝ)) : ℂ) := by
    rw [ha_def]
    push_cast
    ring
  rw [etaPair203, hcast, hcast2, hFTC]
  field_simp
  ring

/-- **Pointwise exponential form:** for real `x > 0` and any complex `w`,
`x^{-w} = exp(-Re w · log x + i (-Im w · log x))`. This is the form in which
the integrand `x^{-s-1}` (take `w = s + 1`) is enclosed. -/
theorem cpow_real_eq_exp208 {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x : ℂ)) ^ (-w) =
      Complex.exp (((-w.re * Real.log x : ℝ) : ℂ) +
        ((-w.im * Real.log x : ℝ) : ℂ) * Complex.I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0]
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) :=
    (Complex.ofReal_log hx.le).symm
  rw [hlog]
  congr 1
  calc (Real.log x : ℂ) * (-w)
      = (Real.log x : ℂ) * (-(((w.re : ℂ)) + ((w.im : ℂ)) * Complex.I)) := by
        rw [Complex.re_add_im]
    _ = (((-w.re * Real.log x : ℝ) : ℂ) +
        ((-w.im * Real.log x : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring

/-- Real part of `s · x^{-s-1}` for real `x > 0`: writing `s = σ + it` and
`θ = t · log x`, it equals `x^{-σ-1} (σ cos θ + t sin θ)`. -/
theorem mul_cpow_re208 {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (s * ((x : ℂ)) ^ (-s - 1)).re =
      x ^ (-s.re - 1) * (s.re * Real.cos (s.im * Real.log x) +
        s.im * Real.sin (s.im * Real.log x)) := by
  have h1 := cpow_real_eq_exp208 hx (s + 1)
  have hre : (s + 1).re = s.re + 1 := by simp
  have him : (s + 1).im = s.im := by simp
  rw [show (-s - 1) = -(s + 1) by ring, h1, hre, him, Complex.exp_add,
    ← Complex.ofReal_exp]
  have hexp : Real.exp (-(s.re + 1) * Real.log x) = x ^ (-s.re - 1) := by
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring
  rw [hexp]
  have hwx : ((((x ^ (-s.re - 1) : ℝ)) : ℂ) *
      Complex.exp (((-s.im * Real.log x : ℝ) : ℂ) * Complex.I)).re =
      x ^ (-s.re - 1) * Real.cos (s.im * Real.log x) := by
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re, Complex.exp_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero,
      Real.exp_zero]
    rw [show (-s.im * Real.log x) = -(s.im * Real.log x) by ring, Real.cos_neg]
    ring
  have hwy : ((((x ^ (-s.re - 1) : ℝ)) : ℂ) *
      Complex.exp (((-s.im * Real.log x : ℝ) : ℂ) * Complex.I)).im =
      -(x ^ (-s.re - 1) * Real.sin (s.im * Real.log x)) := by
    rw [Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re, Complex.exp_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero,
      Real.exp_zero]
    rw [show (-s.im * Real.log x) = -(s.im * Real.log x) by ring, Real.sin_neg]
    ring
  rw [Complex.mul_re, hwx, hwy]
  ring

/-! ## 2. The log interval over a unit interval `[2k+1, 2k+2]` -/

/-- The lower endpoint of `logI207 n` is nonnegative for `1 ≤ n ≤ 1024`:
for `n ≤ 4` this is explicit, and for `n ≥ 5` the width-`1/4` interval
around `log n ≥ log 5 ≥ 1/4` stays nonnegative. -/
theorem logI207_lo_nonneg208 {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    0 ≤ (logI207 n).lo := by
  by_cases hn1 : n = 1
  · subst hn1
    have e : logI207 1 = RatInterval.point 0 := rfl
    rw [e]
    norm_num [RatInterval.point]
  by_cases hn2 : n = 2
  · subst hn2
    have e : logI207 2 = logGrid16I207 11 := rfl
    rw [e]
    norm_num [logGrid16I207]
  by_cases hn3 : n = 3
  · subst hn3
    have e : logI207 3 = logGrid16I207 17 := rfl
    rw [e]
    norm_num [logGrid16I207]
  by_cases hn4 : n = 4
  · subst hn4
    have e : logI207 4 = logGrid16I207 22 := rfl
    rw [e]
    norm_num [logGrid16I207]
  · have h5 : 5 ≤ n := by omega
    have e : logI207 n =
        Classical.choose (exists_logRat_mem206 n (by omega) hN) := by
      unfold logI207
      rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4,
        dite_eq_left ⟨h5, hN⟩]
    have hmem := mem_logI207 n h1 hN
    have hwid : ((logI207 n).hi : ℝ) - ((logI207 n).lo : ℝ) ≤ 1 / 4 := by
      have h2 : (((logI207 n).hi - (logI207 n).lo : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by
        exact_mod_cast logI207_width n h1 hN
      push_cast at h2
      norm_num at h2 ⊢
      exact h2
    have hlog5 : (1 / 4 : ℝ) ≤ Real.log 5 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      refine (Real.exp_le_exp.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans ?_
      have h := Real.exp_one_lt_d9
      norm_num at h ⊢
      linarith
    have hlogn : Real.log 5 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast h5)
    have hreal : (0 : ℝ) ≤ ((logI207 n).lo : ℝ) := by linarith [hmem.1, hmem.2, hwid, hlog5, hlogn]
    rw [e] at hreal ⊢
    exact_mod_cast hreal

/-- Log interval over the unit interval `[2k+1, 2k+2]`: the hull from the
lower endpoint at `2k+1` to the upper endpoint at `2k+2` of the Phase 207
log intervals; junk `[0, 0]` for `2k+2 > 1024`. -/
def logPair208 (k : ℕ) : RatInterval :=
  if h : 2 * k + 2 ≤ 1024 then
    ⟨(logI207 (2 * k + 1)).lo, (logI207 (2 * k + 2)).hi, by
      have hm1 := mem_logI207 (2 * k + 1) (by omega) (by omega)
      have hm2 := mem_logI207 (2 * k + 2) (by omega) (by omega)
      have hle : ((logI207 (2 * k + 1)).lo : ℝ) ≤ ((logI207 (2 * k + 2)).hi : ℝ) :=
        hm1.1.trans ((Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * k + 1))
          (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2))).trans hm2.2)
      exact_mod_cast hle⟩
  else RatInterval.point 0

/-- The unfolding equation for `logPair208 k` when `k < 512`. -/
theorem logPair208_eq {k : ℕ} (hk : k < 512) :
    logPair208 k = ⟨(logI207 (2 * k + 1)).lo, (logI207 (2 * k + 2)).hi, by
      have hm1 := mem_logI207 (2 * k + 1) (by omega) (by omega)
      have hm2 := mem_logI207 (2 * k + 2) (by omega) (by omega)
      have hle : ((logI207 (2 * k + 1)).lo : ℝ) ≤ ((logI207 (2 * k + 2)).hi : ℝ) :=
        hm1.1.trans ((Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * k + 1))
          (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2))).trans hm2.2)
      exact_mod_cast hle⟩ := by
  unfold logPair208
  rw [dite_eq_left (by omega : 2 * k + 2 ≤ 1024)]

/-- **Membership:** `log x ∈ logPair208 k` for `x ∈ [2k+1, 2k+2]`, `k < 512`,
by monotonicity of `log` and the integer log intervals at the endpoints. -/
theorem mem_logPair208 {k : ℕ} (hk : k < 512) {x : ℝ}
    (hx1 : (((2 * k + 1 : ℕ)) : ℝ) ≤ x) (hx2 : x ≤ (((2 * k + 2 : ℕ)) : ℝ)) :
    (logPair208 k).Mem (Real.log x) := by
  rw [logPair208_eq hk]
  have hm1 := mem_logI207 (2 * k + 1) (by omega) (by omega)
  have hm2 := mem_logI207 (2 * k + 2) (by omega) (by omega)
  have hxpos : 0 < x :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < 2 * k + 1)) hx1
  constructor
  · exact hm1.1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * k + 1)) hx1)
  · exact (Real.log_le_log hxpos hx2).trans hm2.2

/-- Lower endpoint of `logPair208 k` is nonnegative. -/
theorem logPair208_lo_nonneg {k : ℕ} (hk : k < 512) : 0 ≤ (logPair208 k).lo := by
  rw [logPair208_eq hk]
  exact logI207_lo_nonneg208 (by omega) (by omega)

/-- Upper endpoint of `logPair208 k` is at most `41/4` (as a real). -/
theorem logPair208_hi_le {k : ℕ} (hk : k < 512) :
    ((logPair208 k).hi : ℝ) ≤ 41 / 4 := by
  rw [logPair208_eq hk]
  exact (logI207_lo_bounds (by omega) (by omega)).2.2.2

/-- **Width of `logPair208`:** at most `1/2 + 1/(2k+1)` as a real number:
`1/4` from each integer log interval plus `log((2k+2)/(2k+1)) ≤ 1/(2k+1)`. -/
theorem logPair208_width_le {k : ℕ} (hk : k < 512) :
    (((logPair208 k).hi - (logPair208 k).lo : ℚ) : ℝ) ≤
      1 / 2 + 1 / (((2 * k + 1 : ℕ)) : ℝ) := by
  have hm1 := mem_logI207 (2 * k + 1) (by omega) (by omega)
  have hm2 := mem_logI207 (2 * k + 2) (by omega) (by omega)
  have hw1 : ((logI207 (2 * k + 1)).hi : ℝ) - ((logI207 (2 * k + 1)).lo : ℝ) ≤ 1 / 4 := by
    have h2 : (((logI207 (2 * k + 1)).hi - (logI207 (2 * k + 1)).lo : ℚ) : ℝ) ≤
        ((1 / 4 : ℚ) : ℝ) := by
      exact_mod_cast logI207_width (2 * k + 1) (by omega) (by omega)
    push_cast at h2
    norm_num at h2 ⊢
    exact h2
  have hw2 : ((logI207 (2 * k + 2)).hi : ℝ) - ((logI207 (2 * k + 2)).lo : ℝ) ≤ 1 / 4 := by
    have h2 : (((logI207 (2 * k + 2)).hi - (logI207 (2 * k + 2)).lo : ℚ) : ℝ) ≤
        ((1 / 4 : ℚ) : ℝ) := by
      exact_mod_cast logI207_width (2 * k + 2) (by omega) (by omega)
    push_cast at h2
    norm_num at h2 ⊢
    exact h2
  have hdiff : Real.log (((2 * k + 2 : ℕ)) : ℝ) - Real.log (((2 * k + 1 : ℕ)) : ℝ) ≤
      1 / (((2 * k + 1 : ℕ)) : ℝ) := by
    have hpos1 : (0 : ℝ) < (((2 * k + 1 : ℕ)) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k + 1)
    have hpos2 : (0 : ℝ) < (((2 * k + 2 : ℕ)) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k + 2)
    have hlogeq : Real.log (((2 * k + 2 : ℕ)) : ℝ) - Real.log (((2 * k + 1 : ℕ)) : ℝ) =
        Real.log ((((2 * k + 2 : ℕ)) : ℝ) / (((2 * k + 1 : ℕ)) : ℝ)) := by
      rw [Real.log_div hpos2.ne' hpos1.ne']
    rw [hlogeq]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    rw [div_sub_one hpos1.ne']
    congr 1
    push_cast
    ring_nf
  have hcast : (((logPair208 k).hi - (logPair208 k).lo : ℚ) : ℝ) =
      ((logI207 (2 * k + 2)).hi : ℝ) - ((logI207 (2 * k + 1)).lo : ℝ) := by
    rw [logPair208_eq hk]
    push_cast
    ring
  rw [hcast]
  linarith [hm1.1, hm1.2, hm2.1, hm2.2, hw1, hw2, hdiff]

/-! ## 3. Interval `exp` enclosure without a range restriction -/

namespace RatInterval

/-- **Interval enclosure of `exp` for arbitrary rational endpoints:**
lower endpoint from `expRatAll` at `I.lo`, upper from `expRatAll` at
`I.hi` (order-10 Taylor with the Phase 204 range reduction `expScale`). -/
def expAll208 (I : RatInterval) : RatInterval where
  lo := (expRatAll I.lo 10 (by norm_num)).lo
  hi := (expRatAll I.hi 10 (by norm_num)).hi
  valid := by
    have h1 : ((expRatAll I.lo 10 (by norm_num)).lo : ℝ) ≤ Real.exp (I.lo : ℝ) :=
      (exp_mem_expRatAll I.lo 10 (by norm_num)).1
    have h2 : Real.exp (I.lo : ℝ) ≤ Real.exp (I.hi : ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast I.valid)
    have h3 : Real.exp (I.hi : ℝ) ≤ ((expRatAll I.hi 10 (by norm_num)).hi : ℝ) :=
      (exp_mem_expRatAll I.hi 10 (by norm_num)).2
    have h4 : ((expRatAll I.lo 10 (by norm_num)).lo : ℝ) ≤
        ((expRatAll I.hi 10 (by norm_num)).hi : ℝ) :=
      h1.trans (h2.trans h3)
    exact_mod_cast h4

/-- **Membership for `expAll208`.** -/
theorem mem_expAll208 {I : RatInterval} {x : ℝ} (hx : I.Mem x) :
    (expAll208 I).Mem (Real.exp x) := by
  have hlo : (expAll208 I).lo = (expRatAll I.lo 10 (by norm_num)).lo := rfl
  have hhi : (expAll208 I).hi = (expRatAll I.hi 10 (by norm_num)).hi := rfl
  constructor
  · rw [hlo]
    exact (exp_mem_expRatAll I.lo 10 (by norm_num)).1.trans (Real.exp_le_exp.mpr hx.1)
  · rw [hhi]
    exact (Real.exp_le_exp.mpr hx.2).trans (exp_mem_expRatAll I.hi 10 (by norm_num)).2

/-- **Complex exponential inclusion (unrestricted):** real/imaginary parts of
`exp (x + i y)` lie in the products of `expAll208` with the midpoint-Lipschitz
enclosures of `cos` and `sin`. -/
theorem cexp_mem_cexpAll208 {Ix Iy : RatInterval} {x y : ℝ} (hx : Ix.Mem x) (hy : Iy.Mem y) :
    (((expAll208 Ix).mul (cosRatLip Iy 10))).Mem
        (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)).re ∧
      (((expAll208 Ix).mul (sinRatLip Iy 10))).Mem
        (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)).im := by
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  constructor
  · rw [Complex.exp_re, hre, him]
    exact mem_mul (mem_expAll208 hx) (mem_cosRatLip hy 10)
  · rw [Complex.exp_im, hre, him]
    exact mem_mul (mem_expAll208 hx) (mem_sinRatLip hy 10)

end RatInterval

/-! ## 4. The integrand box, the integral box, and the correlated pair box -/

/-- Real-exponent box `-(σ+1)·L` of the integrand `x^{-s-1}`, `L ∈ logPair208 k`. -/
def expReBox208 (si : RatInterval) (k : ℕ) : RatInterval :=
  (si.add RatInterval.one).neg.mul (logPair208 k)

/-- Imaginary-exponent box `-t·L` of the integrand. -/
def expImBox208 (ti : RatInterval) (k : ℕ) : RatInterval :=
  ti.neg.mul (logPair208 k)

/-- Enclosure of `x^{-s-1}` (real and imaginary parts) for `x ∈ [2k+1, 2k+2]`
and `s` in `si × ti`, obtained by enclosing the exponent and applying the
complex exponential inclusion. -/
def integrandBox208 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  ((RatInterval.expAll208 (expReBox208 si k)).mul
      (RatInterval.cosRatLip (expImBox208 ti k) 10),
    (RatInterval.expAll208 (expReBox208 si k)).mul
      (RatInterval.sinRatLip (expImBox208 ti k) 10))

/-- The integral box over the unit interval `[2k+1, 2k+2]`: since the interval
has length `1`, the integral of a function enclosed pointwise in `I` is
enclosed in `I` itself (`mem_intervalIntegral208`). -/
def integralBox208 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  integrandBox208 si ti k

/-- **Membership for the integrand box:** for `x > 0` with
`log x ∈ logPair208 k` and `s ∈ si × ti`, the box encloses `x^{-s-1}`. -/
theorem mem_integrandBox208 {si ti : RatInterval} {s : ℂ} {x : ℝ} {k : ℕ}
    (hx : 0 < x) (hσ : si.Mem s.re) (ht : ti.Mem s.im)
    (hlog : (logPair208 k).Mem (Real.log x)) :
    (integrandBox208 si ti k).1.Mem (((x : ℂ)) ^ (-s - 1)).re ∧
      (integrandBox208 si ti k).2.Mem (((x : ℂ)) ^ (-s - 1)).im := by
  have hU : (expReBox208 si k).Mem (-(s.re + 1) * Real.log x) :=
    RatInterval.mem_mul
      (RatInterval.mem_neg (RatInterval.mem_add hσ RatInterval.mem_one)) hlog
  have hV : (expImBox208 ti k).Mem (-s.im * Real.log x) :=
    RatInterval.mem_mul (RatInterval.mem_neg ht) hlog
  have hce := RatInterval.cexp_mem_cexpAll208 hU hV
  have hform : ((x : ℂ)) ^ (-s - 1) =
      Complex.exp (((-(s.re + 1) * Real.log x : ℝ) : ℂ) +
        ((-s.im * Real.log x : ℝ) : ℂ) * Complex.I) := by
    have h := cpow_real_eq_exp208 hx (s + 1)
    rw [show (-s - 1) = -(s + 1) by ring]
    simpa using h
  rw [hform]
  exact hce

/-- **Integral enclosure over a unit interval:** if `g` is interval integrable
on `[a, b]`, `b - a = 1`, and `g x ∈ I` on `[a, b]`, then `∫ g ∈ I`, by
monotonicity of the integral against the constant bounds. -/
theorem mem_intervalIntegral208 {g : ℝ → ℝ} {I : RatInterval} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hI : ∀ x ∈ Set.Icc a b, I.Mem (g x)) (hlen : b - a = 1) :
    I.Mem (∫ x in a..b, g x) := by
  constructor
  · have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const hg
      (fun x hx => (hI x hx).1)
    rw [intervalIntegral.integral_const] at h
    simp only [smul_eq_mul, hlen, one_mul] at h
    exact h
  · have h := intervalIntegral.integral_mono_on hab hg intervalIntegrable_const
      (fun x hx => (hI x hx).2)
    rw [intervalIntegral.integral_const] at h
    simp only [smul_eq_mul, hlen, one_mul] at h
    exact h

/-- **The correlated pair box:** `s · ∫_{2k+1}^{2k+2} x^{-s-1} dx` enclosed by
multiplying the `s`-box (in real/imaginary components) with the
integral box: `Re = σ·Jre - t·Jim`, `Im = σ·Jim + t·Jre`. -/
def pairBox208 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  ((si.mul (integralBox208 si ti k).1).sub (ti.mul (integralBox208 si ti k).2),
    (si.mul (integralBox208 si ti k).2).add (ti.mul (integralBox208 si ti k).1))

/-- **Membership for the correlated pair box:** for `k < 512`, `1/2 ≤ si.lo`
(hence `0 < Re s`), and `s ∈ si × ti`, `pairBox208 si ti k` encloses the
paired eta term `(2k+1)^{-s} - (2k+2)^{-s}`. -/
theorem mem_pairBox208 (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) {k : ℕ} (hk : k < 512) :
    (pairBox208 si ti k).1.Mem (etaPair203 s k).re ∧
      (pairBox208 si ti k).2.Mem (etaPair203 s k).im := by
  have hσpos : (0 : ℝ) < s.re := by
    have h2 : ((1 / 2 : ℚ) : ℝ) ≤ ((si.lo : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [hσ.1, h2]
  set a : ℝ := (((2 * k + 1 : ℕ)) : ℝ) with ha_def
  set b : ℝ := (((2 * k + 2 : ℕ)) : ℝ) with hb_def
  have hab : a ≤ b := by
    rw [ha_def, hb_def]
    exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hlen : b - a = 1 := by
    rw [ha_def, hb_def]
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) (Set.Icc a b) := by
    have h := continuousOn_cpow208 (s := s) (a := a) (by
      rw [ha_def]; exact_mod_cast (by omega : 0 < 2 * k + 1))
    have hb2 : b = a + 1 := by
      rw [ha_def, hb_def]; push_cast; ring
    rw [hb2]
    exact h
  have hInt : IntervalIntegrable (fun x : ℝ => ((x : ℂ)) ^ (-s - 1)) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hIntRe : IntervalIntegrable (fun x : ℝ => (((x : ℂ)) ^ (-s - 1)).re) volume a b :=
    (Complex.continuous_re.comp_continuousOn hcont).intervalIntegrable_of_Icc hab
  have hIntIm : IntervalIntegrable (fun x : ℝ => (((x : ℂ)) ^ (-s - 1)).im) volume a b :=
    (Complex.continuous_im.comp_continuousOn hcont).intervalIntegrable_of_Icc hab
  have hmemInt : ∀ x ∈ Set.Icc a b,
      (integrandBox208 si ti k).1.Mem (((x : ℂ)) ^ (-s - 1)).re ∧
        (integrandBox208 si ti k).2.Mem (((x : ℂ)) ^ (-s - 1)).im := by
    intro x hx
    have hxpos : 0 < x := by
      have h1 : (0 : ℝ) < a := by
        rw [ha_def]; exact_mod_cast (by omega : 0 < 2 * k + 1)
      linarith [hx.1]
    have hlog : (logPair208 k).Mem (Real.log x) :=
      mem_logPair208 hk hx.1 hx.2
    exact mem_integrandBox208 hxpos hσ ht hlog
  have hJre : (integralBox208 si ti k).1.Mem ((∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re) := by
    have hre : (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re =
        ∫ x in a..b, (((x : ℂ)) ^ (-s - 1)).re := by
      simpa using (intervalIntegral.intervalIntegral_re hInt).symm
    rw [hre]
    exact mem_intervalIntegral208 hab hIntRe (fun x hx => (hmemInt x hx).1) hlen
  have hJim : (integralBox208 si ti k).2.Mem ((∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im) := by
    have him : (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im =
        ∫ x in a..b, (((x : ℂ)) ^ (-s - 1)).im := by
      simpa using (intervalIntegral.intervalIntegral_im hInt).symm
    rw [him]
    exact mem_intervalIntegral208 hab hIntIm (fun x hx => (hmemInt x hx).2) hlen
  have hform := etaPair_eq_s_mul_integral208 s hσpos k
  constructor
  · have hre : (etaPair203 s k).re =
        s.re * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re -
          s.im * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im := by
      rw [hform, Complex.mul_re]
    rw [hre]
    exact RatInterval.mem_sub (RatInterval.mem_mul hσ hJre) (RatInterval.mem_mul ht hJim)
  · have him : (etaPair203 s k).im =
        s.re * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).im +
          s.im * (∫ x in a..b, ((x : ℂ)) ^ (-s - 1)).re := by
      rw [hform, Complex.mul_im]
    rw [him]
    exact RatInterval.mem_add (RatInterval.mem_mul hσ hJim) (RatInterval.mem_mul ht hJre)

/-- Real part of the correlated partial-sum box over `K` pairs. -/
def etaPartialReal208P (si ti : RatInterval) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (pairBox208 si ti k).1) K

/-- Imaginary part of the correlated partial-sum box over `K` pairs. -/
def etaPartialIm208P (si ti : RatInterval) (K : ℕ) : RatInterval :=
  RatInterval.sumRange206 (fun k => (pairBox208 si ti k).2) K

/-- **Membership for the correlated partial sum** for `K ≤ 512`. -/
theorem mem_etaPartial208P (si ti : RatInterval) (h1 : (1 / 2 : ℚ) ≤ si.lo)
    (s : ℂ) (hσ : si.Mem s.re) (ht : ti.Mem s.im) (K : ℕ) (hK : K ≤ 512) :
    (etaPartialReal208P si ti K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).re) ∧
      (etaPartialIm208P si ti K).Mem (∑ k ∈ Finset.range K, (etaPair203 s k).im) :=
  ⟨RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_pairBox208 si ti h1 s hσ ht (by omega)).1,
    RatInterval.mem_sumRange206 _ _ K
      fun k hk => (mem_pairBox208 si ti h1 s hσ ht (by omega)).2⟩

/-! ## 5. Width and absolute-bound lemmas for `RatInterval` -/

namespace RatInterval

/-- Width `hi - lo` of a rational interval. -/
def width208 (I : RatInterval) : ℚ := I.hi - I.lo

/-- Absolute bound `max |lo| |hi|` of a rational interval. -/
def absBound208 (I : RatInterval) : ℚ := max |I.lo| |I.hi|

/-- Width as a real number. -/
def widthR208 (I : RatInterval) : ℝ := ((I.width208 : ℚ) : ℝ)

/-- Absolute bound as a real number. -/
def absBR208 (I : RatInterval) : ℝ := ((I.absBound208 : ℚ) : ℝ)

theorem width208_nonneg (I : RatInterval) : 0 ≤ I.width208 := by
  unfold width208
  linarith [I.valid]

theorem absBound208_nonneg (I : RatInterval) : 0 ≤ I.absBound208 :=
  le_trans (abs_nonneg _) (le_max_left _ _)

theorem abs_le_absBound208 {I : RatInterval} {x : ℚ} (hx : I.lo ≤ x ∧ x ≤ I.hi) :
    |x| ≤ I.absBound208 := by
  unfold absBound208
  rw [abs_le]
  constructor
  · have h1 : -max |I.lo| |I.hi| ≤ -|I.lo| := by
      linarith [le_max_left |I.lo| |I.hi|]
    linarith [neg_abs_le I.lo, hx.1, h1]
  · have h2 : (I.hi : ℚ) ≤ max |I.lo| |I.hi| :=
      (le_abs_self _).trans (le_max_right _ _)
    linarith [hx.2, h2]

theorem width208_add (I J : RatInterval) :
    (I.add J).width208 = I.width208 + J.width208 := by
  unfold width208 add
  ring

theorem width208_neg (I : RatInterval) : I.neg.width208 = I.width208 := by
  unfold width208 neg
  ring

theorem width208_sub (I J : RatInterval) :
    (I.sub J).width208 = I.width208 + J.width208 := by
  rw [sub, width208_add, width208_neg]

/-- Product-difference bound at endpoints: for `a, b ∈ I` and `c, d ∈ J`,
`a·c - b·d ≤ width(I)·absBound(J) + width(J)·absBound(I)`. -/
theorem prod_sub_le208 {I J : RatInterval} {a b c d : ℚ}
    (ha : I.lo ≤ a ∧ a ≤ I.hi) (hb : I.lo ≤ b ∧ b ≤ I.hi)
    (hc : J.lo ≤ c ∧ c ≤ J.hi) (hd : J.lo ≤ d ∧ d ≤ J.hi) :
    a * c - b * d ≤ I.width208 * J.absBound208 + J.width208 * I.absBound208 := by
  have hwidth : ∀ {K : RatInterval} {x y : ℚ}, K.lo ≤ x ∧ x ≤ K.hi →
      K.lo ≤ y ∧ y ≤ K.hi → |x - y| ≤ K.width208 := by
    intro K x y hx hy
    rw [abs_le]
    unfold width208
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have e : a * c - b * d = (a - b) * c + b * (c - d) := by ring
  have h1 : (a - b) * c ≤ |a - b| * |c| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 : b * (c - d) ≤ |b| * |c - d| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h3 : |a - b| * |c| ≤ I.width208 * J.absBound208 :=
    mul_le_mul (hwidth ha hb) (abs_le_absBound208 hc) (abs_nonneg _)
      (width208_nonneg I)
  have h4 : |b| * |c - d| ≤ I.absBound208 * J.width208 :=
    mul_le_mul (abs_le_absBound208 hb) (hwidth hc hd) (abs_nonneg _)
      (absBound208_nonneg I)
  rw [e]
  have hcomm : J.width208 * I.absBound208 = I.absBound208 * J.width208 := by ring
  linarith [h1, h2, h3, h4, hcomm]

/-- **Width of a product interval:** `width(I·J) ≤ width(I)·absBound(J) +
width(J)·absBound(I)`, by checking all sixteen endpoint products. -/
theorem width208_mul_le (I J : RatInterval) :
    (I.mul J).width208 ≤ I.width208 * J.absBound208 + J.width208 * I.absBound208 := by
  have hendI : ∀ a : ℚ, a = I.lo ∨ a = I.hi → I.lo ≤ a ∧ a ≤ I.hi := by
    intro a ha
    rcases ha with rfl | rfl
    · exact ⟨le_rfl, I.valid⟩
    · exact ⟨I.valid, le_rfl⟩
  have hendJ : ∀ c : ℚ, c = J.lo ∨ c = J.hi → J.lo ≤ c ∧ c ≤ J.hi := by
    intro c hc
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, J.valid⟩
    · exact ⟨J.valid, le_rfl⟩
  have hprod : ∀ a b c d : ℚ, (a = I.lo ∨ a = I.hi) → (b = I.lo ∨ b = I.hi) →
      (c = J.lo ∨ c = J.hi) → (d = J.lo ∨ d = J.hi) →
      a * c - b * d ≤ I.width208 * J.absBound208 + J.width208 * I.absBound208 :=
    fun a b c d ha hb hc hd =>
      prod_sub_le208 (hendI a ha) (hendI b hb) (hendJ c hc) (hendJ d hd)
  suffices h : (I.mul J).hi ≤ (I.mul J).lo +
      (I.width208 * J.absBound208 + J.width208 * I.absBound208) by
    unfold width208 at h ⊢
    linarith [h]
  have hhi_eq : (I.mul J).hi =
      max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) := rfl
  have hlo_eq : (I.mul J).lo =
      min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) := rfl
  rw [hhi_eq, hlo_eq]
  simp only [min_add]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
    first
      | (have h := hprod I.lo I.lo J.lo J.lo (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl); linarith)
      | (have h := hprod I.lo I.lo J.lo J.hi (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl); linarith)
      | (have h := hprod I.lo I.lo J.hi J.lo (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl); linarith)
      | (have h := hprod I.lo I.lo J.hi J.hi (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl); linarith)
      | (have h := hprod I.lo I.hi J.lo J.lo (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl); linarith)
      | (have h := hprod I.lo I.hi J.lo J.hi (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl); linarith)
      | (have h := hprod I.lo I.hi J.hi J.lo (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl); linarith)
      | (have h := hprod I.lo I.hi J.hi J.hi (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl); linarith)
      | (have h := hprod I.hi I.lo J.lo J.lo (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl); linarith)
      | (have h := hprod I.hi I.lo J.lo J.hi (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl); linarith)
      | (have h := hprod I.hi I.lo J.hi J.lo (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl); linarith)
      | (have h := hprod I.hi I.lo J.hi J.hi (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl); linarith)
      | (have h := hprod I.hi I.hi J.lo J.lo (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl); linarith)
      | (have h := hprod I.hi I.hi J.lo J.hi (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl); linarith)
      | (have h := hprod I.hi I.hi J.hi J.lo (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl); linarith)
      | (have h := hprod I.hi I.hi J.hi J.hi (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl); linarith)

set_option maxHeartbeats 1600000 in
/-- Absolute bound of a product interval: `absBound(I·J) ≤ absBound(I)·absBound(J)`. -/
theorem absBound208_mul_le (I J : RatInterval) :
    (I.mul J).absBound208 ≤ I.absBound208 * J.absBound208 := by
  have hendI : ∀ a : ℚ, a = I.lo ∨ a = I.hi → I.lo ≤ a ∧ a ≤ I.hi := by
    intro a ha
    rcases ha with rfl | rfl
    · exact ⟨le_rfl, I.valid⟩
    · exact ⟨I.valid, le_rfl⟩
  have hendJ : ∀ c : ℚ, c = J.lo ∨ c = J.hi → J.lo ≤ c ∧ c ≤ J.hi := by
    intro c hc
    rcases hc with rfl | rfl
    · exact ⟨le_rfl, J.valid⟩
    · exact ⟨J.valid, le_rfl⟩
  have habs : ∀ a c : ℚ, (a = I.lo ∨ a = I.hi) → (c = J.lo ∨ c = J.hi) →
      |a * c| ≤ I.absBound208 * J.absBound208 := by
    intro a c ha hc
    rw [abs_mul]
    exact mul_le_mul (abs_le_absBound208 (hendI a ha)) (abs_le_absBound208 (hendJ c hc))
      (abs_nonneg _) (absBound208_nonneg I)
  have hhi_eq : (I.mul J).hi =
      max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) := rfl
  have hlo_eq : (I.mul J).lo =
      min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) := rfl
  show max |(I.mul J).lo| |(I.mul J).hi| ≤ I.absBound208 * J.absBound208
  apply max_le
  · rw [abs_le, hlo_eq]
    constructor
    · refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
        · first
            | (have h := habs I.lo J.lo (Or.inl rfl) (Or.inl rfl);
                have h2 := abs_le.mp h; linarith [h2.1])
            | (have h := habs I.lo J.hi (Or.inl rfl) (Or.inr rfl);
                have h2 := abs_le.mp h; linarith [h2.1])
            | (have h := habs I.hi J.lo (Or.inr rfl) (Or.inl rfl);
                have h2 := abs_le.mp h; linarith [h2.1])
            | (have h := habs I.hi J.hi (Or.inr rfl) (Or.inr rfl);
                have h2 := abs_le.mp h; linarith [h2.1])
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
        (le_abs_self _ |>.trans (habs I.lo J.lo (Or.inl rfl) (Or.inl rfl)))
  · rw [abs_le, hhi_eq]
    constructor
    · exact ((abs_le.mp (habs I.lo J.lo (Or.inl rfl) (Or.inl rfl))).1.trans
        ((le_max_left _ _).trans (le_max_left _ _)))
    · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
        · first
            | (exact (le_abs_self (I.lo * J.lo)).trans (habs I.lo J.lo (Or.inl rfl) (Or.inl rfl)))
            | (exact (le_abs_self (I.lo * J.hi)).trans (habs I.lo J.hi (Or.inl rfl) (Or.inr rfl)))
            | (exact (le_abs_self (I.hi * J.lo)).trans (habs I.hi J.lo (Or.inr rfl) (Or.inl rfl)))
            | (exact (le_abs_self (I.hi * J.hi)).trans (habs I.hi J.hi (Or.inr rfl) (Or.inr rfl)))

theorem widthR208_nonneg (I : RatInterval) : 0 ≤ I.widthR208 := by
  unfold widthR208
  exact_mod_cast width208_nonneg I

theorem absBR208_nonneg (I : RatInterval) : 0 ≤ I.absBR208 := by
  unfold absBR208
  exact_mod_cast absBound208_nonneg I

theorem widthR208_add (I J : RatInterval) :
    (I.add J).widthR208 = I.widthR208 + J.widthR208 := by
  unfold widthR208
  rw [width208_add]
  push_cast
  ring

theorem widthR208_sub (I J : RatInterval) :
    (I.sub J).widthR208 = I.widthR208 + J.widthR208 := by
  unfold widthR208
  rw [width208_sub]
  push_cast
  ring

theorem widthR208_mul_le (I J : RatInterval) :
    (I.mul J).widthR208 ≤ I.widthR208 * J.absBR208 + J.widthR208 * I.absBR208 := by
  have h := width208_mul_le I J
  have hR : (((I.mul J).width208 : ℚ) : ℝ) ≤
      ((I.width208 * J.absBound208 + J.width208 * I.absBound208 : ℚ) : ℝ) := by
    exact_mod_cast h
  unfold widthR208 absBR208
  push_cast at hR ⊢
  linarith [hR]

theorem absBR208_mul_le (I J : RatInterval) :
    (I.mul J).absBR208 ≤ I.absBR208 * J.absBR208 := by
  have h := absBound208_mul_le I J
  have hR : (((I.mul J).absBound208 : ℚ) : ℝ) ≤
      ((I.absBound208 * J.absBound208 : ℚ) : ℝ) := by
    exact_mod_cast h
  unfold absBR208
  push_cast at hR ⊢
  linarith [hR]

/-- Endpoint formulas for interval powers of a nonnegative interval:
`(I^n).hi = I.hi^n` and `(I^n).lo = I.lo^n`. -/
theorem pow_hi_lo208 {I : RatInterval} (hI : 0 ≤ I.lo) (n : ℕ) :
    (I.pow n).hi = I.hi ^ n ∧ (I.pow n).lo = I.lo ^ n := by
  induction n with
  | zero => simp [pow, one, point]
  | succ n ih =>
      obtain ⟨hhi, hlo⟩ := ih
      have hIhi : 0 ≤ I.hi := hI.trans I.valid
      have hnn_lo : 0 ≤ (I.pow n).lo := by
        rw [hlo]
        exact pow_nonneg hI n
      have hnn_hi : 0 ≤ (I.pow n).hi := by
        rw [hhi]
        exact pow_nonneg hIhi n
      constructor
      · show (((I.pow n).mul I).hi) = I.hi ^ (n + 1)
        have e : ((I.pow n).mul I).hi =
            max (max ((I.pow n).lo * I.lo) ((I.pow n).lo * I.hi))
              (max ((I.pow n).hi * I.lo) ((I.pow n).hi * I.hi)) := rfl
        rw [e, hhi, hlo, pow_succ]
        apply le_antisymm
        · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
            first
              | exact mul_le_mul (pow_le_pow_left₀ hI I.valid n) I.valid hI (pow_nonneg hIhi n)
              | exact mul_le_mul (pow_le_pow_left₀ hI I.valid n) le_rfl hIhi (pow_nonneg hIhi n)
              | exact mul_le_mul le_rfl I.valid hI (pow_nonneg hIhi n)
              | exact le_rfl
        · exact (le_max_right _ _).trans (le_max_right _ _)
      · show (((I.pow n).mul I).lo) = I.lo ^ (n + 1)
        have e : ((I.pow n).mul I).lo =
            min (min ((I.pow n).lo * I.lo) ((I.pow n).lo * I.hi))
              (min ((I.pow n).hi * I.lo) ((I.pow n).hi * I.hi)) := rfl
        rw [e, hhi, hlo, pow_succ]
        apply le_antisymm
        · exact (min_le_left _ _).trans (min_le_left _ _)
        · refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
            first
              | exact le_rfl
              | exact mul_le_mul le_rfl I.valid hI (pow_nonneg hI n)
              | exact mul_le_mul (pow_le_pow_left₀ hI I.valid n) le_rfl hI (pow_nonneg hIhi n)
              | exact mul_le_mul (pow_le_pow_left₀ hI I.valid n) I.valid hI (pow_nonneg hIhi n)

/-- Order-10 Taylor remainder at a point of `[-1, 1]` is at most `10^{-6}`. -/
theorem expRem10_le208 {q : ℚ} (hq : |q| ≤ 1) : expRem q 10 ≤ 1 / 1000000 := by
  unfold expRem
  have h1 : |q| ^ 10 ≤ (1 : ℚ) := pow_le_one₀ (abs_nonneg q) hq
  have h2 : ((Nat.succ 10 : ℚ) / ((Nat.factorial 10 : ℚ) * 10)) ≤ 1 / 1000000 := by
    norm_num [show Nat.factorial 10 = 3628800 from rfl]
  have h3 : (0 : ℚ) ≤ ((Nat.succ 10 : ℚ) / ((Nat.factorial 10 : ℚ) * 10)) := by
    positivity
  refine le_trans (mul_le_mul h1 h2 h3 zero_le_one) (by norm_num)

/-- The scaled remainder for `expRatAll` is at most `10^{-6}` (as a real). -/
theorem expRem_scale_le208 (a : ℚ) :
    ((expRem (a / expScale a) 10 : ℚ) : ℝ) ≤ 1 / 1000000 := by
  have hℚ : expRem (a / expScale a) 10 ≤ (1 / 1000000 : ℚ) :=
    expRem10_le208 (by exact_mod_cast abs_div_expScale_le_one a)
  have h2 : ((expRem (a / expScale a) 10 : ℚ) : ℝ) ≤ ((1 / 1000000 : ℚ) : ℝ) := by
    exact_mod_cast hℚ
  norm_num at h2 ⊢
  exact h2

/-- `exp (-1) ≥ 1/3`. -/
theorem exp_neg_one_ge208 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

/-- `exp (a / scale) ≥ 1/3` since `|a / scale| ≤ 1`. -/
theorem exp_scale_ge208 (a : ℚ) :
    (1 / 3 : ℝ) ≤ Real.exp (((a / expScale a : ℚ)) : ℝ) :=
  exp_neg_one_ge208.trans
    (Real.exp_le_exp.mpr (abs_le.mp (abs_div_expScale_le_one a)).1)

/-- The lower Taylor endpoint at the scaled point is nonnegative (in fact
`≥ exp(q) - 2·10^{-6} ≥ 1/3 - 2·10^{-6}`). -/
theorem expRat_lo_ge208 (a : ℚ) :
    (0 : ℝ) ≤ (((expRat (a / expScale a) 10 (by norm_num)
      (abs_div_expScale_le_one a)).lo : ℚ) : ℝ) := by
  have hmem := exp_mem_expRat (a / expScale a) 10 (by norm_num) (abs_div_expScale_le_one a)
  have hlo_eq : (((expRat (a / expScale a) 10 (by norm_num)
        (abs_div_expScale_le_one a)).lo : ℚ) : ℝ) =
      ((expTaylor (a / expScale a) 10 : ℚ) : ℝ) -
        ((expRem (a / expScale a) 10 : ℚ) : ℝ) := by
    simp only [expRat]
    push_cast
    ring
  have hhi_eq : (((expRat (a / expScale a) 10 (by norm_num)
        (abs_div_expScale_le_one a)).hi : ℚ) : ℝ) =
      ((expTaylor (a / expScale a) 10 : ℚ) : ℝ) +
        ((expRem (a / expScale a) 10 : ℚ) : ℝ) := by
    simp only [expRat]
    push_cast
    ring
  have hmem2 := hmem.2
  rw [hhi_eq] at hmem2
  have htay : Real.exp (((a / expScale a : ℚ)) : ℝ) -
        ((expRem (a / expScale a) 10 : ℚ) : ℝ) ≤
      ((expTaylor (a / expScale a) 10 : ℚ) : ℝ) := by linarith [hmem2]
  rw [hlo_eq]
  linarith [exp_scale_ge208 a, expRem_scale_le208 a, htay]

/-- The upper Taylor endpoint at the scaled point is at most
`exp(q)·(1 + 6·10^{-6})`. -/
theorem expRat_hi_le208 (a : ℚ) :
    (((expRat (a / expScale a) 10 (by norm_num)
      (abs_div_expScale_le_one a)).hi : ℚ) : ℝ) ≤
      Real.exp (((a / expScale a : ℚ)) : ℝ) * (1 + 6 / 1000000) := by
  have hmem := exp_mem_expRat (a / expScale a) 10 (by norm_num) (abs_div_expScale_le_one a)
  have hlo_eq : (((expRat (a / expScale a) 10 (by norm_num)
        (abs_div_expScale_le_one a)).lo : ℚ) : ℝ) =
      ((expTaylor (a / expScale a) 10 : ℚ) : ℝ) -
        ((expRem (a / expScale a) 10 : ℚ) : ℝ) := by
    simp only [expRat]
    push_cast
    ring
  have hhi_eq : (((expRat (a / expScale a) 10 (by norm_num)
        (abs_div_expScale_le_one a)).hi : ℚ) : ℝ) =
      ((expTaylor (a / expScale a) 10 : ℚ) : ℝ) +
        ((expRem (a / expScale a) 10 : ℚ) : ℝ) := by
    simp only [expRat]
    push_cast
    ring
  have hmem1 := hmem.1
  rw [hlo_eq] at hmem1
  have htay : ((expTaylor (a / expScale a) 10 : ℚ) : ℝ) ≤
      Real.exp (((a / expScale a : ℚ)) : ℝ) +
        ((expRem (a / expScale a) 10 : ℚ) : ℝ) := by linarith [hmem1]
  have hge : (2 : ℝ) / 1000000 ≤ (6 / 1000000) *
      Real.exp (((a / expScale a : ℚ)) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (exp_scale_ge208 a)
      (show (0 : ℝ) ≤ 6 / 1000000 by norm_num)
    norm_num at h ⊢
    linarith [h]
  rw [hhi_eq]
  calc ((expTaylor (a / expScale a) 10 : ℚ) : ℝ) +
        ((expRem (a / expScale a) 10 : ℚ) : ℝ)
      ≤ Real.exp (((a / expScale a : ℚ)) : ℝ) + 2 / 1000000 := by
        linarith [htay, expRem_scale_le208 a]
    _ ≤ Real.exp (((a / expScale a : ℚ)) : ℝ) +
        (6 / 1000000) * Real.exp (((a / expScale a : ℚ)) : ℝ) := by linarith [hge]
    _ = Real.exp (((a / expScale a : ℚ)) : ℝ) * (1 + 6 / 1000000) := by ring

/-- The lower endpoint of `expRatAll a 10` is nonnegative. -/
theorem expRatAll_lo_nonneg208 (a : ℚ) :
    (0 : ℝ) ≤ (((expRatAll a 10 (by norm_num)).lo : ℚ) : ℝ) := by
  have hbase_q : 0 ≤ (expRat (a / expScale a) 10 (by norm_num)
      (abs_div_expScale_le_one a)).lo := by
    exact_mod_cast expRat_lo_ge208 a
  have e : (expRatAll a 10 (by norm_num)).lo =
      ((expRat (a / expScale a) 10 (by norm_num)
        (abs_div_expScale_le_one a)).pow (expScale a)).lo := rfl
  rw [e, (pow_hi_lo208 hbase_q (expScale a)).2]
  push_cast
  exact pow_nonneg (expRat_lo_ge208 a) _

/-- **Upper endpoint bound:** `(expRatAll a 10).hi ≤ 3·exp a` for `|a| ≤ 25`
(the range reduction exponent `expScale a ≤ 26` keeps `(1+6·10^{-6})^N ≤ 3`). -/
theorem expRatAll_hi_le208 {a : ℚ} (ha : |(a : ℝ)| ≤ 25) :
    (((expRatAll a 10 (by norm_num)).hi : ℚ) : ℝ) ≤ 3 * Real.exp (a : ℝ) := by
  have hN : expScale a ≤ 26 := by
    have h25 : |a| ≤ (25 : ℚ) := by exact_mod_cast ha
    have hceil : ⌈|a|⌉₊ ≤ 25 := Nat.ceil_le.mpr h25
    calc expScale a = ⌈|a|⌉₊ + 1 := rfl
      _ ≤ 25 + 1 := Nat.add_le_add_right hceil 1
      _ = 26 := rfl
  have hNpos : 0 < expScale a := expScale_pos a
  have hbase_q : 0 ≤ (expRat (a / expScale a) 10 (by norm_num)
      (abs_div_expScale_le_one a)).lo := by
    exact_mod_cast expRat_lo_ge208 a
  have e : (expRatAll a 10 (by norm_num)).hi =
      ((expRat (a / expScale a) 10 (by norm_num)
        (abs_div_expScale_le_one a)).pow (expScale a)).hi := rfl
  rw [e, (pow_hi_lo208 hbase_q (expScale a)).1]
  have hbase_hi_nonneg : (0 : ℝ) ≤
      (((expRat (a / expScale a) 10 (by norm_num)
        (abs_div_expScale_le_one a)).hi : ℚ) : ℝ) :=
    (expRat_lo_ge208 a).trans (by
      exact_mod_cast (expRat (a / expScale a) 10 (by norm_num)
        (abs_div_expScale_le_one a)).valid)
  have hexp_pow : Real.exp (((a / expScale a : ℚ)) : ℝ) ^ (expScale a) =
      Real.exp (a : ℝ) := by
    have hN0 : ((expScale a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hfactor : (1 + 6 / 1000000 : ℝ) ^ (expScale a) ≤ 3 := by
    refine le_trans
      (pow_le_pow_left₀ (b := Real.exp (6 / 1000000 : ℝ)) (by norm_num) ?_ (expScale a)) ?_
    · have h := Real.add_one_le_exp (6 / 1000000 : ℝ)
      linarith
    · rw [← Real.exp_nat_mul]
      have hN26 : ((expScale a : ℕ) : ℝ) ≤ 26 := by exact_mod_cast hN
      have hle1 : ((expScale a : ℕ) : ℝ) * (6 / 1000000 : ℝ) ≤ 1 := by
        calc ((expScale a : ℕ) : ℝ) * (6 / 1000000 : ℝ)
            ≤ 26 * (6 / 1000000 : ℝ) :=
              mul_le_mul_of_nonneg_right hN26 (by norm_num)
          _ ≤ 1 := by norm_num
      calc Real.exp (((expScale a : ℕ) : ℝ) * (6 / 1000000 : ℝ))
          ≤ Real.exp 1 := Real.exp_le_exp.mpr hle1
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc (((expRat (a / expScale a) 10 (by norm_num)
          (abs_div_expScale_le_one a)).hi ^ (expScale a) : ℚ) : ℝ)
      = (((expRat (a / expScale a) 10 (by norm_num)
          (abs_div_expScale_le_one a)).hi : ℚ) : ℝ) ^ (expScale a) := by
        push_cast
        ring
    _ ≤ (Real.exp (((a / expScale a : ℚ)) : ℝ) * (1 + 6 / 1000000)) ^ (expScale a) :=
        pow_le_pow_left₀ hbase_hi_nonneg (expRat_hi_le208 a) _
    _ = Real.exp (a : ℝ) * (1 + 6 / 1000000) ^ (expScale a) := by
        rw [mul_pow, hexp_pow]
    _ ≤ Real.exp (a : ℝ) * 3 :=
        mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le
    _ = 3 * Real.exp (a : ℝ) := by ring

/-- Absolute bound of `expAll208 I`: at most `3·exp(I.hi)` for `|I.hi| ≤ 25`. -/
theorem expAll208_absBR_le208 {I : RatInterval} (hhi : |(I.hi : ℝ)| ≤ 25) :
    (expAll208 I).absBR208 ≤ 3 * Real.exp (I.hi : ℝ) := by
  have hlo_eq : (expAll208 I).lo = (expRatAll I.lo 10 (by norm_num)).lo := rfl
  have hhi_eq : (expAll208 I).hi = (expRatAll I.hi 10 (by norm_num)).hi := rfl
  have hlo_nonneg : (0 : ℝ) ≤ (((expAll208 I).lo : ℚ) : ℝ) := by
    rw [hlo_eq]
    exact expRatAll_lo_nonneg208 I.lo
  have hhi_le : (((expAll208 I).hi : ℚ) : ℝ) ≤ 3 * Real.exp (I.hi : ℝ) := by
    rw [hhi_eq]
    exact expRatAll_hi_le208 hhi
  have hlo_le_hi : (((expAll208 I).lo : ℚ) : ℝ) ≤ (((expAll208 I).hi : ℚ) : ℝ) := by
    exact_mod_cast (expAll208 I).valid
  unfold absBR208 absBound208
  push_cast only [Rat.cast_max, Rat.cast_abs]
  rw [abs_of_nonneg hlo_nonneg, abs_of_nonneg (hlo_nonneg.trans hlo_le_hi)]
  exact max_le (hlo_le_hi.trans hhi_le) hhi_le

/-- Width of `expAll208 I`: at most `3·exp(I.hi)` for `|I.hi| ≤ 25`. -/
theorem expAll208_widthR_le208 {I : RatInterval} (hhi : |(I.hi : ℝ)| ≤ 25) :
    (expAll208 I).widthR208 ≤ 3 * Real.exp (I.hi : ℝ) := by
  have hlo_eq : (expAll208 I).lo = (expRatAll I.lo 10 (by norm_num)).lo := rfl
  have hhi_eq : (expAll208 I).hi = (expRatAll I.hi 10 (by norm_num)).hi := rfl
  have hlo_nonneg : (0 : ℝ) ≤ (((expAll208 I).lo : ℚ) : ℝ) := by
    rw [hlo_eq]
    exact expRatAll_lo_nonneg208 I.lo
  have hhi_le : (((expAll208 I).hi : ℚ) : ℝ) ≤ 3 * Real.exp (I.hi : ℝ) := by
    rw [hhi_eq]
    exact expRatAll_hi_le208 hhi
  unfold widthR208 width208
  push_cast
  linarith [hlo_nonneg, hhi_le]

/-- `cosRatLip I n ⊆ [-1, 1]`, so its absolute bound is at most `1`. -/
theorem absBR208_cosRatLip_le (I : RatInterval) (n : ℕ) :
    (cosRatLip I n).absBR208 ≤ 1 := by
  have elo : (cosRatLip I n).lo =
      max (-1) (cosTaylorRat I.mid n - cosRem I.mid n - I.radius) := rfl
  have ehi : (cosRatLip I n).hi =
      min 1 (cosTaylorRat I.mid n + cosRem I.mid n + I.radius) := rfl
  have h1 : (cosRatLip I n).hi ≤ 1 := by
    rw [ehi]
    exact min_le_left _ _
  have h2 : (-1 : ℚ) ≤ (cosRatLip I n).lo := by
    rw [elo]
    exact le_max_left _ _
  have hℚ : (cosRatLip I n).absBound208 ≤ 1 := by
    unfold absBound208
    apply max_le
    · rw [abs_le]
      exact ⟨h2, (cosRatLip I n).valid.trans h1⟩
    · rw [abs_le]
      exact ⟨h2.trans (cosRatLip I n).valid, h1⟩
  unfold absBR208
  exact_mod_cast hℚ

/-- `sinRatLip I n ⊆ [-1, 1]`, so its absolute bound is at most `1`. -/
theorem absBR208_sinRatLip_le (I : RatInterval) (n : ℕ) :
    (sinRatLip I n).absBR208 ≤ 1 := by
  have elo : (sinRatLip I n).lo =
      max (-1) (sinTaylorRat I.mid n - sinRem I.mid n - I.radius) := rfl
  have ehi : (sinRatLip I n).hi =
      min 1 (sinTaylorRat I.mid n + sinRem I.mid n + I.radius) := rfl
  have h1 : (sinRatLip I n).hi ≤ 1 := by
    rw [ehi]
    exact min_le_left _ _
  have h2 : (-1 : ℚ) ≤ (sinRatLip I n).lo := by
    rw [elo]
    exact le_max_left _ _
  have hℚ : (sinRatLip I n).absBound208 ≤ 1 := by
    unfold absBound208
    apply max_le
    · rw [abs_le]
      exact ⟨h2, (sinRatLip I n).valid.trans h1⟩
    · rw [abs_le]
      exact ⟨h2.trans (sinRatLip I n).valid, h1⟩
  unfold absBR208
  exact_mod_cast hℚ

/-- Width of `cosRatLip I n` is at most `2`. -/
theorem widthR208_cosRatLip_le (I : RatInterval) (n : ℕ) :
    (cosRatLip I n).widthR208 ≤ 2 := by
  have elo : (cosRatLip I n).lo =
      max (-1) (cosTaylorRat I.mid n - cosRem I.mid n - I.radius) := rfl
  have ehi : (cosRatLip I n).hi =
      min 1 (cosTaylorRat I.mid n + cosRem I.mid n + I.radius) := rfl
  have h1 : ((cosRatLip I n).hi : ℝ) ≤ 1 := by
    have hq : (cosRatLip I n).hi ≤ (1 : ℚ) := by
      rw [ehi]
      exact min_le_left _ _
    exact_mod_cast hq
  have h2 : (-1 : ℝ) ≤ ((cosRatLip I n).lo : ℝ) := by
    have hq : (-1 : ℚ) ≤ (cosRatLip I n).lo := by
      rw [elo]
      exact le_max_left _ _
    exact_mod_cast hq
  unfold widthR208 width208
  push_cast
  linarith [h1, h2]

/-- Width of `sinRatLip I n` is at most `2`. -/
theorem widthR208_sinRatLip_le (I : RatInterval) (n : ℕ) :
    (sinRatLip I n).widthR208 ≤ 2 := by
  have elo : (sinRatLip I n).lo =
      max (-1) (sinTaylorRat I.mid n - sinRem I.mid n - I.radius) := rfl
  have ehi : (sinRatLip I n).hi =
      min 1 (sinTaylorRat I.mid n + sinRem I.mid n + I.radius) := rfl
  have h1 : ((sinRatLip I n).hi : ℝ) ≤ 1 := by
    have hq : (sinRatLip I n).hi ≤ (1 : ℚ) := by
      rw [ehi]
      exact min_le_left _ _
    exact_mod_cast hq
  have h2 : (-1 : ℝ) ≤ ((sinRatLip I n).lo : ℝ) := by
    have hq : (-1 : ℚ) ≤ (sinRatLip I n).lo := by
      rw [elo]
      exact le_max_left _ _
    exact_mod_cast hq
  unfold widthR208 width208
  push_cast
  linarith [h1, h2]

end RatInterval

/-- **Generic exp-trig box bounds:** for `|U.hi| ≤ 25` and `U.hi ≤ B`, both
`(expAll208 U)·cosRatLip V` and `(expAll208 U)·sinRatLip V` have absolute
bound `≤ 3·exp B` and width `≤ 9·exp B`. -/
theorem expTrigBox208_bounds {U V : RatInterval} {B : ℝ}
    (hU : |(U.hi : ℝ)| ≤ 25) (hB : ((U.hi : ℚ) : ℝ) ≤ B) :
    ((RatInterval.expAll208 U).mul (RatInterval.cosRatLip V 10)).absBR208 ≤
        3 * Real.exp B ∧
      ((RatInterval.expAll208 U).mul (RatInterval.cosRatLip V 10)).widthR208 ≤
        9 * Real.exp B ∧
      ((RatInterval.expAll208 U).mul (RatInterval.sinRatLip V 10)).absBR208 ≤
        3 * Real.exp B ∧
      ((RatInterval.expAll208 U).mul (RatInterval.sinRatLip V 10)).widthR208 ≤
        9 * Real.exp B := by
  have hEabs : (RatInterval.expAll208 U).absBR208 ≤ 3 * Real.exp B :=
    (RatInterval.expAll208_absBR_le208 hU).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB) (by norm_num))
  have hEwidth : (RatInterval.expAll208 U).widthR208 ≤ 3 * Real.exp B :=
    (RatInterval.expAll208_widthR_le208 hU).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB) (by norm_num))
  have hCabs := RatInterval.absBR208_cosRatLip_le V 10
  have hSabs := RatInterval.absBR208_sinRatLip_le V 10
  have hCwidth := RatInterval.widthR208_cosRatLip_le V 10
  have hSwidth := RatInterval.widthR208_sinRatLip_le V 10
  have hexpB : (0 : ℝ) ≤ 3 * Real.exp B := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ((RatInterval.expAll208 U).mul (RatInterval.cosRatLip V 10)).absBR208
        ≤ (RatInterval.expAll208 U).absBR208 *
            (RatInterval.cosRatLip V 10).absBR208 :=
          RatInterval.absBR208_mul_le _ _
      _ ≤ 3 * Real.exp B * 1 :=
          mul_le_mul hEabs hCabs (RatInterval.absBR208_nonneg _) hexpB
      _ = 3 * Real.exp B := by ring
  · calc ((RatInterval.expAll208 U).mul (RatInterval.cosRatLip V 10)).widthR208
        ≤ (RatInterval.expAll208 U).widthR208 *
              (RatInterval.cosRatLip V 10).absBR208 +
            (RatInterval.cosRatLip V 10).widthR208 *
              (RatInterval.expAll208 U).absBR208 :=
          RatInterval.widthR208_mul_le _ _
      _ ≤ 3 * Real.exp B * 1 + 2 * (3 * Real.exp B) :=
          add_le_add
            (mul_le_mul hEwidth hCabs (RatInterval.absBR208_nonneg _) hexpB)
            (mul_le_mul hCwidth hEabs (RatInterval.absBR208_nonneg _) (by norm_num))
      _ = 9 * Real.exp B := by ring
  · calc ((RatInterval.expAll208 U).mul (RatInterval.sinRatLip V 10)).absBR208
        ≤ (RatInterval.expAll208 U).absBR208 *
            (RatInterval.sinRatLip V 10).absBR208 :=
          RatInterval.absBR208_mul_le _ _
      _ ≤ 3 * Real.exp B * 1 :=
          mul_le_mul hEabs hSabs (RatInterval.absBR208_nonneg _) hexpB
      _ = 3 * Real.exp B := by ring
  · calc ((RatInterval.expAll208 U).mul (RatInterval.sinRatLip V 10)).widthR208
        ≤ (RatInterval.expAll208 U).widthR208 *
              (RatInterval.sinRatLip V 10).absBR208 +
            (RatInterval.sinRatLip V 10).widthR208 *
              (RatInterval.expAll208 U).absBR208 :=
          RatInterval.widthR208_mul_le _ _
      _ ≤ 3 * Real.exp B * 1 + 2 * (3 * Real.exp B) :=
          add_le_add
            (mul_le_mul hEwidth hSabs (RatInterval.absBR208_nonneg _) hexpB)
            (mul_le_mul hSwidth hEabs (RatInterval.absBR208_nonneg _) (by norm_num))
      _ = 9 * Real.exp B := by ring

namespace RatInterval

/-- If `-1 ≤ I.lo` and `I.hi ≤ 1` then `absBR208 I ≤ 1`. -/
theorem absBR208_le_of208 {I : RatInterval} (hlo : (-1 : ℚ) ≤ I.lo) (hhi : I.hi ≤ 1) :
    I.absBR208 ≤ 1 := by
  have hℚ : I.absBound208 ≤ 1 := by
    unfold absBound208
    apply max_le
    · rw [abs_le]
      exact ⟨hlo, I.valid.trans hhi⟩
    · rw [abs_le]
      exact ⟨hlo.trans I.valid, hhi⟩
  unfold absBR208
  exact_mod_cast hℚ

/-- If `a ≤ I.lo` and `I.hi ≤ b` then `widthR208 I ≤ b - a` (in ℝ). -/
theorem widthR208_le_of208 {I : RatInterval} {a b : ℚ} (hlo : a ≤ I.lo) (hhi : I.hi ≤ b) :
    I.widthR208 ≤ ((b - a : ℚ) : ℝ) := by
  have hℚ : I.width208 ≤ b - a := by
    unfold width208
    linarith [hlo, hhi]
  have hR : ((I.width208 : ℚ) : ℝ) ≤ (((b - a : ℚ)) : ℝ) := by exact_mod_cast hℚ
  unfold widthR208
  exact hR

end RatInterval

/-! ## 6. Width bounds for the correlated and independent pair boxes -/

/-- The real exponent box `U = -(σ+1)·L` of the integrand satisfies
`U.hi ≤ -(3/2)·L.lo` in the regime `1/2 ≤ si.lo` (using `L.lo ≥ 0` and
`L.lo ≤ L.hi`): every endpoint product is `≤ -(3/2)·L.lo`. -/
theorem expReBox208_hi_le208 {si : RatInterval} (hσlo : (1 / 2 : ℚ) ≤ si.lo)
    {k : ℕ} (hk : k < 512) :
    ((expReBox208 si k).hi : ℝ) ≤ -(3 / 2) * ((logPair208 k).lo : ℝ) := by
  have hℚ : (expReBox208 si k).hi ≤ (-(3 / 2 : ℚ)) * (logPair208 k).lo := by
    have e : (expReBox208 si k).hi =
        max (max ((-(si.hi + 1)) * (logPair208 k).lo) ((-(si.hi + 1)) * (logPair208 k).hi))
          (max ((-(si.lo + 1)) * (logPair208 k).lo) ((-(si.lo + 1)) * (logPair208 k).hi)) := rfl
    rw [e]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      refine le_trans (mul_le_mul_of_nonpos_left ?_ ?_)
        (mul_le_mul_of_nonneg_right ?_ ?_) <;>
      linarith [hσlo, si.valid, (logPair208 k).valid, logPair208_lo_nonneg hk]
  have hR : (((expReBox208 si k).hi : ℚ) : ℝ) ≤
      (((-(3 / 2 : ℚ)) * (logPair208 k).lo : ℚ) : ℝ) := by exact_mod_cast hℚ
  push_cast at hR
  norm_num at hR ⊢
  linarith [hR]

/-- `|U.hi| ≤ 25` for the integrand exponent box in the regime
`si ⊆ [1/2, 1]`, `k < 512` (using `logPair208.hi ≤ 41/4`). -/
theorem expReBox208_hi_abs_le208 {si : RatInterval} (hσlo : (1 / 2 : ℚ) ≤ si.lo)
    (hσhi : si.hi ≤ 1) {k : ℕ} (hk : k < 512) :
    |((expReBox208 si k).hi : ℝ)| ≤ 25 := by
  have hhi0 : ((expReBox208 si k).hi : ℝ) ≤ 0 := by
    refine (expReBox208_hi_le208 hσlo hk).trans ?_
    have hL : (0 : ℝ) ≤ ((logPair208 k).lo : ℝ) := by
      exact_mod_cast logPair208_lo_nonneg hk
    linarith
  have hge : (-(41 / 2 : ℚ)) ≤ (expReBox208 si k).hi := by
    have e : (expReBox208 si k).hi =
        max (max ((-(si.hi + 1)) * (logPair208 k).lo) ((-(si.hi + 1)) * (logPair208 k).hi))
          (max ((-(si.lo + 1)) * (logPair208 k).lo) ((-(si.lo + 1)) * (logPair208 k).hi)) := rfl
    have hcomp : (-(si.lo + 1)) * (logPair208 k).hi ≤ (expReBox208 si k).hi := by
      rw [e]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hLhi : (logPair208 k).hi ≤ (41 / 4 : ℚ) := by
      have h2 : (((logPair208 k).hi : ℚ) : ℝ) ≤ (((41 / 4 : ℚ)) : ℝ) := by
        push_cast
        norm_num
        exact logPair208_hi_le hk
      exact_mod_cast h2
    have hL0 : (0 : ℚ) ≤ (logPair208 k).hi :=
      (logPair208_lo_nonneg hk).trans (logPair208 k).valid
    have hs1 : (0 : ℚ) ≤ si.lo + 1 := by linarith [si.valid, hσlo, hσhi]
    have hs2 : si.lo + 1 ≤ 2 := by linarith [si.valid, hσhi]
    have hprod : (-(si.lo + 1)) * (logPair208 k).hi ≥ (-(41 / 2 : ℚ)) := by
      nlinarith [mul_nonneg (show (0 : ℚ) ≤ (2 : ℚ) - (si.lo + 1) by linarith)
        hL0,
        mul_nonneg hs1 (show (0 : ℚ) ≤ (41 / 4 : ℚ) - (logPair208 k).hi by linarith),
        hLhi]
    linarith [hcomp, hprod]
  rw [abs_of_nonpos hhi0]
  have hgeR : (-(41 / 2 : ℝ)) ≤ ((expReBox208 si k).hi : ℝ) := by
    have h2 : (((-(41 / 2 : ℚ)) : ℚ) : ℝ) ≤ (((expReBox208 si k).hi : ℚ) : ℝ) := by
      exact_mod_cast hge
    norm_num at h2 ⊢
    linarith [h2]
  linarith [hgeR]

/-- `exp (-(3/2)·logPair208.lo) ≤ 3·(2k+1)^{-3/2}` since the lower log
endpoint is at least `log (2k+1) - 1/4`. -/
theorem exp_logPair_lo_le208 {k : ℕ} (hk : k < 512) :
    Real.exp (-(3 / 2) * ((logPair208 k).lo : ℝ)) ≤
      3 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have ha : (0 : ℝ) < (((2 * k + 1 : ℕ)) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * k + 1)
  have hm := mem_logI207 (2 * k + 1) (by omega) (by omega)
  have hw : ((logI207 (2 * k + 1)).hi : ℝ) - ((logI207 (2 * k + 1)).lo : ℝ) ≤ 1 / 4 := by
    have h2 : (((logI207 (2 * k + 1)).hi - (logI207 (2 * k + 1)).lo : ℚ) : ℝ) ≤
        ((1 / 4 : ℚ) : ℝ) := by
      exact_mod_cast logI207_width (2 * k + 1) (by omega) (by omega)
    push_cast at h2
    norm_num at h2 ⊢
    exact h2
  have hlo_eq : (logPair208 k).lo = (logI207 (2 * k + 1)).lo := by
    rw [logPair208_eq hk]
  have hLlo : Real.log (((2 * k + 1 : ℕ)) : ℝ) - 1 / 4 ≤ ((logPair208 k).lo : ℝ) := by
    rw [hlo_eq]
    linarith [hm.1, hm.2, hw]
  have hexp38 : Real.exp (3 / 8 : ℝ) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (3 / 8 : ℝ) ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9])
  have heq : Real.exp (-(3 / 2) * (Real.log (((2 * k + 1 : ℕ)) : ℝ) - 1 / 4)) =
      (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 8 : ℝ) := by
    rw [show (-(3 / 2) * (Real.log (((2 * k + 1 : ℕ)) : ℝ) - 1 / 4)) =
        Real.log (((2 * k + 1 : ℕ)) : ℝ) * (-(3 / 2 : ℝ)) + 3 / 8 by ring,
      Real.exp_add, Real.rpow_def_of_pos ha]
  calc Real.exp (-(3 / 2) * ((logPair208 k).lo : ℝ))
      ≤ Real.exp (-(3 / 2) * (Real.log (((2 * k + 1 : ℕ)) : ℝ) - 1 / 4)) :=
        Real.exp_le_exp.mpr (by linarith [hLlo])
    _ = (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (3 / 8 : ℝ) := heq
    _ ≤ (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) * 3 :=
        mul_le_mul_of_nonneg_left hexp38 (Real.rpow_nonneg ha.le _)
    _ = 3 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) := by ring

/-- `exp (U.hi) ≤ 3·(2k+1)^{-3/2}` for the integrand exponent box. -/
theorem exp_expReBox208_le208 {si : RatInterval} (hσlo : (1 / 2 : ℚ) ≤ si.lo)
    {k : ℕ} (hk : k < 512) :
    Real.exp (((expReBox208 si k).hi : ℝ)) ≤
      3 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) :=
  (Real.exp_le_exp.mpr (expReBox208_hi_le208 hσlo hk)).trans (exp_logPair_lo_le208 hk)

/-- **Integrand/integral box bounds:** in the regime `si ⊆ [1/2, 1]`,
`ti ⊆ [-1, 1]`, `k < 512`, both components of `integralBox208 si ti k` have
absolute bound `≤ 9·(2k+1)^{-3/2}` and width `≤ 27·(2k+1)^{-3/2}`. -/
theorem integralBox208_bounds208 {si ti : RatInterval}
    (hσlo : (1 / 2 : ℚ) ≤ si.lo) (hσhi : si.hi ≤ 1)
    {k : ℕ} (hk : k < 512) :
    (integralBox208 si ti k).1.absBR208 ≤
        9 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      (integralBox208 si ti k).1.widthR208 ≤
        27 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      (integralBox208 si ti k).2.absBR208 ≤
        9 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      (integralBox208 si ti k).2.widthR208 ≤
        27 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hb := expTrigBox208_bounds (U := expReBox208 si k) (V := expImBox208 ti k)
    (B := -(3 / 2) * ((logPair208 k).lo : ℝ))
    (expReBox208_hi_abs_le208 hσlo hσhi hk) (expReBox208_hi_le208 hσlo hk)
  have hexpB : Real.exp (-(3 / 2) * ((logPair208 k).lo : ℝ)) ≤
      3 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    exp_logPair_lo_le208 hk
  have h3 : (3 : ℝ) * Real.exp (-(3 / 2) * ((logPair208 k).lo : ℝ)) ≤
      9 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hexpB (show (0 : ℝ) ≤ 3 by norm_num)
    linarith [h]
  have h9 : (9 : ℝ) * Real.exp (-(3 / 2) * ((logPair208 k).lo : ℝ)) ≤
      27 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hexpB (show (0 : ℝ) ≤ 9 by norm_num)
    linarith [h]
  exact ⟨hb.1.trans h3, hb.2.1.trans h9, hb.2.2.1.trans h3, hb.2.2.2.trans h9⟩

/-- Exponent box of the independent summand enclosure: `-σ · logI207 n`. -/
def indExpBox208 (si : RatInterval) (n : ℕ) : RatInterval :=
  si.neg.mul (logI207 n)

/-- **Independent enclosure of `n^{-s}`** (Phase 207 style, with the
unrestricted `expAll208`): the summands are enclosed separately and then
subtracted; junk `[0, 0]` outside `1 ≤ n ≤ 1024`. -/
def indCpowBox208 (si ti : RatInterval) (n : ℕ) : RatInterval × RatInterval :=
  if _h : 1 ≤ n ∧ n ≤ 1024 then
    ((RatInterval.expAll208 (indExpBox208 si n)).mul
        (RatInterval.cosRatLip (ti.neg.mul (logI207 n)) 10),
      (RatInterval.expAll208 (indExpBox208 si n)).mul
        (RatInterval.sinRatLip (ti.neg.mul (logI207 n)) 10))
  else (RatInterval.point 0, RatInterval.point 0)

/-- **Membership for the independent summand box.** -/
theorem mem_indCpowBox208 {si ti : RatInterval} {s : ℂ}
    (hσ : si.Mem s.re) (ht : ti.Mem s.im) {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    (indCpowBox208 si ti n).1.Mem (((n : ℂ)) ^ (-s)).re ∧
      (indCpowBox208 si ti n).2.Mem (((n : ℂ)) ^ (-s)).im := by
  rw [indCpowBox208, dite_eq_left ⟨h1, hN⟩]
  have hlog := mem_logI207 n h1 hN
  have hU : (indExpBox208 si n).Mem (-s.re * Real.log n) :=
    RatInterval.mem_mul (RatInterval.mem_neg hσ) hlog
  have hV : (ti.neg.mul (logI207 n)).Mem (-s.im * Real.log n) :=
    RatInterval.mem_mul (RatInterval.mem_neg ht) hlog
  have hce := RatInterval.cexp_mem_cexpAll208 hU hV
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hform : (((n : ℂ)) ^ (-s)) =
      Complex.exp (((-s.re * Real.log (n : ℝ) : ℝ) : ℂ) +
        ((-s.im * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    have h := cpow_real_eq_exp208 hnpos s
    have e : ((n : ℂ)) = ((((n : ℕ) : ℝ)) : ℂ) := by push_cast; ring
    rw [e]
    exact h
  rw [hform]
  exact hce

/-- The independent paired box: difference of the independent summand boxes. -/
def indPairBox208 (si ti : RatInterval) (k : ℕ) : RatInterval × RatInterval :=
  ((indCpowBox208 si ti (2 * k + 1)).1.sub (indCpowBox208 si ti (2 * k + 2)).1,
    (indCpowBox208 si ti (2 * k + 1)).2.sub (indCpowBox208 si ti (2 * k + 2)).2)

/-- **Membership for the independent paired box** for `k < 512`. -/
theorem mem_indPairBox208 (si ti : RatInterval) (s : ℂ)
    (hσ : si.Mem s.re) (ht : ti.Mem s.im) {k : ℕ} (hk : k < 512) :
    (indPairBox208 si ti k).1.Mem ((etaPair203 s k).re) ∧
      (indPairBox208 si ti k).2.Mem ((etaPair203 s k).im) := by
  have h1 := mem_indCpowBox208 hσ ht (n := 2 * k + 1) (by omega) (by omega)
  have h2 := mem_indCpowBox208 hσ ht (n := 2 * k + 2) (by omega) (by omega)
  constructor
  · simpa only [indPairBox208, etaPair203, Complex.sub_re] using
      RatInterval.mem_sub h1.1 h2.1
  · simpa only [indPairBox208, etaPair203, Complex.sub_im] using
      RatInterval.mem_sub h1.2 h2.2

/-- The independent exponent box satisfies `U.hi ≤ -(1/2)·(logI207 n).lo`. -/
theorem indExpBox208_hi_le208 {si : RatInterval} (hσlo : (1 / 2 : ℚ) ≤ si.lo)
    {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    ((indExpBox208 si n).hi : ℝ) ≤ -(1 / 2) * ((logI207 n).lo : ℝ) := by
  have hℚ : (indExpBox208 si n).hi ≤ (-(1 / 2 : ℚ)) * (logI207 n).lo := by
    have e : (indExpBox208 si n).hi =
        max (max ((-si.hi) * (logI207 n).lo) ((-si.hi) * (logI207 n).hi))
          (max ((-si.lo) * (logI207 n).lo) ((-si.lo) * (logI207 n).hi)) := rfl
    rw [e]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      refine le_trans (mul_le_mul_of_nonpos_left ?_ ?_)
        (mul_le_mul_of_nonneg_right ?_ ?_) <;>
      linarith [hσlo, si.valid, (logI207 n).valid, logI207_lo_nonneg208 h1 hN]
  have hR : (((indExpBox208 si n).hi : ℚ) : ℝ) ≤
      (((-(1 / 2 : ℚ)) * (logI207 n).lo : ℚ) : ℝ) := by exact_mod_cast hℚ
  push_cast at hR
  norm_num at hR ⊢
  linarith [hR]

/-- `|U.hi| ≤ 25` for the independent exponent box in the regime
`si ⊆ [1/2, 1]`, `1 ≤ n ≤ 1024`. -/
theorem indExpBox208_hi_abs_le208 {si : RatInterval} (hσlo : (1 / 2 : ℚ) ≤ si.lo)
    (hσhi : si.hi ≤ 1) {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    |((indExpBox208 si n).hi : ℝ)| ≤ 25 := by
  have hhi0 : ((indExpBox208 si n).hi : ℝ) ≤ 0 := by
    refine (indExpBox208_hi_le208 hσlo h1 hN).trans ?_
    have hL : (0 : ℝ) ≤ ((logI207 n).lo : ℝ) := by
      exact_mod_cast logI207_lo_nonneg208 h1 hN
    linarith
  have hge : (-(41 / 4 : ℚ)) ≤ (indExpBox208 si n).hi := by
    have e : (indExpBox208 si n).hi =
        max (max ((-si.hi) * (logI207 n).lo) ((-si.hi) * (logI207 n).hi))
          (max ((-si.lo) * (logI207 n).lo) ((-si.lo) * (logI207 n).hi)) := rfl
    have hcomp : (-si.lo) * (logI207 n).hi ≤ (indExpBox208 si n).hi := by
      rw [e]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hLhi : (logI207 n).hi ≤ (41 / 4 : ℚ) := by
      have h2 : (((logI207 n).hi : ℚ) : ℝ) ≤ (((41 / 4 : ℚ)) : ℝ) := by
        push_cast
        norm_num
        exact (logI207_lo_bounds h1 hN).2.2.2
      exact_mod_cast h2
    have hL0 : (0 : ℚ) ≤ (logI207 n).hi :=
      (logI207_lo_nonneg208 h1 hN).trans (logI207 n).valid
    have hs1 : (0 : ℚ) ≤ si.lo := by linarith [si.valid, hσlo, hσhi]
    have hs2 : si.lo ≤ 1 := by linarith [si.valid, hσhi]
    have hprod : (-si.lo) * (logI207 n).hi ≥ (-(41 / 4 : ℚ)) := by
      nlinarith [mul_nonneg (show (0 : ℚ) ≤ (1 : ℚ) - si.lo by linarith) hL0,
        mul_nonneg hs1 (show (0 : ℚ) ≤ (41 / 4 : ℚ) - (logI207 n).hi by linarith),
        hLhi]
    linarith [hcomp, hprod]
  rw [abs_of_nonpos hhi0]
  have hgeR : (-(41 / 4 : ℝ)) ≤ ((indExpBox208 si n).hi : ℝ) := by
    have h2 : (((-(41 / 4 : ℚ)) : ℚ) : ℝ) ≤ (((indExpBox208 si n).hi : ℚ) : ℝ) := by
      exact_mod_cast hge
    norm_num at h2 ⊢
    linarith [h2]
  linarith [hgeR]

/-- `exp (-(1/2)·(logI207 n).lo) ≤ 3·n^{-1/2}`. -/
theorem exp_indLog_lo_le208 {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    Real.exp (-(1 / 2) * ((logI207 n).lo : ℝ)) ≤ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have ha : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm := mem_logI207 n h1 hN
  have hw : ((logI207 n).hi : ℝ) - ((logI207 n).lo : ℝ) ≤ 1 / 4 := by
    have h2 : (((logI207 n).hi - (logI207 n).lo : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by
      exact_mod_cast logI207_width n h1 hN
    push_cast at h2
    norm_num at h2 ⊢
    exact h2
  have hLlo : Real.log (n : ℝ) - 1 / 4 ≤ ((logI207 n).lo : ℝ) := by
    linarith [hm.1, hm.2, hw]
  have hexp18 : Real.exp (1 / 8 : ℝ) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9])
  have heq : Real.exp (-(1 / 2) * (Real.log (n : ℝ) - 1 / 4)) =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (1 / 8 : ℝ) := by
    rw [show (-(1 / 2) * (Real.log (n : ℝ) - 1 / 4)) =
        Real.log (n : ℝ) * (-(1 / 2 : ℝ)) + 1 / 8 by ring,
      Real.exp_add, Real.rpow_def_of_pos ha]
  calc Real.exp (-(1 / 2) * ((logI207 n).lo : ℝ))
      ≤ Real.exp (-(1 / 2) * (Real.log (n : ℝ) - 1 / 4)) :=
        Real.exp_le_exp.mpr (by linarith [hLlo])
    _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (1 / 8 : ℝ) := heq
    _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * 3 :=
        mul_le_mul_of_nonneg_left hexp18 (Real.rpow_nonneg ha.le _)
    _ = 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-- **Independent summand box bounds:** absolute bound `≤ 9·n^{-1/2}` and
width `≤ 27·n^{-1/2}` in the regime `si ⊆ [1/2, 1]`, `1 ≤ n ≤ 1024`
(the decay `n^{-1/2}` against the correlated `n^{-3/2}`). -/
theorem indCpowBox208_bounds208 {si ti : RatInterval}
    (hσlo : (1 / 2 : ℚ) ≤ si.lo) (hσhi : si.hi ≤ 1)
    {n : ℕ} (h1 : 1 ≤ n) (hN : n ≤ 1024) :
    (indCpowBox208 si ti n).1.absBR208 ≤ 9 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (indCpowBox208 si ti n).1.widthR208 ≤ 27 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (indCpowBox208 si ti n).2.absBR208 ≤ 9 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (indCpowBox208 si ti n).2.widthR208 ≤ 27 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [indCpowBox208, dite_eq_left ⟨h1, hN⟩]
  have hb := expTrigBox208_bounds (U := indExpBox208 si n)
    (V := ti.neg.mul (logI207 n)) (B := -(1 / 2) * ((logI207 n).lo : ℝ))
    (indExpBox208_hi_abs_le208 hσlo hσhi h1 hN)
    (indExpBox208_hi_le208 hσlo h1 hN)
  have hexpB : Real.exp (-(1 / 2) * ((logI207 n).lo : ℝ)) ≤
      3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    exp_indLog_lo_le208 h1 hN
  have h3 : (3 : ℝ) * Real.exp (-(1 / 2) * ((logI207 n).lo : ℝ)) ≤
      9 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hexpB (show (0 : ℝ) ≤ 3 by norm_num)
    linarith [h]
  have h9 : (9 : ℝ) * Real.exp (-(1 / 2) * ((logI207 n).lo : ℝ)) ≤
      27 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hexpB (show (0 : ℝ) ≤ 9 by norm_num)
    linarith [h]
  exact ⟨hb.1.trans h3, hb.2.1.trans h9, hb.2.2.1.trans h3, hb.2.2.2.trans h9⟩

/-! ## 7. Summability bounds and the width comparison -/

/-- `Σ_{m=1}^{N} m^{-3/2} ≤ 3 - 2(N)^{-1/2} ≤ 3`, by induction using the
secant bound `rpow_secant205` at `σ = 1/2`. -/
theorem sum_rpow_three_half_le208 (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (((m + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      3 - 2 * (((N + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  induction N with
  | zero =>
      simp
      norm_num
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hsec := rpow_secant205 (σ := (1 / 2 : ℝ)) (a := (((N + 1 : ℕ)) : ℝ))
        (by norm_num) (by exact_mod_cast (Nat.succ_pos N))
      have e1 : (((N + 1 : ℕ)) : ℝ) + 1 = (((N + 1 + 1 : ℕ)) : ℝ) := by
        push_cast
        ring
      have e2 : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by ring
      rw [e1, e2] at hsec
      linarith [ih, hsec]

/-- `Σ_{m=1}^{N} m^{-1/2} ≤ 2√N - 1`, by induction using
`1/√(N+2) ≤ 2(√(N+2) - √(N+1))`. -/
theorem sum_rpow_half_le208 (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (((m + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * Real.sqrt (((N + 1 : ℕ)) : ℝ) - 1 := by
  induction N with
  | zero =>
      simp
      norm_num
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep : (((N + 1 + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          2 * (Real.sqrt (((N + 1 + 1 : ℕ)) : ℝ) -
            Real.sqrt (((N + 1 : ℕ)) : ℝ)) := by
        have ha2 : (Real.sqrt (((N + 1 : ℕ)) : ℝ)) ^ 2 = (((N + 1 : ℕ)) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hb2 : (Real.sqrt (((N + 1 + 1 : ℕ)) : ℝ)) ^ 2 = (((N + 1 + 1 : ℕ)) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hbpos : (0 : ℝ) < Real.sqrt (((N + 1 + 1 : ℕ)) : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N + 1 + 1))
        have heq : (((N + 1 + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) =
            (Real.sqrt (((N + 1 + 1 : ℕ)) : ℝ))⁻¹ := by
          rw [show (-(1 / 2 : ℝ)) = -(1 / 2) by ring,
            Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
        rw [heq, ← one_div, div_le_iff₀ hbpos]
        have hcast : (((N + 1 + 1 : ℕ)) : ℝ) = (((N + 1 : ℕ)) : ℝ) + 1 := by
          push_cast
          ring
        nlinarith [sq_nonneg (Real.sqrt (((N + 1 + 1 : ℕ)) : ℝ) -
          Real.sqrt (((N + 1 : ℕ)) : ℝ)), ha2, hb2, hcast]
      linarith [ih, hstep]

/-- Odd and even subsums of a nonnegative sequence are bounded by the full
sum `Σ_{m<1024} F(m+1)`. -/
theorem odd_even_sum_le208 {F : ℕ → ℝ} (hF : ∀ m, 0 ≤ F m) :
    (∑ k ∈ Finset.range 512, F (2 * k + 1) ≤ ∑ m ∈ Finset.range 1024, F (m + 1)) ∧
      (∑ k ∈ Finset.range 512, F (2 * k + 2) ≤ ∑ m ∈ Finset.range 1024, F (m + 1)) := by
  have hodd_eq : ∑ k ∈ Finset.range 512, F (2 * k + 1) =
      ∑ x ∈ Finset.image (fun k => 2 * k) (Finset.range 512), F (x + 1) := by
    rw [Finset.sum_image (fun x _ y _ hxy => by
      have h2 : 2 * x = 2 * y := hxy
      omega)]
  have hsub1 : Finset.image (fun k => 2 * k) (Finset.range 512) ⊆
      Finset.range 1024 := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    omega
  have heven_eq : ∑ k ∈ Finset.range 512, F (2 * k + 2) =
      ∑ x ∈ Finset.image (fun k => 2 * k + 1) (Finset.range 512), F (x + 1) := by
    rw [Finset.sum_image (fun x _ y _ hxy => by
      have h2 : 2 * x + 1 = 2 * y + 1 := hxy
      omega)]
  have hsub2 : Finset.image (fun k => 2 * k + 1) (Finset.range 512) ⊆
      Finset.range 1024 := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    omega
  exact ⟨hodd_eq.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub1
      (fun x _ _ => hF (x + 1))),
    heven_eq.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub2
      (fun x _ _ => hF (x + 1)))⟩

/-- **Correlated width bound:** the sum over `512` pairs of the
`(re + im)` widths of `pairBox208 si ti k` is at most
`54·(width si + width ti) + 324` in the regime `si ⊆ [1/2, 1]`,
`ti ⊆ [-1, 1]`. The coefficient `54` comes from
`Σ_{k<512} (2k+1)^{-3/2} ≤ 3` times the per-pair factor `18`; the constant
`324` is the log-interval/Taylor slack, also summable at the rate
`(2k+1)^{-3/2}`. -/
theorem sum_width_pair208_le {si ti : RatInterval}
    (hσlo : (1 / 2 : ℚ) ≤ si.lo) (hσhi : si.hi ≤ 1)
    (htlo : (-1 : ℚ) ≤ ti.lo) (hthi : ti.hi ≤ 1) :
    (∑ k ∈ Finset.range 512,
        ((pairBox208 si ti k).1.widthR208 + (pairBox208 si ti k).2.widthR208)) ≤
      54 * (si.widthR208 + ti.widthR208) + 324 := by
  have hAσ : si.absBR208 ≤ 1 :=
    RatInterval.absBR208_le_of208 (by linarith [hσlo]) hσhi
  have hAt : ti.absBR208 ≤ 1 := RatInterval.absBR208_le_of208 htlo hthi
  have hpair : ∀ k, k < 512 →
      (pairBox208 si ti k).1.widthR208 + (pairBox208 si ti k).2.widthR208 ≤
        18 * (si.widthR208 + ti.widthR208) *
            (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) +
          108 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro k hk
    set u : ℝ := (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) with hu_def
    obtain ⟨hA1, hW1, hA2, hW2⟩ :=
      integralBox208_bounds208 (si := si) (ti := ti) hσlo hσhi hk
    have hu : (0 : ℝ) ≤ u := Real.rpow_nonneg (by positivity) _
    have hwσ : (0 : ℝ) ≤ si.widthR208 := RatInterval.widthR208_nonneg si
    have hwt : (0 : ℝ) ≤ ti.widthR208 := RatInterval.widthR208_nonneg ti
    have e1 : (pairBox208 si ti k).1.widthR208 =
        (si.mul (integralBox208 si ti k).1).widthR208 +
          (ti.mul (integralBox208 si ti k).2).widthR208 :=
      RatInterval.widthR208_sub _ _
    have e2 : (pairBox208 si ti k).2.widthR208 =
        (si.mul (integralBox208 si ti k).2).widthR208 +
          (ti.mul (integralBox208 si ti k).1).widthR208 :=
      RatInterval.widthR208_add _ _
    have m1 : (si.mul (integralBox208 si ti k).1).widthR208 ≤
        si.widthR208 * (9 * u) + (27 * u) * 1 :=
      (RatInterval.widthR208_mul_le _ _).trans (add_le_add
        (mul_le_mul_of_nonneg_left hA1 hwσ)
        (mul_le_mul hW1 hAσ (RatInterval.absBR208_nonneg si) (by linarith [hu])))
    have m2 : (ti.mul (integralBox208 si ti k).2).widthR208 ≤
        ti.widthR208 * (9 * u) + (27 * u) * 1 :=
      (RatInterval.widthR208_mul_le _ _).trans (add_le_add
        (mul_le_mul_of_nonneg_left hA2 hwt)
        (mul_le_mul hW2 hAt (RatInterval.absBR208_nonneg ti) (by linarith [hu])))
    have m3 : (si.mul (integralBox208 si ti k).2).widthR208 ≤
        si.widthR208 * (9 * u) + (27 * u) * 1 :=
      (RatInterval.widthR208_mul_le _ _).trans (add_le_add
        (mul_le_mul_of_nonneg_left hA2 hwσ)
        (mul_le_mul hW2 hAσ (RatInterval.absBR208_nonneg si) (by linarith [hu])))
    have m4 : (ti.mul (integralBox208 si ti k).1).widthR208 ≤
        ti.widthR208 * (9 * u) + (27 * u) * 1 :=
      (RatInterval.widthR208_mul_le _ _).trans (add_le_add
        (mul_le_mul_of_nonneg_left hA1 hwt)
        (mul_le_mul hW1 hAt (RatInterval.absBR208_nonneg ti) (by linarith [hu])))
    rw [e1, e2]
    linarith [m1, m2, m3, m4]
  have hsumu : (∑ k ∈ Finset.range 512,
        (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
    have hodd := (odd_even_sum_le208
      (F := fun m : ℕ => (((m : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)))
      (fun m => Real.rpow_nonneg (by positivity) _)).1
    have hfull : (∑ m ∈ Finset.range 1024, (((m + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        3 - 2 * (((1024 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      sum_rpow_three_half_le208 1023
    have hnn : (0 : ℝ) ≤ (((1024 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by positivity) _
    linarith [hodd, hfull, hnn]
  calc (∑ k ∈ Finset.range 512,
          ((pairBox208 si ti k).1.widthR208 + (pairBox208 si ti k).2.widthR208))
      ≤ ∑ k ∈ Finset.range 512,
          (18 * (si.widthR208 + ti.widthR208) *
              (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ)) +
            108 * (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ))) :=
        Finset.sum_le_sum (fun k hk => hpair k (Finset.mem_range.mp hk))
    _ = (18 * (si.widthR208 + ti.widthR208) + 108) *
          (∑ k ∈ Finset.range 512, (((2 * k + 1 : ℕ)) : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ (18 * (si.widthR208 + ti.widthR208) + 108) * 3 :=
        mul_le_mul_of_nonneg_left hsumu (by
          linarith [RatInterval.widthR208_nonneg si,
            RatInterval.widthR208_nonneg ti])
    _ = 54 * (si.widthR208 + ti.widthR208) + 324 := by ring

/-- **Independent width bound:** the analogous sum for the
independent-difference boxes `indPairBox208` is at most `6804` in the regime
`si ⊆ [1/2, 1]` (the decay is only `n^{-1/2}` per summand, and
`Σ_{m≤1024} m^{-1/2} ≤ 63`). -/
theorem sum_width_indPair208_le {si ti : RatInterval}
    (hσlo : (1 / 2 : ℚ) ≤ si.lo) (hσhi : si.hi ≤ 1) :
    (∑ k ∈ Finset.range 512,
        ((indPairBox208 si ti k).1.widthR208 + (indPairBox208 si ti k).2.widthR208)) ≤
      6804 := by
  have hpair : ∀ k, k < 512 →
      (indPairBox208 si ti k).1.widthR208 + (indPairBox208 si ti k).2.widthR208 ≤
        54 * ((((2 * k + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) +
          (((2 * k + 2 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro k hk
    obtain ⟨hA1, hW1, hA2, hW2⟩ :=
      indCpowBox208_bounds208 (si := si) (ti := ti) hσlo hσhi
        (n := 2 * k + 1) (by omega) (by omega)
    obtain ⟨hB1, hW3, hB2, hW4⟩ :=
      indCpowBox208_bounds208 (si := si) (ti := ti) hσlo hσhi
        (n := 2 * k + 2) (by omega) (by omega)
    have e1 : (indPairBox208 si ti k).1.widthR208 =
        (indCpowBox208 si ti (2 * k + 1)).1.widthR208 +
          (indCpowBox208 si ti (2 * k + 2)).1.widthR208 :=
      RatInterval.widthR208_sub _ _
    have e2 : (indPairBox208 si ti k).2.widthR208 =
        (indCpowBox208 si ti (2 * k + 1)).2.widthR208 +
          (indCpowBox208 si ti (2 * k + 2)).2.widthR208 :=
      RatInterval.widthR208_sub _ _
    rw [e1, e2]
    linarith [hW1, hW2, hW3, hW4]
  have hfull : (∑ m ∈ Finset.range 1024, (((m + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 63 := by
    have h := sum_rpow_half_le208 1023
    have hsqrt : Real.sqrt (((1024 : ℕ)) : ℝ) = 32 := by
      rw [show (((1024 : ℕ)) : ℝ) = (32 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h' : (∑ m ∈ Finset.range 1024, (((m + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        2 * Real.sqrt (((1024 : ℕ)) : ℝ) - 1 := h
    rw [hsqrt] at h'
    linarith [h']
  obtain ⟨hodd, heven⟩ := odd_even_sum_le208
    (F := fun m : ℕ => (((m : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)))
    (fun m => Real.rpow_nonneg (by positivity) _)
  calc (∑ k ∈ Finset.range 512,
          ((indPairBox208 si ti k).1.widthR208 + (indPairBox208 si ti k).2.widthR208))
      ≤ ∑ k ∈ Finset.range 512,
          (54 * ((((2 * k + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) +
            (((2 * k + 2 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)))) :=
        Finset.sum_le_sum (fun k hk => hpair k (Finset.mem_range.mp hk))
    _ = 54 * ((∑ k ∈ Finset.range 512, (((2 * k + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ))) +
          (∑ k ∈ Finset.range 512, (((2 * k + 2 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 54 * (63 + 63) := by
        have hodd63 : (∑ k ∈ Finset.range 512,
            (((2 * k + 1 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 63 := by linarith [hodd, hfull]
        have heven63 : (∑ k ∈ Finset.range 512,
            (((2 * k + 2 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 63 := by linarith [heven, hfull]
        have h := add_le_add hodd63 heven63
        have h2 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 54 by norm_num)
        linarith [h2]
    _ = 6804 := by norm_num

/-- **Width comparison:** in the regime `si ⊆ [1/2, 1]`, `ti ⊆ [-1, 1]`, the
correlated sum of pair widths over `512` pairs is at most
`54·(width si + width ti) + 324 ≤ 459`, while the independent-difference
sum of widths is at most the (much larger) explicit bound `6804`. Per pair,
the correlated width envelope decays like `(2k+1)^{-3/2}` against the
independent `(2k+2)^{-1/2}`: a gain of the factor `1/(2k+1)`. -/
theorem pair_width_bounds_comparison208 {si ti : RatInterval}
    (hσlo : (1 / 2 : ℚ) ≤ si.lo) (hσhi : si.hi ≤ 1)
    (htlo : (-1 : ℚ) ≤ ti.lo) (hthi : ti.hi ≤ 1) :
    (∑ k ∈ Finset.range 512,
        ((pairBox208 si ti k).1.widthR208 + (pairBox208 si ti k).2.widthR208)) ≤
        54 * (si.widthR208 + ti.widthR208) + 324 ∧
      (∑ k ∈ Finset.range 512,
        ((indPairBox208 si ti k).1.widthR208 + (indPairBox208 si ti k).2.widthR208)) ≤
        6804 ∧
      54 * (si.widthR208 + ti.widthR208) + 324 ≤ 459 := by
  refine ⟨sum_width_pair208_le hσlo hσhi htlo hthi,
    sum_width_indPair208_le hσlo hσhi, ?_⟩
  have hwσ : si.widthR208 ≤ 1 / 2 := by
    have h := RatInterval.widthR208_le_of208 (a := (1 / 2 : ℚ)) (b := (1 : ℚ))
      hσlo hσhi
    norm_num at h ⊢
    exact h
  have hwt : ti.widthR208 ≤ 2 := by
    have h := RatInterval.widthR208_le_of208 (a := (-1 : ℚ)) (b := (1 : ℚ))
      htlo hthi
    norm_num at h ⊢
    exact h
  linarith [hwσ, hwt]

/-! ## 8. Tier A: an analytic certified box on `[1/2, 9/16] × [-1/8, 1/8]`

The kernel evaluation of the 512-pair interval sum is infeasible (Phase 207
documented this), so the certificate is analytic: for `s` in the box, the
real part of each pair is `∫ x^{-σ-1}(σ cos(t log x) + t sin(t log x)) dx`
with bracket `≥ 7/64`, the bracket integrals telescope (odd differences
dominate even ones by the secant bound), and the tail at `K = 512` is
`≤ 3/80`. Altogether `Re η(s) ≥ 217/2304 - 3/80 ≥ 1/100`. -/

/-- Consecutive real difference `(m)^{-σ} - (m+1)^{-σ}`. -/
def rpowDiff208 (σ : ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ)) ^ (-σ) - (((m + 1 : ℕ)) : ℝ) ^ (-σ)

/-- `∫_a^{a+1} x^{-σ-1} dx = (a^{-σ} - (a+1)^{-σ})/σ` for `σ, a > 0`. -/
theorem integral_rpow_eq208 {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    ∫ x in a..(a + 1), x ^ (-σ - 1) = (a ^ (-σ) - (a + 1) ^ (-σ)) / σ := by
  have hab : a ≤ a + 1 := by linarith
  have hmem : (0 : ℝ) ∉ Set.uIcc a (a + 1) := by
    rw [Set.uIcc_of_le hab]
    exact fun h => (not_le.mpr ha) h.1
  rw [integral_rpow (Or.inr ⟨by intro h; linarith, hmem⟩)]
  rw [show -σ - 1 + 1 = -σ by ring]
  field_simp
  ring

/-- Upper secant bound: `a^{-σ} - (a+1)^{-σ} ≤ σ·a^{-σ-1}`. -/
theorem rpow_diff_upper208 {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    a ^ (-σ) - (a + 1) ^ (-σ) ≤ σ * a ^ (-σ - 1) := by
  have hab : a ≤ a + 1 := by linarith
  have hmem : (0 : ℝ) ∉ Set.uIcc a (a + 1) := by
    rw [Set.uIcc_of_le hab]
    exact fun h => (not_le.mpr ha) h.1
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1)) volume a (a + 1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hmem)
  have hmono : ∫ x in a..(a + 1), x ^ (-σ - 1) ≤
      ∫ _x in a..(a + 1), a ^ (-σ - 1) := by
    apply intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
    intro x hx
    exact rpow_le_rpow_of_nonpos205 ha hx.1 (by linarith)
  have hconst : ∫ _x in a..(a + 1), a ^ (-σ - 1) = a ^ (-σ - 1) := by
    rw [intervalIntegral.integral_const]
    simp
  have hdiff : a ^ (-σ) - (a + 1) ^ (-σ) = σ * ∫ x in a..(a + 1), x ^ (-σ - 1) := by
    rw [integral_rpow_eq208 hσ ha]
    field_simp
  rw [hconst] at hmono
  rw [hdiff]
  exact mul_le_mul_of_nonneg_left hmono hσ.le

/-- Consecutive differences decrease: the difference over `[a+1, a+2]` is at
most that over `[a, a+1]` (upper secant at `a+1`, lower secant at `a`). -/
theorem rpow_diff_antitone208 {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    (a + 1) ^ (-σ) - ((a + 1) + 1) ^ (-σ) ≤ a ^ (-σ) - (a + 1) ^ (-σ) := by
  have h1 := rpow_diff_upper208 hσ (a := a + 1) (by linarith)
  have h2 := rpow_secant205 hσ ha
  linarith [h1, h2]

/-- Telescoping: `Σ_{m<K} ((m+1)^{-σ} - (m+2)^{-σ}) = 1 - (K+1)^{-σ}`. -/
theorem sum_rpowDiff_telescope208 (σ : ℝ) (K : ℕ) :
    ∑ m ∈ Finset.range K, rpowDiff208 σ (m + 1) =
      1 - (((K + 1 : ℕ)) : ℝ) ^ (-σ) := by
  induction K with
  | zero => simp [rpowDiff208]
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      unfold rpowDiff208
      ring

/-- Odd/even partition of the telescoping sum over `2K` consecutive
differences. -/
theorem sum_rpowDiff_partition208 (σ : ℝ) (K : ℕ) :
    ∑ m ∈ Finset.range (2 * K), rpowDiff208 σ (m + 1) =
      (∑ k ∈ Finset.range K, rpowDiff208 σ (2 * k + 1)) +
        (∑ k ∈ Finset.range K, rpowDiff208 σ (2 * k + 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
      have e : 2 * (K + 1) = 2 * K + 2 := by ring
      rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring

/-- Even consecutive differences are dominated by the preceding odd ones. -/
theorem odd_rpowDiff_ge208 {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    ∑ k ∈ Finset.range K, rpowDiff208 σ (2 * k + 2) ≤
      ∑ k ∈ Finset.range K, rpowDiff208 σ (2 * k + 1) := by
  apply Finset.sum_le_sum
  intro k _
  have h := rpow_diff_antitone208 hσ (a := (((2 * k + 1 : ℕ)) : ℝ))
    (by exact_mod_cast (by omega : 0 < 2 * k + 1))
  have e1 : (((2 * k + 2 : ℕ)) : ℝ) = (((2 * k + 1 : ℕ)) : ℝ) + 1 := by
    push_cast
    ring
  have e2 : (((2 * k + 2 + 1 : ℕ)) : ℝ) = (((2 * k + 1 : ℕ)) : ℝ) + 1 + 1 := by
    push_cast
    ring
  unfold rpowDiff208
  rw [e1, e2]
  exact h

/-- **Bracket lower bound:** for `σ ≥ 1/2`, `|t| ≤ 1/8`, `1 ≤ x ≤ 1024`,
`σ cos(t log x) + t sin(t log x) ≥ 7/64`. Indeed `|t log x| ≤ 5/4`, so
`cos ≥ 1 - (5/4)^2/2 = 7/32`, and `t sin(t log x) ≥ 0`. -/
theorem bracket_ge208 {σ t x : ℝ} (hσ : 1 / 2 ≤ σ) (ht : |t| ≤ 1 / 8)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 1024) :
    (7 / 64 : ℝ) ≤ σ * Real.cos (t * Real.log x) + t * Real.sin (t * Real.log x) := by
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
  have hσcos : (7 / 64 : ℝ) ≤ σ * Real.cos θ := by
    have hc0 : (0 : ℝ) ≤ Real.cos θ := by linarith [hcos]
    calc (7 / 64 : ℝ) = (1 / 2) * (7 / 32) := by norm_num
      _ ≤ (1 / 2) * Real.cos θ :=
          mul_le_mul_of_nonneg_left hcos (by norm_num)
      _ ≤ σ * Real.cos θ := mul_le_mul_of_nonneg_right hσ hc0
  linarith [hσcos, hsin_nonneg]

/-- **Real-part lower bound per pair:** for `s` in the Tier A box and
`k < 512`, `Re (etaPair s k) ≥ (7/64)·((2k+1)^{-σ} - (2k+2)^{-σ})/σ`. -/
theorem re_etaPair_ge208 {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 9 / 16)
    (ht : |s.im| ≤ 1 / 8) {k : ℕ} (hk : k < 512) :
    (7 / 64) * ((((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re) -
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
  have hmem208 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro h
    linarith [h.1, ha1]
  have hIntBound : IntervalIntegrable (fun x : ℝ => (7 / 64) * x ^ (-s.re - 1))
      volume a b :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hmem208)).const_mul _
  have hpt : ∀ x ∈ Set.Icc a b,
      (7 / 64) * x ^ (-s.re - 1) ≤ (s * ((x : ℂ)) ^ (-s - 1)).re := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := ha1.trans hx.1
    have hx1024 : x ≤ 1024 := by
      refine hx.2.trans ?_
      rw [hb_def]
      exact_mod_cast (by omega : 2 * k + 2 ≤ 1024)
    have hxpos : 0 < x := by linarith
    rw [mul_cpow_re208 hxpos s]
    have hbracket := bracket_ge208 hσ1 ht hx1 hx1024
    have hnn : (0 : ℝ) ≤ x ^ (-s.re - 1) := Real.rpow_nonneg hxpos.le _
    calc (7 / 64) * x ^ (-s.re - 1)
        ≤ (s.re * Real.cos (s.im * Real.log x) +
            s.im * Real.sin (s.im * Real.log x)) * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right hbracket hnn
      _ = x ^ (-s.re - 1) * (s.re * Real.cos (s.im * Real.log x) +
            s.im * Real.sin (s.im * Real.log x)) := by ring
  have hIntMono := intervalIntegral.integral_mono_on hab hIntBound hIntReSF hpt
  have hIntVal : (∫ x in a..b, (7 / 64) * x ^ (-s.re - 1)) =
      (7 / 64) * (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
    rw [intervalIntegral.integral_const_mul, hb_eq,
      integral_rpow_eq208 hspos (a := a) (by linarith [ha1])]
    ring
  rw [hre_eq]
  exact hIntVal.ge.trans hIntMono

/-- `‖s‖ ≤ 3/5` on the Tier A box. -/
theorem norm_le208 {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 9 / 16)
    (ht : |s.im| ≤ 1 / 8) : ‖s‖ ≤ 3 / 5 := by
  have hre2 : s.re ^ 2 ≤ (9 / 16) ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 9 / 16 - s.re by linarith)
      (show (0 : ℝ) ≤ 9 / 16 + s.re by linarith)]
  have him2 : s.im ^ 2 ≤ (1 / 8) ^ 2 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 8 - s.im by linarith)
      (show (0 : ℝ) ≤ 1 / 8 + s.im by linarith)]
  have hsq : ‖s‖ ^ 2 ≤ (3 / 5) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg s]

/-- Tail at `K = 512` on the Tier A box: `≤ 3/80`. -/
theorem tail_le208_512 {s : ℂ} (hσ1 : (1 / 2 : ℝ) ≤ s.re) (hσ2 : s.re ≤ 9 / 16)
    (ht : |s.im| ≤ 1 / 8) :
    ‖dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k‖ ≤ (3 / 80 : ℝ) := by
  have htail := norm_dirichletEta_tail_le205 s hσ1 (K := 512) (by norm_num)
  rw [show (2 * (512 : ℕ) : ℝ) = 1024 by norm_num] at htail
  refine htail.trans ?_
  have hpow : (1024 : ℝ) ^ (-s.re) ≤ 1 / 32 := by
    have h1 : (1024 : ℝ) ^ (-s.re) ≤ (1024 : ℝ) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (1024 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 32 := by
      rw [show (-(1 / 2) : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show (1024 : ℝ) = 32 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    exact h1.trans_eq h2
  have hinv : 1 / s.re ≤ 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < s.re)]
    linarith
  have hnorm := norm_le208 hσ1 hσ2 ht
  calc ‖s‖ * (1024 : ℝ) ^ (-s.re) / s.re
      = ‖s‖ * ((1024 : ℝ) ^ (-s.re) * (1 / s.re)) := by ring
    _ ≤ (3 / 5) * ((1 / 32) * 2) :=
        mul_le_mul hnorm
          (mul_le_mul hpow hinv (by positivity) (by norm_num))
          (by positivity) (by norm_num)
    _ = 3 / 80 := by norm_num

/-- **Tier A certified box:** for every complex `s` with
`1/2 ≤ Re s ≤ 9/16` and `|Im s| ≤ 1/8`, `‖η(s)‖ ≥ 1/100`. The proof is
analytic (per-pair real-part lower bound `≥ 7/64` times the secant
difference, odd/even telescoping, and the `3/80` tail at `K = 512`), giving
`Re η(s) ≥ 217/2304 - 3/80 ≥ 1/100`. -/
theorem eta_lower_half_box208 :
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 9 / 16 → |s.im| ≤ (1 / 8 : ℝ) →
      (1 / 100 : ℝ) ≤ ‖dirichletEta s‖ := by
  intro s hσ1 hσ2 ht
  have hspos : 0 < s.re := by linarith
  have hodd_ge : (31 / 64 : ℝ) ≤ ∑ k ∈ Finset.range 512, rpowDiff208 s.re (2 * k + 1) := by
    have hpart : (∑ m ∈ Finset.range 1024, rpowDiff208 s.re (m + 1)) =
        (∑ k ∈ Finset.range 512, rpowDiff208 s.re (2 * k + 1)) +
          (∑ k ∈ Finset.range 512, rpowDiff208 s.re (2 * k + 2)) :=
      sum_rpowDiff_partition208 s.re 512
    have htel : (∑ m ∈ Finset.range 1024, rpowDiff208 s.re (m + 1)) =
        1 - (((1025 : ℕ)) : ℝ) ^ (-s.re) :=
      sum_rpowDiff_telescope208 s.re 1024
    have hle := odd_rpowDiff_ge208 hspos 512
    have hpow : (((1025 : ℕ)) : ℝ) ^ (-s.re) ≤ 1 / 32 := by
      have h1 : (((1025 : ℕ)) : ℝ) ^ (-s.re) ≤ (((1025 : ℕ)) : ℝ) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (((1025 : ℕ)) : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 / 32 := by
        rw [show (-(1 / 2) : ℝ) = -(1 / 2) by ring,
          Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
          show (1 / 32 : ℝ) = (32 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num)
          ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))
      exact h1.trans h2
    have hsum : (31 / 32 : ℝ) ≤ ∑ m ∈ Finset.range 1024, rpowDiff208 s.re (m + 1) := by
      rw [htel]
      linarith [hpow]
    rw [hpart] at hsum
    linarith [hsum, hle]
  have hpart_re : (217 / 2304 : ℝ) ≤ ∑ k ∈ Finset.range 512, (etaPair203 s k).re := by
    have hterm : ∀ k ∈ Finset.range 512,
        (7 / 64) * (rpowDiff208 s.re (2 * k + 1)) / s.re ≤ (etaPair203 s k).re := by
      intro k hk
      exact re_etaPair_ge208 hσ1 hσ2 ht (Finset.mem_range.mp hk)
    have hinv : (16 / 9 : ℝ) ≤ 1 / s.re := by
      have h := one_div_le_one_div_of_le hspos hσ2
      norm_num at h ⊢
      exact h
    calc (217 / 2304 : ℝ) = (7 / 64) * (16 / 9) * (31 / 64) := by norm_num
      _ ≤ (7 / 64) * (1 / s.re) * (∑ k ∈ Finset.range 512, rpowDiff208 s.re (2 * k + 1)) := by
          have hstep1 : (7 / 64) * (16 / 9) * (31 / 64) ≤
              (7 / 64) * (1 / s.re) * (31 / 64) := by
            have h := mul_le_mul_of_nonneg_right hinv
              (show (0 : ℝ) ≤ (7 / 64) * (31 / 64) by norm_num)
            linarith [h]
          have hstep2 : (7 / 64) * (1 / s.re) * (31 / 64) ≤
              (7 / 64) * (1 / s.re) *
                (∑ k ∈ Finset.range 512, rpowDiff208 s.re (2 * k + 1)) :=
            mul_le_mul_of_nonneg_left hodd_ge
              (mul_nonneg (by norm_num) (one_div_nonneg.mpr hspos.le))
          linarith [hstep1, hstep2]
      _ = ∑ k ∈ Finset.range 512, (7 / 64) * (rpowDiff208 s.re (2 * k + 1)) / s.re := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ ≤ ∑ k ∈ Finset.range 512, (etaPair203 s k).re :=
          Finset.sum_le_sum hterm
  have htail := tail_le208_512 hσ1 hσ2 ht
  have hre : (dirichletEta s).re =
      (∑ k ∈ Finset.range 512, etaPair203 s k).re +
        (dirichletEta s - ∑ k ∈ Finset.range 512, etaPair203 s k).re := by
    rw [← Complex.add_re]
    ring
  have htail_re : -(3 / 80 : ℝ) ≤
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
