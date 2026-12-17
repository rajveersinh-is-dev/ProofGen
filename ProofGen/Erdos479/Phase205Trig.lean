module

public import ProofGen.Erdos479.Phase204Interval
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Erdős Problem 479: Phase 205 — certified `π`, `sin`, `cos` and complex `exp`

Phase 204 built exact rational-endpoint intervals (`RatInterval`) with a
validated inclusion for `exp`. This file extends that core with

* a certified 20-digit rational interval `piInterval` for `π`, from Mathlib's
  `Real.pi_gt_d20`/`Real.pi_lt_d20`;
* Taylor bounds for `sin` and `cos` with the sharp Lagrange remainder
  `|sin x - ∑_{k<n} (-1)^k x^{2k+1}/(2k+1)!| ≤ |x|^{2n+1}/(2n+1)!` (and the
  analogous `cos` bound), proved from Mathlib's Taylor theorem with Lagrange
  remainder and the derivative bounds `Real.abs_iteratedDeriv_sin_le_one`;
* rational interval enclosures of `sin`/`cos` on monotone pieces, and of
  `Complex.exp (x + y*I)` from the identity `exp (x + iy) = e^x (cos y + i sin y)`.

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

namespace RatInterval

open Set

/-! ### A certified rational interval for `π` -/

/-- Certified rational interval for `π` with 20 decimal digits, from
`Real.pi_gt_d20 : 3.14159265358979323846 < π` and
`Real.pi_lt_d20 : π < 3.14159265358979323847`. -/
def piInterval : RatInterval where
  lo := 3.14159265358979323846
  hi := 3.14159265358979323847
  valid := by norm_num

/-- **Validated inclusion:** `π ∈ piInterval`. -/
theorem pi_mem_piInterval : piInterval.Mem Real.pi := by
  constructor
  · have h : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
    have hc : ((piInterval.lo : ℚ) : ℝ) = 3.14159265358979323846 := by norm_num [piInterval]
    rw [hc]
    exact h.le
  · have h : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
    have hc : ((piInterval.hi : ℚ) : ℝ) = 3.14159265358979323847 := by norm_num [piInterval]
    rw [hc]
    exact h.le

/-- Certified rational interval for `π/2`: half of `piInterval`. -/
def halfPiInterval : RatInterval where
  lo := 1.57079632679489661923
  hi := 1.57079632679489661924
  valid := by norm_num

/-- **Validated inclusion:** `π/2 ∈ halfPiInterval`. -/
theorem halfPi_mem_halfPiInterval : halfPiInterval.Mem (Real.pi / 2) := by
  constructor
  · have h : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
    have hc : ((halfPiInterval.lo : ℚ) : ℝ) = 1.57079632679489661923 := by
      norm_num [halfPiInterval]
    rw [hc]
    linarith
  · have h : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
    have hc : ((halfPiInterval.hi : ℚ) : ℝ) = 1.57079632679489661924 := by
      norm_num [halfPiInterval]
    rw [hc]
    linarith

/-- `π/2` is at least the lower endpoint of `halfPiInterval` (used to place
monotonicity intervals). -/
theorem pi_div_two_ge_halfPi_lo : (halfPiInterval.lo : ℝ) ≤ Real.pi / 2 :=
  halfPi_mem_halfPiInterval.1

/-- `π` is at least the lower endpoint of `piInterval`. -/
theorem pi_ge_piInterval_lo : (piInterval.lo : ℝ) ≤ Real.pi := pi_mem_piInterval.1

/-- `π` is at most the upper endpoint of `piInterval`. -/
theorem pi_le_piInterval_hi : Real.pi ≤ (piInterval.hi : ℝ) := pi_mem_piInterval.2

/-! ### Taylor polynomials for `sin` and `cos` -/

/-- Taylor polynomial of `sin` at `0` through degree `2n-1`:
`∑_{k<n} (-1)^k x^{2k+1}/(2k+1)!`. -/
noncomputable def sinTaylor (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

/-- Taylor polynomial of `cos` at `0` through degree `2n-2`:
`∑_{k<n} (-1)^k x^{2k}/(2k)!`. -/
noncomputable def cosTaylor (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

/-- `(-x)^(2k) = x^(2k)`. -/
private theorem neg_pow_even (x : ℝ) (k : ℕ) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  rw [pow_mul, neg_sq, ← pow_mul]

/-- `sin` is odd and its Taylor polynomial is odd. -/
theorem sinTaylor_neg (x : ℝ) (n : ℕ) : sinTaylor (-x) n = -sinTaylor x n := by
  rw [sinTaylor, sinTaylor, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (-x) ^ (2 * k + 1) = - x ^ (2 * k + 1) := by
    rw [pow_succ, neg_pow_even, pow_succ]
    ring
  rw [h]
  ring

/-- `cos` is even and its Taylor polynomial is even. -/
theorem cosTaylor_neg (x : ℝ) (n : ℕ) : cosTaylor (-x) n = cosTaylor x n := by
  rw [cosTaylor, cosTaylor]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_pow_even]

/-- The `2n`-th Taylor polynomial of `sin` at `0` (a sum over `k ≤ 2n`) equals
`sinTaylor x n`: the even terms vanish and the odd ones are the alternating series. -/
private theorem sum_range_sin_taylor (x : ℝ) :
    ∀ n, (∑ k ∈ Finset.range (2 * n + 1),
        ((k.factorial : ℝ))⁻¹ * x ^ k * iteratedDeriv k Real.sin 0) = sinTaylor x n
  | 0 => by simp [sinTaylor]
  | n + 1 => by
      have ih := sum_range_sin_taylor x n
      have hstep :
          (∑ k ∈ Finset.range (2 * (n + 1) + 1),
              ((k.factorial : ℝ))⁻¹ * x ^ k * iteratedDeriv k Real.sin 0)
            = (∑ k ∈ Finset.range (2 * n + 1),
              ((k.factorial : ℝ))⁻¹ * x ^ k * iteratedDeriv k Real.sin 0)
              + (-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
        rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 from by ring,
          Finset.sum_range_succ, Finset.sum_range_succ,
          Real.iteratedDeriv_odd_sin, show 2 * n + 2 = 2 * (n + 1) from by ring,
          Real.iteratedDeriv_even_sin]
        simp [Real.cos_zero, Real.sin_zero]
        ring
      rw [hstep, ih]
      simp only [sinTaylor, Finset.sum_range_succ]

/-- The `(2n-1)`-th Taylor polynomial of `cos` at `0` equals `cosTaylor x n`. -/
private theorem sum_range_cos_taylor (x : ℝ) :
    ∀ n, (∑ k ∈ Finset.range (2 * n),
        ((k.factorial : ℝ))⁻¹ * x ^ k * iteratedDeriv k Real.cos 0) = cosTaylor x n
  | 0 => by simp [cosTaylor]
  | n + 1 => by
      have ih := sum_range_cos_taylor x n
      have hstep :
          (∑ k ∈ Finset.range (2 * (n + 1)),
              ((k.factorial : ℝ))⁻¹ * x ^ k * iteratedDeriv k Real.cos 0)
            = (∑ k ∈ Finset.range (2 * n),
              ((k.factorial : ℝ))⁻¹ * x ^ k * iteratedDeriv k Real.cos 0)
              + (-1) ^ n * x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
        rw [show 2 * (n + 1) = 2 * n + 2 from by ring,
          Finset.sum_range_succ, Finset.sum_range_succ,
          Real.iteratedDeriv_even_cos, Real.iteratedDeriv_odd_cos]
        simp [Real.cos_zero, Real.sin_zero]
        ring
      rw [hstep, ih]
      simp only [cosTaylor, Finset.sum_range_succ]

/-- For `x > 0`, the Taylor polynomial of `sin` at `0` of order `2n` evaluated at
`x` is `sinTaylor x n`. -/
private theorem taylorWithinEval_sin {x : ℝ} (hx : 0 < x) (n : ℕ) :
    taylorWithinEval Real.sin (2 * n) (uIcc 0 x) 0 x = sinTaylor x n := by
  rw [taylor_within_apply, uIcc_of_le hx.le]
  simp only [smul_eq_mul, sub_zero]
  have hpt : ∀ k ∈ Finset.range (2 * n + 1),
      iteratedDerivWithin k Real.sin (Set.Icc 0 x) 0 = iteratedDeriv k Real.sin 0 :=
    fun k _ => Real.iteratedDerivWithin_sin_Icc k hx (Set.left_mem_Icc.mpr hx.le)
  exact (Finset.sum_congr rfl fun k hk => by rw [hpt k hk]).trans (sum_range_sin_taylor x n)

/-- For `x > 0`, the Taylor polynomial of `cos` at `0` of order `2n+1` evaluated at
`x` is `cosTaylor x (n+1)`. -/
private theorem taylorWithinEval_cos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    taylorWithinEval Real.cos (2 * n + 1) (uIcc 0 x) 0 x = cosTaylor x (n + 1) := by
  rw [taylor_within_apply, uIcc_of_le hx.le]
  simp only [smul_eq_mul, sub_zero]
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) from by ring]
  have hpt : ∀ k ∈ Finset.range (2 * (n + 1)),
      iteratedDerivWithin k Real.cos (Set.Icc 0 x) 0 = iteratedDeriv k Real.cos 0 :=
    fun k _ => Real.iteratedDerivWithin_cos_Icc k hx (Set.left_mem_Icc.mpr hx.le)
  exact (Finset.sum_congr rfl fun k hk => by rw [hpt k hk]).trans (sum_range_cos_taylor x (n + 1))

/-! ### Taylor bounds with the Lagrange remainder -/

/-- **Taylor bound for `sin`** on `x ≥ 0`: the Lagrange remainder is bounded by
the first omitted term, `|x|^{2n+1}/(2n+1)!`. -/
theorem abs_sin_sub_sinTaylor_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    |Real.sin x - sinTaylor x n| ≤ |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [sinTaylor]
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin (2 * n) Real.sin (uIcc 0 x))
      (uIoo 0 x) := by
    refine (Real.differentiable_iteratedDeriv_sin (2 * n)).differentiableOn.congr ?_
    intro y hy
    have hy' : y ∈ Set.Ioo 0 x := by rwa [uIoo_of_le hx.le] at hy
    rw [uIcc_of_le hx.le]
    exact Real.iteratedDerivWithin_sin_Icc (2 * n) hx ⟨hy'.1.le, hy'.2.le⟩
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange (f := Real.sin) (x := x)
    (x₀ := 0) (n := 2 * n) hx.ne'.symm Real.contDiff_sin.contDiffOn hdiff
  rw [taylorWithinEval_sin hx n] at hrem
  rw [uIoo_of_le hx.le] at hx'
  have hb : |iteratedDerivWithin (2 * n + 1) Real.sin (uIcc 0 x) x'| ≤ 1 := by
    rw [uIcc_of_le hx.le,
      Real.iteratedDerivWithin_sin_Icc (2 * n + 1) hx ⟨hx'.1.le, hx'.2.le⟩]
    exact Real.abs_iteratedDeriv_sin_le_one _ _
  have hfac : (0 : ℝ) < ((2 * n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc |Real.sin x - sinTaylor x n|
      = |iteratedDerivWithin (2 * n + 1) Real.sin (uIcc 0 x) x'
          * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)| := by
        rw [hrem, sub_zero]
    _ = |iteratedDerivWithin (2 * n + 1) Real.sin (uIcc 0 x) x'|
          * |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hfac]
    _ ≤ 1 * |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
        gcongr
    _ = |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by ring

/-- **Taylor bound for `sin`**: `|sin x - ∑_{k<n} (-1)^k x^{2k+1}/(2k+1)!| ≤ |x|^{2n+1}/(2n+1)!`
for every real `x`. -/
theorem abs_sin_sub_sinTaylor_le (x : ℝ) (n : ℕ) :
    |Real.sin x - sinTaylor x n| ≤ |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · exact abs_sin_sub_sinTaylor_le_of_nonneg hx n
  · have h := abs_sin_sub_sinTaylor_le_of_nonneg (neg_nonneg.mpr hx.le) n
    rw [Real.sin_neg, sinTaylor_neg] at h
    have h2 : -Real.sin x - -sinTaylor x n = -(Real.sin x - sinTaylor x n) := by ring
    rw [h2, abs_neg, abs_neg] at h
    exact h

/-- **Taylor bound for `cos`** on `x ≥ 0`: the Lagrange remainder is bounded by
the first omitted term, `|x|^{2n}/(2n)!`. -/
theorem abs_cos_sub_cosTaylor_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    |Real.cos x - cosTaylor x n| ≤ |x| ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  rcases n with _ | n
  · simpa [cosTaylor] using Real.abs_cos_le_one x
  rcases hx.eq_or_lt with rfl | hx
  · have h0 : cosTaylor 0 (n + 1) = 1 := by
      rw [cosTaylor, Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        rw [zero_pow (by omega : 2 * b ≠ 0)]
        simp
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    simp [h0]
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin (2 * n + 1) Real.cos (uIcc 0 x))
      (uIoo 0 x) := by
    refine (Real.differentiable_iteratedDeriv_cos (2 * n + 1)).differentiableOn.congr ?_
    intro y hy
    have hy' : y ∈ Set.Ioo 0 x := by rwa [uIoo_of_le hx.le] at hy
    rw [uIcc_of_le hx.le]
    exact Real.iteratedDerivWithin_cos_Icc (2 * n + 1) hx ⟨hy'.1.le, hy'.2.le⟩
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange (f := Real.cos) (x := x)
    (x₀ := 0) (n := 2 * n + 1) hx.ne'.symm Real.contDiff_cos.contDiffOn hdiff
  rw [taylorWithinEval_cos hx n] at hrem
  rw [uIoo_of_le hx.le] at hx'
  have hb : |iteratedDerivWithin (2 * n + 1 + 1) Real.cos (uIcc 0 x) x'| ≤ 1 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) from by ring, uIcc_of_le hx.le,
      Real.iteratedDerivWithin_cos_Icc (2 * (n + 1)) hx ⟨hx'.1.le, hx'.2.le⟩]
    exact Real.abs_iteratedDeriv_cos_le_one _ _
  have hfac : (0 : ℝ) < ((2 * n + 1 + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  calc |Real.cos x - cosTaylor x (n + 1)|
      = |iteratedDerivWithin (2 * n + 1 + 1) Real.cos (uIcc 0 x) x'
          * x ^ (2 * n + 1 + 1) / ((2 * n + 1 + 1).factorial : ℝ)| := by
        rw [hrem, sub_zero]
    _ = |iteratedDerivWithin (2 * n + 1 + 1) Real.cos (uIcc 0 x) x'|
          * |x| ^ (2 * n + 1 + 1) / ((2 * n + 1 + 1).factorial : ℝ) := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hfac]
    _ ≤ 1 * |x| ^ (2 * n + 1 + 1) / ((2 * n + 1 + 1).factorial : ℝ) := by
        gcongr
    _ = |x| ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
        rw [show 2 * n + 1 + 1 = 2 * (n + 1) from by ring, one_mul]

/-- **Taylor bound for `cos`**: `|cos x - ∑_{k<n} (-1)^k x^{2k}/(2k)!| ≤ |x|^{2n}/(2n)!`
for every real `x`. -/
theorem abs_cos_sub_cosTaylor_le (x : ℝ) (n : ℕ) :
    |Real.cos x - cosTaylor x n| ≤ |x| ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · exact abs_cos_sub_cosTaylor_le_of_nonneg hx n
  · have h := abs_cos_sub_cosTaylor_le_of_nonneg (neg_nonneg.mpr hx.le) n
    rw [Real.cos_neg, cosTaylor_neg, abs_neg] at h
    exact h

/-! ### Rational Taylor enclosures for `sin` and `cos` -/

/-- Taylor polynomial of `sin` with rational coefficients:
`∑_{k<n} (-1)^k a^{2k+1}/(2k+1)!` for `a : ℚ`. -/
def sinTaylorRat (a : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * a ^ (2 * k + 1) / ((2 * k + 1).factorial : ℚ)

/-- Taylor polynomial of `cos` with rational coefficients:
`∑_{k<n} (-1)^k a^{2k}/(2k)!` for `a : ℚ`. -/
def cosTaylorRat (a : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * a ^ (2 * k) / ((2 * k).factorial : ℚ)

/-- Taylor remainder bound for `sin`, as a rational number. -/
def sinRem (a : ℚ) (n : ℕ) : ℚ := |a| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ)

/-- Taylor remainder bound for `cos`, as a rational number. -/
def cosRem (a : ℚ) (n : ℕ) : ℚ := |a| ^ (2 * n) / ((2 * n).factorial : ℚ)

theorem sinRem_nonneg (a : ℚ) (n : ℕ) : 0 ≤ sinRem a n := by
  unfold sinRem
  positivity

theorem cosRem_nonneg (a : ℚ) (n : ℕ) : 0 ≤ cosRem a n := by
  unfold cosRem
  positivity

theorem sinTaylorRat_cast (a : ℚ) (n : ℕ) :
    ((sinTaylorRat a n : ℚ) : ℝ) = sinTaylor (a : ℝ) n := by
  simp only [sinTaylorRat, sinTaylor]
  push_cast
  rfl

theorem cosTaylorRat_cast (a : ℚ) (n : ℕ) :
    ((cosTaylorRat a n : ℚ) : ℝ) = cosTaylor (a : ℝ) n := by
  simp only [cosTaylorRat, cosTaylor]
  push_cast
  rfl

theorem sinRem_cast (a : ℚ) (n : ℕ) :
    ((sinRem a n : ℚ) : ℝ)
      = |(a : ℝ)| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  simp only [sinRem]
  push_cast
  rfl

theorem cosRem_cast (a : ℚ) (n : ℕ) :
    ((cosRem a n : ℚ) : ℝ) = |(a : ℝ)| ^ (2 * n) / ((2 * n).factorial : ℝ) := by
  simp only [cosRem]
  push_cast
  rfl

/-- Cast of the rational lower bound `-halfPiInterval.lo`. -/
theorem halfPi_neg_cast {a : ℚ} (h : -(halfPiInterval.lo) ≤ a) :
    -(halfPiInterval.lo : ℝ) ≤ (a : ℝ) := by
  have h' : ((-halfPiInterval.lo : ℚ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
  simpa using h'

/-- `-(π/2) ≤ a` from the rational bound `-halfPiInterval.lo ≤ a`. -/
theorem neg_pi_div_two_le_of_halfPi_lo {a : ℝ} (h : -(halfPiInterval.lo : ℝ) ≤ a) :
    -(Real.pi / 2) ≤ a :=
  (neg_le_neg pi_div_two_ge_halfPi_lo).trans h

/-- `b ≤ π/2` from the rational bound `b ≤ halfPiInterval.lo`. -/
theorem le_pi_div_two_of_halfPi_lo {b : ℝ} (h : b ≤ (halfPiInterval.lo : ℝ)) :
    b ≤ Real.pi / 2 := h.trans pi_div_two_ge_halfPi_lo

/-- Interval enclosure of `sin` on `[a, b] ⊆ [-π/2, π/2]` (where `sin` is
increasing), with the Taylor bounds at both endpoints. -/
def sinRat (I : RatInterval) (n : ℕ)
    (ha : -(halfPiInterval.lo) ≤ I.lo) (hb : I.hi ≤ halfPiInterval.lo) : RatInterval where
  lo := sinTaylorRat I.lo n - sinRem I.lo n
  hi := sinTaylorRat I.hi n + sinRem I.hi n
  valid := by
    have h1 : ((sinTaylorRat I.lo n - sinRem I.lo n : ℚ) : ℝ) ≤ Real.sin (I.lo : ℝ) := by
      push_cast [sinTaylorRat_cast, sinRem_cast]
      have h := abs_sin_sub_sinTaylor_le (I.lo : ℝ) n
      linarith [(abs_sub_le_iff.1 h).2]
    have h2 : Real.sin (I.lo : ℝ) ≤ Real.sin (I.hi : ℝ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (x := (I.lo : ℝ)) (y := (I.hi : ℝ))
        (neg_pi_div_two_le_of_halfPi_lo (halfPi_neg_cast ha))
        (le_pi_div_two_of_halfPi_lo (by exact_mod_cast hb))
        (by exact_mod_cast I.valid)
    have h3 : Real.sin (I.hi : ℝ) ≤ ((sinTaylorRat I.hi n + sinRem I.hi n : ℚ) : ℝ) := by
      push_cast [sinTaylorRat_cast, sinRem_cast]
      have h := abs_sin_sub_sinTaylor_le (I.hi : ℝ) n
      linarith [(abs_sub_le_iff.1 h).1]
    exact_mod_cast h1.trans (h2.trans h3)

/-- **Membership for `sin`:** for `x ∈ I ⊆ [-π/2, π/2]` and any `n`,
`sin x ∈ sinRat I n`. -/
theorem mem_sinRat {I : RatInterval} {x : ℝ} (hx : I.Mem x) (n : ℕ)
    (ha : -(halfPiInterval.lo) ≤ I.lo) (hb : I.hi ≤ halfPiInterval.lo) :
    (sinRat I n ha hb).Mem (Real.sin x) := by
  constructor
  · have h1 : ((sinRat I n ha hb).lo : ℝ) ≤ Real.sin (I.lo : ℝ) := by
      push_cast [sinRat, sinTaylorRat_cast, sinRem_cast]
      have h := abs_sin_sub_sinTaylor_le (I.lo : ℝ) n
      linarith [(abs_sub_le_iff.1 h).2]
    have h2 : Real.sin (I.lo : ℝ) ≤ Real.sin x :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (x := (I.lo : ℝ)) (y := x)
        (neg_pi_div_two_le_of_halfPi_lo (halfPi_neg_cast ha))
        (le_pi_div_two_of_halfPi_lo (hx.2.trans (by exact_mod_cast hb)))
        hx.1
    exact h1.trans h2
  · have h3 : Real.sin x ≤ Real.sin (I.hi : ℝ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (x := x) (y := (I.hi : ℝ))
        (neg_pi_div_two_le_of_halfPi_lo ((halfPi_neg_cast ha).trans hx.1))
        (le_pi_div_two_of_halfPi_lo (by exact_mod_cast hb))
        hx.2
    have h4 : Real.sin (I.hi : ℝ) ≤ ((sinRat I n ha hb).hi : ℝ) := by
      push_cast [sinRat, sinTaylorRat_cast, sinRem_cast]
      have h := abs_sin_sub_sinTaylor_le (I.hi : ℝ) n
      linarith [(abs_sub_le_iff.1 h).1]
    exact h3.trans h4

/-- Interval enclosure of `cos` on any `I ⊆ [-π, π]`: since `cos` is even and
decreasing on `[0, π]`, for `M = max |a| |b|` we have `cos x ∈ [cos M, 1]`, and
`cos M` is enclosed by its Taylor bound. -/
def cosRatEven (I : RatInterval) (n : ℕ) : RatInterval where
  lo := cosTaylorRat I.abs.hi n - cosRem I.abs.hi n
  hi := 1
  valid := by
    have h1 : ((cosTaylorRat I.abs.hi n : ℚ) : ℝ) - ((cosRem I.abs.hi n : ℚ) : ℝ)
        ≤ Real.cos (I.abs.hi : ℝ) := by
      rw [cosTaylorRat_cast, cosRem_cast]
      have h := abs_cos_sub_cosTaylor_le (I.abs.hi : ℝ) n
      linarith [(abs_sub_le_iff.1 h).2]
    have h2 : Real.cos (I.abs.hi : ℝ) ≤ 1 := Real.cos_le_one _
    have h4 : ((cosTaylorRat I.abs.hi n - cosRem I.abs.hi n : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by
      push_cast
      exact h1.trans h2
    exact_mod_cast h4

/-- **Membership for `cos`:** for `x ∈ I` with `max |a| |b| ≤ π`,
`cos x ∈ cosRatEven I n`. -/
theorem mem_cosRatEven {I : RatInterval} {x : ℝ} (hx : I.Mem x) (n : ℕ)
    (hM : (I.abs.hi : ℝ) ≤ Real.pi) : (cosRatEven I n).Mem (Real.cos x) := by
  have hxM : |x| ≤ (I.abs.hi : ℝ) := (mem_abs hx).2
  have hM0 : (0 : ℝ) ≤ (I.abs.hi : ℝ) := by
    have h0 : (0 : ℚ) ≤ I.abs.hi := by
      simp only [abs]
      exact (abs_nonneg _).trans (le_max_left _ _)
    exact_mod_cast h0
  constructor
  · have h1 : ((cosRatEven I n).lo : ℝ) ≤ Real.cos (I.abs.hi : ℝ) := by
      push_cast [cosRatEven, cosTaylorRat_cast, cosRem_cast]
      have h := abs_cos_sub_cosTaylor_le (I.abs.hi : ℝ) n
      linarith [(abs_sub_le_iff.1 h).2]
    have h2 : Real.cos (I.abs.hi : ℝ) ≤ Real.cos x := by
      have h := Real.cos_le_cos_of_nonneg_of_le_pi (x := |x|) (y := (I.abs.hi : ℝ))
        (abs_nonneg x) hM hxM
      rwa [Real.cos_abs] at h
    exact h1.trans h2
  · have h2 : Real.cos x ≤ 1 := Real.cos_le_one _
    have hc : ((cosRatEven I n).hi : ℝ) = 1 := by
      simp [cosRatEven]
    rw [hc]
    exact h2

/-! ### Complex exponential on a rectangle -/

theorem neg_halfPi_lo_le_half {a : ℚ} (h : -(1 / 2 : ℚ) ≤ a) : -(halfPiInterval.lo) ≤ a :=
  (by norm_num [halfPiInterval] : -(halfPiInterval.lo) ≤ -(1 / 2 : ℚ)).trans h

theorem half_le_halfPi_lo {a : ℚ} (h : a ≤ (1 / 2 : ℚ)) : a ≤ halfPiInterval.lo :=
  h.trans (by norm_num [halfPiInterval] : (1 / 2 : ℚ) ≤ halfPiInterval.lo)

/-- **Complex exponential inclusion:** for `x ∈ Ix` and `y ∈ Iy ⊆ [-1/2, 1/2]`,
`exp (x + i y) = e^x (cos y + i sin y)` has real part in `Ix.exp * cosRatEven Iy`
and imaginary part in `Ix.exp * sinRat Iy`. -/
theorem cexp_mem_cexpRat {Ix Iy : RatInterval} {x y : ℝ} (hx : Ix.Mem x) (hy : Iy.Mem y)
    (n : ℕ) (hn : 0 < n) (hxa : |(Ix.lo : ℝ)| ≤ 1) (hxb : |(Ix.hi : ℝ)| ≤ 1)
    (hy1 : -(1 / 2 : ℚ) ≤ Iy.lo) (hy2 : Iy.hi ≤ (1 / 2 : ℚ)) :
    ((Ix.exp n hn hxa hxb).mul (cosRatEven Iy n)).Mem
        (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)).re ∧
      ((Ix.exp n hn hxa hxb).mul
        (sinRat Iy n (neg_halfPi_lo_le_half hy1) (half_le_halfPi_lo hy2))).Mem
        (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)).im := by
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  have hM : (Iy.abs.hi : ℝ) ≤ Real.pi := by
    have h1 : Iy.abs.hi ≤ (1 / 2 : ℚ) := by
      simp only [abs]
      rw [max_le_iff]
      exact ⟨abs_le.mpr ⟨hy1, Iy.valid.trans hy2⟩, abs_le.mpr ⟨hy1.trans Iy.valid, hy2⟩⟩
    have h2 : ((1 / 2 : ℚ) : ℝ) ≤ Real.pi := by
      have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h4 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      rw [h4]
      linarith
    exact (by exact_mod_cast h1 : (Iy.abs.hi : ℝ) ≤ ((1 / 2 : ℚ) : ℝ)).trans h2
  constructor
  · rw [Complex.exp_re, hre, him]
    exact mem_mul (mem_exp hx n hn hxa hxb) (mem_cosRatEven hy n hM)
  · rw [Complex.exp_im, hre, him]
    exact mem_mul (mem_exp hx n hn hxa hxb)
      (mem_sinRat hy n (neg_halfPi_lo_le_half hy1) (half_le_halfPi_lo hy2))

/-! ### Enclosures on arbitrary intervals via Lipschitz bounds at the midpoint

For a wide interval the monotonicity argument above does not apply. The
following uniform construction encloses `sin`/`cos` on *any* rational interval:
at the midpoint `m = (a + b)/2` we have `|sin x - sin m| ≤ |x - m| ≤ (b - a)/2`
(Lipschitz), and the Taylor bound at `m` controls `sin m`. Intersecting with the
trivial range `[-1, 1]` gives a certified enclosure valid for all `x`. The
quality degrades to `[-1, 1]` as the interval widens, but it is valid everywhere
(no restriction such as `|y| ≤ 3` is needed). -/

/-- Midpoint of a rational interval. -/
def mid (I : RatInterval) : ℚ := (I.lo + I.hi) / 2

/-- Half-width of a rational interval. -/
def radius (I : RatInterval) : ℚ := (I.hi - I.lo) / 2

theorem radius_nonneg (I : RatInterval) : 0 ≤ I.radius := by
  unfold radius
  linarith [I.valid]

/-- Every `x ∈ I` is within `radius I` of the midpoint `mid I`. -/
theorem abs_sub_mid_le_radius {I : RatInterval} {x : ℝ} (hx : I.Mem x) :
    |x - (I.mid : ℝ)| ≤ (I.radius : ℝ) := by
  have hmid : (I.mid : ℝ) = ((I.lo : ℝ) + (I.hi : ℝ)) / 2 := by
    simp only [mid]
    push_cast
    ring
  have hrad : (I.radius : ℝ) = ((I.hi : ℝ) - (I.lo : ℝ)) / 2 := by
    simp only [radius]
    push_cast
    ring
  rw [hmid, hrad, abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- Enclosure of `sin` on an arbitrary interval, from the Lipschitz bound at the
midpoint and the Taylor bound there. -/
def sinRatLip (I : RatInterval) (n : ℕ) : RatInterval where
  lo := max (-1) (sinTaylorRat I.mid n - sinRem I.mid n - I.radius)
  hi := min 1 (sinTaylorRat I.mid n + sinRem I.mid n + I.radius)
  valid := by
    have h1 : ((max (-1) (sinTaylorRat I.mid n - sinRem I.mid n - I.radius) : ℚ) : ℝ) ≤
        ((min 1 (sinTaylorRat I.mid n + sinRem I.mid n + I.radius) : ℚ) : ℝ) := by
      push_cast [Rat.cast_max, Rat.cast_min, sinTaylorRat_cast, sinRem_cast]
      have hT := abs_sin_sub_sinTaylor_le (I.mid : ℝ) n
      have hR0 : (0 : ℝ) ≤ |(I.mid : ℝ)| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
        by positivity
      have hw0 : (0 : ℝ) ≤ (I.radius : ℝ) := by exact_mod_cast radius_nonneg I
      apply max_le
      · apply le_min
        · norm_num
        · linarith [(abs_sub_le_iff.1 hT).1, Real.neg_one_le_sin (I.mid : ℝ)]
      · apply le_min
        · linarith [(abs_sub_le_iff.1 hT).2, Real.sin_le_one (I.mid : ℝ)]
        · linarith
    exact_mod_cast h1

/-- Enclosure of `cos` on an arbitrary interval, from the Lipschitz bound at the
midpoint and the Taylor bound there. -/
def cosRatLip (I : RatInterval) (n : ℕ) : RatInterval where
  lo := max (-1) (cosTaylorRat I.mid n - cosRem I.mid n - I.radius)
  hi := min 1 (cosTaylorRat I.mid n + cosRem I.mid n + I.radius)
  valid := by
    have h1 : ((max (-1) (cosTaylorRat I.mid n - cosRem I.mid n - I.radius) : ℚ) : ℝ) ≤
        ((min 1 (cosTaylorRat I.mid n + cosRem I.mid n + I.radius) : ℚ) : ℝ) := by
      push_cast [Rat.cast_max, Rat.cast_min, cosTaylorRat_cast, cosRem_cast]
      have hT := abs_cos_sub_cosTaylor_le (I.mid : ℝ) n
      have hR0 : (0 : ℝ) ≤ |(I.mid : ℝ)| ^ (2 * n) / ((2 * n).factorial : ℝ) := by positivity
      have hw0 : (0 : ℝ) ≤ (I.radius : ℝ) := by exact_mod_cast radius_nonneg I
      apply max_le
      · apply le_min
        · norm_num
        · linarith [(abs_sub_le_iff.1 hT).1, Real.neg_one_le_cos (I.mid : ℝ)]
      · apply le_min
        · linarith [(abs_sub_le_iff.1 hT).2, Real.cos_le_one (I.mid : ℝ)]
        · linarith
    exact_mod_cast h1

/-- **Membership for `sin`** on an arbitrary interval: Lipschitz at the midpoint
plus the Taylor bound, intersected with `[-1, 1]`. -/
theorem mem_sinRatLip {I : RatInterval} {x : ℝ} (hx : I.Mem x) (n : ℕ) :
    (sinRatLip I n).Mem (Real.sin x) := by
  have hw : |x - (I.mid : ℝ)| ≤ (I.radius : ℝ) := abs_sub_mid_le_radius hx
  have hlip : |Real.sin x - Real.sin (I.mid : ℝ)| ≤ |x - (I.mid : ℝ)| :=
    Real.abs_sin_sub_sin_le _ _
  have hT := abs_sin_sub_sinTaylor_le (I.mid : ℝ) n
  constructor
  · change ((max (-1) (sinTaylorRat I.mid n - sinRem I.mid n - I.radius) : ℚ) : ℝ) ≤ _
    push_cast [Rat.cast_max, sinTaylorRat_cast, sinRem_cast]
    apply max_le
    · exact Real.neg_one_le_sin x
    · linarith [(abs_sub_le_iff.1 hT).2, abs_sub_le_iff.1 hlip, hw]
  · change _ ≤ ((min 1 (sinTaylorRat I.mid n + sinRem I.mid n + I.radius) : ℚ) : ℝ)
    push_cast [Rat.cast_min, sinTaylorRat_cast, sinRem_cast]
    apply le_min
    · exact Real.sin_le_one x
    · linarith [(abs_sub_le_iff.1 hT).1, abs_sub_le_iff.1 hlip, hw]

/-- **Membership for `cos`** on an arbitrary interval: Lipschitz at the midpoint
plus the Taylor bound, intersected with `[-1, 1]`. -/
theorem mem_cosRatLip {I : RatInterval} {x : ℝ} (hx : I.Mem x) (n : ℕ) :
    (cosRatLip I n).Mem (Real.cos x) := by
  have hw : |x - (I.mid : ℝ)| ≤ (I.radius : ℝ) := abs_sub_mid_le_radius hx
  have hlip : |Real.cos x - Real.cos (I.mid : ℝ)| ≤ |x - (I.mid : ℝ)| :=
    Real.abs_cos_sub_cos_le _ _
  have hT := abs_cos_sub_cosTaylor_le (I.mid : ℝ) n
  constructor
  · change ((max (-1) (cosTaylorRat I.mid n - cosRem I.mid n - I.radius) : ℚ) : ℝ) ≤ _
    push_cast [Rat.cast_max, cosTaylorRat_cast, cosRem_cast]
    apply max_le
    · exact Real.neg_one_le_cos x
    · linarith [(abs_sub_le_iff.1 hT).2, abs_sub_le_iff.1 hlip, hw]
  · change _ ≤ ((min 1 (cosTaylorRat I.mid n + cosRem I.mid n + I.radius) : ℚ) : ℝ)
    push_cast [Rat.cast_min, cosTaylorRat_cast, cosRem_cast]
    apply le_min
    · exact Real.cos_le_one x
    · linarith [(abs_sub_le_iff.1 hT).1, abs_sub_le_iff.1 hlip, hw]

/-- **Complex exponential inclusion for an arbitrary imaginary interval:**
for `x ∈ Ix` and `y ∈ Iy`, the real and imaginary parts of
`exp (x + i y) = e^x (cos y + i sin y)` lie in the products of the `exp`
enclosure with the midpoint-Lipschitz enclosures of `cos` and `sin`. No
restriction on `y` is needed; the enclosures sharpen as `Iy` narrows. -/
theorem cexp_mem_cexpRatAll {Ix Iy : RatInterval} {x y : ℝ} (hx : Ix.Mem x) (hy : Iy.Mem y)
    (n : ℕ) (hn : 0 < n) (hxa : |(Ix.lo : ℝ)| ≤ 1) (hxb : |(Ix.hi : ℝ)| ≤ 1) :
    ((Ix.exp n hn hxa hxb).mul (cosRatLip Iy n)).Mem
        (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)).re ∧
      ((Ix.exp n hn hxa hxb).mul (sinRatLip Iy n)).Mem
        (Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)).im := by
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  constructor
  · rw [Complex.exp_re, hre, him]
    exact mem_mul (mem_exp hx n hn hxa hxb) (mem_cosRatLip hy n)
  · rw [Complex.exp_im, hre, him]
    exact mem_mul (mem_exp hx n hn hxa hxb) (mem_sinRatLip hy n)

end RatInterval

end ProofGen.Erdos479
