module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Phase 186: locally uniform convergence of the Euler-limit formula for `Γ`

## Goal

Euler's limit `GammaSeq s n = n ^ s * n! / ∏_{j ≤ n} (s + j)` converges to `Γ s`
locally uniformly on the domain `D = {s : ℂ | ∀ m : ℕ, s ≠ -m}`:

`TendstoLocallyUniformlyOn (fun n s => GammaSeq s n) Gamma atTop D`.

## Strategy

* **`Re s > 0`.**  On a compact `K` with `0 < min Re` we have the integral representations
  `GammaSeq s n = ∫ x in 0..n, (1 - x/n)^n * x^(s-1)` and `Γ s = ∫ x in Ioi 0, e^{-x} x^(s-1)`.
  Splitting `∫_{Ioi 0} = ∫_0^n + ∫_{Ioi n}` and using
  `0 ≤ (1 - x/n)^n ≤ e^{-x}` together with the quantitative bound
  `e^{-x} - (1 - x/n)^n ≤ e · x² e^{-x} / n` (proved from `1 - u ≤ e^{-u}` and
  `e^u - 1 ≤ u + u²`) gives, uniformly for `s ∈ K`,
  `‖GammaSeq s n - Γ s‖ ≤ e/n · ∫ e^{-x} x^(σ+1) + ∫_{Ioi n} e^{-x} x^(σ-1)`,
  with `σ = Re s` bounded in `[σmin, σmax]`, `σmin > 0`.  Both terms tend to `0`.
* **All `s`.**  For compact `K ⊆ D` choose `k` with `Re (s + k) > 0` on `K`.  Iterating
  `GammaSeq (s+1) n / s = n/(n+1+s) * GammaSeq s n` and `Γ (s+1) = s Γ s` gives
  `GammaSeq s n = Q n s / P s * GammaSeq (s+k) n` and `Γ s = Γ (s+k) / P s` with
  `P s = ∏_{j<k}(s+j)` and `Q n s = ∏_{j<k}(n+1+s+j)/n → 1` uniformly on `K`.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Filter Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

/-! ## Part 0: the domain of `Γ` -/

/-- The domain of the Gamma function: all complex numbers which are not nonpositive
integers. -/
def GammaDomain186 : Set ℂ := {s : ℂ | ∀ m : ℕ, s ≠ -(m : ℂ)}

lemma mem_GammaDomain186 {s : ℂ} :
    s ∈ GammaDomain186 ↔ ∀ m : ℕ, s ≠ -(m : ℂ) := Iff.rfl

/-- Around a point of the domain of `Γ` there is a positive distance to all poles `-m`. -/
lemma exists_pos_le_dist_pole186 (z : ℂ) (hz : z ∈ GammaDomain186) :
    ∃ r : ℝ, 0 < r ∧ ∀ m : ℕ, r ≤ dist z (-(m : ℂ)) := by
  classical
  -- Beyond `M` the poles are far away, since `‖-m‖ = m` grows.
  set M : ℕ := ⌊‖z‖⌋₊ + 2 with hM
  have hMpos : 0 < M := by omega
  have hzM : ‖z‖ + 1 < (M : ℝ) := by
    have h1 : (⌊‖z‖⌋₊ : ℝ) ≤ ‖z‖ := Nat.floor_le (norm_nonneg z)
    have h2 : ‖z‖ < (⌊‖z‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ‖z‖
    rw [hM]
    push_cast
    linarith
  have hfar : ∀ m : ℕ, M ≤ m → (1 : ℝ) ≤ dist z (-(m : ℂ)) := by
    intro m hm
    have htri : dist (-(m : ℂ)) 0 ≤ dist (-(m : ℂ)) z + dist z 0 := dist_triangle _ _ _
    have h1 : dist (-(m : ℂ)) 0 = (m : ℝ) := by
      rw [dist_zero_right, norm_neg, Complex.norm_natCast]
    have h2 : dist z 0 = ‖z‖ := dist_zero_right z
    rw [h1, h2] at htri
    rw [dist_comm]
    have hmR : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  -- On the finitely many remaining poles take the minimum distance.
  set S : Finset ℝ := (Finset.range M).image (fun m : ℕ => dist z (-(m : ℂ))) with hS
  have hSne : S.Nonempty := by
    rw [hS, Finset.image_nonempty]
    exact Finset.nonempty_range_iff.mpr hMpos.ne'
  refine ⟨min 1 (S.min' hSne), lt_min one_pos ?_, ?_⟩
  · have hall : ∀ y ∈ S, 0 < y := by
      intro y hy
      rw [hS, Finset.mem_image] at hy
      obtain ⟨m, -, rfl⟩ := hy
      exact dist_pos.mpr (hz m)
    exact hall _ (Finset.min'_mem S hSne)
  · intro m
    have hle : min 1 (S.min' hSne) ≤ dist z (-(m : ℂ)) := by
      rcases lt_or_ge m M with hm | hm
      · refine (min_le_right _ _).trans (Finset.min'_le S _ ?_)
        rw [hS]
        exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
      · exact (min_le_left _ _).trans (hfar m hm)
    exact hle

/-- The domain of `Γ` is open. -/
lemma isOpen_GammaDomain186 : IsOpen GammaDomain186 := by
  rw [Metric.isOpen_iff]
  intro z hz
  obtain ⟨r, hr, hsub⟩ := exists_pos_le_dist_pole186 z hz
  refine ⟨r, hr, ?_⟩
  intro w hw m hwm
  have h2 : dist w z < r := hw
  rw [hwm, dist_comm] at h2
  linarith [hsub m]

/-! ## Part 1: the quantitative exponential approximation -/

/-- The geometric bound `1 - w^n ≤ n (1 - w)` for `0 ≤ w ≤ 1`. -/
lemma one_sub_pow_le186 {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) :
    (1 : ℝ) - w ^ n ≤ (n : ℝ) * (1 - w) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : w ^ k ≤ 1 := pow_le_one₀ hw0 hw1
    have h1w : 0 ≤ 1 - w := by linarith
    calc (1 : ℝ) - w ^ (k + 1) = (1 - w ^ k) + w ^ k * (1 - w) := by ring
      _ ≤ (k : ℝ) * (1 - w) + 1 * (1 - w) := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * (1 - w) := by push_cast; ring

/-- `1 - exp u * (1 - u) ≤ u² exp u` for `0 ≤ u ≤ 1`. -/
lemma one_sub_mul_one_sub_le186 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - Real.exp u * (1 - u) ≤ u ^ 2 * Real.exp u := by
  have h1 : Real.exp u - 1 ≤ u + u ^ 2 := by
    have habs := Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0])
    have h := le_abs_self (Real.exp u - 1 - u)
    linarith
  have h2 : u + u ^ 2 ≤ u * Real.exp u := by
    have h := Real.add_one_le_exp u
    nlinarith [hu0]
  have h3 : u ≤ Real.exp u - 1 := by
    have h := Real.add_one_le_exp u
    linarith
  calc 1 - Real.exp u * (1 - u) = u * Real.exp u - (Real.exp u - 1) := by ring
    _ ≤ u * Real.exp u - u := by linarith
    _ = u * (Real.exp u - 1) := by ring
    _ ≤ u * (u + u ^ 2) := by exact mul_le_mul_of_nonneg_left h1 hu0
    _ = u ^ 2 * (1 + u) := by ring
    _ ≤ u ^ 2 * Real.exp u := by
        have h := Real.add_one_le_exp u
        nlinarith [sq_nonneg u]

/-- Quantitative form of `(1 - x/n)^n → exp (-x)`: for `0 ≤ x ≤ n`,
`exp (-x) - (1 - x/n)^n ≤ exp 1 · exp (-x) · x² / n`. -/
lemma exp_neg_sub_one_sub_div_pow_le186 {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx0 : 0 ≤ x) (hxn : x ≤ n) :
    Real.exp (-x) - (1 - x / n) ^ n ≤ Real.exp 1 * Real.exp (-x) * x ^ 2 / n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set u : ℝ := x / n with hu
  have hu0 : 0 ≤ u := div_nonneg hx0 hnR.le
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hnR]; exact hxn
  set w : ℝ := Real.exp u * (1 - u) with hw
  have hw0 : 0 ≤ w := mul_nonneg (Real.exp_pos u).le (by linarith)
  have hw1 : w ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg u) (Real.exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    exact h
  have hxun : u * n = x := by rw [hu]; field_simp
  -- `exp (-x) * w ^ n = (1 - x / n) ^ n`
  have hwpow : Real.exp (-x) * w ^ n = (1 - x / n) ^ n := by
    have h1 : w ^ n = Real.exp x * (1 - x / n) ^ n := by
      calc w ^ n = Real.exp u ^ n * (1 - u) ^ n := by rw [hw, mul_pow]
        _ = Real.exp (u * n) * (1 - u) ^ n := by rw [mul_comm u n, ← Real.exp_nat_mul]
        _ = Real.exp x * (1 - x / n) ^ n := by rw [hxun, hu]
    rw [h1, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hkey : 1 - w ≤ u ^ 2 * Real.exp u := one_sub_mul_one_sub_le186 hu0 hu1
  have hpow : (1 : ℝ) - w ^ n ≤ (n : ℝ) * (1 - w) := one_sub_pow_le186 hw0 hw1 n
  have hx2 : 0 ≤ Real.exp (-x) * x ^ 2 / n := by positivity
  calc Real.exp (-x) - (1 - x / n) ^ n = Real.exp (-x) * (1 - w ^ n) := by
        rw [← hwpow]; ring
    _ ≤ Real.exp (-x) * ((n : ℝ) * (1 - w)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-x)).le
    _ = (n : ℝ) * (Real.exp (-x) * (1 - w)) := by ring
    _ ≤ (n : ℝ) * (Real.exp (-x) * (u ^ 2 * Real.exp u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hkey (Real.exp_pos (-x)).le) (Nat.cast_nonneg n)
    _ = Real.exp (-x) * x ^ 2 * Real.exp u / n := by
        rw [hu]; field_simp
    _ ≤ Real.exp 1 * Real.exp (-x) * x ^ 2 / n := by
        have hexp : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu1
        calc Real.exp (-x) * x ^ 2 * Real.exp u / n
            = (Real.exp (-x) * x ^ 2 / n) * Real.exp u := by ring
          _ ≤ (Real.exp (-x) * x ^ 2 / n) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left hexp hx2
          _ = Real.exp 1 * Real.exp (-x) * x ^ 2 / n := by ring

/-- `x ↦ e^{-x} x^c` is integrable on `(0, ∞)` for `c > -1`. -/
lemma integrableOn_exp_mul_rpow186 {c : ℝ} (hc : -1 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ c) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := c + 1) (by linarith)
  convert h using 1
  ext x
  simp

/-! ## Part 2: uniform convergence on compact subsets of `{Re s > 0}` -/
/-! ## Part 2: uniform convergence on compact subsets of `{Re s > 0}` -/

/-- Comparison of powers when the exponent lies in a strip. -/
lemma rpow_le_add_rpow186 {σmin σmax σ x : ℝ} (hmin : σmin ≤ σ) (hmax : σ ≤ σmax)
    (hx : 0 < x) : x ^ σ ≤ x ^ σmin + x ^ σmax := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 hmin).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hmax).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))

/-- Pointwise estimate for `Re s > 0`: `GammaSeq s n` is within
`e/n · ∫_{Ioi 0} e^{-x} x^{σ+1} + ∫_{Ioi n} e^{-x} x^{σ-1}` of `Γ s`, where `σ = Re s`. -/
lemma norm_GammaSeq_sub_Gamma_le186 {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    ‖Complex.GammaSeq s n - Complex.Gamma s‖ ≤
      Real.exp 1 / n * (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (s.re + 1)) +
        ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (s.re - 1) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hs1 : -1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hs hn, Complex.Gamma_eq_integral hs,
    Complex.GammaIntegral]
  set F : ℝ → ℂ := fun x => (((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) with hF
  set G : ℝ → ℂ := fun x => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) with hG
  have hGint : IntegrableOn G (Ioi (0 : ℝ)) := Complex.GammaIntegral_convergent hs
  have hGintn : IntegrableOn G (Ioi (n : ℝ)) := hGint.mono_set (Ioi_subset_Ioi hn0)
  have hGint' : IntervalIntegrable G volume (0 : ℝ) n :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hn0).mpr (hGint.mono_set Ioc_subset_Ioi_self)
  have hFint : IntervalIntegrable F volume (0 : ℝ) n :=
    (intervalIntegral.intervalIntegrable_cpow' (a := (0 : ℝ)) (b := (n : ℝ)) hs1).continuousOn_mul
      (by fun_prop : ContinuousOn (fun x : ℝ => (((1 - x / n) ^ n : ℝ) : ℂ)) (Set.uIcc (0 : ℝ) n))
  have hsplit : ∫ x in Ioi (0 : ℝ), G x =
      (∫ x in (0 : ℝ)..n, G x) + ∫ x in Ioi (n : ℝ), G x :=
    (integral_interval_add_Ioi hGint hGintn).symm
  rw [hsplit]
  change ‖(∫ x in (0 : ℝ)..n, F x) -
      ((∫ x in (0 : ℝ)..n, G x) + ∫ x in Ioi (n : ℝ), G x)‖ ≤
    Real.exp 1 / n * (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (s.re + 1)) +
      ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (s.re - 1)
  rw [show (∫ x in (0 : ℝ)..n, F x) - ((∫ x in (0 : ℝ)..n, G x) + ∫ x in Ioi (n : ℝ), G x)
      = ((∫ x in (0 : ℝ)..n, F x) - ∫ x in (0 : ℝ)..n, G x) - ∫ x in Ioi (n : ℝ), G x by ring,
    ← intervalIntegral.integral_sub hFint hGint']
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · -- the finite-interval part
    have hcongr : ∫ x in (0 : ℝ)..n, ‖F x - G x‖ =
        ∫ x in (0 : ℝ)..n, (Real.exp (-x) - (1 - x / n) ^ n) * x ^ (s.re - 1) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hn0 ?_
      intro x hx
      obtain ⟨hx0, hxn⟩ := hx
      have hdiff : F x - G x =
          (((1 - x / n) ^ n - Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
        simp only [hF, hG]
        push_cast
        ring
      change ‖F x - G x‖ = (Real.exp (-x) - (1 - x / n) ^ n) * x ^ (s.re - 1)
      rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        Complex.sub_re, Complex.one_re, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (Real.one_sub_div_pow_le_exp_neg hxn.le))]
      ring
    refine (intervalIntegral.norm_integral_le_integral_norm hn0).trans ?_
    rw [hcongr]
    have hleft : IntervalIntegrable
        (fun x : ℝ => (Real.exp (-x) - (1 - x / n) ^ n) * x ^ (s.re - 1)) volume (0 : ℝ) n := by
      have hA : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * x ^ (s.re - 1)) volume
          (0 : ℝ) n :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hn0).mpr
          ((integrableOn_exp_mul_rpow186 (c := s.re - 1) (by linarith)).mono_set
            Ioc_subset_Ioi_self)
      have hB : IntervalIntegrable (fun x : ℝ => (1 - x / n) ^ n * x ^ (s.re - 1)) volume
          (0 : ℝ) n :=
        (intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)).continuousOn_mul (by fun_prop)
      have h := hA.sub hB
      convert h using 1
      ext x
      ring
    have hright : IntervalIntegrable
        (fun x : ℝ => Real.exp 1 / n * (Real.exp (-x) * x ^ (s.re + 1))) volume (0 : ℝ) n :=
      IntervalIntegrable.const_mul
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hn0).mpr
          ((integrableOn_exp_mul_rpow186 (c := s.re + 1) (by linarith)).mono_set
            Ioc_subset_Ioi_self)) _
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hn0 hleft hright ?_).trans ?_
    · intro x hx
      obtain ⟨hx0, hxn⟩ := hx
      have hxn' : x ≤ n := hxn.le
      have h := exp_neg_sub_one_sub_div_pow_le186 hn hx0.le hxn'
      have hxr : 0 ≤ x ^ (s.re - 1) := Real.rpow_nonneg hx0.le _
      calc (Real.exp (-x) - (1 - x / n) ^ n) * x ^ (s.re - 1)
          ≤ (Real.exp 1 * Real.exp (-x) * x ^ 2 / n) * x ^ (s.re - 1) :=
            mul_le_mul_of_nonneg_right h hxr
        _ = Real.exp 1 / n * (Real.exp (-x) * x ^ (s.re + 1)) := by
            have h2 : x ^ (2 : ℕ) = x ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
            have h3 : x ^ ((2 : ℕ) : ℝ) * x ^ (s.re - 1) = x ^ (s.re + 1) := by
              rw [← Real.rpow_add hx0]
              congr 1
              push_cast
              ring
            rw [h2]
            calc Real.exp 1 * Real.exp (-x) * x ^ ((2 : ℕ) : ℝ) / ↑n * x ^ (s.re - 1)
                = Real.exp 1 / ↑n *
                    (Real.exp (-x) * (x ^ ((2 : ℕ) : ℝ) * x ^ (s.re - 1))) := by ring
              _ = Real.exp 1 / ↑n * (Real.exp (-x) * x ^ (s.re + 1)) := by rw [h3]
    · rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [intervalIntegral.integral_of_le hn0]
      refine MeasureTheory.setIntegral_mono_set
        (integrableOn_exp_mul_rpow186 (c := s.re + 1) (by linarith))
        ?_ (Filter.Eventually.of_forall fun x hx => Ioc_subset_Ioi_self hx)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
  · -- the tail
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    have hxpos : (0 : ℝ) < x := by
      rw [mem_Ioi] at hx
      have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    change ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)‖ = Real.exp (-x) * x ^ (s.re - 1)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Complex.sub_re, Complex.one_re]

/-- Uniform convergence of the Euler limit to `Γ` on compact subsets of `{Re s > 0}`. -/
theorem tendstoUniformlyOn_GammaSeq_of_re_pos186 (K : Set ℂ) (hK : IsCompact K)
    (hKpos : K ⊆ {s : ℂ | 0 < s.re}) :
    TendstoUniformlyOn (fun (n : ℕ) (s : ℂ) => Complex.GammaSeq s n) Complex.Gamma atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · intro u hu
    filter_upwards with n x hx
    exact hx.elim
  obtain ⟨zmin, hzminK, hzmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨zmax, hzmaxK, hzmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
  set σmin : ℝ := zmin.re with hσmin
  set σmax : ℝ := zmax.re with hσmax
  have hσmin_pos : 0 < σmin := hKpos hzminK
  have hσmin_le : ∀ s ∈ K, σmin ≤ s.re := hzmin
  have hσmax_ge : ∀ s ∈ K, s.re ≤ σmax := hzmax
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  -- the tail is small
  have htail1 : Tendsto (fun n : ℕ => ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmin - 1))
      atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f := fun x : ℝ => Real.exp (-x) * x ^ (σmin - 1))
      tendsto_natCast_atTop_atTop
  have htail2 : Tendsto (fun n : ℕ => ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmax - 1))
      atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero (f := fun x : ℝ => Real.exp (-x) * x ^ (σmax - 1))
      tendsto_natCast_atTop_atTop
  have htail : ∀ᶠ n : ℕ in atTop,
      (∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmin - 1)) +
        ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmax - 1) < ε / 2 := by
    have h0 : Tendsto (fun n : ℕ => (∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmin - 1)) +
        ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmax - 1)) atTop (𝓝 (0 + 0)) :=
      htail1.add htail2
    rw [zero_add] at h0
    exact h0.eventually (eventually_lt_nhds hε2)
  -- the constant factor
  set C : ℝ := (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (σmin + 1)) +
    ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (σmax + 1) with hC
  have hnum : Tendsto (fun n : ℕ => Real.exp 1 * C / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hnum' : ∀ᶠ n : ℕ in atTop, Real.exp 1 * C / n < ε / 2 :=
    hnum.eventually (eventually_lt_nhds hε2)
  filter_upwards [hnum', htail, eventually_ge_atTop 1] with n hn1 hn2 hn3
  intro s hs
  rw [dist_eq_norm, norm_sub_rev]
  have hσmin_s : σmin ≤ s.re := hσmin_le s hs
  have hσmax_s : s.re ≤ σmax := hσmax_ge s hs
  have hbound := norm_GammaSeq_sub_Gamma_le186 (hKpos hs) (by omega : n ≠ 0)
  have hfirst : Real.exp 1 / n * (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (s.re + 1)) ≤
      Real.exp 1 / n * C := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmono : ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (s.re + 1) ≤
        ∫ x in Ioi (0 : ℝ),
          (Real.exp (-x) * x ^ (σmin + 1) + Real.exp (-x) * x ^ (σmax + 1)) := by
      refine MeasureTheory.setIntegral_mono_ae_restrict
        (integrableOn_exp_mul_rpow186 (c := s.re + 1) (by linarith))
        ((integrableOn_exp_mul_rpow186 (c := σmin + 1) (by linarith)).add
          (integrableOn_exp_mul_rpow186 (c := σmax + 1) (by linarith))) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hxpos : (0 : ℝ) < x := hx
      calc Real.exp (-x) * x ^ (s.re + 1)
          ≤ Real.exp (-x) * (x ^ (σmin + 1) + x ^ (σmax + 1)) :=
            mul_le_mul_of_nonneg_left
              (rpow_le_add_rpow186 (x := x) (σ := s.re + 1) (σmin := σmin + 1)
                (σmax := σmax + 1) (by linarith) (by linarith) hxpos)
              (Real.exp_pos _).le
        _ = Real.exp (-x) * x ^ (σmin + 1) + Real.exp (-x) * x ^ (σmax + 1) := by ring
    refine hmono.trans (le_of_eq ?_)
    rw [MeasureTheory.integral_add
      (integrableOn_exp_mul_rpow186 (c := σmin + 1) (by linarith))
      (integrableOn_exp_mul_rpow186 (c := σmax + 1) (by linarith)), ← hC]
  have hsecond : ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (s.re - 1) ≤
      (∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmin - 1)) +
        ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmax - 1) := by
    have hmono : ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (s.re - 1) ≤
        ∫ x in Ioi (n : ℝ),
          (Real.exp (-x) * x ^ (σmin - 1) + Real.exp (-x) * x ^ (σmax - 1)) := by
      refine MeasureTheory.setIntegral_mono_ae_restrict
        ((integrableOn_exp_mul_rpow186 (c := s.re - 1) (by linarith)).mono_set
          (Ioi_subset_Ioi (Nat.cast_nonneg n)))
        (((integrableOn_exp_mul_rpow186 (c := σmin - 1) (by linarith)).mono_set
          (Ioi_subset_Ioi (Nat.cast_nonneg n))).add
          ((integrableOn_exp_mul_rpow186 (c := σmax - 1) (by linarith)).mono_set
            (Ioi_subset_Ioi (Nat.cast_nonneg n)))) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hxpos : (0 : ℝ) < x := by
        rw [mem_Ioi] at hx
        have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      calc Real.exp (-x) * x ^ (s.re - 1)
          ≤ Real.exp (-x) * (x ^ (σmin - 1) + x ^ (σmax - 1)) :=
            mul_le_mul_of_nonneg_left
              (rpow_le_add_rpow186 (x := x) (σ := s.re - 1) (σmin := σmin - 1)
                (σmax := σmax - 1) (by linarith) (by linarith) hxpos)
              (Real.exp_pos _).le
        _ = Real.exp (-x) * x ^ (σmin - 1) + Real.exp (-x) * x ^ (σmax - 1) := by ring
    refine hmono.trans (le_of_eq ?_)
    rw [MeasureTheory.integral_add
      ((integrableOn_exp_mul_rpow186 (c := σmin - 1) (by linarith)).mono_set
        (Ioi_subset_Ioi (Nat.cast_nonneg n)))
      ((integrableOn_exp_mul_rpow186 (c := σmax - 1) (by linarith)).mono_set
        (Ioi_subset_Ioi (Nat.cast_nonneg n)))]
  calc ‖Complex.GammaSeq s n - Complex.Gamma s‖
      ≤ Real.exp 1 / n * (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (s.re + 1)) +
          ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (s.re - 1) := hbound
    _ ≤ Real.exp 1 / n * C +
          ((∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmin - 1)) +
            ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmax - 1)) := add_le_add hfirst hsecond
    _ = Real.exp 1 * C / n +
          ((∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmin - 1)) +
            ∫ x in Ioi (n : ℝ), Real.exp (-x) * x ^ (σmax - 1)) := by ring
    _ < ε / 2 + ε / 2 := by
        rw [add_comm (ε / 2)]
        exact add_lt_add hn1 hn2
    _ = ε := by ring
/-! ## Part 3: transfer to the whole domain by the recurrence -/

/-- The key algebraic identity for the transfer step. -/
lemma mul_sub_add_mul_sub186 (a b c d : ℂ) : a * (c - d) + (a - b) * d = a * c - b * d := by
  ring

/-- One step of the recurrence, in the direction eliminating `GammaSeq s n`. -/
lemma GammaSeq_eq_mul_GammaSeq_add_one186 (s : ℂ) {n : ℕ} (hn : n ≠ 0)
    (hs : s ≠ 0) (hd : (n : ℂ) + 1 + s ≠ 0) :
    Complex.GammaSeq s n =
      (s⁻¹ * (1 + (1 + s) / (n : ℂ))) * Complex.GammaSeq (s + 1) n := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h := Complex.GammaSeq_add_one_left s hn
  have h1 : (1 : ℂ) + (1 + s) / (n : ℂ) = ((n : ℂ) + 1 + s) / (n : ℂ) := by
    field_simp
    ring
  rw [div_eq_iff hs] at h
  rw [h1, h]
  field_simp

/-- Iterated recurrence: for `s` in the domain of `Γ` and `n ≠ 0`,
`GammaSeq s n = (∏_{j<k}(s+j)⁻¹) * ∏_{j<k}(1 + (1+s+j)/n) * GammaSeq (s+k) n`. -/
lemma GammaSeq_eq_prod_mul186 (s : ℂ) (hD : s ∈ GammaDomain186) {n : ℕ} (hn : n ≠ 0)
    (k : ℕ) :
    Complex.GammaSeq s n =
      (∏ j ∈ Finset.range k, (s + j)⁻¹) *
        (∏ j ∈ Finset.range k, (1 + (1 + s + j) / (n : ℂ))) * Complex.GammaSeq (s + k) n := by
  have hmem : ∀ j : ℕ, s + j ∈ GammaDomain186 := by
    intro j m h0
    exact hD (m + j) (by
      push_cast
      linear_combination h0)
  have hnz : ∀ j : ℕ, s + j ≠ 0 := by
    intro j h0
    exact hmem j 0 (by simpa only [Nat.cast_zero, neg_zero] using h0)
  have hdn : ∀ j : ℕ, (n : ℂ) + 1 + (s + j) ≠ 0 := by
    intro j h0
    exact hmem j (n + 1) (by
      push_cast
      linear_combination h0)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, GammaSeq_eq_mul_GammaSeq_add_one186 (s + k) hn (hnz k) (hdn k)]
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : (1 : ℂ) + (1 + (s + ↑k)) / (n : ℂ) = 1 + (1 + s + ↑k) / (n : ℂ) := by ring
    rw [h1]
    have h2 : (s + ↑k) + 1 = s + ↑(k + 1) := by push_cast; ring
    rw [h2]
    ring

/-- The Gamma function satisfies `Γ (s+k) = (∏_{j<k}(s+j)) · Γ s` on the domain. -/
lemma Gamma_add_nat_eq_prod_mul186 (s : ℂ) (hD : s ∈ GammaDomain186) (k : ℕ) :
    Complex.Gamma (s + k) = (∏ j ∈ Finset.range k, (s + j)) * Complex.Gamma s := by
  have hmem : ∀ j : ℕ, s + j ∈ GammaDomain186 := by
    intro j m h0
    exact hD (m + j) (by
      push_cast
      linear_combination h0)
  have hnz : ∀ j : ℕ, s + j ≠ 0 := by
    intro j h0
    exact hmem j 0 (by simpa only [Nat.cast_zero, neg_zero] using h0)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show s + ↑(k + 1) = (s + k) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ (hnz k), ih, Finset.prod_range_succ]
    ring

/-- Consequence: `Γ s = (∏_{j<k}(s+j)⁻¹) · Γ (s+k)` on the domain. -/
lemma Gamma_eq_prod_inv_mul186 (s : ℂ) (hD : s ∈ GammaDomain186) (k : ℕ) :
    Complex.Gamma s = (∏ j ∈ Finset.range k, (s + j)⁻¹) * Complex.Gamma (s + k) := by
  have hmem : ∀ j : ℕ, s + j ∈ GammaDomain186 := by
    intro j m h0
    exact hD (m + j) (by
      push_cast
      linear_combination h0)
  have hnz : ∀ j : ℕ, s + j ≠ 0 := by
    intro j h0
    exact hmem j 0 (by simpa only [Nat.cast_zero, neg_zero] using h0)
  have hprod : (∏ j ∈ Finset.range k, (s + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hnz j
  rw [Gamma_add_nat_eq_prod_mul186 s hD k, Finset.prod_inv_distrib, ← mul_assoc,
    inv_mul_cancel₀ hprod, one_mul]

/-- A sequence which is constant in `n` converges locally uniformly to itself. -/
lemma tendstoLocallyUniformlyOn_const186 (K : Set ℂ) (g : ℂ → ℂ) :
    TendstoLocallyUniformlyOn (fun (_ : ℕ) => g) g atTop K := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  exact ⟨K, self_mem_nhdsWithin, Eventually.of_forall fun n y hy => by simpa using hε⟩

/-- `∏_{j<k} (1 + (1+s+j)/n)` tends to `1` locally uniformly. -/
lemma tendstoLocallyUniformlyOn_prod_one_add_div186 (K : Set ℂ) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℂ) => ∏ j ∈ Finset.range k, (1 + (1 + s + j) / (n : ℂ)))
      (fun _ => 1) atTop K := by
  have hconst : ∀ g : ℂ → ℂ, TendstoLocallyUniformlyOn (fun (_ : ℕ) => g) g atTop K :=
    tendstoLocallyUniformlyOn_const186 K
  have hinv0 : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [norm_inv, Complex.norm_natCast]
  have hinv : TendstoLocallyUniformlyOn (fun (n : ℕ) (_ : ℂ) => (n : ℂ)⁻¹)
      (fun _ => 0) atTop K :=
    (hinv0.tendstoUniformlyOn_const (s := K)).tendstoLocallyUniformlyOn
  have hsingle : ∀ j : ℕ,
      TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) => 1 + (1 + s + j) / (n : ℂ))
        (fun _ => 1) atTop K := by
    intro j
    have h1 : TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) => (1 + s + (j : ℂ)) * (n : ℂ)⁻¹)
        (fun s : ℂ => (1 + s + (j : ℂ)) * 0) atTop K :=
      (hconst (fun s : ℂ => 1 + s + (j : ℂ))).mul₀ hinv (by fun_prop) continuousOn_const
    have h2 := (hconst (fun _ : ℂ => (1 : ℂ))).add h1
    have h3 : ((fun _ : ℂ => (1 : ℂ)) + fun s => (1 + s + (j : ℂ)) * 0) = fun _ => 1 := by
      funext s
      simp
    rw [h3] at h2
    have h5 : ((fun _ : ℕ => fun _ : ℂ => (1 : ℂ)) +
        fun (n : ℕ) (s : ℂ) => (1 + s + (j : ℂ)) * (↑n)⁻¹)
        = fun (n : ℕ) (s : ℂ) => 1 + (1 + s + (j : ℂ)) * (↑n)⁻¹ := by
      funext n s
      simp
    rw [h5] at h2
    simpa only [div_eq_mul_inv] using h2
  induction k with
  | zero => simpa using hconst (fun _ : ℂ => (1 : ℂ))
  | succ k ih =>
    have h := ih.mul₀ (hsingle k) continuousOn_const continuousOn_const
    have h5 : ((fun (n : ℕ) (s : ℂ) => ∏ j ∈ Finset.range k, (1 + (1 + s + j) / (n : ℂ))) *
        fun (n : ℕ) (s : ℂ) => 1 + (1 + s + ↑k) / (n : ℂ))
        = fun (n : ℕ) (s : ℂ) =>
          (∏ j ∈ Finset.range k, (1 + (1 + s + j) / (n : ℂ))) * (1 + (1 + s + ↑k) / (n : ℂ)) := by
      funext n s
      simp
    have h6 : ((fun x : ℂ => (1 : ℂ)) * fun x : ℂ => 1) = fun x : ℂ => 1 := by
      funext s
      simp
    rw [h5, h6] at h
    simpa only [Finset.prod_range_succ] using h

/-! ## Part 4: uniform convergence on compact subsets of the domain -/

/-- `Γ` is differentiable on its domain. -/
lemma differentiableOn_Gamma186 : DifferentiableOn ℂ Complex.Gamma GammaDomain186 :=
  fun s hs => (Complex.differentiableAt_Gamma s hs).differentiableWithinAt

/-- Uniform convergence of the Euler limit on any compact subset of the domain of `Γ`. -/
theorem tendstoUniformlyOn_GammaSeq186 (K : Set ℂ) (hK : IsCompact K)
    (hKD : K ⊆ GammaDomain186) :
    TendstoUniformlyOn (fun (n : ℕ) (s : ℂ) => Complex.GammaSeq s n) Complex.Gamma atTop K := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK]
  rcases K.eq_empty_or_nonempty with rfl | hne
  · intro u hu x hx
    exact hx.elim
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  have hR0 : 0 ≤ R := by
    obtain ⟨s, hs⟩ := hne
    have := hR hs
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (norm_nonneg s).trans this
  -- choose `k` so that `Re (s + k) > 0` on `K`
  set k : ℕ := ⌈R⌉₊ + 1 with hk
  have hkR : R < (k : ℝ) := by
    have h1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    rw [hk]
    push_cast
    linarith
  have hpos : ∀ s ∈ K, 0 < (s + k).re := by
    intro s hs
    have h1 : ‖s‖ ≤ R := by
      have := hR hs
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have h2 : -‖s‖ ≤ s.re := by
      have h := Complex.re_le_norm (-s)
      simp only [Complex.neg_re, norm_neg] at h
      linarith
    have h3 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [Complex.add_re, Complex.natCast_re]
    linarith
  -- uniform convergence on `K + k`, which lies in `{Re > 0}`
  have hKk : IsCompact ((fun s : ℂ => s + k) '' K) := hK.image (by fun_prop)
  have hKkpos : ((fun s : ℂ => s + k) '' K) ⊆ {s : ℂ | 0 < s.re} := by
    rintro t ⟨s, hs, rfl⟩
    exact hpos s hs
  have hbase : TendstoLocallyUniformlyOn (fun (n : ℕ) (t : ℂ) => Complex.GammaSeq t n)
      Complex.Gamma atTop ((fun s : ℂ => s + k) '' K) :=
    (tendstoUniformlyOn_GammaSeq_of_re_pos186 _ hKk hKkpos).tendstoLocallyUniformlyOn
  have herr : TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) => Complex.GammaSeq (s + k) n)
      (fun s : ℂ => Complex.Gamma (s + k)) atTop K :=
    hbase.comp (fun s : ℂ => s + k) (fun s hs => ⟨s, hs, rfl⟩) (by fun_prop)
  -- continuity of the limit functions
  have hGammaOn : ContinuousOn Complex.Gamma GammaDomain186 :=
    differentiableOn_Gamma186.continuousOn
  have hGk_cont : ContinuousOn (fun s : ℂ => Complex.Gamma (s + k)) K := by
    have hmaps : MapsTo (fun s : ℂ => s + k) K GammaDomain186 := by
      intro s hs m h
      exact hKD hs (m + k) (by
        push_cast
        linear_combination h)
    exact hGammaOn.comp (by fun_prop) hmaps
  have hPinv_cont : ContinuousOn (fun s : ℂ => ∏ j ∈ Finset.range k, (s + j)⁻¹) K := by
    refine continuousOn_finsetProd _ fun j hj => ?_
    exact ContinuousOn.inv₀ (by fun_prop) fun s hs => by
      intro h0
      exact hKD hs j (by linear_combination h0)
  -- the product over `j < k` tends to `∏ (s+j)⁻¹`
  have hQ : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℂ) => ∏ j ∈ Finset.range k, (1 + (1 + s + j) / (n : ℂ)))
      (fun _ => 1) atTop K := tendstoLocallyUniformlyOn_prod_one_add_div186 K k
  have hPinv : TendstoLocallyUniformlyOn
      (fun (_ : ℕ) (s : ℂ) => ∏ j ∈ Finset.range k, (s + j)⁻¹)
      (fun s : ℂ => ∏ j ∈ Finset.range k, (s + j)⁻¹) atTop K :=
    tendstoLocallyUniformlyOn_const186 K _
  have hfacA : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℂ) => (∏ j ∈ Finset.range k, (1 + (1 + s + j) / (n : ℂ))) *
        (∏ j ∈ Finset.range k, (s + j)⁻¹))
      (fun s : ℂ => 1 * (∏ j ∈ Finset.range k, (s + j)⁻¹)) atTop K :=
    hQ.mul₀ hPinv continuousOn_const hPinv_cont
  have hfac : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℂ) => ∏ j ∈ Finset.range k, (((n : ℂ) + 1 + s + j) / ((s + j) * (n : ℂ))))
      (fun s : ℂ => ∏ j ∈ Finset.range k, (s + j)⁻¹) atTop K := by
    refine (hfacA.congr_inseparable ?_).congr_right ?_
    · refine (eventually_ne_atTop 0).mono ?_
      intro n hn s hs
      refine Inseparable.of_eq ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hsj : (s + j) ≠ 0 := by
        intro h0
        exact hKD hs j (by linear_combination h0)
      field_simp
      ring
    · intro s hs
      simp
  have hGk : TendstoLocallyUniformlyOn (fun (_ : ℕ) (s : ℂ) => Complex.Gamma (s + k))
      (fun s : ℂ => Complex.Gamma (s + k)) atTop K :=
    tendstoLocallyUniformlyOn_const186 K _
  have herr0 : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℂ) => Complex.GammaSeq (s + k) n - Complex.Gamma (s + k))
      (fun _ => 0) atTop K := by
    have h := herr.sub hGk
    refine h.congr_right ?_
    intro s hs
    simp
  have hmul1 : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℂ) =>
        (∏ j ∈ Finset.range k, (((n : ℂ) + 1 + s + j) / ((s + j) * (n : ℂ)))) *
          (Complex.GammaSeq (s + k) n - Complex.Gamma (s + k)))
      (fun s : ℂ => (∏ j ∈ Finset.range k, (s + j)⁻¹) * 0) atTop K :=
    hfac.mul₀ herr0 hPinv_cont continuousOn_const
  have hsub : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℂ) =>
        (∏ j ∈ Finset.range k, (((n : ℂ) + 1 + s + j) / ((s + j) * (n : ℂ)))) -
          (∏ j ∈ Finset.range k, (s + j)⁻¹))
      (fun _ => 0) atTop K := by
    have h := hfac.sub hPinv
    refine h.congr_right ?_
    intro s hs
    simp
  have hmul2 : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℂ) =>
        ((∏ j ∈ Finset.range k, (((n : ℂ) + 1 + s + j) / ((s + j) * (n : ℂ)))) -
          (∏ j ∈ Finset.range k, (s + j)⁻¹)) * Complex.Gamma (s + k))
      (fun s : ℂ => 0 * Complex.Gamma (s + k)) atTop K :=
    hsub.mul₀ hGk continuousOn_const hGk_cont
  have hsum := hmul1.add hmul2
  have hgoal : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℂ) => Complex.GammaSeq s n - Complex.Gamma s)
      (fun _ => 0) atTop K := by
    refine (hsum.congr_inseparable ?_).congr_right ?_
    · refine (eventually_ne_atTop 0).mono ?_
      intro n hn s hs
      refine Inseparable.of_eq ?_
      simp only [Pi.add_apply]
      have hPeq : (∏ j ∈ Finset.range k, (((n : ℂ) + 1 + s + j) / ((s + j) * (n : ℂ))))
          = (∏ j ∈ Finset.range k, (s + j)⁻¹) *
            ∏ j ∈ Finset.range k, (1 + (1 + s + j) / (n : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hsj : (s + j) ≠ 0 := by
          intro h0
          exact hKD hs j (by linear_combination h0)
        field_simp
        ring
      rw [hPeq, GammaSeq_eq_prod_mul186 s (hKD hs) hn k, Gamma_eq_prod_inv_mul186 s (hKD hs) k]
      exact mul_sub_add_mul_sub186 _ _ _ _
    · intro s hs
      simp
  have hfinal := hgoal.add (tendstoLocallyUniformlyOn_const186 K Complex.Gamma)
  refine (hfinal.congr ?_).congr_right ?_
  · intro n s hs
    simp
  · intro s hs
    simp

end

/-- Euler's limit converges to `Γ` locally uniformly on the domain of `Γ`. -/
theorem tendstoLocallyUniformlyOn_GammaSeq186 :
    TendstoLocallyUniformlyOn (fun n : ℕ => fun s : ℂ => Complex.GammaSeq s n) Complex.Gamma
      Filter.atTop GammaDomain186 := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_GammaDomain186]
  intro K hK hKc
  exact tendstoUniformlyOn_GammaSeq186 K hKc hK

end ProofGen.Erdos479
