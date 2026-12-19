module

public import ProofGen.Erdos479.Phase251ChiStripLower
public import ProofGen.Erdos479.Phase340ChiDiscUpper
public import ProofGen.Erdos479.Phase339GoodHeightEdge
public import ProofGen.Erdos479.Phase235HadamardRest

/-!
# Phase 341: a Borel–Carathéodory log-derivative bound for `L(·, χ₃)`

## Goal

`Phase251ChiStripLower.lean` records the sharp χ left-half log-derivative input
`ChiLeftLogDerivSharp251` (`:603`) as a named `Prop`, the χ analogue of
`LeftLogDerivSharp237`.  This file supplies the Borel–Carathéodory step for
`L'/L(·, χ₃)` (the χ analogue of `norm_logDeriv_le_of_ball237`,
`Phase237HorizontalTierB.lean:136`), now that the polynomial disc upper bound
`exists_norm_LFunction_chi3_le_disc232` (`Phase340ChiDiscUpper.lean:49`) is
available, and derives from it the honest consequence at a good height.

## What is proved here

* `norm_logDeriv_le_of_ball_L251`: the BC step.  If `L(·, χ₃)` is differentiable
  and zero-free on `ball c R`, nonzero at `c`, `log ‖L‖ ≤ U` there and
  `V ≤ log ‖L c‖`, then `‖L'/L s‖ ≤ 8(U - V + 1)/R` for `s ∈ ball c (R/4)`.
  (`L(χ₃)` is entire, so unlike the `ζ` version there is no pole condition.)
* `log_norm_LFunction_chi3_le_disc251`: the disc upper bound in logarithmic
  form, `log ‖L(z,χ₃)‖ ≤ log 3 + 8·log(‖z‖ + 2)` for `1/2 ≤ Re z ≤ 2`,
  `1 ≤ |Im z|`.
* `norm_logDeriv_LFunction_chi3_le_sq_of_chiStripLogLower251`: from the strip
  lower bound `ChiStripLogLower251`, at every good height (`min` of the `ζ` and
  `χ₃` margins from `exists_good_height_both339`) and every
  `1/2 + δ/2 ≤ Re s ≤ 1` (`δ = goodHeightChiConst339/log(T+2)`),
  `‖L'/L(s, χ₃)‖ ≤ K·(log(T+2))²`.

## What is missing: why the sharp `O(log T)` form is not proved

The target `ChiLeftLogDerivSharp251` asks for `‖L'/L s‖ ≤ K·log(|Im s|+2)` for
*every* `δ > 0` with `ChiZeroSeparated251 s δ`.  That statement is not reachable
from the tree (and is not the true sharp statement):

1. **`δ` is unconstrained.**  `L'/L(·, χ₃)` has a simple pole at every zero `ρ`
   of `L(χ₃)` in the strip, while `log(|Im s|+2)` stays bounded, and separation
   with an arbitrarily small `δ` holds for `s` arbitrarily close to `ρ`.  Hence no
   constant `K` can work for all `δ` as soon as a strip zero with
   `1/2 ≤ Re ρ ≤ 1`, `|Im ρ| ≥ 2` exists.  The correct form must fix `δ` at the
   good-height margin `≍ 1/log T`.
2. **The `O(log T)` exponent needs a local zero count.**  At `δ ≍ 1/log T` the
   near-zero terms of the Hadamard sum are `≤ 1/δ ≍ log T` each, so bounding the
   unit height band needs `N_χ(T+1) - N_χ(T) ≪ log T`: the χ analogue of
   `LocalZeroCountHyp184` (`Phase184IsolationRepair.lean:69`), which is open.
   With the disc upper bound and a Jensen count one only reaches the polynomial
   factor, and the BC step at radius `δ/2` gives `(log T)²`, not `log T` (the
   `δ`-loss `1/δ` is intrinsic to the good-height radius).

So the sharp form remains a named input; this file proves the `(log T)²` form
that the BC method honestly yields at a good height and documents the gap.

This is a log-derivative bound on a strip away from zeros.  It does **not** by
itself give the horizontal edge (that needs the strip lower bound
`ChiStripLogLower251` and the convexity/BC assembly of
`Phase251ChiStripLower.lean`), and gives **no** infinitude statement.  Erdős 479
remains **OPEN**.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

/-! ## 1. Borel–Carathéodory step for `L'/L(·, χ₃)` on a zero-free disc -/

/-- **BC step for `L'/L(·, χ₃)` on a zero-free disc** (χ analogue of
`norm_logDeriv_le_of_ball237`).  If `L(·, χ₃)` is differentiable and zero-free on
`ball c R`, nonzero at `c`, `log ‖L z‖ ≤ U` on that ball and `V ≤ log ‖L c‖`,
then for `s ∈ ball c (R/4)`,

  `‖L'/L s‖ ≤ 8·(U - V + 1)/R`.

Proof: apply `norm_logDeriv_le_of_zeroFree` (Phase 182) to `g = L / L c`
(`g c = 1`, zero-free, `log ‖g‖ ≤ U - V + 1`) and note
`logDeriv g = logDeriv L`. -/
theorem norm_logDeriv_le_of_ball_L251 {c s : ℂ} {R U V : ℝ}
    (hR : 0 < R)
    (hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction chi3Dir226) (Metric.ball c R))
    (hne : ∀ z ∈ Metric.ball c R, DirichletCharacter.LFunction chi3Dir226 z ≠ 0)
    (hc0 : DirichletCharacter.LFunction chi3Dir226 c ≠ 0)
    (hU : ∀ z ∈ Metric.ball c R, Real.log ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ U)
    (hV : V ≤ Real.log ‖DirichletCharacter.LFunction chi3Dir226 c‖)
    (hs : s ∈ Metric.ball c (R / 4)) :
    ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) s‖ ≤ 8 * (U - V + 1) / R := by
  have hcmem : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hLs : DirichletCharacter.LFunction chi3Dir226 s ≠ 0 :=
    hne s (Metric.ball_subset_ball (by linarith : R / 4 ≤ R) hs)
  -- the pointwise bound at the centre forces `0 ≤ U - V`
  have hUV : (0 : ℝ) ≤ U - V := by
    have h1 : Real.log ‖DirichletCharacter.LFunction chi3Dir226 c‖ ≤ U := hU c hcmem
    linarith
  have hM : (0 : ℝ) < U - V + 1 := by linarith
  have hg : DifferentiableOn ℂ
      (fun z => DirichletCharacter.LFunction chi3Dir226 z
        / DirichletCharacter.LFunction chi3Dir226 c) (Metric.ball c R) :=
    hdiff.div_const _
  have hg_ne : ∀ z ∈ Metric.ball c R,
      DirichletCharacter.LFunction chi3Dir226 z
        / DirichletCharacter.LFunction chi3Dir226 c ≠ 0 :=
    fun z hz => div_ne_zero (hne z hz) hc0
  have hg_c : DirichletCharacter.LFunction chi3Dir226 c
      / DirichletCharacter.LFunction chi3Dir226 c = 1 := div_self hc0
  have hg_bound : ∀ z ∈ Metric.ball c R,
      Real.log ‖DirichletCharacter.LFunction chi3Dir226 z
        / DirichletCharacter.LFunction chi3Dir226 c‖ ≤ U - V + 1 := by
    intro z hz
    have hz0 : DirichletCharacter.LFunction chi3Dir226 z ≠ 0 := hne z hz
    have h1 : Real.log ‖DirichletCharacter.LFunction chi3Dir226 z
          / DirichletCharacter.LFunction chi3Dir226 c‖
        = Real.log ‖DirichletCharacter.LFunction chi3Dir226 z‖
          - Real.log ‖DirichletCharacter.LFunction chi3Dir226 c‖ := by
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr hc0)]
    have h2 : Real.log ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ U := hU z hz
    have h3 : Real.log ‖DirichletCharacter.LFunction chi3Dir226 c‖ ≥ V := hV
    rw [h1]
    linarith
  have hmain := norm_logDeriv_le_of_zeroFree hR hM hg hg_ne hg_c hg_bound s hs
  have hlog : logDeriv (fun z => DirichletCharacter.LFunction chi3Dir226 z
        / DirichletCharacter.LFunction chi3Dir226 c) s
      = logDeriv (DirichletCharacter.LFunction chi3Dir226) s := by
    have hd : deriv (fun z : ℂ => DirichletCharacter.LFunction chi3Dir226 z
          / DirichletCharacter.LFunction chi3Dir226 c) s
        = deriv (DirichletCharacter.LFunction chi3Dir226) s
          / DirichletCharacter.LFunction chi3Dir226 c := by
      have h1 : HasDerivAt (DirichletCharacter.LFunction chi3Dir226)
          (deriv (DirichletCharacter.LFunction chi3Dir226) s) s :=
        (chi3Dir226_differentiable_LFunction s).hasDerivAt
      exact (h1.div_const (DirichletCharacter.LFunction chi3Dir226 c)).deriv
    rw [logDeriv_apply, logDeriv_apply, hd]
    field_simp
  rwa [hlog] at hmain

/-! ## 2. The disc upper bound in logarithmic form -/

/-- **Logarithmic disc upper bound for `L(·, χ₃)`** (from
`norm_LFunction_chi3_le_strip232`): for `1/2 ≤ Re z ≤ 2`, `1 ≤ |Im z|`,

  `log ‖L(z, χ₃)‖ ≤ log 3 + 8·log(‖z‖ + 2)`.

Indeed `‖L z‖ ≤ 3(|Im z| + 2) ≤ 3(‖z‖ + 2)⁸`. -/
theorem log_norm_LFunction_chi3_le_disc251 {z : ℂ} (h1 : 1 / 2 ≤ z.re)
    (h2 : z.re ≤ 2) (_h3 : 1 ≤ |z.im|) :
    Real.log ‖DirichletCharacter.LFunction chi3Dir226 z‖
      ≤ Real.log 3 + 8 * Real.log (‖z‖ + 2) := by
  have hstrip : ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ 3 * (|z.im| + 2) :=
    norm_LFunction_chi3_le_strip232 h1 h2
  have hX : (|z.im| + 2) ≤ (‖z‖ + 2) ^ 8 := by
    have hle : (|z.im| + 2) ≤ ‖z‖ + 2 := by
      have := Complex.abs_im_le_norm z
      linarith
    have h1' : (1 : ℝ) ≤ ‖z‖ + 2 := by linarith [norm_nonneg z]
    have h8 : (‖z‖ + 2) ≤ (‖z‖ + 2) ^ 8 := by
      calc (‖z‖ + 2) = (‖z‖ + 2) * 1 := by ring
        _ ≤ (‖z‖ + 2) * (‖z‖ + 2) ^ 7 := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact one_le_pow₀ h1' (n := 7)
        _ = (‖z‖ + 2) ^ 8 := by ring
    linarith
  have hle : ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ 3 * (‖z‖ + 2) ^ 8 := by
    calc ‖DirichletCharacter.LFunction chi3Dir226 z‖ ≤ 3 * (|z.im| + 2) := hstrip
      _ ≤ 3 * (‖z‖ + 2) ^ 8 := by
          exact mul_le_mul_of_nonneg_left hX (by norm_num)
  have harg : (0 : ℝ) < 3 * (‖z‖ + 2) ^ 8 := by
    have : (0 : ℝ) < ‖z‖ + 2 := by linarith [norm_nonneg z]
    positivity
  have hmain : Real.log ‖DirichletCharacter.LFunction chi3Dir226 z‖
      ≤ Real.log (3 * (‖z‖ + 2) ^ 8) := by
    rcases eq_or_lt_of_le (norm_nonneg (DirichletCharacter.LFunction chi3Dir226 z)) with h | h
    · rw [← h, Real.log_zero]
      apply Real.log_nonneg
      have h1' : (1 : ℝ) ≤ ‖z‖ + 2 := by linarith [norm_nonneg z]
      have h2' : (1 : ℝ) ≤ 3 * (‖z‖ + 2) ^ 8 := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ 3 * (‖z‖ + 2) ^ 8 :=
              mul_le_mul (by norm_num) (one_le_pow₀ h1' (n := 8)) (by norm_num)
                (by positivity)
      linarith
    · exact Real.log_le_log h hle
  calc Real.log ‖DirichletCharacter.LFunction chi3Dir226 z‖
        ≤ Real.log (3 * (‖z‖ + 2) ^ 8) := hmain
    _ = Real.log 3 + 8 * Real.log (‖z‖ + 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring

/-! ## 3. The honest consequence at a good height: `O((log T)²)`

The good-height margin of `exists_good_height_both339` is
`≍ 1/log(T+2)`; with the strip lower bound `ChiStripLogLower251` as the value
`V` at `s`, and the disc upper bound at radius `δ/2`, the BC step yields
`O((log T)²)`.  The `O(log T)` exponent would need a local zero count. -/

/-- **`(log T)²` log-derivative bound at good heights** (from the strip lower
bound).  Assume `ChiStripLogLower251`.  Then there is `K > 0` such that for
`T ≥ 3`, every height `T' ∈ [T, 2T]` at distance
`≥ min goodHeightConst235 goodHeightChiConst339 / log(T+2)` from every
`L(χ₃)`-zero height, and every `σ` with
`1/2 + δ/2 ≤ σ ≤ 1` (`δ = goodHeightChiConst339/log(T+2)`),

  `‖L'/L(σ + iT', χ₃)‖ ≤ K·(log(T+2))²`. -/
theorem norm_logDeriv_LFunction_chi3_le_sq_of_chiStripLogLower251
    (hstrip : ChiStripLogLower251) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 3 ≤ T →
      ∀ T' : ℝ, T ≤ T' → T' ≤ 2 * T →
      (∀ ρ : ZeroChi234,
        max goodHeightConst235 goodHeightChiConst339 / Real.log (T + 2)
          ≤ |T' - ((ρ : ℂ).im)|) →
      ∀ σ : ℝ,
        1 / 2 + (max goodHeightConst235 goodHeightChiConst339 / Real.log (T + 2)) / 2 ≤ σ →
        σ ≤ 1 →
        ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
          ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
        ≤ K * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := hstrip
  set cm := max goodHeightConst235 goodHeightChiConst339 with hcm
  have hcm0 : 0 < cm := lt_of_lt_of_le goodHeightConst235_pos (le_max_left _ _)
  refine ⟨16 * (Real.log 3 + 17 + A) / cm, ?_, ?_⟩
  · have h3 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    positivity
  intro T hT T' hT1 hT2 hgood σ hσlo hσhi
  -- basic quantities
  have hlog1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hlogpos : 0 < Real.log (T + 2) := by linarith
  set L : ℝ := Real.log (T + 2) with hL
  set δ : ℝ := cm / L with hδdef
  have hδ0 : 0 < δ := div_pos hcm0 hlogpos
  have hT'3 : 3 ≤ T' := le_trans hT hT1
  have hT'pos : 0 < T' := by linarith
  have hT'abs : |T'| = T' := abs_of_nonneg hT'pos.le
  set s : ℂ := (σ : ℂ) + (T' : ℂ) * Complex.I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = T' := by simp [hs]
  have him1 : 1 ≤ |s.im| := by rw [hsim, hT'abs]; linarith
  have him2 : 2 ≤ |s.im| := by rw [hsim, hT'abs]; linarith
  -- separation from the zeros at the good height
  have hsep : ChiZeroSeparated251 s δ := by
    intro ρ
    have hρ := hgood ρ
    have h1 : δ ≤ |T' - ((ρ : ℂ).im)| := by
      rw [hδdef]
      exact hρ
    have h2 : |T' - ((ρ : ℂ).im)| = |(s - (ρ : ℂ)).im| := by
      rw [hs]
      simp
    rw [h2] at h1
    exact h1.trans (Complex.abs_im_le_norm _)
  -- the strip lower bound gives the value `V` at `s`
  have hV : -(A * L) ≤ Real.log ‖DirichletCharacter.LFunction chi3Dir226 s‖ := by
    have hρ235 : ∀ ρ : ZeroChi234,
        goodHeightConst235 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)| := by
      intro ρ
      refine le_trans (div_le_div_of_nonneg_right (le_max_left _ _) hlogpos.le) (hgood ρ)
    have h := hA T hT T' hT1 hT2 hρ235 σ (by linarith) (by linarith)
    rw [hL]
    have hre : ((σ : ℂ) + (T' : ℂ) * Complex.I) = s := by rw [hs]
    rw [← hre]
    simpa [neg_mul] using h
  -- the disc of radius `δ/2` around `s` is zero-free
  have hne : ∀ z ∈ Metric.ball s (δ / 2),
      DirichletCharacter.LFunction chi3Dir226 z ≠ 0 := by
    intro z hz hz0
    have hd : ‖z - s‖ < δ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have himz : |z.im - T'| < δ / 2 := by
      have h1 : |z.im - T'| = |(z - s).im| := by
        rw [hs]
        simp
      rw [h1]
      exact lt_of_le_of_lt (Complex.abs_im_le_norm _) hd
    have hzre0 : 0 < z.re := by
      have h1 : -‖z - s‖ ≤ (z - s).re := (abs_le.mp (Complex.abs_re_le_norm (z - s))).1
      have h2 : z.re = σ + (z - s).re := by
        rw [hs]
        simp
      have h3 : σ - δ / 2 < z.re := by rw [h2]; linarith
      linarith
    have hzre1 : z.re < 1 := by
      by_contra h
      push Not at h
      exact chi3Dir226_LFunction_ne_zero_of_one_le_re h hz0
    have hnt : NontrivialLZero232 z := ⟨hzre0, hzre1, hz0⟩
    have h3 : δ ≤ ‖s - z‖ := by
      have h4 : δ ≤ ‖s - (⟨z, hnt⟩ : ZeroChi234)‖ := hsep ⟨z, hnt⟩
      simpa using h4
    rw [norm_sub_rev] at hd
    linarith
  -- `L s ≠ 0`
  have hLs : DirichletCharacter.LFunction chi3Dir226 s ≠ 0 :=
    LFunction_chi3_ne_zero_of_chiZeroSeparated251 hδ0 him1 hsep
  -- the upper bound `U` on the disc
  have hU : ∀ z ∈ Metric.ball s (δ / 2),
      Real.log ‖DirichletCharacter.LFunction chi3Dir226 z‖
        ≤ Real.log 3 + 8 * Real.log (‖s‖ + δ / 2 + 2) := by
    intro z hz
    have hd : ‖z - s‖ < δ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hδ1 : δ ≤ 1 := by
      rw [hδdef, div_le_one hlogpos]
      exact le_trans (max_le goodHeightConst235_le_one goodHeightChiConst339_le_one) hlog1
    have hzre0 : 1 / 2 ≤ z.re := by
      have h1 : -‖z - s‖ ≤ (z - s).re := (abs_le.mp (Complex.abs_re_le_norm (z - s))).1
      have h2 : z.re = σ + (z - s).re := by rw [hs]; simp
      have h3 : σ - δ / 2 < z.re := by rw [h2]; linarith
      have h4 : 1 / 2 ≤ σ - δ / 2 := by linarith
      linarith
    have hzre2 : z.re ≤ 2 := by
      have h1 : (z - s).re ≤ ‖z - s‖ := (abs_le.mp (Complex.abs_re_le_norm (z - s))).2
      have h2 : z.re = σ + (z - s).re := by rw [hs]; simp
      have h3 : z.re < σ + δ / 2 := by rw [h2]; linarith
      linarith
    have hzim1 : 1 ≤ |z.im| := by
      -- reverse triangle inequality, keeping `|T'|` for the final rewrite
      have htri : |T'| - |z.im| ≤ |z.im - T'| := by
        have h := abs_sub_abs_le_abs_sub T' z.im
        rwa [abs_sub_comm] at h
      have h2 : |z.im - T'| ≤ ‖z - s‖ := by
        have h3 : |z.im - T'| = |(z - s).im| := by rw [hs]; simp
        rw [h3]
        exact Complex.abs_im_le_norm _
      have h4 : |z.im - T'| < δ / 2 := lt_of_le_of_lt h2 hd
      have hlt : |z.im - T'| < 1 := lt_of_lt_of_le h4 (by linarith)
      have h2le : 2 ≤ |z.im| := by
        rw [hT'abs] at htri
        linarith
      linarith
    have hmain := log_norm_LFunction_chi3_le_disc251 hzre0 hzre2 hzim1
    have hnorm : ‖z‖ + 2 ≤ ‖s‖ + δ / 2 + 2 := by
      have : ‖z‖ ≤ ‖s‖ + ‖z - s‖ := by
        calc ‖z‖ = ‖s + (z - s)‖ := by ring_nf
          _ ≤ ‖s‖ + ‖z - s‖ := norm_add_le _ _
      linarith
    have harg1 : (0 : ℝ) < ‖z‖ + 2 := by linarith [norm_nonneg z]
    have harg2 : (0 : ℝ) < ‖s‖ + δ / 2 + 2 := by linarith [norm_nonneg s]
    linarith [Real.log_le_log harg1 hnorm]
  -- apply the BC step
  have hmain := norm_logDeriv_le_of_ball_L251 (c := s) (s := s) (R := δ / 2)
    (U := Real.log 3 + 8 * Real.log (‖s‖ + δ / 2 + 2)) (V := -(A * L))
    (by positivity)
    (chi3Dir226_differentiable_LFunction.differentiableOn)
    hne hLs hU hV (Metric.mem_ball_self (by positivity))
  -- arithmetic: bound the right-hand side by `K·L²`
  have hnorm_s : ‖s‖ ≤ 2 * T + 1 := by
    have h1 : ‖s‖ ≤ |σ| + |T'| := by
      simpa [hsre, hsim] using Complex.norm_le_abs_re_add_abs_im s
    have h2 : |σ| ≤ 1 := by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ)]
      exact hσhi
    rw [hT'abs] at h1
    linarith
  have hlog_arg : Real.log (‖s‖ + δ / 2 + 2) ≤ 2 * L := by
    have h1 : ‖s‖ + δ / 2 + 2 ≤ (T + 2) ^ 2 := by
      have hδhalf : δ / 2 ≤ 1 := by linarith
      nlinarith
    have harg : (0 : ℝ) < ‖s‖ + δ / 2 + 2 := by linarith [norm_nonneg s]
    calc Real.log (‖s‖ + δ / 2 + 2) ≤ Real.log ((T + 2) ^ 2) :=
          Real.log_le_log harg h1
      _ = 2 * L := by rw [hL, Real.log_pow]; push_cast; ring
  have hUle : Real.log 3 + 8 * Real.log (‖s‖ + δ / 2 + 2) ≤ Real.log 3 + 16 * L := by
    linarith
  have h3nonneg : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hsum_le : Real.log 3 + 8 * Real.log (‖s‖ + δ / 2 + 2) + A * L + 1
      ≤ (Real.log 3 + 17 + A) * L := by
    nlinarith [hUle, hA0, hlog1, h3nonneg]
  have hstep : 8 * ((Real.log 3 + 8 * Real.log (‖s‖ + δ / 2 + 2)) - (-(A * L)) + 1)
        / (δ / 2)
      = 16 * (Real.log 3 + 8 * Real.log (‖s‖ + δ / 2 + 2) + A * L + 1) * L / cm := by
    rw [hδdef]
    field_simp
    ring
  rw [hstep] at hmain
  have hL2 : (0 : ℝ) ≤ L := by linarith
  have hfin : 16 * (Real.log 3 + 8 * Real.log (‖s‖ + δ / 2 + 2) + A * L + 1) * L
        / cm
      ≤ 16 * ((Real.log 3 + 17 + A) * L) * L / cm := by
    apply div_le_div_of_nonneg_right _ hcm0.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) hL2
  refine hmain.trans (hfin.trans ?_)
  have heq : 16 * ((Real.log 3 + 17 + A) * L) * L / cm
      = 16 * (Real.log 3 + 17 + A) / cm * L ^ 2 := by
    ring
  rw [heq]

end

end ProofGen.Erdos479
