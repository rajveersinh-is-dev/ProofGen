module

public import ProofGen.Erdos479.Phase237ChiVerticalL1
public import ProofGen.Erdos479.Phase234XiChiAffine
public import ProofGen.Erdos479.Phase231LChi3Hadamard
public import ProofGen.Erdos479.Phase179PerronRect
public import ProofGen.Erdos479.Phase237ZKRect
public import ProofGen.Erdos479.Phase237Separated

/-!
# Erdős Problem 479: Phase 237 (L(χ₃) rate) — Perron machinery and the ψ_{χ₃} rate

## Goal

Phase 226 named `DirichletL3Rate226` as the open `χ₃`-twisted `ψ`-rate
`‖∑_{n≤X} χ₃(n)Λ(n)‖ ≤ C·X/(log X)²`, and Phase 237
(`Phase237ChiVerticalL1.lean`) proved the corrected vertical `L¹` bound
`exists_chiVerticalLogDerivBoundCorrected237` for `‖L'/L(·,χ₃)‖` in the Perron band.
This file assembles the Perron machinery for `L(χ₃)` and the rate statement.

## What is proved here (all unconditional)

* `exists_chiVerticalLogDerivBoundCorrected237_explicit`: the named input unpacked
  into explicit constants `c > 0`, `Cv ≥ 0`, the zero-free region conjunct and the
  vertical integral conjunct.
* `LFunction_chi3_ne_zero_segment237` / `integral_norm_logDeriv_L3_le237`:
  the zero-free-segment hypothesis of the vertical integral conjunct is redundant
  (it follows from the zero-free region plus the compact strip), so the integral
  bound holds from band conditions + separation alone.
* `chiStripSeparation237_of_im_le237` / `eventuallySeparatedChi237`: the
  separation condition holds unconditionally for all strip zeros with
  `|Im ρ| ≤ 2T` (from the Phase 235 `1/log` region plus the compact strip
  `SmallStripLChi3ZeroFree237`), so the separation side condition of the
  vertical input is discharged - unlike the `ζ` analogue, where the sharp
  width of Phase 219 was needed.
* `lamChi237`, `hasSum_lamChi237`, `perron_corrected_chi237`: the `χ₃`-twisted
  von Mangoldt Perron formula
  `‖(ψ_{χ₃}(X) − χ₃(X)Λ(X)/2) − (2π)⁻¹∫_{−T}^{T} X^{c+it}/(c+it)·(−L'/L)(c+it) dt‖
     ≤ 200·X(1+log X)²/T` at `c = 1+1/log X` (the kernel error is Phase 173's
  `tsum_boundLam173_le`, since `|χ₃(n)Λ(n)| ≤ Λ(n)`).
* `boundary_perronChi237`: the rectangle boundary identity for the `χ₃` Perron
  integrand `X^s/s·(−L'/L)(s)` (no pole term: `L(χ₃)` is entire) under a
  zero-free rectangle excluding `0`.
* `LChi3Rect237` / `exists_LChi3Rect237`: the zero-free rectangle for `L(χ₃)`
  from the Phase 235 `1/log²` zero-free region and the Phase 237 compact strip
  `SmallStripLChi3ZeroFree237`.

## The remaining gap (named, not hidden)

Separation is **not** a gap for `L(χ₃)`: the Phase 235 region
`exists_Lchi3_zfr_log_width235` is a `1/log` region (unlike the `1/log²` region
for `ζ`), so together with the compact strip `SmallStripLChi3ZeroFree237` it
gives `EventuallySeparatedChi237` unconditionally: the separation side
condition of `ChiVerticalLogDerivBoundCorrected237` is discharged.

The remaining χ gap is the **horizontal-edge input**
`ChiHorizontalEdgeBoundGoodHeight237`: a pointwise bound for
`‖L'/L(σ+iT',χ₃)‖` on `1/2 ≤ σ ≤ 2` at a height `T' ∈ [T, 2T]`. Its analytic
content is the χ analogue of `StripLogLowerGoodHeight237`
(`Phase237HorizontalTierB.lean`): a lower bound `log ‖L(σ+iT',χ₃)‖ ≥ −A·log(T+2)`
on the strip, which needs a *local* zero count for `L(χ₃)` (the χ analogue of
`LocalZeroCountHyp184`, open) and is genuinely missing in the tree. It is a
`Prop` (`def`), never an axiom. The final quantitative rate for `ψ_{χ₃}`
(`DirichletL3Rate226`) is therefore stated conditionally on it (and on the
vertical input `ChiVerticalLogDerivBoundCorrected237`), not claimed
unconditionally.

Erdős 479 remains open.  No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The `χ₃`-twisted von Mangoldt coefficients and their `L`-series -/

/-- `χ₃`-twisted von Mangoldt coefficients `χ₃(n)·Λ(n)` as complex numbers. -/
noncomputable def lamChi237 (n : ℕ) : ℂ :=
  chi3Dir226 (n : ZMod 3) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

/-- `lamChi237 0 = 0` (`Λ(0) = 0`). -/
theorem lamChi237_zero : lamChi237 0 = 0 := by
  simp [lamChi237]

/-- `‖lamChi237 n‖ ≤ Λ(n)` (since `‖χ₃(n)‖ ≤ 1`). -/
theorem norm_lamChi237_le (n : ℕ) : ‖lamChi237 n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  rw [lamChi237, norm_mul]
  have h1 : ‖chi3Dir226 (n : ZMod 3)‖ ≤ 1 := DirichletCharacter.norm_le_one chi3Dir226 _
  have h2 : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖
      = ArithmeticFunction.vonMangoldt n := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rw [h2]
  calc ‖chi3Dir226 (n : ZMod 3)‖ * ArithmeticFunction.vonMangoldt n
      ≤ 1 * ArithmeticFunction.vonMangoldt n :=
        mul_le_mul_of_nonneg_right h1 ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt n := one_mul _

/-- The `ψ_{χ₃}` sum is the finite sum of the twisted coefficients. -/
theorem psiChi3_226_eq_sum_lamChi237 (X : ℕ) :
    psiChi3_226 X = ∑ n ∈ Finset.Icc 1 X, lamChi237 n := by
  rw [psiChi3_226]
  apply Finset.sum_congr rfl
  intro n _
  rfl

/-- **The `L`-series of `χ₃·Λ` is `−L'/L(·, χ₃)` on `Re s > 1`:** Mathlib's
`DirichletCharacter.LSeries_twist_vonMangoldt_eq`, transported to `lamChi237`. -/
theorem hasSum_lamChi237 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => LSeries.term lamChi237 s n)
      (-(deriv (DirichletCharacter.LFunction chi3Dir226) s
        / DirichletCharacter.LFunction chi3Dir226 s)) := by
  have hsumm : LSeriesSummable lamChi237 s :=
    (LSeriesSummable_congr s (fun {n} _ => by simp [lamChi237])).mpr
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi3Dir226 hs)
  have hhas := hsumm.LSeriesHasSum
  have hfun : DirichletCharacter.LFunction chi3Dir226 =ᶠ[𝓝 s]
      LSeries (fun n => chi3Dir226 (n : ZMod 3)) := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [hmem] with z hz using chi3Dir226_LFunction_eq_LSeries hz
  have hL : LSeries lamChi237 s
      = -(deriv (DirichletCharacter.LFunction chi3Dir226) s
          / DirichletCharacter.LFunction chi3Dir226 s) := by
    rw [hfun.deriv_eq, chi3Dir226_LFunction_eq_LSeries hs, ← neg_div,
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq chi3Dir226 hs]
    exact (LSeries_congr (fun {n} _ => by simp [lamChi237, mul_comm]) s).symm
  rw [hL] at hhas
  simpa [LSeriesHasSum] using hhas

/-- `∑ ‖χ₃(n)Λ(n)‖·n^{−c}` is summable for `c > 1`, by `‖χ₃Λ‖ ≤ Λ` and
`summable_lam_div_rpow173`. -/
theorem summable_lamChi_div_rpow237 {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => ‖lamChi237 n‖ * (((n : ℝ) ^ c)⁻¹)) :=
  (summable_lam_div_rpow173 hc).of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)))
    (fun n => mul_le_mul_of_nonneg_right (norm_lamChi237_le n)
      (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)))

/-! ## 2. The Perron integrand, its series expansion and the truncated Perron formula

Mirror of Phase 179 (`perron_corrected179`) with `Λ` replaced by `χ₃·Λ` and
`−ζ'/ζ` by `−L'/L(·,χ₃)`.  The kernel `kernel163` and its bounds are reused
verbatim (they only concern `1/s`). -/

/-- The Perron integrand for `ψ_{χ₃}`: `X^s/s · (−L'/L)(s, χ₃)`.  `L(χ₃)` is
entire so the only singularity in `Re s > 0` is `s = 0` (and the zeros of `L`). -/
noncomputable def perronIntegrandChi237 (X : ℕ) (s : ℂ) : ℂ :=
  ((X : ℂ)) ^ s / s *
    (-(deriv (DirichletCharacter.LFunction chi3Dir226) s
      / DirichletCharacter.LFunction chi3Dir226 s))

/-- The `n`-th kernel integrand in the series expansion of the `χ₃` Perron
integrand. -/
noncomputable def FChi237 (X : ℕ) (c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  if n = 0 then 0
  else lamChi237 n * ((Complex.ofReal ((X : ℝ) / (n : ℝ)))
    ^ ((c : ℂ) + (t : ℂ) * Complex.I)
    * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)

/-- Pointwise series expansion of the `χ₃` Perron integrand. -/
theorem perronIntegrandChi_eq_tsum237 {X : ℕ} {c t : ℝ} (hX : 0 < X) (hc : 1 < c) :
    perronIntegrandChi237 X ((c : ℂ) + (t : ℂ) * Complex.I) = ∑' n, FChi237 X c n t := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hsre : (((c : ℂ) + (t : ℂ) * Complex.I)).re = c := by simp
  have hsum := hasSum_lamChi237 (s := ((c : ℂ) + (t : ℂ) * Complex.I))
    (by rw [hsre]; exact hc)
  have htsum : -(deriv (DirichletCharacter.LFunction chi3Dir226)
        ((c : ℂ) + (t : ℂ) * Complex.I)
        / DirichletCharacter.LFunction chi3Dir226 ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∑' n, LSeries.term lamChi237 (((c : ℂ) + (t : ℂ) * Complex.I)) n :=
    hsum.tsum_eq.symm
  rw [perronIntegrandChi237, htsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [FChi237]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn]
    have hXcast : ((X : ℂ)) = (((X : ℝ) : ℂ)) := by push_cast; ring
    have hncast : ((n : ℂ)) = (((n : ℝ) : ℂ)) := by push_cast; ring
    rw [hXcast, hncast]
    have hdiv : (((X : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        = ((Complex.ofReal ((X : ℝ) / (n : ℝ)))
          ^ ((c : ℂ) + (t : ℂ) * Complex.I)) :=
      ofReal_cpow_div163 hXpos hnpos _
    have heq : (((X : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I)
          * (lamChi237 n / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I))
        = lamChi237 n * (((((X : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I))
          * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [heq, hdiv]
    simp [FChi237, hn]

/-- Continuity of `FChi237 X c n` in `t`. -/
theorem continuous_FChi237 {X : ℕ} {c : ℝ} (hX : 0 < X) (hc : 0 < c) (n : ℕ) :
    Continuous (FChi237 X c n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have heq0 : FChi237 X c 0 = (fun _ : ℝ => (0 : ℂ)) := by
      funext t
      simp [FChi237]
    rw [heq0]
    exact continuous_const
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hcont := continuous_kernel_integrand_path163
      (y := (X : ℝ) / (n : ℝ)) (div_pos hXpos hnpos)
      (p := fun t : ℝ => ((c : ℂ) + (t : ℂ) * Complex.I)) (by fun_prop) (by
        intro t ht
        have hre := congrArg Complex.re ht
        simp at hre
        exact hc.ne' hre)
    have heq : FChi237 X c n
        = (fun t : ℝ => lamChi237 n * ((Complex.ofReal ((X : ℝ) / (n : ℝ)))
          ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)) := by
      funext t
      simp [FChi237, hn]
    rw [heq]
    exact continuous_const.mul hcont

/-- Integrability of `FChi237` on the segment. -/
theorem integrable_FChi237 {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 0 < c) (n : ℕ) :
    MeasureTheory.Integrable (FChi237 X c n)
      (MeasureTheory.volume.restrict (Set.Ioc (-T) T)) := by
  exact ((continuous_FChi237 hX hc n).integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

/-- Bound for `∫ ‖FChi237‖`; the dominating series is `Σ ‖χ₃Λ(n)‖·n^{−c}`. -/
theorem integral_norm_FChi237_le {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 1 < c)
    (hT : 0 < T) (n : ℕ) :
    ∫ t, ‖FChi237 X c n t‖
        ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T))
      ≤ (2 * T) * (((X : ℝ) ^ c / c)
          * (‖lamChi237 n‖ * (((n : ℝ) ^ c))⁻¹)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hcpos : 0 < c := by linarith [hc]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [FChi237, lamChi237_zero, Real.zero_rpow hcpos.ne']
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpt : ∀ t ∈ Set.Icc (-T) T, ‖FChi237 X c n t‖
        ≤ ((X : ℝ) ^ c / c) * (‖lamChi237 n‖ * (((n : ℝ) ^ c))⁻¹) := by
      intro t _
      have hF : FChi237 X c n t
          = lamChi237 n * ((Complex.ofReal ((X : ℝ) / (n : ℝ)))
            ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
        simp [FChi237, hn]
      rw [hF, norm_mul, norm_mul]
      have hpow : ‖(Complex.ofReal ((X : ℝ) / (n : ℝ)))
            ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖
          = ((X : ℝ) / (n : ℝ)) ^ c := by
        rw [norm_ofReal_cpow163 (div_pos hXpos hnpos)]
        simp
      have hinvle : ‖(((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ c⁻¹ := by
        rw [norm_inv]
        have hnorm : c ≤ ‖((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
          have h := Complex.abs_re_le_norm (((c : ℂ) + (t : ℂ) * Complex.I))
          simpa [abs_of_pos hcpos] using h
        exact inv_anti₀ hcpos hnorm
      have hAeq : ((X : ℝ) / (n : ℝ)) ^ c * c⁻¹
          = ((X : ℝ) ^ c / c) * (((n : ℝ) ^ c))⁻¹ := by
        rw [Real.div_rpow hXpos.le hnpos.le, div_eq_mul_inv, div_eq_mul_inv]
        ring
      calc ‖lamChi237 n‖
            * (‖(Complex.ofReal ((X : ℝ) / (n : ℝ)))
              ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖
            * ‖(((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
          ≤ ‖lamChi237 n‖ * (((X : ℝ) / (n : ℝ)) ^ c * c⁻¹) := by
            rw [hpow]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinvle
                (Real.rpow_nonneg (div_pos hXpos hnpos).le _))
              (norm_nonneg _)
        _ = ((X : ℝ) ^ c / c)
              * (‖lamChi237 n‖ * (((n : ℝ) ^ c))⁻¹) := by
            rw [hAeq]
            ring
    have hint_norm : IntervalIntegrable (fun t => ‖FChi237 X c n t‖)
        MeasureTheory.volume (-T) T :=
      ((continuous_FChi237 hX hcpos n).norm).intervalIntegrable _ _
    have hint_const : IntervalIntegrable
        (fun _ : ℝ => ((X : ℝ) ^ c / c)
          * (‖lamChi237 n‖ * (((n : ℝ) ^ c))⁻¹))
        MeasureTheory.volume (-T) T :=
      continuous_const.intervalIntegrable _ _
    have hle_interval : (∫ t in (-T)..T, ‖FChi237 X c n t‖)
        ≤ ∫ _t in (-T)..T,
          ((X : ℝ) ^ c / c) * (‖lamChi237 n‖ * (((n : ℝ) ^ c))⁻¹) :=
      intervalIntegral.integral_mono_on (by linarith [hT.le]) hint_norm hint_const hpt
    have hconst_int : (∫ _t in (-T)..T,
          ((X : ℝ) ^ c / c) * (‖lamChi237 n‖ * (((n : ℝ) ^ c))⁻¹))
        = (2 * T) * (((X : ℝ) ^ c / c)
            * (‖lamChi237 n‖ * (((n : ℝ) ^ c))⁻¹)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hIoc : (∫ t, ‖FChi237 X c n t‖
          ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T)))
        = ∫ t in (-T)..T, ‖FChi237 X c n t‖ :=
      (intervalIntegral.integral_of_le (by linarith [hT.le])).symm
    rw [hIoc]
    exact hle_interval.trans_eq hconst_int

/-- Summability of the dominating bounds in the interchange. -/
theorem summable_integral_norm_FChi237 {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 1 < c)
    (hT : 0 < T) :
    Summable (fun n => ∫ t, ‖FChi237 X c n t‖
      ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T))) := by
  have hsumm : Summable (fun n : ℕ => (2 * T)
      * ((X : ℝ) ^ c / c * (‖lamChi237 n‖ * (((n : ℝ) ^ c))⁻¹))) := by
    have h := (summable_lamChi_div_rpow237 hc).mul_left ((2 * T) * ((X : ℝ) ^ c / c))
    refine h.congr (fun n => ?_)
    ring
  refine hsumm.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg (fun t => norm_nonneg _))
    (fun n => integral_norm_FChi237_le hX hc hT n)

/-- **Integral–series interchange for `χ₃·Λ`:** the Perron integral equals
`∑' n, χ₃(n)Λ(n)·K_T(X/n)` (kernel `kernel163` reused verbatim). -/
theorem perronChi_integral_eq_tsum237 {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 1 < c)
    (hT : 0 < T) :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
        * (∫ t in (-T)..T, perronIntegrandChi237 X ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∑' n, lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T := by
  have hcpos : 0 < c := by linarith [hc]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (-T) T)) (F := FChi237 X c)
    (fun n => integrable_FChi237 hX hcpos n)
    (summable_integral_norm_FChi237 hX hc hT)
  have hIntEq : (∫ t in (-T)..T, perronIntegrandChi237 X ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∫ t in (-T)..T, ∑' n, FChi237 X c n t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    exact perronIntegrandChi_eq_tsum237 hX hc
  have hswap_interval : (∫ t in (-T)..T, ∑' n, FChi237 X c n t)
      = ∑' n, ∫ t in (-T)..T, FChi237 X c n t := by
    rw [intervalIntegral.integral_of_le (by linarith [hT.le] : (-T) ≤ T), ← hswap]
    apply tsum_congr
    intro n
    exact (intervalIntegral.integral_of_le (by linarith [hT.le] : (-T) ≤ T)).symm
  rw [hIntEq, hswap_interval, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [FChi237, lamChi237_zero]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hFint : (∫ t in (-T)..T, FChi237 X c n t)
        = lamChi237 n * ∫ t in (-T)..T,
          ((Complex.ofReal ((X : ℝ) / (n : ℝ))) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      simp [FChi237, hn]
    rw [hFint, kernel163]
    ring

/-! ## 3. Target coefficients and the kernel error bound -/

/-- Target (main-term) coefficients for `χ₃·Λ`: `χ₃(n)Λ(n)` for `n < X`,
`χ₃(X)Λ(X)/2` for `n = X`, else `0`. -/
noncomputable def targetLamChi237 (X n : ℕ) : ℂ :=
  if n < X then lamChi237 n else if n = X then lamChi237 n / 2 else 0

theorem targetLamChi237_eq_zero_of_not_mem {X n : ℕ} (hn : n ∉ Finset.Icc 0 X) :
    targetLamChi237 X n = 0 := by
  have hgt : X < n := by
    rw [Finset.mem_Icc] at hn
    omega
  simp only [targetLamChi237,
    ite_eq_right (show ¬n < X by omega), ite_eq_right (show n ≠ X by omega)]

theorem summable_targetLamChi237 (X : ℕ) : Summable (targetLamChi237 X) :=
  summable_of_ne_finset_zero (fun _n hn => targetLamChi237_eq_zero_of_not_mem hn)

/-- The target series sums to `ψ_{χ₃}(X) − χ₃(X)Λ(X)/2` (the `1/2` is the jump
contribution at `n = X`). -/
theorem tsum_targetLamChi237 {X : ℕ} (hX : 1 ≤ X) :
    (∑' n, targetLamChi237 X n)
      = psiChi3_226 X - lamChi237 X / 2 := by
  rw [tsum_eq_sum (s := Finset.Icc 1 X) (fun n hn => by
    by_cases h0 : n = 0
    · subst h0
      have hX0 : 0 < X := by omega
      simp [targetLamChi237, hX0, lamChi237]
    · apply targetLamChi237_eq_zero_of_not_mem
      rw [Finset.mem_Icc] at hn ⊢
      omega)]
  have hpoint : ∀ n ∈ Finset.Icc 1 X,
      targetLamChi237 X n = lamChi237 n -
        (if n = X then lamChi237 X / 2 else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    by_cases hlt : n < X
    · have hne : n ≠ X := by omega
      simp [targetLamChi237, hlt, hne]
    · have heq : n = X := by omega
      subst heq
      simp [targetLamChi237]
      ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib]
  have hsum_if : (∑ n ∈ Finset.Icc 1 X,
        (if n = X then lamChi237 X / 2 else 0)) = lamChi237 X / 2 := by
    refine (Finset.sum_eq_single X ?_ ?_).trans ?_
    · intro b _ hb
      exact ite_eq_right hb
    · intro hXmem
      exact absurd (Finset.mem_Icc.mpr ⟨hX, le_refl X⟩) hXmem
    · simp
  rw [hsum_if, psiChi3_226_eq_sum_lamChi237]

/-- **Pointwise kernel error bound for `χ₃·Λ`:** the Phase 173 bound, since
`|χ₃(n)Λ(n)| ≤ Λ(n)` and the target factor is the same. -/
theorem norm_lamChiErr237_le {X : ℕ} {c T : ℝ} (hX : 3 ≤ X) (hc1 : 1 < c)
    (hc2 : c ≤ 2) (hT : 2 ≤ T) (n : ℕ) :
    ‖lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLamChi237 X n‖
      ≤ boundLam173 X c T n := by
  set tf : ℂ := if n < X then (1 : ℂ) else if n = X then (1 : ℂ) / 2 else 0 with htfdef
  have ht : targetLamChi237 X n = lamChi237 n * tf := by
    simp only [targetLamChi237, htfdef]
    exact target_factor230
  have ht173 : targetLam173 X n = lamC173 n * tf := by
    simp only [targetLam173, htfdef]
    exact target_factor230
  have herr : lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLamChi237 X n
      = lamChi237 n * (kernel163 ((X : ℝ) / (n : ℝ)) c T - tf) := by
    rw [ht]
    ring
  have herr173 : lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLam173 X n
      = lamC173 n * (kernel163 ((X : ℝ) / (n : ℝ)) c T - tf) := by
    rw [ht173]
    ring
  calc ‖lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLamChi237 X n‖
      = ‖lamChi237 n‖ * ‖kernel163 ((X : ℝ) / (n : ℝ)) c T - tf‖ := by
        rw [herr, norm_mul]
    _ ≤ ArithmeticFunction.vonMangoldt n
          * ‖kernel163 ((X : ℝ) / (n : ℝ)) c T - tf‖ :=
        mul_le_mul_of_nonneg_right (norm_lamChi237_le n) (norm_nonneg _)
    _ = ‖lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLam173 X n‖ := by
        rw [herr173, norm_mul, norm_lamC173]
    _ ≤ boundLam173 X c T n := norm_lamErr173_le hX hc1 hc2 hT n

/-- **Corrected truncated Perron formula for `ψ_{χ₃}`:** for `X ≥ 3`, `T ≥ 2`,
`c = 1+1/log X`,
`‖(ψ_{χ₃}(X) − χ₃(X)Λ(X)/2) − (2π)⁻¹∫_{−T}^{T} X^{c+it}/(c+it)·(−L'/L)(c+it) dt‖
  ≤ 200·X(1+log X)²/T`. -/
theorem perron_corrected_chi237 {X : ℕ} {T : ℝ} (hX : 3 ≤ X) (hT : 2 ≤ T) :
    ‖psiChi3_226 X - lamChi237 X / 2
      - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
        perronIntegrandChi237 X
          (((1 + 1 / Real.log (X : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
  set c : ℝ := 1 + 1 / Real.log (X : ℝ) with hcdef
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hXpos : 0 < X := by omega
  have hTpos : (0 : ℝ) < T := by linarith [hT]
  have hlogX1 : (1 : ℝ) ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hXposR).mpr (by
      have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith [hexp28, h3])
  have hlogXpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith [hlogX1]
  have hc1 : 1 < c := by
    rw [hcdef]
    have h : (0 : ℝ) < 1 / Real.log (X : ℝ) := by positivity
    linarith
  have hc2 : c ≤ 2 := by
    rw [hcdef]
    have h1log : (1 : ℝ) / Real.log (X : ℝ) ≤ 1 := by
      rw [div_le_one hlogXpos]
      exact hlogX1
    linarith
  have hinterchange := perronChi_integral_eq_tsum237 (c := c) hXpos hc1 hTpos
  have htarget_tsum := tsum_targetLamChi237 (X := X) (by omega)
  have herr_norm_summable :
      Summable (fun n => ‖lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
        - targetLamChi237 X n‖) :=
    (summable_boundLam173 hX hc1 hTpos).of_nonneg_of_le
      (fun n => norm_nonneg _)
      (fun n => norm_lamChiErr237_le hX hc1 hc2 hT n)
  have herr_summable :
      Summable (fun n => lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
        - targetLamChi237 X n) :=
    herr_norm_summable.of_norm
  have hlam_summable :
      Summable (fun n => lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T) := by
    have h := herr_summable.add (summable_targetLamChi237 X)
    refine h.congr (fun n => ?_)
    simp
  have hdiff_tsum :
      (∑' n, (lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLamChi237 X n))
        = (∑' n, lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T)
          - (∑' n, targetLamChi237 X n) :=
    hlam_summable.tsum_sub (summable_targetLamChi237 X)
  have heqnorm : ‖psiChi3_226 X - lamChi237 X / 2
        - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
          perronIntegrandChi237 X ((c : ℂ) + (t : ℂ) * Complex.I))‖
      = ‖∑' n, (lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
          - targetLamChi237 X n)‖ := by
    rw [← htarget_tsum, hinterchange]
    have hneg : (∑' n, targetLamChi237 X n)
          - (∑' n, lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T)
        = -(∑' n, (lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
            - targetLamChi237 X n)) := by
      rw [hdiff_tsum]
      ring
    rw [hneg, norm_neg]
  rw [heqnorm]
  calc ‖∑' n, (lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLamChi237 X n)‖
      ≤ ∑' n, ‖lamChi237 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLamChi237 X n‖ :=
        norm_tsum_le_tsum_norm herr_norm_summable
    _ ≤ ∑' n, boundLam173 X c T n :=
        herr_norm_summable.tsum_le_tsum
          (fun n => norm_lamChiErr237_le hX hc1 hc2 hT n)
          (summable_boundLam173 hX hc1 hTpos)
    _ ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
        have h := tsum_boundLam173_le hX hT
        rw [← hcdef] at h
        exact h

/-! ## 4. Separation for `L(χ₃)` from the `1/log` zero-free region and the compact strip

The Phase 235 zero-free region `exists_Lchi3_zfr_log_width235` is a `1/log`
region (unlike the Phase 197 `1/log²` region for `ζ`), so together with the
compact strip `SmallStripLChi3ZeroFree237` it controls the real parts of all
strip zeros up to height `2T` at the scale `1/log(T+2)`: the separation
condition `ChiStripSeparation237` is derivable, unlike its `ζ` analogue
`EventuallySeparated237` (which needed the sharp width of Phase 219). -/

/-- **`1/log` zero-free region at a strip zero of `L(χ₃)`.** A zero `ρ` with
`|Im ρ| ≥ 2` satisfies `Re ρ < 1 − cχ/log(|Im ρ|+2)`. -/
theorem re_lt_of_zfr_Lchi3_237 {cχ : ℝ}
    (hZFR : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - cχ / Real.log (|s.im| + 2) ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0)
    {ρ : ZeroChi234} (hρ : 2 ≤ |(ρ : ℂ).im|) :
    (ρ : ℂ).re < 1 - cχ / Real.log (|(ρ : ℂ).im| + 2) := by
  have hnot : ¬ (1 - cχ / Real.log (|(ρ : ℂ).im| + 2) ≤ (ρ : ℂ).re) := by
    intro h
    exact hZFR (ρ : ℂ) hρ h ρ.2.2.2
  linarith

/-- **Compact strip at a strip zero of `L(χ₃)`.** A zero `ρ` with
`|Im ρ| ≤ 2` satisfies `Re ρ < 1 − c0` (the compact strip excludes
`1 − c0 ≤ Re ≤ 1`). -/
theorem re_lt_of_smallStrip_Lchi3_237 {c0 : ℝ} (hS : SmallStripLChi3ZeroFree237 c0)
    {ρ : ZeroChi234} (hρ : |(ρ : ℂ).im| ≤ 2) :
    (ρ : ℂ).re < 1 - c0 := by
  have hnot : ¬ (1 - c0 ≤ (ρ : ℂ).re) := by
    intro h
    exact hS (ρ : ℂ) hρ h (le_of_lt ρ.2.2.1) ρ.2.2.2
  linarith

/-- **`ChiStripSeparation237` at a fixed `T`.** Assume the `1/log` zero-free
region at `cχ`, the compact strip at `c0 > 0`, `c > 0`, `T ≥ 0`, and the size
conditions `c ≤ c0·log²(T+2)` and `2c ≤ cχ·log(T+2)`. Then the band abscissa
`sigma199 c T` is `c/(2 log²(T+2))`-separated from the real parts of all zeros
of `L(χ₃)` with `|Im ρ| ≤ 2T`.

Proof: for `|Im ρ| ≤ 2` either `Re ρ < 1 − c0` (then
`sigma199 c T − Re ρ ≥ c0 − c/(2L²) ≥ c/(2L²)`), or the compact strip
contradicts `L ρ = 0`; for `|Im ρ| ≥ 2` the region gives
`sigma199 c T − Re ρ ≥ cχ/log(|Im ρ|+2) − c/(2L²) ≥ cχ/(2L) − c/(2L²) ≥ c/(2L²)`. -/
theorem chiStripSeparation237_of_im_le237 {cχ c0 c T : ℝ}
    (hZFR : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - cχ / Real.log (|s.im| + 2) ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0)
    (_hc0 : 0 < c0) (hS : SmallStripLChi3ZeroFree237 c0)
    (hc : 0 < c) (hT : 0 ≤ T)
    (hLc : c ≤ c0 * (Real.log (T + 2)) ^ 2)
    (hcχ : 2 * c ≤ cχ * Real.log (T + 2)) :
    ChiStripSeparation237 c (sigma199 c T) T := by
  intro ρ hρ
  set L : ℝ := Real.log (T + 2) with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]
    exact Real.log_pos (by linarith)
  have hcχpos : 0 < cχ := by nlinarith [hcχ, hLpos, hc]
  have hsigma : sigma199 c T = 1 - c / (2 * L ^ 2) := by
    rw [sigma199, delta199, ← hLdef]
  have hmain : c / (2 * L ^ 2) ≤ sigma199 c T - (ρ : ℂ).re := by
    by_cases hsmall : |(ρ : ℂ).im| ≤ 2
    · by_cases hlt : (ρ : ℂ).re < 1 - c0
      · -- below the compact strip: already separated
        have hc0L : c / L ^ 2 ≤ c0 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
          exact hLc
        have h2 : 2 * (c / (2 * L ^ 2)) = c / L ^ 2 := by field_simp
        rw [hsigma]
        linarith [hc0L, hlt, h2]
      · -- inside the compact strip `L` cannot vanish
        push Not at hlt
        exact absurd (re_lt_of_smallStrip_Lchi3_237 hS hsmall) (not_lt.mpr hlt)
    · -- `1/log` region above height 2
      push Not at hsmall
      have hlt := re_lt_of_zfr_Lchi3_237 hZFR (le_of_lt hsmall)
      have hlogpos : 0 < Real.log (|(ρ : ℂ).im| + 2) :=
        Real.log_pos (by linarith [abs_nonneg (ρ : ℂ).im])
      have hlogle : Real.log (|(ρ : ℂ).im| + 2) ≤ 2 * L := by
        rw [hLdef]
        exact Phase237.log_abs_add_two_le_two_mul_log237 hT hρ
      have hstep : 2 * (c / (2 * L ^ 2)) ≤ cχ / Real.log (|(ρ : ℂ).im| + 2) := by
        have h2a : 2 * (c / (2 * L ^ 2)) = c / L ^ 2 := by field_simp
        rw [h2a]
        have h1 : c / L ^ 2 ≤ cχ / (2 * L) := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)
            (by positivity : (0 : ℝ) < 2 * L)]
          nlinarith [hcχ, hLpos.le]
        have h2 : cχ / (2 * L) ≤ cχ / Real.log (|(ρ : ℂ).im| + 2) :=
          div_le_div_of_nonneg_left hcχpos.le hlogpos hlogle
        exact h1.trans h2
      rw [hsigma]
      linarith [hlt, hstep]
  have hpos : 0 < sigma199 c T - (ρ : ℂ).re := by
    have hδpos : 0 < c / (2 * L ^ 2) := by positivity
    linarith
  rw [abs_of_pos hpos]
  exact hmain

/-- **Eventual separation for `L(χ₃)`** (χ analogue of `EventuallySeparated237`):
for every `c > 0`, the band abscissa is separated from the χ zeros up to height
`2T` for all sufficiently large `T`. -/
def EventuallySeparatedChi237 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ChiStripSeparation237 c (sigma199 c T) T

/-- **`EventuallySeparatedChi237` is true** (unconditional): the Phase 235
`1/log` region plus the Phase 237 compact strip. -/
theorem eventuallySeparatedChi237 : EventuallySeparatedChi237 := by
  intro c hc
  obtain ⟨cχ, hcχ, hZFR⟩ := exists_Lchi3_zfr_log_width235
  obtain ⟨c0, hc0, hS⟩ := exists_smallStripLChi3ZeroFree237_zkr237
  refine ⟨Real.exp (max (c / c0) (max 1 (2 * c / cχ))), ?_⟩
  intro T hT
  have hexp : Real.exp (max (c / c0) (max 1 (2 * c / cχ))) ≤ T + 2 := by
    have h1 : Real.exp (max (c / c0) (max 1 (2 * c / cχ))) ≤ T := hT
    linarith
  have hT0 : 0 ≤ T :=
    le_trans (Real.exp_pos _).le (le_trans hT (by linarith))
  have hLbig : max (c / c0) (max 1 (2 * c / cχ)) ≤ Real.log (T + 2) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hL1 : (1 : ℝ) ≤ Real.log (T + 2) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hLc0 : c / c0 ≤ Real.log (T + 2) := le_trans (le_max_left _ _) hLbig
  have hL2c : 2 * c / cχ ≤ Real.log (T + 2) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
  have hLpos : 0 < Real.log (T + 2) := by linarith
  refine chiStripSeparation237_of_im_le237 hZFR hc0 hS hc hT0 ?_ ?_
  · -- `c ≤ c0·L²`
    have h1 : c ≤ c0 * Real.log (T + 2) := by
      have h := mul_le_mul_of_nonneg_left hLc0 hc0.le
      have h' : c0 * (c / c0) = c := by rw [mul_comm, div_mul_cancel₀ _ hc0.ne']
      linarith
    calc c ≤ c0 * Real.log (T + 2) := h1
      _ ≤ c0 * (Real.log (T + 2)) ^ 2 := by nlinarith [mul_nonneg hc0.le hLpos.le]
  · -- `2c ≤ cχ·L`
    have h := mul_le_mul_of_nonneg_left hL2c hcχ.le
    have h' : cχ * (2 * c / cχ) = 2 * c := by rw [mul_comm, div_mul_cancel₀ _ hcχ.ne']
    linarith

/-! ## 5. The zero-free segment from separation -/

/-- **The vertical segment `σ₀ + it`, `|t| ≤ T`, is zero-free for `L(χ₃)`** given
the separation condition (`1/2 ≤ σ₀ < 1`, `T ≥ 3`, `c > 0`): a zero on the
segment would be a strip zero `ρ` with `Re ρ = σ₀`, contradicting the positive
separation `c/(2 log²(T+2)) ≤ |σ₀ − Re ρ| = 0`. -/
theorem LFunction_chi3_ne_zero_segment237 {c σ₀ T : ℝ} (hc : 0 < c) (hT : 3 ≤ T)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1) (hsep : ChiStripSeparation237 c σ₀ T) :
    ∀ t : ℝ, |t| ≤ T →
      DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro t ht hzero
  have hpos : 0 < σ₀ := by linarith
  have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
  have him : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hnt : NontrivialLZero232 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) :=
    ⟨by rw [hre]; exact hpos, by rw [hre]; exact hσ1, hzero⟩
  let ρ : ZeroChi234 := ⟨((σ₀ : ℂ) + (t : ℂ) * Complex.I), hnt⟩
  have hγ : |(ρ : ℂ).im| ≤ 2 * T := by
    have hρval : (ρ : ℂ) = ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := rfl
    rw [hρval, him]
    linarith
  have hd := hsep ρ hγ
  have hρre : (ρ : ℂ).re = σ₀ := by
    have hρval : (ρ : ℂ) = ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := rfl
    rw [hρval, hre]
  rw [hρre, sub_self, abs_zero] at hd
  have hδpos : 0 < c / (2 * (Real.log (T + 2)) ^ 2) := by
    apply div_pos hc
    have : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
    positivity
  linarith

/-! ## 6. The zero-free Perron rectangle for `L(χ₃)` -/

/-- **Zero-freeness of the Perron rectangle for `L(χ₃)`.** Let `c > 0`,
`c0 > 0`, `T > −1`, `c' ≤ 2`, the squared-width zero-free region for `|Im s| ≥ 2`
and the compact strip at `c0`. Then `L(s,χ₃) ≠ 0` for
`sigma199 c T ≤ Re s`, `1 − c0 ≤ Re s`, `Re s ≤ c'`, `|Im s| ≤ T`.

Split on `|Im s| ≤ 2`: inside, use the compact strip for `Re s ≤ 1` and
Mathlib's nonvanishing for `Re s ≥ 1`; outside, the region applies since
`log(|Im s|+2) ≤ log(T+2)` gives
`1 − c/log²(|Im s|+2) ≤ 1 − c/(2 log²(T+2)) = sigma199 c T ≤ Re s`. -/
theorem LChi3Rect237 {c c0 c' T : ℝ} (hc : 0 < c) (_hT : -1 < T) (_hc0 : 0 < c0)
    (hZFR : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0)
    (hSmall : SmallStripLChi3ZeroFree237 c0)
    {s : ℂ} (h1 : sigma199 c T ≤ s.re) (h1' : 1 - c0 ≤ s.re) (_h2 : s.re ≤ c')
    (h3 : |s.im| ≤ T) :
    DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := by
  by_cases hsmall : |s.im| ≤ 2
  · by_cases hle1 : s.re ≤ 1
    · exact hSmall s hsmall h1' hle1
    · push Not at hle1
      exact chi3Dir226_LFunction_ne_zero_of_one_le_re hle1.le
  · push Not at hsmall
    apply hZFR s (le_of_lt hsmall)
    have hlog : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
    have hlogpos : 0 < Real.log (|s.im| + 2) := Real.log_pos (by linarith [abs_nonneg s.im])
    have hlogposT : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
    have hsq : (Real.log (|s.im| + 2)) ^ 2 ≤ (Real.log (T + 2)) ^ 2 :=
      pow_le_pow_left₀ hlogpos.le hlog 2
    have hdiv : c / (Real.log (T + 2)) ^ 2 ≤ c / (Real.log (|s.im| + 2)) ^ 2 :=
      div_le_div_of_nonneg_left hc.le (by positivity) hsq
    have h1'' : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ s.re := by
      simpa [sigma199, delta199] using h1
    have h2' : c / (2 * (Real.log (T + 2)) ^ 2) ≤ c / (Real.log (T + 2)) ^ 2 :=
      div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith [hlogposT])
    linarith

/-- **The zero-free Perron rectangle for `L(χ₃)`, unconditional:** there are
`c > 0`, `c0 > 0` such that `L(s,χ₃) ≠ 0` for `|Im s| ≤ T`, `sigma199 c T ≤ Re s`,
`1 − c0 ≤ Re s`, `Re s ≤ c' ≤ 2`, `T > −1`. -/
theorem exists_LChi3Rect237 :
    ∃ c c0 : ℝ, 0 < c ∧ 0 < c0 ∧ ∀ {c' T : ℝ}, -1 < T → c' ≤ 2 → ∀ {s : ℂ},
      sigma199 c T ≤ s.re → 1 - c0 ≤ s.re → s.re ≤ c' → |s.im| ≤ T →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := by
  obtain ⟨c, hc, hZFR⟩ := exists_Lchi3_zfr_log_width235
  obtain ⟨c0, hc0, hS⟩ := exists_smallStripLChi3ZeroFree237_zkr237
  refine ⟨c, c0, hc, hc0, ?_⟩
  intro c' T hT hc' s h1 h1' h2 h3
  refine LChi3Rect237 hc hT hc0 ?_ hS h1 h1' h2 h3
  intro z hz2 hzre
  apply hZFR z hz2
  have hlog1 : 1 ≤ Real.log (|z.im| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg z.im] : (0 : ℝ) < |z.im| + 2)]
    linarith [Real.exp_one_lt_d9, abs_nonneg z.im]
  have hlogpos : 0 < Real.log (|z.im| + 2) := by linarith
  have hle : c / (Real.log (|z.im| + 2)) ^ 2 ≤ c / Real.log (|z.im| + 2) :=
    div_le_div_of_nonneg_left hc.le hlogpos (by nlinarith)
  linarith

/-! ## 7. The rectangle boundary identity for the `χ₃` Perron integrand

`L(χ₃)` is entire, so there is no pole term (unlike the `ζ` case, where the
principal part `X^s/(s−1)` contributes `2πi·X`): the boundary integral of
`X^s/s·(−L'/L)(s)` over the rectangle vanishes by Cauchy–Goursat. -/

/-- **Continuity of the `χ₃` Perron integrand off `0` and the zeros of `L`.** -/
theorem continuousAt_perronIntegrandChi237 {X : ℕ} (hX : 0 < X) {s : ℂ} (hs0 : s ≠ 0)
    (hL : DirichletCharacter.LFunction chi3Dir226 s ≠ 0) :
    ContinuousAt (perronIntegrandChi237 X) s := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hLd : Differentiable ℂ (DirichletCharacter.LFunction chi3Dir226) :=
    DirichletCharacter.differentiable_LFunction chi3Dir226_ne_one
  have h1 : ContinuousAt (fun z : ℂ => (X : ℂ) ^ z) s := continuousAt_const_cpow hX0
  have h2 : ContinuousAt (fun z : ℂ => z⁻¹) s := continuousAt_id.inv₀ hs0
  have h3 : ContinuousAt
      (fun z : ℂ => deriv (DirichletCharacter.LFunction chi3Dir226) z
        / DirichletCharacter.LFunction chi3Dir226 z) s :=
    ((hLd.deriv.differentiableAt).div hLd.differentiableAt hL).continuousAt
  have h4 : ContinuousAt
      (fun z : ℂ => -(deriv (DirichletCharacter.LFunction chi3Dir226) z
        / DirichletCharacter.LFunction chi3Dir226 z)) s := h3.neg
  unfold perronIntegrandChi237
  exact (h1.div continuousAt_id hs0).mul h4

/-- **Differentiability of the `χ₃` Perron integrand off `0` and the zeros of `L`.** -/
theorem differentiableAt_perronIntegrandChi237 {X : ℕ} (hX : 0 < X) {s : ℂ} (hs0 : s ≠ 0)
    (hL : DirichletCharacter.LFunction chi3Dir226 s ≠ 0) :
    DifferentiableAt ℂ (perronIntegrandChi237 X) s := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hLd : Differentiable ℂ (DirichletCharacter.LFunction chi3Dir226) :=
    DirichletCharacter.differentiable_LFunction chi3Dir226_ne_one
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl hX0)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_id
  have h3 : DifferentiableAt ℂ
      (fun z : ℂ => deriv (DirichletCharacter.LFunction chi3Dir226) z
        / DirichletCharacter.LFunction chi3Dir226 z) s :=
    hLd.deriv.differentiableAt.div hLd.differentiableAt hL
  unfold perronIntegrandChi237
  exact (h1.div h2 hs0).mul h3.neg

/-- **Rectangle boundary identity for the `χ₃` Perron integrand.** For
`0 < σ₀ < 1 < c`, `T > 0`, `X ≥ 3` and `L(·,χ₃)` nonzero on the closed
rectangle `[σ₀,c] × [−T,T]` (in particular no `s = 0` since `σ₀ > 0`),
`bottom − top + i·right − i·left = 0` (Cauchy–Goursat, no pole term). -/
theorem boundary_perronChi237 {X : ℕ} {σ₀ c T : ℝ} (hX : 3 ≤ X)
    (hT : 0 < T) (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ < 1) (hc : 1 < c)
    (hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0) :
    (∫ σ in σ₀..c, perronIntegrandChi237 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ σ in σ₀..c, perronIntegrandChi237 X ((σ : ℂ) + (T : ℂ) * Complex.I))
      + Complex.I * (∫ t in (-T)..T, perronIntegrandChi237 X ((c : ℂ) + (t : ℂ) * Complex.I))
      - Complex.I * (∫ t in (-T)..T,
        perronIntegrandChi237 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      = 0 := by
  have hX0 : 0 < X := by omega
  set z : ℂ := (σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I with hzdef
  set w : ℂ := (c : ℂ) + (T : ℂ) * Complex.I with hwdef
  have hzre : z.re = σ₀ := by simp [hzdef]
  have hwre : w.re = c := by simp [hwdef]
  have hzim : z.im = -T := by simp [hzdef]
  have hwim : w.im = T := by simp [hwdef]
  have hcont : ContinuousOn (perronIntegrandChi237 X)
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    intro s hs
    rw [Complex.mem_reProdIm, hzre, hwre, hzim, hwim] at hs
    rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c),
      Set.uIcc_of_le (by linarith : (-T) ≤ T)] at hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h] at hs
      simp at hs
      linarith [hs.1.1]
    have hL : DirichletCharacter.LFunction chi3Dir226 s ≠ 0 :=
      hZF s hs.1.1 hs.1.2 (abs_le.mpr ⟨hs.2.1, hs.2.2⟩)
    exact (continuousAt_perronIntegrandChi237 hX0 hs0 hL).continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Set.Ioo (min z.im w.im) (max z.im w.im) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (perronIntegrandChi237 X) x := by
    intro x hx
    rw [Set.mem_sdiff, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo,
      Set.mem_empty_iff_false, not_false_iff, and_true] at hx
    obtain ⟨⟨hxr1, hxr2⟩, hxim1, hxim2⟩ := hx
    have hmin1 : min z.re w.re = σ₀ := by
      rw [hzre, hwre, min_def, ite_eq_left (by linarith)]
    have hmax1 : max z.re w.re = c := by
      rw [hzre, hwre, max_def, ite_eq_left (by linarith)]
    have hmin2 : min z.im w.im = -T := by
      rw [hzim, hwim, min_def, ite_eq_left (by linarith)]
    have hmax2 : max z.im w.im = T := by
      rw [hzim, hwim, max_def, ite_eq_left (by linarith)]
    rw [hmin1] at hxr1
    rw [hmax1] at hxr2
    rw [hmin2] at hxim1
    rw [hmax2] at hxim2
    have hx0 : x ≠ 0 := by
      intro h
      rw [h] at hxr1
      simp at hxr1
      linarith
    have hL : DirichletCharacter.LFunction chi3Dir226 x ≠ 0 :=
      hZF x hxr1.le hxr2.le (abs_le.mpr ⟨hxim1.le, hxim2.le⟩)
    exact differentiableAt_perronIntegrandChi237 hX0 hx0 hL
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (perronIntegrandChi237 X) z w ∅ Set.countable_empty hcont hdiff
  simpa only [hzre, hwre, hzim, hwim, smul_eq_mul] using hrect

/-- **Norm form of the rectangle identity for `χ₃`:** the right-edge Perron
integral over `Re = c` satisfies
`‖(2π)⁻¹·∫_{c−iT}^{c+iT} F‖ ≤ (2π)⁻¹·(∫_vertical + ∫_bottom + ∫_top ‖F‖)`. -/
theorem norm_perron_edgeChi237 {X : ℕ} {σ₀ c T : ℝ} (hX : 3 ≤ X)
    (hT : 0 < T) (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ < 1) (hc : 1 < c)
    (hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0) :
    ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (∫ t in (-T)..T, perronIntegrandChi237 X ((c : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ ((2 * Real.pi)⁻¹) *
        ((∫ t in (-T)..T,
            ‖perronIntegrandChi237 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c,
            ‖perronIntegrandChi237 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c,
            ‖perronIntegrandChi237 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := by
  set B : ℂ := ∫ σ in σ₀..c,
    perronIntegrandChi237 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) with hB
  set Tp : ℂ := ∫ σ in σ₀..c,
    perronIntegrandChi237 X ((σ : ℂ) + (T : ℂ) * Complex.I) with hTp
  set R : ℂ := ∫ t in (-T)..T,
    perronIntegrandChi237 X ((c : ℂ) + (t : ℂ) * Complex.I) with hR
  set L : ℂ := ∫ t in (-T)..T,
    perronIntegrandChi237 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I) with hL
  have hrect := boundary_perronChi237 hX hT hσ₀ hσ₀1 hc hZF
  rw [← hB, ← hTp, ← hR, ← hL] at hrect
  have hIsq : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  have hEq : R = L + Complex.I * (B - Tp) := by
    linear_combination -Complex.I * hrect + (R - L) * hIsq
  rw [hEq]
  have hstep : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (L + Complex.I * (B - Tp))‖
      ≤ ((2 * Real.pi)⁻¹) * (‖L‖ + ‖B‖ + ‖Tp‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖L + Complex.I * (B - Tp)‖ ≤ ‖L‖ + ‖Complex.I * (B - Tp)‖ := norm_add_le _ _
      _ = ‖L‖ + ‖B - Tp‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ ‖L‖ + (‖B‖ + ‖Tp‖) := by linarith [norm_sub_le B Tp]
      _ = ‖L‖ + ‖B‖ + ‖Tp‖ := by ring
  refine hstep.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hLb : ‖L‖ ≤ ∫ t in (-T)..T,
      ‖perronIntegrandChi237 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith : (-T) ≤ T)
  have hBb : ‖B‖ ≤ ∫ σ in σ₀..c,
      ‖perronIntegrandChi237 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith : σ₀ ≤ c)
  have hTpb : ‖Tp‖ ≤ ∫ σ in σ₀..c,
      ‖perronIntegrandChi237 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith : σ₀ ≤ c)
  linarith [hLb, hBb, hTpb]

/-! ## 8. The vertical piece for `χ₃`

Mirror of the `ζ` vertical piece in `Phase237PsiRateCorrected.integral_norm_perronIntegrand_le237`:
the Perron integrand is dominated by `2·X^{σ₀}·‖L'/L‖` on the segment
(`‖X^s‖ = X^{σ₀}`, `‖1/s‖ ≤ 2` for `σ₀ ≥ 1/2`), and the integral of `‖L'/L‖` is
bounded by the vertical input. -/

/-- **Vertical piece at a band abscissa for `χ₃`.** For `1/2 ≤ σ₀ < 1`, `T ≥ 3`,
`X ≥ 1`, a zero-free segment `σ₀ + it`, `|t| ≤ T`, and an integral bound
`∫_{−T}^{T} ‖L'/L(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)`, the Perron integrand satisfies
`∫_{−T}^{T} ‖X^s/s·(−L'/L)(s)‖ dt ≤ 2·X^{σ₀}·Cv·T·log²(T+2)`. -/
theorem integral_norm_perronIntegrandChi_le237 {Cv T σ₀ : ℝ} {X : ℕ}
    (hT : 3 ≤ T) (hX : 1 ≤ X)
    (hσhalf : 1 / 2 ≤ σ₀) (hσ1 : σ₀ < 1)
    (hline : (∫ t in (-T)..T,
        ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ Cv * T * (Real.log (T + 2)) ^ 2)
    (hzero : ∀ t : ℝ, |t| ≤ T →
      DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    (∫ t in (-T)..T, ‖perronIntegrandChi237 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖)
      ≤ 2 * (X : ℝ) ^ σ₀ * (Cv * T * (Real.log (T + 2)) ^ 2) := by
  have hTpos : (0 : ℝ) < T := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hσpos : (0 : ℝ) < σ₀ := by linarith
  have hLd : Differentiable ℂ (DirichletCharacter.LFunction chi3Dir226) :=
    DirichletCharacter.differentiable_LFunction chi3Dir226_ne_one
  -- integrability of the log-derivative on the segment
  have hcontL : ContinuousOn
      (fun t : ℝ => ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) (Set.uIcc (-T) T) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hLne : DirichletCharacter.LFunction chi3Dir226
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := hzero t htabs
    have h1 : ContinuousAt (fun z : ℂ => deriv (DirichletCharacter.LFunction chi3Dir226) z
        / DirichletCharacter.LFunction chi3Dir226 z) ((σ₀ : ℂ) + (t : ℂ) * Complex.I) :=
      (hLd.deriv.continuous.continuousAt).div hLd.continuous.continuousAt hLne
    have h2 : ContinuousAt (fun t : ℝ =>
        deriv (DirichletCharacter.LFunction chi3Dir226) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
        / DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) t := by
      have h := h1.comp (f := fun t : ℝ => (σ₀ : ℂ) + (t : ℂ) * Complex.I) (by fun_prop)
      simpa only [Function.comp_def] using h
    have h3 : ContinuousAt (fun t : ℝ =>
        logDeriv (DirichletCharacter.LFunction chi3Dir226)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) t := by
      simpa [logDeriv_apply] using h2
    exact h3.norm.continuousWithinAt
  have hIntL : IntervalIntegrable
      (fun t : ℝ => ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) MeasureTheory.volume (-T) T :=
    hcontL.intervalIntegrable
  -- integrability of the Perron integrand
  have hIntP : IntervalIntegrable
      (fun t : ℝ => ‖perronIntegrandChi237 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) T := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    have htabs : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hs0 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
        Complex.zero_re] at hre
      linarith
    have hLne := hzero t htabs
    have hcomp := (continuousAt_perronIntegrandChi237 (by omega : 0 < X) hs0 hLne).comp
      (f := fun u : ℝ => (σ₀ : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
    simpa only [Function.comp_def] using hcomp.norm.continuousWithinAt
  -- pointwise comparison
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖perronIntegrandChi237 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 2 * (X : ℝ) ^ σ₀ *
          ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    intro t _
    set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * Complex.I with hs
    have hre : s.re = σ₀ := by simp [hs]
    have hs0 : s ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      rw [hre] at h'
      simp at h'
      linarith
    have hpow : ‖(X : ℂ) ^ s‖ = (X : ℝ) ^ σ₀ := by
      rw [show (X : ℂ) = ((X : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hre]
    have hnorm_s : σ₀ ≤ ‖s‖ := by
      have h := Complex.abs_re_le_norm s
      rw [hre, abs_of_pos hσpos] at h
      exact h
    have hinv : ‖s‖⁻¹ ≤ 2 := by
      calc (‖s‖)⁻¹ ≤ σ₀⁻¹ := inv_anti₀ hσpos hnorm_s
        _ ≤ 2 := by
            rw [show σ₀⁻¹ = 1 / σ₀ by ring, div_le_iff₀ hσpos]
            linarith
    have hlogeq : ‖deriv (DirichletCharacter.LFunction chi3Dir226) s
        / DirichletCharacter.LFunction chi3Dir226 s‖
        = ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) s‖ := rfl
    rw [perronIntegrandChi237, div_eq_mul_inv, norm_mul, norm_mul, norm_inv, norm_neg, hpow]
    have h1 : ‖s‖⁻¹ * ‖deriv (DirichletCharacter.LFunction chi3Dir226) s
          / DirichletCharacter.LFunction chi3Dir226 s‖
        ≤ 2 * ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) s‖ := by
      rw [hlogeq]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    calc (X : ℝ) ^ σ₀ * ‖s‖⁻¹
          * ‖deriv (DirichletCharacter.LFunction chi3Dir226) s
            / DirichletCharacter.LFunction chi3Dir226 s‖
        = (X : ℝ) ^ σ₀ * (‖s‖⁻¹
            * ‖deriv (DirichletCharacter.LFunction chi3Dir226) s
              / DirichletCharacter.LFunction chi3Dir226 s‖) := by ring
      _ ≤ (X : ℝ) ^ σ₀ * (2 * ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) s‖) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hXpos.le _)
      _ = 2 * (X : ℝ) ^ σ₀ * ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) s‖ := by ring
  have hmono := intervalIntegral.integral_mono_on (by linarith : (-T) ≤ T) hIntP
    (hIntL.const_mul (2 * (X : ℝ) ^ σ₀)) hpt
  calc (∫ t in (-T)..T, ‖perronIntegrandChi237 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ∫ t in (-T)..T, 2 * (X : ℝ) ^ σ₀ *
          ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ := hmono
    _ = 2 * (X : ℝ) ^ σ₀ * (∫ t in (-T)..T,
          ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ 2 * (X : ℝ) ^ σ₀ * (Cv * T * (Real.log (T + 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left hline (by positivity)

/-! ## 9. The horizontal edge for `χ₃` -/

/-- **Horizontal edge integral bound for `χ₃`.** On the horizontal edge
`Im s = t` with `|t| = Tg ≥ T ≥ 3`, `1/2 ≤ σ₀ ≤ c' ≤ 2`, a pointwise bound
`‖L'/L(σ+it)‖ ≤ Ch·log²(T+2)` for `σ ∈ [1/2,2]` gives
`∫_{σ₀}^{c'} ‖X^s/s·(−L'/L)(s)‖ dσ ≤ (c'−σ₀)·X^{c'}·Ch·log²(T+2)/Tg`
(mirror of `Phase237PsiRateCorrected.horizontal_integral_bound_goodHeight237`). -/
theorem horizontal_integral_bound_chi237 {Ch T Tg t σ₀ c' : ℝ} {X : ℕ}
    (hpoint : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
      ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ Ch * (Real.log (T + 2)) ^ 2)
    (hX : 1 ≤ X) (hT : 3 ≤ T) (hTgT : T ≤ Tg) (ht : |t| = Tg)
    (hc'T : c' ≤ 2) (hσ₀ : 1 / 2 ≤ σ₀) (hσc : σ₀ ≤ c')
    (hL : ∀ σ ∈ Set.uIcc σ₀ c',
      DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) :
    (∫ σ in σ₀..c', ‖perronIntegrandChi237 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg := by
  have hTgpos : (0 : ℝ) < Tg := by linarith
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have htne : t ≠ 0 := by
    intro h
    rw [h, abs_zero] at ht
    linarith
  -- pointwise bound
  have hpt : ∀ σ ∈ Set.Icc σ₀ c',
      ‖perronIntegrandChi237 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg := by
    intro σ hσ
    have hσ1 : 1 / 2 ≤ σ := le_trans hσ₀ hσ.1
    have hσ2 : σ ≤ 2 := le_trans hσ.2 hc'T
    have hLσ : DirichletCharacter.LFunction chi3Dir226
        ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
      hL σ (by rw [Set.uIcc_of_le hσc]; exact hσ)
    have hlog := hpoint σ hσ1 hσ2
    have hσpos : (0 : ℝ) < σ := by linarith
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
    have hre : s.re = σ := by simp [hs]
    have him : s.im = t := by simp [hs]
    have hpow : ‖(X : ℂ) ^ s‖ = (X : ℝ) ^ σ := by
      rw [show (X : ℂ) = ((X : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hXposR, hre]
    have hpowle : (X : ℝ) ^ σ ≤ (X : ℝ) ^ c' :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) hσ.2
    have hnorm : Tg ≤ ‖s‖ := by
      calc Tg = |t| := ht.symm
        _ = |s.im| := by rw [him]
        _ ≤ ‖s‖ := Complex.abs_im_le_norm s
    have hinv : ‖s⁻¹‖ ≤ 1 / Tg := by
      rw [norm_inv]
      calc ‖s‖⁻¹ ≤ Tg⁻¹ := inv_anti₀ hTgpos hnorm
        _ = 1 / Tg := by ring
    have hlogeq : ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) s‖
        = ‖deriv (DirichletCharacter.LFunction chi3Dir226) s
          / DirichletCharacter.LFunction chi3Dir226 s‖ := rfl
    rw [perronIntegrandChi237, div_eq_mul_inv, norm_mul, norm_mul, norm_neg, hpow]
    calc (X : ℝ) ^ σ * ‖s⁻¹‖
          * ‖deriv (DirichletCharacter.LFunction chi3Dir226) s
            / DirichletCharacter.LFunction chi3Dir226 s‖
        = (X : ℝ) ^ σ * (‖s⁻¹‖
            * ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) s‖) := by rw [hlogeq]; ring
      _ ≤ (X : ℝ) ^ c' * ((1 / Tg) * (Ch * (Real.log (T + 2)) ^ 2)) := by
          have h1 : ‖s⁻¹‖ * ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) s‖
              ≤ (1 / Tg) * (Ch * (Real.log (T + 2)) ^ 2) :=
            mul_le_mul hinv (by simpa [hs] using hlog) (norm_nonneg _) (by positivity)
          exact mul_le_mul hpowle h1 (by positivity) (by positivity)
      _ = (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg := by ring
  -- integrability of the edge integrand
  have hint : IntervalIntegrable
      (fun σ : ℝ => ‖perronIntegrandChi237 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume σ₀ c' := by
    apply ContinuousOn.intervalIntegrable
    intro σ hσ
    rw [Set.uIcc_of_le hσc] at hσ
    have hs0 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
        Complex.zero_re] at hre
      linarith [hσ.1]
    have hLne := hL σ (by rw [Set.uIcc_of_le hσc]; exact hσ)
    have hcomp := (continuousAt_perronIntegrandChi237 (X := X) (by omega : 0 < X) hs0 hLne).comp
      (f := fun u : ℝ => ((u : ℂ) + (t : ℂ) * Complex.I)) (x := σ)
      (by fun_prop)
    simpa using hcomp.norm.continuousWithinAt
  have hconst : IntervalIntegrable
      (fun _ : ℝ => (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg)
      MeasureTheory.volume σ₀ c' := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hσc hint hconst hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc (∫ σ in σ₀..c', ‖perronIntegrandChi237 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ (c' - σ₀) * ((X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg) := hmono
    _ = (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / Tg := by ring

/-- **Horizontal-edge input for `χ₃`** (named `Prop`, not an axiom; χ analogue of
`HorizontalEdgeBoundGoodHeight235`): there is `Ch ≥ 0` such that for every
`T ≥ 3` there is a height `T' ∈ [T, 2T]` with
`‖L'/L(σ+iT',χ₃)‖ ≤ Ch·log²(T+2)` for `1/2 ≤ σ ≤ 2` (both signs of the height,
so no conjugation symmetry is needed).

Its analytic content is the χ analogue of `StripLogLowerGoodHeight237`
(`Phase237HorizontalTierB.lean`): a lower bound `log ‖L(σ+iT',χ₃)‖ ≥ −A·log(T+2)`
on the strip `Re ∈ [1/2, 2]` at a good height, which needs a *local* zero count
for `L(χ₃)` (χ analogue of the open `LocalZeroCountHyp184`) and is genuinely
missing in the tree. -/
def ChiHorizontalEdgeBoundGoodHeight237 (Ch : ℝ) : Prop :=
  0 ≤ Ch ∧ ∀ T : ℝ, 3 ≤ T →
    ∃ T' : ℝ, T ≤ T' ∧ T' ≤ 2 * T ∧
      ∀ t : ℝ, |t| = T' → ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
        ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ Ch * (Real.log (T + 2)) ^ 2

/-! ## 10. The `χ₃` ψ-rate: `DirichletL3Rate226` from the three inputs -/

/-- **`DirichletL3Rate226` from the χ inputs.** Assume

* `hV : ChiVerticalLogDerivBoundCorrected237 Cv` (the corrected vertical `L¹`
  bound in the Perron band, under separation);
* `hSmall : SmallStripLChi3ZeroFree237 c0` with `0 < c0`
  (proved at some `c0 > 0` in `Phase237ZKRect.exists_smallStripLChi3ZeroFree237_zkr237`);
* `hH : ChiHorizontalEdgeBoundGoodHeight237 Ch` (the named horizontal-edge
  input; see its docs for the missing χ analogue of `StripLogLowerGoodHeight237`).

Then `DirichletL3Rate226`: `‖ψ_{χ₃}(X)‖ ≤ C·X/(log X)²` eventually.

The contour is `[σ₀, c'] × [−T',T']` with `T'` the good height for the balance
height `T = (log X)^4`, `σ₀ = sigma199 c T'` and `c' = 1 + 1/log X`.
Separation is unconditional (`eventuallySeparatedChi237`), the segment is
zero-free (`LFunction_chi3_ne_zero_segment237`), the rectangle is
`LChi3Rect237`, and the three pieces are bounded by
`integral_norm_perronIntegrandChi_le237` + `Phase237.vertical_balance_corrected237`,
`horizontal_integral_bound_chi237`, and `perron_term_balance199`; the jump term
`χ₃(X)Λ(X)/2` is absorbed by `exists_vonMangoldt_half_le200`. -/
theorem dirichletL3Rate226_of_inputs {Cv Ch c0 : ℝ} (hc0 : 0 < c0)
    (hV : ChiVerticalLogDerivBoundCorrected237 Cv)
    (hSmall : SmallStripLChi3ZeroFree237 c0)
    (hH : ChiHorizontalEdgeBoundGoodHeight237 Ch) :
    DirichletL3Rate226 := by
  obtain ⟨c, hc, hZFR, hline⟩ := hV
  obtain ⟨hCh0, hCh⟩ := hH
  obtain ⟨Tsep, hTsep⟩ := eventuallySeparatedChi237 c hc
  obtain ⟨Kv, hKvpos, Xv, hXv⟩ := Phase237.vertical_balance_corrected237 (Cv := Cv) hc
  obtain ⟨Xl, hXl⟩ := exists_log_sq_le200 (Ch := Ch) hCh0
  obtain ⟨X3, hX3ge⟩ := exists_nat_ge (max 3 (Real.exp 3))
  obtain ⟨Xc, hXc⟩ := exists_nat_ge (Real.exp (Real.exp (Real.sqrt c)))
  obtain ⟨X2, hX2⟩ := exists_vonMangoldt_half_le200
  obtain ⟨XT, hXT⟩ := exists_nat_ge
    (Real.exp (max (max Tsep 3) (max (Real.exp (Real.sqrt (c / (32 * c0)))) 4)))
  refine ⟨801 + (2 * Real.pi)⁻¹ * (Kv + 2), ?_,
    max (max Xv Xl) (max X3 (max Xc (max X2 XT))), fun X hX => ?_⟩
  · have h1 : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    nlinarith
  have hXv' : Xv ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXl' : Xl ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3' : X3 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXc' : Xc ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX2' : X2 ≤ X :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hX
  have hXT' : XT ≤ X :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)) hX
  have hX3R : (3 : ℝ) ≤ (X : ℝ) := by
    have h1 : (3 : ℝ) ≤ (X3 : ℝ) := le_trans (le_max_left _ _) hX3ge
    have h2 : (X3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3'
    linarith
  have hX3 : 3 ≤ X := by exact_mod_cast hX3R
  have hX1 : 1 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ) with hLdef
  have hXposR : (0 : ℝ) < (X : ℝ) := by linarith
  have hLbig : max (max Tsep 3) (max (Real.exp (Real.sqrt (c / (32 * c0)))) 4) ≤ L := by
    have h1 : Real.exp (max (max Tsep 3) (max (Real.exp (Real.sqrt (c / (32 * c0)))) 4))
        ≤ (X : ℝ) := le_trans hXT (by exact_mod_cast hXT')
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, ← hLdef] at h2
    exact h2
  have hL3 : 3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hL4 : 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
  have hLsep : Tsep ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hLexp : Real.exp (Real.sqrt (c / (32 * c0))) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hLsqrt : Real.sqrt (c / (32 * c0)) ≤ Real.log L := by
    calc Real.sqrt (c / (32 * c0)) = Real.log (Real.exp (Real.sqrt (c / (32 * c0)))) :=
          (Real.log_exp _).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) hLexp
  have hLpos : 0 < L := by linarith
  have hL2 : 2 ≤ L := by linarith
  set T : ℝ := height199 X with hTdef
  have hT4 : T = L ^ 4 := by rw [hTdef, height199, ← hLdef]
  have hL4ge : L ≤ L ^ 4 := by
    have h1 : (1 : ℝ) ≤ L ^ 3 := by
      have := pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ L) 3
      simpa using this
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_left h1 hLpos.le
      _ = L ^ 4 := by ring
  have hT3 : 3 ≤ T := by rw [hT4]; nlinarith
  -- the good height at the balance height
  obtain ⟨T', hT'1, hT'2, hT'bound⟩ := hCh T hT3
  have hT'3 : 3 ≤ T' := le_trans hT3 hT'1
  have hT'pos : 0 < T' := by linarith
  have hT'sep : Tsep ≤ T' := le_trans (le_trans hLsep hL4ge) hT'1
  have hsepT' : ChiStripSeparation237 c (sigma199 c T') T' := hTsep T' hT'sep
  set σ₀ : ℝ := sigma199 c T' with hσdef
  have hσeq : σ₀ = 1 - c / (2 * (Real.log (T' + 2)) ^ 2) := by
    rw [hσdef, sigma199, delta199]
  have hcT : c ≤ (Real.log (T' + 2)) ^ 2 := by
    have h1 : Real.sqrt c ≤ Real.log L := by
      have h2 : Real.exp (Real.sqrt c) ≤ L := by
        have h4 : (Xc : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXc'
        have h5 := Real.log_le_log (Real.exp_pos _) (le_trans hXc h4)
        rw [Real.log_exp, ← hLdef] at h5
        exact h5
      calc Real.sqrt c = Real.log (Real.exp (Real.sqrt c)) := (Real.log_exp _).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h2
    have h3 : c ≤ (Real.log L) ^ 2 := by
      have h4 : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
      calc c = (Real.sqrt c) ^ 2 := (Real.sq_sqrt hc.le).symm
        _ ≤ (Real.log L) ^ 2 := by nlinarith
    have h4 : Real.log L ≤ Real.log (T' + 2) := by
      apply Real.log_le_log (by linarith)
      rw [hT4] at hT'1
      linarith
    have h5 : (Real.log L) ^ 2 ≤ (Real.log (T' + 2)) ^ 2 := by
      have h0 : 0 ≤ Real.log L := by linarith [Real.sqrt_nonneg c, h1]
      nlinarith
    linarith
  have hσhalf : 1 / 2 ≤ σ₀ := by
    rw [hσdef]
    exact sigma199_half hc (by linarith) hcT
  have hσlt1 : σ₀ < 1 := by
    rw [hσdef]
    exact sigma199_lt_one hc (by linarith)
  have hσpos : 0 < σ₀ := by linarith
  have hσ2 : σ₀ ≤ 2 := by linarith
  have hσlower : 1 - c / (2 * (Real.log (T' + 2)) ^ 2) ≤ σ₀ := by rw [hσeq]
  have hσupper : σ₀ ≤ 1 - c / (4 * (Real.log (T' + 2)) ^ 2) := by
    rw [hσeq]
    have hlogp : (0 : ℝ) < Real.log (T' + 2) := Real.log_pos (by linarith)
    have h4 : (0 : ℝ) < 4 * (Real.log (T' + 2)) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 2 * (Real.log (T' + 2)) ^ 2 := by positivity
    have hle : c / (4 * (Real.log (T' + 2)) ^ 2) ≤ c / (2 * (Real.log (T' + 2)) ^ 2) :=
      div_le_div_of_nonneg_left hc.le h2 (by linarith)
    linarith
  have hσc0 : 1 - c0 ≤ σ₀ := by
    have hlogT' : 4 * Real.log L ≤ Real.log (T' + 2) := by
      calc 4 * Real.log L = Real.log (L ^ 4) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ Real.log (T' + 2) := by
            apply Real.log_le_log (by positivity)
            rw [hT4] at hT'1
            linarith
    have hsq : c / (32 * c0) ≤ (Real.log L) ^ 2 := by
      have h0 : (0 : ℝ) ≤ c / (32 * c0) := by positivity
      have h1 : Real.sqrt (c / (32 * c0)) ^ 2 ≤ (Real.log L) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hLsqrt 2
      rwa [Real.sq_sqrt h0] at h1
    have hlog2 : c ≤ 2 * c0 * (Real.log (T' + 2)) ^ 2 := by
      have h16 : 16 * (Real.log L) ^ 2 ≤ (Real.log (T' + 2)) ^ 2 := by
        have hlogL : (0 : ℝ) < Real.log L := Real.log_pos (by linarith)
        have h0 : (0 : ℝ) ≤ 4 * Real.log L := by linarith
        have h1 := mul_le_mul hlogT' hlogT' h0 (by linarith : (0 : ℝ) ≤ Real.log (T' + 2))
        nlinarith
      have hc32 : c ≤ 32 * c0 * (Real.log L) ^ 2 := by
        have hne : (32 * c0 : ℝ) ≠ 0 := ne_of_gt (by positivity)
        have h := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 32 * c0)
        have h' : c / (32 * c0) * (32 * c0) = c := div_mul_cancel₀ c hne
        rw [h'] at h
        linarith
      have h2c0 : 2 * c0 * (16 * (Real.log L) ^ 2) ≤ 2 * c0 * (Real.log (T' + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left h16 (by positivity)
      nlinarith [hc32, h2c0]
    have h : c / (2 * (Real.log (T' + 2)) ^ 2) ≤ c0 := by
      have hdenpos : (0 : ℝ) < 2 * (Real.log (T' + 2)) ^ 2 := by
        have := Real.log_pos (by linarith : (1 : ℝ) < T' + 2)
        positivity
      rw [div_le_iff₀ hdenpos]
      nlinarith [hlog2]
    rw [hσeq]
    linarith
  set c' : ℝ := 1 + 1 / L with hc'def
  have hc'1 : 1 < c' := by
    rw [hc'def]
    have h : 0 < 1 / L := div_pos one_pos hLpos
    linarith
  have hc'2 : c' ≤ 2 := by
    rw [hc'def]
    have h : 1 / L ≤ 1 := by
      rw [div_le_one hLpos]
      linarith
    linarith
  have hσc : σ₀ ≤ c' := by
    rw [hσeq, hc'def]
    linarith
  -- zero-freeness of the rectangle at the good height
  have hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c' → |s.im| ≤ T' →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := by
    intro s h1 h2 h3
    exact LChi3Rect237 hc (by linarith : -1 < T') hc0 hZFR hSmall h1 (by linarith) h2 h3
  -- the vertical segment is zero-free (from separation)
  have hseg : ∀ t : ℝ, |t| ≤ T' →
      DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
    LFunction_chi3_ne_zero_segment237 hc hT'3 hσhalf hσlt1 hsepT'
  -- vertical piece
  have hlineT' := hline σ₀ T' hσhalf hσlower hσupper hσlt1 hT'3 hseg hsepT'
  have hvert := integral_norm_perronIntegrandChi_le237 hT'3 hX1 hσhalf hσlt1 hlineT' hseg
  have hvertKv : (∫ t in (-T')..T',
      ‖perronIntegrandChi237 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖) ≤ Kv * (X : ℝ) / L ^ 2 := by
    refine hvert.trans ?_
    have h := hXv X hXv' T' hT'1 hT'2
    simpa [← hσdef, ← hLdef] using h
  -- horizontal edges
  have hlogT5 : Real.log (T + 2) ≤ 5 * Real.log L := by
    rw [hT4]
    have h1 : L ^ 4 + 2 ≤ 2 * L ^ 4 := by nlinarith [pow_pos hLpos 4]
    calc Real.log (L ^ 4 + 2) ≤ Real.log (2 * L ^ 4) := Real.log_le_log (by positivity) h1
      _ = Real.log 2 + Real.log (L ^ 4) := Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 2 + 4 * Real.log L := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 5 * Real.log L := by
          have h2 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
          linarith
  have hlogT0 : 0 ≤ Real.log (T + 2) := by
    apply Real.log_nonneg
    linarith
  have hlogTsq : (Real.log (T + 2)) ^ 2 ≤ 25 * (Real.log L) ^ 2 := by nlinarith
  have hXc'e : (X : ℝ) ^ c' ≤ 3 * (X : ℝ) := by
    have hXc' : (X : ℝ) ^ c' = Real.exp 1 * (X : ℝ) := by
      rw [hc'def, Real.rpow_add hXposR, Real.rpow_one]
      have h : (X : ℝ) ^ (1 / L) = Real.exp 1 := by
        rw [Real.rpow_def_of_pos hXposR, ← hLdef]
        have e : L * (1 / L) = 1 := by field_simp
        rw [e]
      rw [h]
      ring
    rw [hXc']
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  have hHbound : (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2) / T'
      ≤ X / L ^ 2 := by
    have h1 : c' - σ₀ ≤ 2 := by linarith
    have h2 : (0 : ℝ) ≤ c' - σ₀ := by linarith
    have h4 : Ch * (Real.log (T + 2)) ^ 2 ≤ Ch * (25 * (Real.log L) ^ 2) :=
      mul_le_mul_of_nonneg_left hlogTsq hCh0
    have key : (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2)
        ≤ 150 * Ch * (Real.log L) ^ 2 * (X : ℝ) := by
      calc (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2)
          ≤ 2 * (3 * (X : ℝ)) * (Ch * (25 * (Real.log L) ^ 2)) := by
            apply mul_le_mul (mul_le_mul h1 hXc'e (by positivity) (by norm_num)) h4
              (by positivity) (by positivity)
        _ = 150 * Ch * (Real.log L) ^ 2 * (X : ℝ) := by ring
    have hT'ge : height199 X ≤ T' := hT'1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < T')]
    have hXL : 150 * Ch * (Real.log L) ^ 2 ≤ L ^ 2 := hXl X hXl'
    have hstep : (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2)
        ≤ L ^ 2 * (X : ℝ) := by
      refine key.trans ?_
      have h0 : (0 : ℝ) ≤ (X : ℝ) := hXposR.le
      nlinarith [hXL, hXposR.le]
    calc (c' - σ₀) * (X : ℝ) ^ c' * (Ch * (Real.log (T + 2)) ^ 2)
        ≤ L ^ 2 * (X : ℝ) := hstep
      _ ≤ X / L ^ 2 * T' := by
          rw [div_mul_eq_mul_div]
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
          have hT4' : L ^ 4 ≤ T' := by rw [← hT4]; exact hT'1
          nlinarith [hT4', hXposR.le]
  have hhoriz : ∀ t : ℝ, |t| = T' →
      (∫ σ in σ₀..c', ‖perronIntegrandChi237 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ X / L ^ 2 := by
    intro t ht
    have hLt : ∀ σ ∈ Set.uIcc σ₀ c',
        DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro σ hσ
      rw [Set.uIcc_of_le hσc] at hσ
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      refine LChi3Rect237 (T := T') (c' := c') hc (by linarith : -1 < T') hc0 hZFR hSmall
        ?_ ?_ ?_ ?_
      · rw [← hσdef, hre]
        exact hσ.1
      · rw [hre]
        exact le_trans hσc0 hσ.1
      · rw [hre]
        exact hσ.2
      · rw [him]
        exact le_of_eq ht
    have hpoint : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
        ‖logDeriv (DirichletCharacter.LFunction chi3Dir226) ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ Ch * (Real.log (T + 2)) ^ 2 :=
      fun σ h1 h2 => hT'bound t ht σ h1 h2
    exact (horizontal_integral_bound_chi237 hpoint hX1 hT3 hT'1 ht hc'2 hσhalf hσc
      hLt).trans hHbound
  have htop : (∫ σ in σ₀..c',
      ‖perronIntegrandChi237 X ((σ : ℂ) + (T' : ℂ) * Complex.I)‖) ≤ X / L ^ 2 := by
    have h := hhoriz T' (by rw [abs_of_pos hT'pos])
    simpa using h
  have hbot : (∫ σ in σ₀..c',
      ‖perronIntegrandChi237 X ((σ : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖) ≤ X / L ^ 2 := by
    have h := hhoriz (-T') (by rw [abs_neg, abs_of_pos hT'pos])
    simpa using h
  -- the Perron formula and the rectangle identity
  have hperr := perron_corrected_chi237 (X := X) (T := T') hX3 (by linarith : 2 ≤ T')
  have hperr' : ‖psiChi3_226 X - lamChi237 X / 2
      - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T')..T',
        perronIntegrandChi237 X (((c' : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T') := by
    simpa [hc'def, hLdef] using hperr
  have hedge := norm_perron_edgeChi237 (X := X) (σ₀ := σ₀) (c := c') (T := T')
    hX3 hT'pos hσpos hσlt1 hc'1 hZF
  have hnormsum : ‖psiChi3_226 X - lamChi237 X / 2‖
      ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T')
        + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T')..T',
              ‖perronIntegrandChi237 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c',
              ‖perronIntegrandChi237 X ((σ : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c',
              ‖perronIntegrandChi237 X ((σ : ℂ) + (T' : ℂ) * Complex.I)‖)) := by
    have hsplit : psiChi3_226 X - lamChi237 X / 2
        = (psiChi3_226 X - lamChi237 X / 2
            - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T')..T',
              perronIntegrandChi237 X ((c' : ℂ) + (t : ℂ) * Complex.I)))
          + (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T')..T',
              perronIntegrandChi237 X ((c' : ℂ) + (t : ℂ) * Complex.I)) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add hperr' ?_)
    exact hedge
  -- `‖ψ_χ(X) − χ(X)Λ(X)/2‖ ≤ O(X/log²)`
  have h2 : ‖psiChi3_226 X - lamChi237 X / 2‖
      ≤ 800 * ((X : ℝ) / L ^ 2)
        + (2 * Real.pi)⁻¹ * (Kv * (X : ℝ) / L ^ 2 + 2 * ((X : ℝ) / L ^ 2)) := by
    have hp : 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T') ≤ 800 * ((X : ℝ) / L ^ 2) := by
      have h1 := perron_term_balance199 hX3
      have hle : 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T')
          ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_left (by positivity) (by rw [hTdef]; linarith) hT'1
      have e1 : 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
          = 200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / height199 X := by
        rw [hTdef]
        ring
      have e2 : 800 * ((X : ℝ) / L ^ 2)
          = 800 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by rw [hLdef]
      rw [e1] at hle
      rw [e2]
      exact hle.trans h1
    have hsum : (∫ t in (-T')..T',
          ‖perronIntegrandChi237 X ((σ₀ : ℝ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c', ‖perronIntegrandChi237 X ((σ : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c', ‖perronIntegrandChi237 X ((σ : ℂ) + (T' : ℂ) * Complex.I)‖)
        ≤ Kv * (X : ℝ) / L ^ 2 + X / L ^ 2 + X / L ^ 2 := by
      linarith [hvertKv, htop, hbot]
    have hπ0 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum hπ0
    have heq : (2 * Real.pi)⁻¹ * (Kv * (X : ℝ) / L ^ 2 + X / L ^ 2 + X / L ^ 2)
        = (2 * Real.pi)⁻¹ * (Kv * (X : ℝ) / L ^ 2 + 2 * ((X : ℝ) / L ^ 2)) := by
      ring
    linarith [hnormsum, hp, hmul, heq]
  -- absorb the jump term
  have h1 : ‖psiChi3_226 X‖ ≤
      ‖psiChi3_226 X - lamChi237 X / 2‖ + ‖lamChi237 X / 2‖ := by
    have h := norm_add_le (psiChi3_226 X - lamChi237 X / 2) (lamChi237 X / 2)
    have heq : psiChi3_226 X - lamChi237 X / 2 + lamChi237 X / 2 = psiChi3_226 X := by ring
    rwa [heq] at h
  have hjump : ‖lamChi237 X / 2‖ ≤ (X : ℝ) / L ^ 2 := by
    have h1 : ‖lamChi237 X / 2‖ = ‖lamChi237 X‖ / 2 := by
      rw [norm_div]
      norm_num
    have h2 : ‖lamChi237 X‖ ≤ ArithmeticFunction.vonMangoldt X := norm_lamChi237_le X
    have h3 := hX2 X hX2'
    rw [← hLdef] at h3
    linarith
  calc ‖psiChi3_226 X‖
      ≤ ‖psiChi3_226 X - lamChi237 X / 2‖ + ‖lamChi237 X / 2‖ := h1
    _ ≤ 800 * ((X : ℝ) / L ^ 2)
          + (2 * Real.pi)⁻¹ * (Kv * (X : ℝ) / L ^ 2 + 2 * ((X : ℝ) / L ^ 2))
          + (X : ℝ) / L ^ 2 := by linarith [h2, hjump]
    _ = (801 + (2 * Real.pi)⁻¹ * (Kv + 2)) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        rw [hLdef]
        ring

/-- **`DirichletL3Rate226` from the named inputs of the tree, with the compact
strip discharged:** `ChiVerticalLogDerivBoundCorrected237 Cv` (some `Cv ≥ 0`,
`exists_chiVerticalLogDerivBoundCorrected237`), `SmallStripLChi3ZeroFree237 c0`
(some `c0 > 0`) and the horizontal-edge input `ChiHorizontalEdgeBoundGoodHeight237 Ch`. -/
theorem dirichletL3Rate226_of_chiInputs
    (hH : ∃ Ch : ℝ, ChiHorizontalEdgeBoundGoodHeight237 Ch) :
    (∃ Cv : ℝ, ChiVerticalLogDerivBoundCorrected237 Cv) → DirichletL3Rate226 := by
  rintro ⟨Cv, hV⟩
  obtain ⟨Ch, hH'⟩ := hH
  obtain ⟨c0, hc0, hS⟩ := exists_smallStripLChi3ZeroFree237_zkr237
  exact dirichletL3Rate226_of_inputs hc0 hV hS hH'

end

end ProofGen.Erdos479
