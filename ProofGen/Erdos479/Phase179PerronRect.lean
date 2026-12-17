module

public import ProofGen.Erdos479.Phase178PsiRateSharp

/-!
# Erdős Problem 479: Phase 179 — deriving `PerronRectHyp178`

## Goal

Phase 178 reduced the ψ-rate to four named inputs: `LogDerivBound177`,
`SharpWidth173`, `SmallLogDerivHyp178`, and the contour-assembly identity
`PerronRectHyp178`. This phase formalises the assembly identity (Perron
inversion for `ψ` plus the rectangle shift of `X^s/s·(−ζ'/ζ)(s)`).

## What is delivered

* `perron_corrected179`: the corrected truncated Perron formula for `ψ`,
  `‖(ψ(X) − Λ(X)/2) − (2π)⁻¹∫_{−T}^{T} X^{c+it}/(c+it)·(−ζ'/ζ)(c+it) dt‖
    ≤ 200·X(1+log X)²/T` at `c = 1 + 1/log X` (the Λ-kernel bound is
  Phase 173's `tsum_boundLam173_le`).
* `boundary_inv_rect_general179`: the rectangle boundary integral of
  `1/s` over any rectangle `[a,b] × [−T,T]` with `a < 0 < b` is `2πi`;
  `boundary_inv_shift179`: the same for `1/(s−1)` over `[σ₀,c] × [−T,T]`
  with `σ₀ < 1 < c`.
* `boundary_perronIntegrand179`: the rectangle shift identity
  `bottom − top + i·right − i·left = 2πi·X`
  for the Perron integrand `F = X^s/s·(−ζ'/ζ)`, under the zero-free
  hypothesis on the rectangle and `0 < σ₀ < 1 < c` (proved by
  Cauchy–Goursat for `F − X/(s−1)`; the principal part at `s = 1` is
  removed using `ζ'/ζ = −1/(s−1) + ζ₁'/ζ₁`).
* `perronRectAux179`: `PerronRectHyp178`'s inequality for those `T` with
  `c'/log(T+2) ≤ 1/2` (where `σ₀ ≥ 1/2`, so `SharpWidth173` together
  with `SmallLogDerivHyp178` excludes all zeros of `ζ` in the rectangle),
  **with an extra jump term `Λ(X)/2`** on the right.
* `psiRate_of_sharp179`: the ψ-rate `psiRate173` from
  `SharpWidth173`, `LogDerivBound177`, `SmallLogDerivHyp178` only.

## Honest status

The literal `PerronRectHyp178` (all `T ≥ 2`, no jump term) is not derived:

1. For `c'/log(T+2) > 1/2` the rectangle reaches `Re s < 1/2` with
   `|Im s| ≤ 2`, where `SharpWidth173` says nothing and
   `SmallLogDerivHyp178` does not apply; excluding zeros there is beyond
   Mathlib.
2. The jump term `Λ(X)/2` of the truncated Perron formula is only
   dominated by the edge integrals (it is *not* implied by the Perron
   term alone), so removing it from `perronRectAux179` needs a lower
   bound for `∫ ‖X^s/s·(−ζ'/ζ)‖` along the shifted line.

The ψ-rate only needs the balance height `T = exp(η√log X)`, where
`c'/log(T+2) ≤ 1/2` holds eventually (`exists_height_conditions178`), and
the jump term is absorbed into the rate constant via
`Λ(X) ≤ log X` and `(log X)³ ≤ 2X` eventually. Erdős 479 remains open;
no unconditional rate is claimed.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

/-! ## The Λ-series and its Perron inversion -/

/-- The L-series of the von Mangoldt function converges to `−ζ'/ζ` for
`Re s > 1` (Mathlib's `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`, with
`lamC173` the complexified `Λ`). -/
theorem hasSum_lamC179 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => LSeries.term lamC173 s n) (-(deriv riemannZeta s / riemannZeta s)) := by
  have hsumm : LSeriesSummable lamC173 s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s) hs
  have hhas := hsumm.LSeriesHasSum
  have hL : LSeries lamC173 s = - deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s) hs
  rw [hL] at hhas
  simpa [LSeriesHasSum, neg_div] using hhas

/-- The `n`-th kernel integrand in the series expansion of the Λ Perron
integrand. -/
noncomputable def F179 (X : ℕ) (c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  if n = 0 then 0
  else lamC173 n * ((Complex.ofReal ((X : ℝ) / (n : ℝ)))
    ^ ((c : ℂ) + (t : ℂ) * Complex.I)
    * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)

/-- Pointwise series expansion of the Λ Perron integrand. -/
theorem perronIntegrand_eq_tsum179 {X : ℕ} {c t : ℝ} (hX : 0 < X) (hc : 1 < c) :
    perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I) = ∑' n, F179 X c n t := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hsre : (((c : ℂ) + (t : ℂ) * Complex.I)).re = c := by simp
  have hs1 : ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre] at this
    simp at this
    linarith [hc, this]
  have hsum := hasSum_lamC179 (s := ((c : ℂ) + (t : ℂ) * Complex.I))
    (by rw [hsre]; exact hc)
  have htsum : -(deriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)
        / riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∑' n, LSeries.term lamC173 (((c : ℂ) + (t : ℂ) * Complex.I)) n :=
    hsum.tsum_eq.symm
  rw [perronIntegrand178, htsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F179]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn]
    have hXcast : ((X : ℂ)) = (((X : ℝ) : ℂ)) := by push_cast; ring
    have hncast : ((n : ℂ)) = (((n : ℝ) : ℂ)) := by push_cast; ring
    rw [hXcast, hncast]
    have hdiv : (((X : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        = ((Complex.ofReal ((X : ℝ) / (n : ℝ))))
          ^ ((c : ℂ) + (t : ℂ) * Complex.I) :=
      ofReal_cpow_div163 hXpos hnpos _
    have heq : (((X : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          / ((c : ℂ) + (t : ℂ) * Complex.I)
          * (lamC173 n / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I))
        = lamC173 n * (((((X : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            / (((n : ℝ) : ℂ)) ^ ((c : ℂ) + (t : ℂ) * Complex.I))
          * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [heq, hdiv]
    simp [F179, hn]

/-- Continuity of `F179 X c n` in `t`. -/
theorem continuous_F179 {X : ℕ} {c : ℝ} (hX : 0 < X) (hc : 0 < c) (n : ℕ) :
    Continuous (F179 X c n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have heq0 : F179 X c 0 = (fun _ : ℝ => (0 : ℂ)) := by
      funext t
      simp [F179]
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
    have heq : F179 X c n
        = (fun t : ℝ => lamC173 n * ((Complex.ofReal ((X : ℝ) / (n : ℝ)))
          ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹)) := by
      funext t
      simp [F179, hn]
    rw [heq]
    exact continuous_const.mul hcont

/-- Integrability of `F179` on the segment. -/
theorem integrable_F179 {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 0 < c) (n : ℕ) :
    MeasureTheory.Integrable (F179 X c n)
      (MeasureTheory.volume.restrict (Set.Ioc (-T) T)) := by
  exact ((continuous_F179 hX hc n).integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

/-- Bound for `∫ ‖F179‖`; the dominating series is `Σ Λ(n)·n^{−c}`. -/
theorem integral_norm_F179_le {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 1 < c)
    (hT : 0 < T) (n : ℕ) :
    ∫ t, ‖F179 X c n t‖
        ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T))
      ≤ (2 * T) * (((X : ℝ) ^ c / c)
          * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c))⁻¹)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hcpos : 0 < c := by linarith [hc]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F179, Real.zero_rpow hcpos.ne']
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hBnn : (0 : ℝ) ≤ ((X : ℝ) ^ c / c)
        * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c))⁻¹) := by
      have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      positivity
    have hpt : ∀ t ∈ Set.Icc (-T) T, ‖F179 X c n t‖
        ≤ ((X : ℝ) ^ c / c) * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c))⁻¹) := by
      intro t _
      have hF : F179 X c n t
          = lamC173 n * ((Complex.ofReal ((X : ℝ) / (n : ℝ)))
            ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
        simp [F179, hn]
      rw [hF, norm_mul, norm_mul, norm_lamC173]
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
      calc ArithmeticFunction.vonMangoldt n
            * (‖(Complex.ofReal ((X : ℝ) / (n : ℝ)))
              ^ ((c : ℂ) + (t : ℂ) * Complex.I)‖
            * ‖(((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖)
          ≤ ArithmeticFunction.vonMangoldt n * (((X : ℝ) / (n : ℝ)) ^ c * c⁻¹) := by
            rw [hpow]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinvle
                (Real.rpow_nonneg (div_pos hXpos hnpos).le _))
              ArithmeticFunction.vonMangoldt_nonneg
        _ = ((X : ℝ) ^ c / c)
              * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c))⁻¹) := by
            rw [hAeq]
            ring
    have hint_norm : IntervalIntegrable (fun t => ‖F179 X c n t‖)
        MeasureTheory.volume (-T) T :=
      ((continuous_F179 hX hcpos n).norm).intervalIntegrable _ _
    have hint_const : IntervalIntegrable
        (fun _ : ℝ => ((X : ℝ) ^ c / c)
          * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c))⁻¹))
        MeasureTheory.volume (-T) T :=
      continuous_const.intervalIntegrable _ _
    have hle_interval : (∫ t in (-T)..T, ‖F179 X c n t‖)
        ≤ ∫ _t in (-T)..T,
          ((X : ℝ) ^ c / c) * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c))⁻¹) :=
      intervalIntegral.integral_mono_on (by linarith [hT.le]) hint_norm hint_const hpt
    have hconst_int : (∫ _t in (-T)..T,
          ((X : ℝ) ^ c / c) * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c))⁻¹))
        = (2 * T) * (((X : ℝ) ^ c / c)
            * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c))⁻¹)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hIoc : (∫ t, ‖F179 X c n t‖
          ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T)))
        = ∫ t in (-T)..T, ‖F179 X c n t‖ :=
      (intervalIntegral.integral_of_le (by linarith [hT.le])).symm
    rw [hIoc]
    exact hle_interval.trans_eq hconst_int

/-- Summability of the dominating bounds in the interchange. -/
theorem summable_integral_norm_F179 {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 1 < c)
    (hT : 0 < T) :
    Summable (fun n => ∫ t, ‖F179 X c n t‖
      ∂(MeasureTheory.volume.restrict (Set.Ioc (-T) T))) := by
  have hsumm : Summable (fun n : ℕ => (2 * T)
      * ((X : ℝ) ^ c / c * (ArithmeticFunction.vonMangoldt n * (((n : ℝ) ^ c))⁻¹))) := by
    have h := (summable_lam_div_rpow173 hc).mul_left ((2 * T) * ((X : ℝ) ^ c / c))
    refine h.congr (fun n => ?_)
    ring
  refine hsumm.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg (fun t => norm_nonneg _))
    (fun n => integral_norm_F179_le hX hc hT n)

/-- **Integral–series interchange for Λ:** the Perron integral equals
`∑' n, Λ(n)·K_T(X/n)`. -/
theorem perron_integral_eq_tsum179 {X : ℕ} {c T : ℝ} (hX : 0 < X) (hc : 1 < c)
    (hT : 0 < T) :
    (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
        * (∫ t in (-T)..T, perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∑' n, lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hcpos : 0 < c := by linarith [hc]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (-T) T)) (F := F179 X c)
    (fun n => integrable_F179 hX hcpos n)
    (summable_integral_norm_F179 hX hc hT)
  have hIntEq : (∫ t in (-T)..T, perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I))
      = ∫ t in (-T)..T, ∑' n, F179 X c n t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    exact perronIntegrand_eq_tsum179 hX hc
  have hswap_interval : (∫ t in (-T)..T, ∑' n, F179 X c n t)
      = ∑' n, ∫ t in (-T)..T, F179 X c n t := by
    rw [intervalIntegral.integral_of_le (by linarith [hT.le] : (-T) ≤ T), ← hswap]
    apply tsum_congr
    intro n
    exact (intervalIntegral.integral_of_le (by linarith [hT.le] : (-T) ≤ T)).symm
  rw [hIntEq, hswap_interval, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [F179, lamC173_zero]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hFint : (∫ t in (-T)..T, F179 X c n t)
        = lamC173 n * ∫ t in (-T)..T,
          ((Complex.ofReal ((X : ℝ) / (n : ℝ))) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            * (((c : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      simp [F179, hn]
    rw [hFint, kernel163]
    ring

/-- **Corrected truncated Perron formula for `ψ`** (main term
`ψ(X) − Λ(X)/2`, the `1/2` being the jump contribution at `n = X`):
for `X ≥ 3`, `T ≥ 2`, `c = 1+1/log X`,
`‖(ψ(X) − Λ(X)/2) − (2π)⁻¹∫_{−T}^{T} X^{c+it}/(c+it)·(−ζ'/ζ)(c+it) dt‖
  ≤ 200·X(1+log X)²/T`. -/
theorem perron_corrected179 {X : ℕ} {T : ℝ} (hX : 3 ≤ X) (hT : 2 ≤ T) :
    ‖(((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
      - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
        perronIntegrand178 X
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
  have hinterchange := perron_integral_eq_tsum179 (c := c) hXpos hc1 hTpos
  have htarget_tsum := tsum_targetLam173 (X := X) (by omega)
  have herr_norm_summable :
      Summable (fun n => ‖lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
        - targetLam173 X n‖) :=
    (summable_boundLam173 hX hc1 hTpos).of_nonneg_of_le
      (fun n => norm_nonneg _)
      (fun n => norm_lamErr173_le hX hc1 hc2 hT n)
  have herr_summable :
      Summable (fun n => lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
        - targetLam173 X n) :=
    herr_norm_summable.of_norm
  have hlamK_summable :
      Summable (fun n => lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T) := by
    have h := herr_summable.add (summable_targetLam173 X)
    refine h.congr (fun n => ?_)
    simp
  have hdiff_tsum :
      (∑' n, (lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLam173 X n))
        = (∑' n, lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T)
          - (∑' n, targetLam173 X n) :=
    hlamK_summable.tsum_sub (summable_targetLam173 X)
  have heqnorm : ‖(((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
        - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t in (-T)..T,
          perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I))‖
      = ‖∑' n, (lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
          - targetLam173 X n)‖ := by
    rw [← htarget_tsum, hinterchange]
    have hneg : (∑' n, targetLam173 X n)
          - (∑' n, lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T)
        = -(∑' n, (lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T
            - targetLam173 X n)) := by
      rw [hdiff_tsum]
      ring
    rw [hneg, norm_neg]
  rw [heqnorm]
  calc ‖∑' n, (lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLam173 X n)‖
      ≤ ∑' n, ‖lamC173 n * kernel163 ((X : ℝ) / (n : ℝ)) c T - targetLam173 X n‖ :=
        norm_tsum_le_tsum_norm herr_norm_summable
    _ ≤ ∑' n, boundLam173 X c T n :=
        herr_norm_summable.tsum_le_tsum
          (fun n => norm_lamErr173_le hX hc1 hc2 hT n)
          (summable_boundLam173 hX hc1 hTpos)
    _ ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T) := by
        have h := tsum_boundLam173_le hX hT
        rw [← hcdef] at h
        exact h

/-! ## The rectangle boundary integral of `1/s` (general rectangle) -/

/-- **Rectangle boundary integral of `1/s`** for an arbitrary rectangle
`[a,b] × [−T,T]` containing `0` in its interior (`a < 0 < b`): the integral is
`2πi`. Generalizes Phase 163's `boundary_inv_rect163` (the symmetric case
`a = −c`, `b = c`) using the general antiderivative integrals. -/
theorem boundary_inv_rect_general179 {a b T : ℝ} (ha : a < 0) (hb : 0 < b)
    (hT : 0 < T) :
    (∫ σ in a..b, (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))⁻¹)
      - (∫ σ in a..b, (((σ : ℂ) + (T : ℂ) * Complex.I))⁻¹)
      + Complex.I * (∫ t in (-T)..T, (((b : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      - Complex.I * (∫ t in (-T)..T, ((((a : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  have hbot := integral_inv_horizontal163 (a := a) (b := b) (T := -T)
    (neg_ne_zero.mpr hT.ne')
  have htop := integral_inv_horizontal163 (a := a) (b := b) (T := T) hT.ne'
  have hright := integral_inv_vertical_general163 (a := b) (T := T) hb.ne'
  have hleft := integral_inv_vertical_general163 (a := a) (T := T) ha.ne
  have harc_b : Real.arctan (b / T) + Real.arctan (T / b) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (show (0 : ℝ) < b / T by positivity)
    rw [inv_div] at h
    linarith
  have harc_a : Real.arctan (a / T) + Real.arctan (T / a) = -(Real.pi / 2) := by
    have h := Real.arctan_inv_of_neg
      (show a / T < 0 by exact div_neg_of_neg_of_pos ha hT)
    rw [inv_div] at h
    linarith
  have hcast_b : ((Real.arctan (b / T) : ℝ) : ℂ) + ((Real.arctan (T / b) : ℝ) : ℂ)
      = ((Real.pi : ℝ) : ℂ) / 2 := by
    exact_mod_cast harc_b
  have hcast_a : ((Real.arctan (a / T) : ℝ) : ℂ) + ((Real.arctan (T / a) : ℝ) : ℂ)
      = -(((Real.pi : ℝ) : ℂ) / 2) := by
    exact_mod_cast harc_a
  rw [hbot, htop, hright, hleft]
  simp only [neg_sq, div_neg, Real.arctan_neg]
  push_cast
  linear_combination 2 * Complex.I * hcast_b - 2 * Complex.I * hcast_a

/-- **Shifted rectangle boundary integral:** for a rectangle
`[σ₀,c] × [−T,T]` with `σ₀ < 1 < c`, the boundary integral of `1/(s−1)` is
`2πi`. This is `boundary_inv_rect_general179` for the shifted rectangle
`[σ₀−1, c−1] × [−T,T]`. -/
theorem boundary_inv_shift179 {σ₀ c T : ℝ} (hσ₀ : σ₀ < 1) (hc : 1 < c)
    (hT : 0 < T) :
    (∫ σ in σ₀..c, ((((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) - 1)⁻¹)
      - (∫ σ in σ₀..c, ((((σ : ℂ) + (T : ℂ) * Complex.I)) - 1)⁻¹)
      + Complex.I * (∫ t in (-T)..T, ((((c : ℂ) + (t : ℂ) * Complex.I)) - 1)⁻¹)
      - Complex.I * (∫ t in (-T)..T, ((((σ₀ : ℂ) + (t : ℂ) * Complex.I)) - 1)⁻¹)
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  have hsub : ∀ t : ℝ, (∫ σ in σ₀..c, (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)⁻¹)
      = ∫ u in σ₀ - 1..c - 1, (((u : ℂ) + (t : ℂ) * Complex.I))⁻¹ := by
    intro t
    rw [← intervalIntegral.integral_comp_sub_right (a := σ₀) (b := c)
      (f := fun u : ℝ => (((u : ℂ) + (t : ℂ) * Complex.I))⁻¹) (d := 1)]
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    ring
  have hv : ∀ a : ℝ, (∫ t in (-T)..T, ((((a : ℂ) + (t : ℂ) * Complex.I)) - 1)⁻¹)
      = ∫ t in (-T)..T, ((((a - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹ := by
    intro a
    apply intervalIntegral.integral_congr
    intro t _
    push_cast
    ring
  have h := boundary_inv_rect_general179 (a := σ₀ - 1) (b := c - 1) (T := T)
    (by linarith) (by linarith) hT
  rw [← hsub (-T), ← hsub T, ← hv c, ← hv σ₀] at h
  exact h

/-! ## The Perron integrand with the pole at `s = 1` removed -/

/-- The Perron integrand `X^s/s·(−ζ'/ζ)(s)` with the principal part `X/(s−1)`
at the pole `s = 1` removed: at `s = 1` it is set to the continuous limit
`X·(d/ds[X^s/s] − ζ₁'/ζ₁)(1)`, where `ζ₁` is Mathlib's completed-zeta
numerator (`riemannZeta = (s−1)⁻¹·ζ₁`). -/
noncomputable def G179 (X : ℕ) (s : ℂ) : ℂ :=
  if s = 1 then deriv (fun u : ℂ => (X : ℂ) ^ u / u) 1
      - (X : ℂ) * (deriv riemannZeta₁ 1 / riemannZeta₁ 1)
  else perronIntegrand178 X s - (X : ℂ) * (s - 1)⁻¹

theorem G179_of_ne {X : ℕ} {s : ℂ} (hs : s ≠ 1) :
    G179 X s = perronIntegrand178 X s - (X : ℂ) * (s - 1)⁻¹ := by
  simp [G179, hs]

/-- Continuity of the Perron integrand away from `0`, `1`, and the zeros of `ζ`. -/
theorem continuousAt_perronIntegrand178 {X : ℕ} {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) : ContinuousAt (perronIntegrand178 X) s := by
  have hpow : ContinuousAt (fun z : ℂ => (X : ℂ) ^ z) s :=
    continuousAt_const_cpow' hs0
  have hlog : ContinuousAt (fun z => deriv riemannZeta z / riemannZeta z) s :=
    continuousAt_logDeriv_zeta178 hs1 hζ
  have h : ContinuousAt
      (fun z : ℂ => (X : ℂ) ^ z / z * (-(deriv riemannZeta z / riemannZeta z))) s :=
    (hpow.div continuousAt_id hs0).mul hlog.neg
  exact h

theorem continuousAt_G179_of_ne {X : ℕ} {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) : ContinuousAt (G179 X) s := by
  have hF := continuousAt_perronIntegrand178 (X := X) hs0 hs1 hζ
  have hP : ContinuousAt (fun z : ℂ => (X : ℂ) * (z - 1)⁻¹) s :=
    continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs1))
  have heq : G179 X =ᶠ[𝓝 s]
      (fun z : ℂ => perronIntegrand178 X z - (X : ℂ) * (z - 1)⁻¹) := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact G179_of_ne hz
  exact (hF.sub hP).congr heq.symm

theorem differentiableAt_G179_of_ne {X : ℕ} {s : ℂ} (hX : X ≠ 0) (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) : DifferentiableAt ℂ (G179 X) s := by
  have hXne : (X : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
    exact_mod_cast this.ne'
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl hXne)
  have hζan : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs1)
  have hlogd : DifferentiableAt ℂ (fun z => deriv riemannZeta z / riemannZeta z) s :=
    (hζan.deriv.div hζan hζ).differentiableAt
  have hF : DifferentiableAt ℂ (perronIntegrand178 X) s := by
    have h : DifferentiableAt ℂ
        (fun z : ℂ => (X : ℂ) ^ z / z * (-(deriv riemannZeta z / riemannZeta z))) s :=
      (hpow.div differentiableAt_id hs0).mul hlogd.neg
    exact h
  have hP : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) * (z - 1)⁻¹) s :=
    (differentiableAt_const (X : ℂ)).mul
      ((differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hs1))
  have heq : G179 X =ᶠ[𝓝 s]
      (fun z : ℂ => perronIntegrand178 X z - (X : ℂ) * (z - 1)⁻¹) := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact G179_of_ne hz
  exact (hF.sub hP).congr_of_eventuallyEq heq

/-- Continuity of `G179` at the removed pole `s = 1` (where the completed-zeta
identity `ζ'/ζ = −1/(s−1) + ζ₁'/ζ₁` removes the singularity). -/
theorem continuousAt_G179_one {X : ℕ} (hX : X ≠ 0) : ContinuousAt (G179 X) 1 := by
  have hXne : (X : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
    exact_mod_cast this.ne'
  have hh : DifferentiableAt ℂ (fun u : ℂ => (X : ℂ) ^ u / u) 1 :=
    (differentiableAt_id.const_cpow (Or.inl hXne)).div differentiableAt_id one_ne_zero
  have hζ1 : riemannZeta₁ 1 ≠ 0 := by simp [riemannZeta₁]
  have hζ1d : DifferentiableAt ℂ (fun s => deriv riemannZeta₁ s / riemannZeta₁ s) 1 :=
    (differentiable_riemannZeta₁.deriv.differentiableAt).div
      differentiable_riemannZeta₁.differentiableAt hζ1
  have hφ : ContinuousAt (fun s : ℂ =>
      (((X : ℂ) ^ s / s) * (-(deriv riemannZeta₁ s / riemannZeta₁ s))
        + dslope (fun u : ℂ => (X : ℂ) ^ u / u) 1 s)) 1 :=
    (((differentiableAt_id.const_cpow (Or.inl hXne)).div
        differentiableAt_id one_ne_zero).continuousAt.mul hζ1d.continuousAt.neg).add
      (continuousAt_dslope_same.mpr hh)
  have hG1 : G179 X 1 = (fun s : ℂ =>
      (((X : ℂ) ^ s / s) * (-(deriv riemannZeta₁ s / riemannZeta₁ s))
        + dslope (fun u : ℂ => (X : ℂ) ^ u / u) 1 s)) 1 := by
    simp only [G179, ite_true, dslope_same]
    rw [Complex.cpow_one]
    ring
  have h1 : ∀ᶠ s : ℂ in 𝓝 1, s ≠ 1 →
      deriv riemannZeta s / riemannZeta s
        = - (s - 1)⁻¹ + deriv riemannZeta₁ s / riemannZeta₁ s := by
    have h := log_deriv_riemannZeta_eq_neg_inv_sub_add
    rwa [eventually_nhdsWithin_iff] at h
  have heq : G179 X =ᶠ[𝓝 1] (fun s : ℂ =>
      (((X : ℂ) ^ s / s) * (-(deriv riemannZeta₁ s / riemannZeta₁ s))
        + dslope (fun u : ℂ => (X : ℂ) ^ u / u) 1 s)) := by
    filter_upwards [h1] with s hs
    by_cases hsne : s = 1
    · subst hsne
      exact hG1
    · rw [G179, ite_eq_right hsne, dslope_of_ne _ hsne, slope_def_field]
      have hζid := hs hsne
      rw [perronIntegrand178, hζid, Complex.cpow_one]
      ring
  have h := hφ.congr' heq.symm
  rwa [← hG1] at h

/-- Continuity of `G179` on a closed rectangle avoiding the zeros of `ζ` and
lying in `Re > 0`. -/
theorem continuousOn_G179 {X : ℕ} {σ₀ c T : ℝ} (hX : X ≠ 0) (hσ₀ : 0 < σ₀)
    (hσ₀1 : σ₀ < 1) (hc : 1 < c) (hT : 0 < T)
    (hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ 1 → riemannZeta s ≠ 0) :
    ContinuousOn (G179 X)
      {s : ℂ | s.re ∈ Set.uIcc σ₀ c ∧ s.im ∈ Set.uIcc (-T) T} := by
  intro s hs
  rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hs
  rw [Set.uIcc_of_le (by linarith : (-T) ≤ T)] at hs
  obtain ⟨h1, h2⟩ := hs
  have hsen : |s.im| ≤ T := abs_le.mpr ⟨h2.1, h2.2⟩
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
    linarith [h1.1, hσ₀]
  by_cases hs1 : s = 1
  · subst hs1
    exact (continuousAt_G179_one hX).continuousWithinAt
  · exact (continuousAt_G179_of_ne hs0 hs1 (hZF s h1.1 h1.2 hsen hs1)).continuousWithinAt

/-- Splitting an edge integral of `G179` into the Perron integrand minus the
principal part `X/(s−1)`. -/
theorem integral_G179_edge {X : ℕ} {a b : ℝ} {p : ℝ → ℂ}
    (hp : Continuous p) (hp0 : ∀ u, p u ≠ 0) (hp1 : ∀ u, p u ≠ 1)
    (hζ : ∀ u ∈ Set.uIcc a b, riemannZeta (p u) ≠ 0) :
    (∫ u in a..b, G179 X (p u))
      = (∫ u in a..b, perronIntegrand178 X (p u))
        - (X : ℂ) * (∫ u in a..b, (p u - 1)⁻¹) := by
  have hF : ContinuousOn (fun u => perronIntegrand178 X (p u)) (Set.uIcc a b) := by
    intro u hu
    exact ((continuousAt_perronIntegrand178 (hp0 u) (hp1 u) (hζ u hu)).comp
      hp.continuousAt).continuousWithinAt
  have hP : ContinuousOn (fun u => (X : ℂ) * (p u - 1)⁻¹) (Set.uIcc a b) :=
    (continuous_const.mul ((hp.sub continuous_const).inv₀
      (fun u => sub_ne_zero.mpr (hp1 u)))).continuousOn
  have heq : (∫ u in a..b, G179 X (p u))
      = ∫ u in a..b, (perronIntegrand178 X (p u) - (X : ℂ) * (p u - 1)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro u _
    exact G179_of_ne (hp1 u)
  rw [heq, intervalIntegral.integral_sub hF.intervalIntegrable hP.intervalIntegrable,
    intervalIntegral.integral_const_mul]

/-- **Rectangle shift identity for the Perron integrand.** For `0 < σ₀ < 1 < c`,
`T > 0`, and `ζ` nonzero on the closed rectangle `[σ₀,c] × [−T,T]` except at
`s = 1`, the right-edge integral equals `2πi·X` plus the left and horizontal
edge integrals:
`bottom − top + i·right − i·left = 2πi·X`. -/
theorem boundary_perronIntegrand179 {X : ℕ} {σ₀ c T : ℝ} (hX : 3 ≤ X)
    (hT : 0 < T) (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ < 1) (hc : 1 < c)
    (hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ 1 →
      riemannZeta s ≠ 0) :
    (∫ σ in σ₀..c, perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ σ in σ₀..c, perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I))
      + Complex.I *
        (∫ t in (-T)..T, perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I))
      - Complex.I *
        (∫ t in (-T)..T, perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (X : ℂ) := by
  have hX0 : X ≠ 0 := by omega
  set z : ℂ := (σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I with hzdef
  set w : ℂ := (c : ℂ) + (T : ℂ) * Complex.I with hwdef
  have hzre : z.re = σ₀ := by simp [hzdef]
  have hwre : w.re = c := by simp [hwdef]
  have hzim : z.im = -T := by simp [hzdef]
  have hwim : w.im = T := by simp [hwdef]
  have hcont : ContinuousOn (G179 X)
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rw [hzre, hwre, hzim, hwim]
    exact continuousOn_G179 hX0 hσ₀ hσ₀1 hc hT hZF
  have hdiff : ∀ x ∈ Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Set.Ioo (min z.im w.im) (max z.im w.im) \ {1}, DifferentiableAt ℂ (G179 X) x := by
    intro x hx
    rw [Set.mem_sdiff, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo,
      Set.mem_singleton_iff] at hx
    have hmin1 : min z.re w.re = σ₀ := by
      rw [hzre, hwre, min_def, ite_eq_left (by linarith)]
    have hmax1 : max z.re w.re = c := by
      rw [hzre, hwre, max_def, ite_eq_left (by linarith)]
    have hmin2 : min z.im w.im = -T := by
      rw [hzim, hwim, min_def, ite_eq_left (by linarith)]
    have hmax2 : max z.im w.im = T := by
      rw [hzim, hwim, max_def, ite_eq_left (by linarith)]
    rw [hmin1, hmax1, hmin2, hmax2] at hx
    obtain ⟨⟨⟨hxr1, hxr2⟩, hxim1, hxim2⟩, hxne1⟩ := hx
    have hx0 : x ≠ 0 := by
      intro h
      rw [h] at hxr1
      simp at hxr1
      linarith
    exact differentiableAt_G179_of_ne hX0 hx0 hxne1
      (hZF x hxr1.le hxr2.le (abs_le.mpr ⟨hxim1.le, hxim2.le⟩) hxne1)
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (G179 X) z w {1} (Set.countable_singleton 1) hcont hdiff
  simp only [hzre, hwre, hzim, hwim, smul_eq_mul] at hrect
  -- edge rewrites
  have hbot := integral_G179_edge (X := X) (a := σ₀) (b := c)
    (p := fun u : ℝ => (u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
    (by fun_prop)
    (fun u h => by
      have him := congrArg Complex.im h
      simp at him
      linarith [hT])
    (fun u h => by
      have him := congrArg Complex.im h
      simp at him
      linarith [hT])
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hu
      exact hZF _ (by simpa using hu.1) (by simpa using hu.2)
        (by simp [abs_of_pos hT]) (by
          intro h
          have him := congrArg Complex.im h
          simp at him
          linarith [hT]))
  have htop := integral_G179_edge (X := X) (a := σ₀) (b := c)
    (p := fun u : ℝ => (u : ℂ) + (T : ℂ) * Complex.I)
    (by fun_prop)
    (fun u h => by
      have him := congrArg Complex.im h
      simp at him
      linarith [hT])
    (fun u h => by
      have him := congrArg Complex.im h
      simp at him
      linarith [hT])
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hu
      exact hZF _ (by simpa using hu.1) (by simpa using hu.2)
        (by simp [abs_of_pos hT]) (by
          intro h
          have him := congrArg Complex.im h
          simp at him
          linarith [hT]))
  have hright := integral_G179_edge (X := X) (a := -T) (b := T)
    (p := fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I)
    (by fun_prop)
    (fun u h => by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hc])
    (fun u h => by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hc])
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : (-T) ≤ T)] at hu
      exact hZF _ (by simpa using hσ₀1.le.trans hc.le) (by simp) (by
        rw [show ((c : ℂ) + (u : ℂ) * Complex.I).im = u from by simp]
        exact abs_le.mpr ⟨hu.1, hu.2⟩) (by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith [hc]))
  have hleft := integral_G179_edge (X := X) (a := -T) (b := T)
    (p := fun u : ℝ => (σ₀ : ℂ) + (u : ℂ) * Complex.I)
    (by fun_prop)
    (fun u h => by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hσ₀])
    (fun u h => by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hσ₀1])
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : (-T) ≤ T)] at hu
      exact hZF _ (by simp) (by simpa using hσ₀1.le.trans hc.le) (by
        rw [show ((σ₀ : ℂ) + (u : ℂ) * Complex.I).im = u from by simp]
        exact abs_le.mpr ⟨hu.1, hu.2⟩) (by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith [hσ₀1]))
  have hBin := boundary_inv_shift179 hσ₀1 hc hT
  rw [hbot, htop, hright, hleft] at hrect
  have hfin : (∫ σ in σ₀..c,
        perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ σ in σ₀..c, perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I))
      + Complex.I *
        (∫ t in (-T)..T, perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I))
      - Complex.I *
        (∫ t in (-T)..T, perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * (X : ℂ) := by
    linear_combination hrect + (X : ℂ) * hBin
  exact hfin

/-! ## From the rectangle identity to the norm bound -/

/-- **Norm form of the rectangle identity.** The right-edge Perron integral
(over `Re = c`) satisfies
`‖(2π)⁻¹·∫_{c−iT}^{c+iT} F − X‖ ≤ (2π)⁻¹·(∫_vertical + ∫_bottom + ∫_top ‖F‖)`. -/
theorem norm_perron_edge179 {X : ℕ} {σ₀ c T : ℝ} (hX : 3 ≤ X)
    (hT : 0 < T) (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ < 1) (hc : 1 < c)
    (hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ 1 →
      riemannZeta s ≠ 0) :
    ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (∫ t in (-T)..T, perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I))
      - (X : ℂ)‖
      ≤ ((2 * Real.pi)⁻¹) *
        ((∫ t in (-T)..T,
            ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c,
            ‖perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c,
            ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := by
  set B : ℂ := ∫ σ in σ₀..c,
    perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) with hB
  set Tp : ℂ := ∫ σ in σ₀..c,
    perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I) with hTp
  set R : ℂ := ∫ t in (-T)..T,
    perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I) with hR
  set L : ℂ := ∫ t in (-T)..T,
    perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I) with hL
  have hrect := boundary_perronIntegrand179 hX hT hσ₀ hσ₀1 hc hZF
  rw [← hB, ← hTp, ← hR, ← hL] at hrect
  have hIsq : Complex.I ^ 2 = -1 := by
    rw [pow_two, Complex.I_mul_I]
  have hEq : R - (X : ℂ) * (((2 * Real.pi : ℝ) : ℂ))
      = L + Complex.I * (B - Tp) := by
    linear_combination -Complex.I * hrect
      + (R - (X : ℂ) * (((2 * Real.pi : ℝ) : ℂ)) - L) * hIsq
  have hfac : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    push_cast
    field_simp [Real.pi_pos.ne']
  have heq2 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * R - (X : ℂ)
      = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (L + Complex.I * (B - Tp)) := by
    rw [← hEq]
    linear_combination ((X : ℂ)) * hfac
  rw [heq2]
  have hstep : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (L + Complex.I * (B - Tp))‖
      ≤ ((2 * Real.pi)⁻¹) * (‖L‖ + ‖B‖ + ‖Tp‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖L + Complex.I * (B - Tp)‖ ≤ ‖L‖ + ‖Complex.I * (B - Tp)‖ := norm_add_le _ _
      _ = ‖L‖ + ‖B - Tp‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ ‖L‖ + (‖B‖ + ‖Tp‖) := by linarith [norm_sub_le B Tp]
      _ = ‖L‖ + ‖B‖ + ‖Tp‖ := by ring
  refine hstep.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hLb : ‖L‖ ≤ ∫ t in (-T)..T,
      ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith : (-T) ≤ T)
  have hBb : ‖B‖ ≤ ∫ σ in σ₀..c,
      ‖perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith : σ₀ ≤ c)
  have hTpb : ‖Tp‖ ≤ ∫ σ in σ₀..c,
      ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith : σ₀ ≤ c)
  linarith [hLb, hBb, hTpb]

/-- **`PerronRectHyp178` up to the jump correction and for `δ ≤ 1/2`.** Under
`SharpWidth173` and `SmallLogDerivHyp178`, for `X ≥ 3`, `T ≥ 2` and
`c'/log(T+2) ≤ 1/2` (so `σ₀ ≥ 1/2` and the zero-free inputs cover the whole
rectangle),
`|ψ(X) − X| ≤ 200·X(1+log X)²/T + Λ(X)/2
  + (2π)⁻¹(∫_vertical + ∫_top + ∫_bottom ‖X^s/s·(−ζ'/ζ)(s)‖)`.
Compared with `PerronRectHyp178` there is the extra jump term `Λ(X)/2`: the
truncated Perron formula for `ψ` has main term `ψ(X) − Λ(X)/2`, and the
`Λ(X)/2` difference is absorbed by the vertical-edge integral for large `T`
(not formalized here); it is absorbed by the rate constant at the end. -/
theorem perronRectAux179 {c' Cpp Bs : ℝ} (hZFR : SharpWidth173 c')
    (hSmall : SmallLogDerivHyp178 Cpp Bs) :
    ∀ (X : ℕ) (T : ℝ), 3 ≤ X → 2 ≤ T → c' / Real.log (T + 2) ≤ 1 / 2 →
      |psiNat173 X - (X : ℝ)| ≤
        200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T
        + ArithmeticFunction.vonMangoldt X / 2
        + (2 * Real.pi)⁻¹ *
            ((∫ t in (-T)..T,
                ‖perronIntegrand178 X ((sharpSigma178 c' T : ℝ) + (t : ℂ) * Complex.I)‖)
            + (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
                ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
            + (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
                ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖)) := by
  intro X T hX hT hδ
  set c : ℝ := 1 + 1 / Real.log (X : ℝ) with hcdef
  set σ₀ : ℝ := sharpSigma178 c' T with hσ₀def
  have hc'pos : 0 < c' := hZFR.1
  have hT2 : -1 < T := by linarith
  have hTpos : 0 < T := by linarith
  have hδ1 : c' / Real.log (T + 2) < 1 := by linarith
  have hσ₀pos : 0 < σ₀ := by
    rw [hσ₀def]
    exact sharpSigma178_pos hδ1
  have hσ₀half : 1 / 2 ≤ σ₀ := by
    rw [hσ₀def]
    exact half_le_sharpSigma178 hδ
  have hσ₀lt1 : σ₀ < 1 := by
    rw [hσ₀def]
    exact sharpSigma178_lt_one hc'pos hT2
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hLpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hXposR]
    have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hc1 : 1 < c := by
    rw [hcdef]
    have h : (0 : ℝ) < 1 / Real.log (X : ℝ) := by positivity
    linarith
  have hc2 : c ≤ 2 := by
    rw [hcdef]
    have h1log : (1 : ℝ) / Real.log (X : ℝ) ≤ 1 := by
      rw [div_le_one hLpos]
      exact hL1
    linarith
  have hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ 1 →
      riemannZeta s ≠ 0 := by
    intro s h1 h2 h3 h4
    by_cases h5 : |s.im| ≤ 2
    · exact (hSmall.2.2 s h5 h4 (le_trans hσ₀half h1) (le_trans h2 hc2)).1
    · apply hZFR.2 s (le_of_not_ge h5)
      have hlog : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
        Real.log_le_log (by positivity) (by linarith [abs_le.mp h3])
      have hdiv : c' / Real.log (T + 2) ≤ c' / Real.log (|s.im| + 2) :=
        div_le_div_of_nonneg_left hc'pos.le (Real.log_pos (by linarith)) hlog
      have hσeq : σ₀ = 1 - c' / Real.log (T + 2) := by
        rw [hσ₀def]
        rfl
      linarith
  have hperr := perron_corrected179 (X := X) (T := T) hX hT
  rw [← hcdef] at hperr
  have hedge := norm_perron_edge179 (X := X) (σ₀ := σ₀) (c := c) (T := T)
    hX hTpos hσ₀pos hσ₀lt1 hc1 hZF
  have hbot_eq : (∫ σ in σ₀..c,
        ‖perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
      = ∫ σ in σ₀..c,
        ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖ := by
    apply intervalIntegral.integral_congr
    intro σ _
    have harg : ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        = ((σ : ℂ) - (T : ℂ) * Complex.I) := by
      push_cast
      ring
    exact congrArg (fun z => ‖perronIntegrand178 X z‖) harg
  have hedge' : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (∫ t in (-T)..T, perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I))
      - (X : ℂ)‖
      ≤ ((2 * Real.pi)⁻¹) *
        ((∫ t in (-T)..T,
            ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c,
            ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
        + (∫ σ in σ₀..c,
            ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖)) := by
    calc ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          (∫ t in (-T)..T, perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I))
        - (X : ℂ)‖
        ≤ ((2 * Real.pi)⁻¹) *
          ((∫ t in (-T)..T,
              ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)) := hedge
      _ = ((2 * Real.pi)⁻¹) *
          ((∫ t in (-T)..T,
              ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖)) := by
        rw [hbot_eq]
        ring
  have hnormsum : ‖((((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
        - (X : ℂ))‖
      ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
        + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T)..T,
              ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖)) := by
    have hsplit : ((((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
          - (X : ℂ))
        = ((((psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 : ℝ)) : ℂ)
            - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              (∫ t in (-T)..T, perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I)))
          + ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              (∫ t in (-T)..T, perronIntegrand178 X ((c : ℂ) + (t : ℂ) * Complex.I))
            - (X : ℂ)) := by
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add hperr hedge')
  have h2 : |psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 - (X : ℝ)|
      ≤ 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
        + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T)..T,
              ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖)) := by
    have h := hnormsum
    rw [show ((X : ℂ)) = (((X : ℝ)) : ℂ) from by push_cast; ring,
      ← Complex.ofReal_sub] at h
    rwa [Complex.norm_real, Real.norm_eq_abs] at h
  have h1 : |psiNat173 X - (X : ℝ)| ≤
      |psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 - (X : ℝ)|
        + ArithmeticFunction.vonMangoldt X / 2 := by
    have h := abs_add_le (psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 - (X : ℝ))
      (ArithmeticFunction.vonMangoldt X / 2)
    have habs : |ArithmeticFunction.vonMangoldt X / 2|
        = ArithmeticFunction.vonMangoldt X / 2 := abs_of_nonneg (by positivity)
    rw [habs,
      show psiNat173 X - ArithmeticFunction.vonMangoldt X / 2 - (X : ℝ)
        + ArithmeticFunction.vonMangoldt X / 2 = psiNat173 X - (X : ℝ) by ring] at h
    exact h
  have hfin : 200 * ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T)
        + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T)..T,
              ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖))
      = 200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T
        + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T)..T,
              ‖perronIntegrand178 X ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
          + (∫ σ in σ₀..c,
              ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖)) := by
    ring
  rw [show σ₀ = sharpSigma178 c' T from hσ₀def,
    show c = 1 + 1 / Real.log (X : ℝ) from hcdef] at h2
  linarith [h1, h2, hfin]

/-! ## The ψ-rate from the derived rectangle bound -/

/-- **ψ-rate from the sharp-width package (Phase 179).** Assume
`LogDerivBound177 c A B`, `SharpWidth173 c'` with `c' ≤ c`, and
`SmallLogDerivHyp178 Cpp Bs` (plus `A, B, Cpp, Bs ≥ 0`). Then Phase 173's
target rate `psiRate173` holds. The proof is Phase 178's balance argument,
with `PerronRectHyp178` replaced by the derived rectangle bound
`perronRectAux179`; the jump term `Λ(X)/2` is absorbed into the constant of
the rate using `Λ(X) ≤ log X` and `log X ³ ≤ 2X` eventually. -/
theorem psiRate_of_sharp179 {c c' A B Cpp Bs : ℝ} (hcc : c' ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCpp : 0 ≤ Cpp) (hBs : 0 ≤ Bs)
    (hLD : LogDerivBound177 c A B) (hZFR : SharpWidth173 c')
    (hSmall : SmallLogDerivHyp178 Cpp Bs) :
    psiRate173 := by
  obtain ⟨C, hCpos, X0, hX0⟩ := exists_psiSharpErr178_le hZFR.1 hA hB hCpp hBs
  obtain ⟨X1, hX1⟩ := exists_height_conditions178 hZFR.1
  have hX2 : ∃ X2 : ℕ, ∀ X ≥ X2,
      ArithmeticFunction.vonMangoldt X / 2 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have h := Real.isLittleO_pow_log_id_atTop (n := 3)
    rw [Asymptotics.isLittleO_iff] at h
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (h (c := 2) (by norm_num))
    obtain ⟨m', hm'⟩ := exists_nat_ge m
    refine ⟨max m' 3, fun X hX => ?_⟩
    have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
    have hXm : m' ≤ X := le_trans (le_max_left _ _) hX
    have hXR : m ≤ (X : ℝ) := by
      have h1 : (m' : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXm
      have h2 : (m : ℝ) ≤ (m' : ℝ) := hm'
      linarith
    have hstep := hm (X : ℝ) hXR
    simp only [id_eq] at hstep
    have hXposR : (0 : ℝ) < (X : ℝ) := by
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
      linarith
    have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
      linarith)
    have h1 : Real.log (X : ℝ) ^ 3 ≤ ‖Real.log (X : ℝ) ^ 3‖ := le_abs_self _
    have h2 : ‖(X : ℝ)‖ = (X : ℝ) := Real.norm_of_nonneg hXposR.le
    rw [h2] at hstep
    have hcube : Real.log (X : ℝ) ^ 3 ≤ 2 * (X : ℝ) := by linarith
    have hΛ : ArithmeticFunction.vonMangoldt X ≤ Real.log (X : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hsq : 0 < Real.log (X : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hsq]
    nlinarith
  obtain ⟨X2, hX2'⟩ := hX2
  refine ⟨C + 1, by linarith, max X0 (max X1 (max 3 X2)), fun X hX => ?_⟩
  have hXX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hXX1 : X1 ≤ X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hX3 : 3 ≤ X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  have hXX2 : X2 ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
  obtain ⟨hT2, hδhalf⟩ := hX1 X hXX1
  have hperr := perronRectAux179 hZFR hSmall X (sharpHeight178 c' X) hX3 hT2 hδhalf
  have hV := vertical_integral_bound178 hX3 hT2 hA hB hcc hLD hZFR hSmall hδhalf
  have hH := horizontal_integral_bound178 hX3 hT2 hA hB hcc hLD hZFR hδhalf
  have hXposR : (0 : ℝ) < (X : ℝ) := by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith)
  have hmain : |psiNat173 X - (X : ℝ)|
      ≤ psiSharpErr178 c' A B Cpp Bs X + ArithmeticFunction.vonMangoldt X / 2 := by
    rw [psiSharpErr178]
    unfold sharpSigma178 at hperr hH hV
    have hsum : (∫ t in (-sharpHeight178 c' X)..sharpHeight178 c' X,
          ‖perronIntegrand178 X
            (((1 - c' / Real.log (sharpHeight178 c' X + 2) : ℝ)) + (t : ℂ) * Complex.I)‖)
        + ((∫ σ in (1 - c' / Real.log (sharpHeight178 c' X + 2))..(1 + 1 / Real.log (X : ℝ)),
            ‖perronIntegrand178 X ((σ : ℂ) + (sharpHeight178 c' X : ℂ) * Complex.I)‖)
          + (∫ σ in (1 - c' / Real.log (sharpHeight178 c' X + 2))..(1 + 1 / Real.log (X : ℝ)),
            ‖perronIntegrand178 X ((σ : ℂ) - (sharpHeight178 c' X : ℂ) * Complex.I)‖))
        ≤ 4 * sharpHeight178 c' X
            * (X : ℝ) ^ (1 - c' / Real.log (sharpHeight178 c' X + 2))
            * (Cpp / (c' / Real.log (sharpHeight178 c' X + 2)) + Bs
              + B * (Real.log (sharpHeight178 c' X + 2)) ^ A)
          + 4 * Real.exp 1 * (X : ℝ) * B
              * (Real.log (sharpHeight178 c' X + 2)) ^ A / sharpHeight178 c' X := by
      linarith [hV, hH]
    have hπ : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left hsum hπ
    linarith [hperr, this]
  have hX0' : psiSharpErr178 c' A B Cpp Bs X
      ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hX0 X hXX0
  have hΛ : ArithmeticFunction.vonMangoldt X / 2
      ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := hX2' X hXX2
  have hfin : (C + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
      = C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        + (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
  linarith [hmain, hX0', hΛ, hfin]

end ProofGen.Erdos479
