module

public import ProofGen.Erdos479.Phase251M4Edge
public import ProofGen.Erdos479.Phase237M4ZFR

/-!
# Erdős Problem 479: Phase 252 (M4 Factor) — the weighted vertical `L¹` bound at `M4`
from a per-factor `L¹` package

## What this file does

`Phase251M4Edge.M4VerticalL1Weighted251 ℓ k κ` is the weighted vertical `L¹` input for
the `M4` Perron edge bound: for every `c₀ > 0` and eventually in `X`, the log-derivative
of `H = zetaExtension (M4 ℓ k) κ` on the left vertical edge
`Re s = 1 − c₀/log(height199 X + 2)`, `|Im s| ≤ height199 X`, is interval integrable with
`1/(1+|t|)`-weighted integral `≤ Cv·log²(height199 X + 2)`.

`Phase251M4Edge` documents the plan of assembling this from the Artin factorization
`ζ_{M4} = ζ_{Fcyc}·∏_{χ≠1} L(s,χ)` (`Phase237M4ZFR`) together with per-factor weighted
`L¹` bounds.  This file executes the assembly:

* `M4FactorL1Package251` (named `Prop`, not an axiom) is the per-factor package: factor
  continuations `Fc`, `F i` of `H` with a half-plane factorization
  `H s = Fc s · ∏ i, F i s` on `Re s > θ` (`θ < 1`), nonvanishing and differentiability
  of every factor on the edge, per-factor interval integrability on the edge, and
  weighted `L¹` bounds `∫ ‖(F i)'/(F i)‖/(1+|t|) ≤ C i·log²(T+2)` (and `C0` for `Fc`).
* `logDeriv_zetaExtension_sum252`: on the edge,
  `H'/H = Fc'/Fc + ∑ i, (F i)'/(F i)` (`logDeriv_congr_nhds` from the factorization,
  then `logDeriv_mul` and `logDeriv_prod`).
* `m4VerticalL1Weighted251_of_factorPackage252` (the target theorem):
  `M4FactorL1Package251 ℓ k κ → M4VerticalL1Weighted251 ℓ k κ`, with
  `Cv = C0 + ∑ i, C i`, by the triangle inequality, `intervalIntegral.integral_mono_on`,
  `integral_add`, `integral_finsetSum` and a final `ring`.

## What remains

`M4FactorL1Package251` is not proved: it contains (a) the continued Artin factorization
of `H` over `Fcyc` with `Fc` and the Hecke factor continuations, (b) the zero-free
region on the edge for every factor, and (c) the weighted `L¹` bounds for the individual
`L`-functions.  These are the analytic inputs beyond Mathlib recorded in
`Phase237M4ZFR` (`M4ContinuedFactorPackage237`) plus per-factor `L¹` estimates.
`M4EdgeHorizontal251` (the horizontal half of the Perron edge bound) remains open too.

Erdős 479 remains OPEN; no infinitude is claimed.  No `sorry`/`admit`/`axiom`/
`native_decide` is used: every unavailable input is a named `Prop`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
-- `letI := hι` (the `Fintype` instance extracted from the package) is needed for
-- `Finset.univ`; the style linter's `let` preference does not apply to instances.
set_option linter.style.haveILetI false

namespace ProofGen.Erdos479

open Classical Complex Filter Finset
open scoped Topology ArithmeticFunction NumberField

noncomputable section

/-! ## 1. The edge point and the per-factor package -/

/-- The point of the left vertical Perron edge at height `t`: `σ₀ + it` with
`σ₀ = 1 − c₀/log(height199 X + 2)` (the abscissa of `M4EdgeVertical251`). -/
def m4EdgePoint252 (c0 : ℝ) (X : ℕ) (t : ℝ) : ℂ :=
  ((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem m4EdgePoint252_re (c0 : ℝ) (X : ℕ) (t : ℝ) :
    (m4EdgePoint252 c0 X t).re = 1 - c0 / Real.log (height199 X + 2) := by
  simp [m4EdgePoint252]

@[simp] theorem m4EdgePoint252_im (c0 : ℝ) (X : ℕ) (t : ℝ) :
    (m4EdgePoint252 c0 X t).im = t := by
  simp [m4EdgePoint252]

/-- **The per-factor weighted `L¹` package for the `M4` Artin factorization**
(named `Prop`, not an axiom).  Factor data `Fc`, `F i` for `H = zetaExtension (M4 ℓ k) κ`,
an abscissa `θ < 1`, constants `C0`, `C i ≥ 0`, with

* the half-plane factorization `H s = Fc s · ∏ i, F i s` for `Re s > θ`;
* for every `c₀ > 0`, eventually in `X`, nonvanishing and differentiability of every
  factor at every point of the vertical edge `Re s = 1 − c₀/log(height199 X + 2)`
  (all heights `t`, in particular `|Im s| ≤ height199 X`);
* for every `c₀ > 0`, eventually in `X`, interval integrability of every factor's
  log-derivative along that edge and the weighted `L¹` bounds
  `∫ ‖Fc'/Fc‖/(1+|t|) ≤ C0·log²(T+2)` and
  `∫ ‖(F i)'/(F i)‖/(1+|t|) ≤ C i·log²(T+2)`.

For `M4` the factors are `Fc = (s−1)ζ_{Fcyc}` continued and the `ℓ − 1` nontrivial
Hecke `L`-functions of `Fcyc = ℚ(ζ_{2ℓ})` (`Phase237M4ZFR`); their continuation, the
zero-free region on the edge and the per-factor `L¹` bounds are exactly the open
analytic inputs beyond Mathlib. -/
def M4FactorL1Package251 (ℓ : ℕ) (k : ℤ) (κ : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Fc : ℂ → ℂ) (F : ι → ℂ → ℂ) (θ C0 : ℝ) (C : ι → ℝ),
    0 ≤ C0 ∧ (∀ i, 0 ≤ C i) ∧ θ < 1 ∧
    (∀ s : ℂ, θ < s.re → zetaExtension (M4 ℓ k) κ s = Fc s * ∏ i, F i s) ∧
    (∀ c0 : ℝ, 0 < c0 → ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
      Fc (m4EdgePoint252 c0 X t) ≠ 0 ∧ (∀ i, F i (m4EdgePoint252 c0 X t) ≠ 0) ∧
      DifferentiableAt ℂ Fc (m4EdgePoint252 c0 X t) ∧
      (∀ i, DifferentiableAt ℂ (F i) (m4EdgePoint252 c0 X t))) ∧
    (∀ c0 : ℝ, 0 < c0 → ∀ᶠ X : ℕ in atTop,
      IntervalIntegrable (fun t : ℝ => logDeriv Fc (m4EdgePoint252 c0 X t))
        MeasureTheory.volume (-(height199 X)) (height199 X) ∧
      (∀ i, IntervalIntegrable (fun t : ℝ => logDeriv (F i) (m4EdgePoint252 c0 X t))
        MeasureTheory.volume (-(height199 X)) (height199 X)) ∧
      (∫ t in (-(height199 X))..height199 X,
          ‖logDeriv Fc (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
        ≤ C0 * (Real.log (height199 X + 2)) ^ 2 ∧
      (∀ i, (∫ t in (-(height199 X))..height199 X,
          ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
        ≤ C i * (Real.log (height199 X + 2)) ^ 2))

/-! ## 2. The log-derivative identity on the edge -/

/-- **Log-derivative of `H` on the edge as a sum over the factors.**  If
`H = Fc·∏ i, F i` on the half-plane `Re s > θ` and every factor is nonzero and
differentiable at `s`, then `H'/H(s) = Fc'/Fc(s) + ∑ i, (F i)'/(F i)(s)`.

Proof: `H` agrees with `Fc·∏ i, F i` in a neighborhood of `s` (the factorization is
valid on the open set `θ < Re`), so `logDeriv` agrees (`logDeriv_congr_nhds`), then
`logDeriv_mul` and `logDeriv_prod` split the product. -/
theorem logDeriv_zetaExtension_sum252 {ℓ : ℕ} {k : ℤ} {κ : ℝ}
    {ι : Type} [Fintype ι] {Fc : ℂ → ℂ} {F : ι → ℂ → ℂ} {θ : ℝ}
    (hfac : ∀ s : ℂ, θ < s.re → zetaExtension (M4 ℓ k) κ s = Fc s * ∏ i, F i s)
    {s : ℂ} (hθs : θ < s.re)
    (hFcne : Fc s ≠ 0) (hFne : ∀ i, F i s ≠ 0)
    (hFcdiff : DifferentiableAt ℂ Fc s) (hFdiff : ∀ i, DifferentiableAt ℂ (F i) s) :
    logDeriv (zetaExtension (M4 ℓ k) κ) s
      = logDeriv Fc s + ∑ i, logDeriv (F i) s := by
  have hopen : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hEqFun : zetaExtension (M4 ℓ k) κ =ᶠ[𝓝 s] (Fc * ∏ i, F i) := by
    filter_upwards [hopen.mem_nhds hθs] with z hz
    rw [hfac z hz, Pi.mul_apply, Finset.prod_apply]
  have hProdNe : (∏ i, F i) s ≠ 0 := by
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hFne i
  have hProdDiff : DifferentiableAt ℂ (∏ i, F i) s :=
    DifferentiableAt.finsetProd fun i _ => hFdiff i
  have hprod : logDeriv (∏ i, F i) s = ∑ i, logDeriv (F i) s := by
    simpa using logDeriv_prod (s := Finset.univ) (f := F) (x := s)
      (fun i _ => hFne i) (fun i _ => hFdiff i)
  rw [(logDeriv_congr_nhds hEqFun).eq_of_nhds,
    logDeriv_mul s hFcne hProdNe hFcdiff hProdDiff, hprod]

/-! ## 3. The weighted vertical `L¹` bound from the per-factor package -/

/-- **The target theorem**: the weighted vertical `L¹` bound `M4VerticalL1Weighted251`
for `H = zetaExtension (M4 ℓ k) κ` follows from the per-factor package
`M4FactorL1Package251`, with constant `Cv = C0 + ∑ i, C i`.

Proof: on the edge (`Re s > θ`, which holds eventually since `θ < 1` and
`Re s = 1 − c₀/log(T+2) → 1`) all factors are nonzero and differentiable, so
`H'/H = Fc'/Fc + ∑ i, (F i)'/(F i)`; the triangle inequality gives
`‖H'/H‖ ≤ ‖Fc'/Fc‖ + ∑ i, ‖(F i)'/(F i)‖`; dividing by `1+|t|` and integrating
(`integral_mono_on`, `integral_add`, `integral_finsetSum`) yields the sum of the
per-factor bounds `(C0 + ∑ i, C i)·log²(T+2)`. -/
theorem m4VerticalL1Weighted251_of_factorPackage252 {ℓ : ℕ} {k : ℤ} {κ : ℝ}
    (hpkg : M4FactorL1Package251 ℓ k κ) : M4VerticalL1Weighted251 ℓ k κ := by
  obtain ⟨ι, hι, Fc, F, θ, C0, C, hC0, hC, hθ1, hfac, hne, hL1⟩ := hpkg
  letI := hι
  refine ⟨C0 + ∑ i, C i, ?_, fun c0 hc0 => ?_⟩
  · have hsum : (0 : ℝ) ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
    linarith
  -- the edge eventually lies in `[1/2, 2)` and in the half-plane `Re s > θ`
  have hlogT : ∀ᶠ X : ℕ in atTop, 2 * c0 / (1 - θ) ≤ Real.log (height199 X + 2) := by
    have hLX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hexp : ∀ᶠ X : ℕ in atTop,
        Real.exp (2 * c0 / (1 - θ)) ≤ Real.log (X : ℝ) :=
      hLX.eventually (eventually_ge_atTop (Real.exp (2 * c0 / (1 - θ))))
    filter_upwards [hexp] with X hX
    have hpos : (0 : ℝ) < Real.exp (2 * c0 / (1 - θ)) := Real.exp_pos _
    have hLpos : (0 : ℝ) < Real.log (X : ℝ) := lt_of_lt_of_le hpos hX
    have h1 : 2 * c0 / (1 - θ) ≤ Real.log (Real.log (X : ℝ)) := by
      have h := Real.log_le_log hpos hX
      rwa [Real.log_exp] at h
    have h2 : Real.log ((Real.log (X : ℝ)) ^ 4) ≤ Real.log (height199 X + 2) := by
      apply Real.log_le_log (pow_pos hLpos 4)
      rw [height199]
      linarith
    have h3 : Real.log ((Real.log (X : ℝ)) ^ 4) = 4 * Real.log (Real.log (X : ℝ)) := by
      rw [Real.log_pow]
      push_cast
      ring
    have h4 : 4 * (2 * c0 / (1 - θ)) ≤ Real.log (height199 X + 2) := by
      have h5 : 4 * (2 * c0 / (1 - θ)) ≤ 4 * Real.log (Real.log (X : ℝ)) := by linarith
      linarith
    have hnonneg : (0 : ℝ) ≤ 2 * c0 / (1 - θ) := by positivity
    linarith
  filter_upwards [hL1 c0 hc0, hne c0 hc0, hlogT] with X hX hXne hlogX
  obtain ⟨hIntFc, hIntFi, hB0, hBi⟩ := hX
  have hTnonneg : (0 : ℝ) ≤ height199 X := by rw [height199]; positivity
  have hTT : -(height199 X) ≤ height199 X := by linarith
  have hLpos : (0 : ℝ) < Real.log (height199 X + 2) := Real.log_pos (by linarith)
  have h1θ : (0 : ℝ) < 1 - θ := by linarith
  have hθσ : θ < 1 - c0 / Real.log (height199 X + 2) := by
    have h : c0 / Real.log (height199 X + 2) ≤ (1 - θ) / 2 := by
      rw [div_le_iff₀ hLpos]
      have h3 : c0 * (1 - θ)⁻¹ ≤ Real.log (height199 X + 2) / 2 := by
        have h4 : 2 * c0 * (1 - θ)⁻¹ ≤ Real.log (height199 X + 2) := by
          rwa [div_eq_mul_inv] at hlogX
        linarith
      have h4 : c0 * (1 - θ)⁻¹ * (1 - θ)
          ≤ Real.log (height199 X + 2) / 2 * (1 - θ) :=
        mul_le_mul_of_nonneg_right h3 h1θ.le
      have h5 : c0 * (1 - θ)⁻¹ * (1 - θ) = c0 := by
        rw [mul_assoc, inv_mul_cancel₀ h1θ.ne', mul_one]
      have h6 : Real.log (height199 X + 2) / 2 * (1 - θ)
          = (1 - θ) / 2 * Real.log (height199 X + 2) := by ring
      nlinarith [h4, h5, h6]
    nlinarith [h, hθ1]
  -- the log-derivative identity at every edge point
  have hlogderiv : ∀ t : ℝ,
      logDeriv (zetaExtension (M4 ℓ k) κ) (m4EdgePoint252 c0 X t)
        = logDeriv Fc (m4EdgePoint252 c0 X t)
          + ∑ i, logDeriv (F i) (m4EdgePoint252 c0 X t) := by
    intro t
    have hre : (m4EdgePoint252 c0 X t).re
        = 1 - c0 / Real.log (height199 X + 2) := by simp
    obtain ⟨hFcne, hFne, hFcdiff, hFdiff⟩ := hXne t
    exact logDeriv_zetaExtension_sum252 hfac (by rw [hre]; exact hθσ)
      hFcne hFne hFcdiff hFdiff
  -- weighted pointwise bound
  have hweight : ∀ t : ℝ,
      ‖logDeriv (zetaExtension (M4 ℓ k) κ) (m4EdgePoint252 c0 X t)‖ / (1 + |t|)
        ≤ ‖logDeriv Fc (m4EdgePoint252 c0 X t)‖ / (1 + |t|)
          + ∑ i, ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|) := by
    intro t
    have h1 : ‖logDeriv Fc (m4EdgePoint252 c0 X t)
          + ∑ i, logDeriv (F i) (m4EdgePoint252 c0 X t)‖
        ≤ ‖logDeriv Fc (m4EdgePoint252 c0 X t)‖
          + ∑ i, ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ := by
      refine (norm_add_le _ _).trans ?_
      gcongr
      exact norm_sum_le _ _
    rw [hlogderiv t]
    calc ‖logDeriv Fc (m4EdgePoint252 c0 X t)
          + ∑ i, logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|)
        ≤ (‖logDeriv Fc (m4EdgePoint252 c0 X t)‖
            + ∑ i, ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖) / (1 + |t|) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = ‖logDeriv Fc (m4EdgePoint252 c0 X t)‖ / (1 + |t|)
            + ∑ i, ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|) := by
          rw [add_div, Finset.sum_div]
  -- integrability of the weight
  have hcontWfun : Continuous (fun t : ℝ => (1 + |t|)⁻¹) := by
    apply Continuous.inv₀
    · fun_prop
    · intro t
      have := abs_nonneg t
      linarith
  have hcontW : ContinuousOn (fun t : ℝ => (1 + |t|)⁻¹)
      (Set.uIcc (-(height199 X)) (height199 X)) := hcontWfun.continuousOn
  -- weighted integrability of the factors
  have hIntFcW : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv Fc (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    simpa only [div_eq_mul_inv] using hIntFc.norm.mul_continuousOn hcontW
  have hIntFiW : ∀ i, IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    intro i
    simpa only [div_eq_mul_inv] using (hIntFi i).norm.mul_continuousOn hcontW
  have hIntSumW : IntervalIntegrable (fun t : ℝ =>
      ∑ i, ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    have h := IntervalIntegrable.sum (Finset.univ : Finset ι) fun i _ => hIntFiW i
    have hfun : (∑ i, fun t : ℝ =>
        ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
        = fun t => ∑ i, ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|) := by
      funext t
      rw [Finset.sum_apply]
    rwa [hfun] at h
  have hIntMajor : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv Fc (m4EdgePoint252 c0 X t)‖ / (1 + |t|)
        + ∑ i, ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
      MeasureTheory.volume (-(height199 X)) (height199 X) :=
    hIntFcW.add hIntSumW
  -- integrability of the log-derivative of `H`
  have hIntSumLog : IntervalIntegrable (fun t : ℝ =>
      ∑ i, logDeriv (F i) (m4EdgePoint252 c0 X t))
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    have h := IntervalIntegrable.sum (Finset.univ : Finset ι) fun i _ => hIntFi i
    have hfun : (∑ i, fun t : ℝ => logDeriv (F i) (m4EdgePoint252 c0 X t))
        = fun t => ∑ i, logDeriv (F i) (m4EdgePoint252 c0 X t) := by
      funext t
      rw [Finset.sum_apply]
    rwa [hfun] at h
  have hIntH : IntervalIntegrable (fun t : ℝ =>
      logDeriv (zetaExtension (M4 ℓ k) κ) (m4EdgePoint252 c0 X t))
      MeasureTheory.volume (-(height199 X)) (height199 X) :=
    (intervalIntegrable_congr (g := fun t : ℝ =>
        logDeriv (zetaExtension (M4 ℓ k) κ) (m4EdgePoint252 c0 X t))
      (fun t _ => (hlogderiv t).symm)).mp (hIntFc.add hIntSumLog)
  -- integrability of the weighted log-derivative of `H`
  have hIntWeightedH : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv (zetaExtension (M4 ℓ k) κ) (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    refine IntervalIntegrable.mono_fun' hIntMajor ?_ ?_
    · have hw : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => (1 + |t|)⁻¹)
          (MeasureTheory.volume.restrict (Set.uIoc (-(height199 X)) (height199 X))) :=
        hcontWfun.aestronglyMeasurable
      simpa only [div_eq_mul_inv, Pi.mul_def] using
        hIntH.aestronglyMeasurable_restrict_uIoc.norm.mul hw
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hweight t
  -- the integral of the majorant
  have hEq1 : (∫ t in (-(height199 X))..height199 X,
        (‖logDeriv Fc (m4EdgePoint252 c0 X t)‖ / (1 + |t|)
          + ∑ i, ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|)))
      = (∫ t in (-(height199 X))..height199 X,
          ‖logDeriv Fc (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
        + ∑ i, ∫ t in (-(height199 X))..height199 X,
            ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|) := by
    rw [intervalIntegral.integral_add hIntFcW hIntSumW]
    congr 1
    exact intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
      (a := -(height199 X)) (b := height199 X) (s := Finset.univ)
      (f := fun i t => ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
      (fun i _ => hIntFiW i)
  -- the final bound
  have hMain : (∫ t in (-(height199 X))..height199 X,
      ‖logDeriv (zetaExtension (M4 ℓ k) κ) (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
      ≤ (C0 + ∑ i, C i) * (Real.log (height199 X + 2)) ^ 2 := by
    have hL2 : (0 : ℝ) ≤ (Real.log (height199 X + 2)) ^ 2 := sq_nonneg _
    calc (∫ t in (-(height199 X))..height199 X,
          ‖logDeriv (zetaExtension (M4 ℓ k) κ) (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
        ≤ ∫ t in (-(height199 X))..height199 X,
            (‖logDeriv Fc (m4EdgePoint252 c0 X t)‖ / (1 + |t|)
              + ∑ i, ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|)) :=
          intervalIntegral.integral_mono_on hTT hIntWeightedH hIntMajor
            (fun t _ => hweight t)
      _ = (∫ t in (-(height199 X))..height199 X,
            ‖logDeriv Fc (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
          + ∑ i, ∫ t in (-(height199 X))..height199 X,
              ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|) := hEq1
      _ ≤ C0 * (Real.log (height199 X + 2)) ^ 2
            + ∑ i, C i * (Real.log (height199 X + 2)) ^ 2 := by
          have h2 : ∑ i, (∫ t in (-(height199 X))..height199 X,
              ‖logDeriv (F i) (m4EdgePoint252 c0 X t)‖ / (1 + |t|))
              ≤ ∑ i, C i * (Real.log (height199 X + 2)) ^ 2 :=
            Finset.sum_le_sum fun i _ => hBi i
          linarith [hB0]
      _ = (C0 + ∑ i, C i) * (Real.log (height199 X + 2)) ^ 2 := by
          have h : ∑ i, C i * (Real.log (height199 X + 2)) ^ 2
              = (∑ i, C i) * (Real.log (height199 X + 2)) ^ 2 :=
            (Finset.sum_mul (Finset.univ) (fun i => C i)
              ((Real.log (height199 X + 2)) ^ 2)).symm
          rw [h]
          ring
  exact ⟨hIntH, hMain⟩

end

end ProofGen.Erdos479
