module

public import ProofGen.Erdos479.Phase237AboveBand
public import ProofGen.Erdos479.Phase237DedekindEdgeFinal

/-!
# Erdős Problem 479: Phase 237VerticalCommon — one common constant for the
# vertical `L¹` bound of `H'/H`

## What this file does

`Phase237AboveBand` proved the above-band `L¹` bound (`VerticalLogDerivBoundAboveBand237`)
and `Phase237DedekindEdgeFinal` the band-restricted one (`VerticalLogDerivBoundBand237`),
but each is a separate `∃ Cv` (and `∃ c`) statement: combining them into a single
bound with one constant required a common `c` and a common `Cv`.

The key observation here is that the pole-free decomposition
`H'/H = ζ₁'/ζ₁ + L'/L` used in `Phase237AboveBand` §4 works on the *whole* half-band
in one step: the band upper edge `σ₀ ≤ 1 − c/(4 log²(T+2))` was only used there to
derive `θ < σ₀` from `c ≤ 2(1 − θ)`, and with `θ = 1/2` this follows from
`1/2 < σ₀`. The half-band `L¹` bounds for `ζ₁'/ζ₁` and `L'/L` are available for
`1/2 ≤ σ₀` at *any* `c > 0` (they are `∃ C` statements parameterised by `c`), so a
single fixed `c` covers band and above-band at once:

* `exists_halfBand_verticalLogDerivBound237` (§2): for every counting package
  `(κ, θ, C)` of `ℚ(ω)` and every `c > 0` there is `Cv ≥ 0` with
  `∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)` for `T ≥ 3`, `1/2 < σ₀ < 1`,
  `θ < σ₀`, `σ₀ ≥ 1 − c/(2 log²(T+2))` and the separation conditions;
* `VerticalLogDerivBoundSeparated237` (§1) and
  `exists_verticalLogDerivBoundSeparated237` (§3): `VerticalLogDerivBound237` with
  the separation hypotheses added, proved at one pair of constants `(Cv, c)`.

## Separation from the zero-free region (§4)

`PerronBandSeparationAll237 c` asks for separation on all of
`[1 − c/(2 log²(T+2)), 1)`. The zero-free region at `c` proves it at `c/4` for
every zero with `|Im ρ| ≤ 2T` (using `log²(|Im ρ|+2) ≤ log²(2T+2) ≤ 4 log²(T+2)`),
and together with the compact strip one gets `∃ c > 0, PerronBandSeparationAll237 c`
(`exists_perronBandSeparationAll237`). It does **not** hold for every `c`:
`not_perronBandSeparationAll237_of_criticalZero` shows that at a critical-line
zero `ρ` and `σ₀ = 1/2 = Re ρ` the required distance is `0`, so for `c` large
relative to `|Im ρ|` the separation fails. The `∀ c > 0` separation input of
`exists_verticalLogDerivBound237_of_aboveBand` is therefore not provable.

## The vertical input `VerticalLogDerivBound237` is provable (§5)

`VerticalLogDerivBound237` (`Phase237DedekindZFRThree` §5) is the original named
input, without separation. Its `∃ c₀` is crucial: for `c₀ ≤ 1` and `T ≥ 3` the
lower edge `1 − c₀/(2 log²(T+2)) ≤ σ₀` forces `σ₀ > 1/2` (since
`log²(T+2) ≥ log² 5 > 1`), and at the same small `c₀` the zero-free region
supplies the separation needed for the segment. Hence the statement is *true*
and is proved at the Phase 232 counting constant:
`exists_verticalLogDerivBound237 : ∃ κ > 0, VerticalLogDerivBound237 κ`.
(For large `c₀` the statement would fail at critical zeros, which is why the
separated form keeps separation as a hypothesis; but `∃ c₀` may pick the small
one.)

Erdős 479 remains open. No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The separated form of the vertical `L¹` input

`VerticalLogDerivBound237` (`Phase237DedekindZFRThree` §5) has no separation
hypothesis. Adding `StripSeparation236`/`ChiStripSeparation237` gives the
separated form below: these are exactly the hypotheses under which the per-zero
integrals are finite, and they keep the statement uniform in `c₀`. -/

/-- **Separated form of `VerticalLogDerivBound237` (Phase 237 common constants).**
For the counting constant `κ` there are `Cv ≥ 0` and `c₀ > 0` such that for
`T ≥ 3`, `1/2 ≤ σ₀ < 1`, `σ₀ ≥ 1 − c₀/(2 log²(T+2))` and the separation
conditions `StripSeparation236 c₀ σ₀ T`, `ChiStripSeparation237 c₀ σ₀ T`,

`∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)`.

This is `VerticalLogDerivBound237` with the two separation hypotheses added; it
is implied by `VerticalLogDerivBound237` and is proved in §3 (with `c₀ = 1`).
Both statements hold at the Phase 232 counting constant (§5). -/
def VerticalLogDerivBoundSeparated237 (κ : ℝ) : Prop :=
  ∃ Cv c0 : ℝ, 0 < c0 ∧ 0 ≤ Cv ∧
    ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 ≤ σ₀ → σ₀ < 1 →
      1 - c0 / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      StripSeparation236 c0 σ₀ T → ChiStripSeparation237 c0 σ₀ T →
      (∫ t in (-T)..T,
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2

/-- **The separated form follows from the original named input:** adding
hypotheses to `VerticalLogDerivBound237` (with the same `σ₀` range) gives
`VerticalLogDerivBoundSeparated237` at the same constants. Both are proved in
this file (§3, §5), but at different `c₀`. -/
theorem VerticalLogDerivBoundSeparated237_of_VerticalLogDerivBound237 {κ : ℝ}
    (h : VerticalLogDerivBound237 κ) : VerticalLogDerivBoundSeparated237 κ := by
  obtain ⟨Cv, c0, hc0, hCv, hbound⟩ := h
  exact ⟨Cv, c0, hc0, hCv, fun σ₀ T hT hhalf h1 hlower _hsepζ _hsepχ =>
    hbound σ₀ T hT hhalf h1 hlower⟩

/-- **If `σ₀ ≥ 1/2` lies above the lower edge at a small constant, it is `> 1/2`.**
For `T ≥ 3` and `0 < c ≤ 1` one has `log²(T+2) > 1`, so
`σ₀ ≥ 1 − c/(2 log²(T+2))` with `σ₀ ≥ 1/2` forces `σ₀ > 1/2` (at `σ₀ = 1/2` the
edge would give `log²(T+2) ≤ c ≤ 1`, a contradiction). This is what lets the
endpoint `σ₀ = 1/2` of `VerticalLogDerivBound237` be vacuous for the small `c₀`
produced in §4. -/
theorem half_lt_of_lower237 {c σ₀ T : ℝ} (hc : c ≤ 1) (hT : 3 ≤ T)
    (hσ : 1 / 2 ≤ σ₀)
    (hlower : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀) : 1 / 2 < σ₀ := by
  rcases lt_or_eq_of_le hσ with h | h
  · exact h
  · exfalso
    have hlog : (1 : ℝ) < Real.log (T + 2) := by
      have h5 : (5 : ℝ) ≤ T + 2 := by linarith
      have hlog5 : (1 : ℝ) < Real.log 5 := by
        have hexp : Real.exp 1 < 5 := by linarith [Real.exp_one_lt_d9]
        have h := Real.log_lt_log (Real.exp_pos 1) hexp
        rwa [Real.log_exp] at h
      exact lt_of_lt_of_le hlog5 (Real.log_le_log (by norm_num) h5)
    have hL2 : (1 : ℝ) < (Real.log (T + 2)) ^ 2 := by nlinarith
    have hle : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ 1 / 2 := by linarith
    have hcL : (Real.log (T + 2)) ^ 2 ≤ c := by
      have h2 : (1 : ℝ) / 2 ≤ c / (2 * (Real.log (T + 2)) ^ 2) := by linarith
      have h3 : (1 : ℝ) / 2 * (2 * (Real.log (T + 2)) ^ 2) ≤ c :=
        (le_div_iff₀ (by positivity)).mp h2
      linarith
    linarith

/-! ## 2. The half-band `L¹` bound at a counting package and a fixed `c`

This is the Phase 237 above-band assembly (`Phase237AboveBand` §4) with the band
upper edge removed: the argument only needs `θ < σ₀` and the half-band bounds of
`ζ₁'/ζ₁` and `L'/L`, which hold for `1/2 ≤ σ₀` at every `c > 0`. -/

/-- **Half-band `L¹` bound at a counting package and a fixed `c`.**
For a counting package `(κ, θ, C)` of `ℚ(ω)` (`θ < 1`, `κ ≥ 0`, `C ≥ 0`) and
`c > 0` there is `Cv ≥ 0` such that for `T ≥ 3`, `1/2 < σ₀`, `θ < σ₀`, `σ₀ < 1`,
`σ₀ ≥ 1 − c/(2 log²(T+2))` and the two separation conditions,

`∫_{−T}^{T} ‖H'/H(σ₀+it)‖ dt ≤ Cv·T·log²(T+2)`.

Proof: on the segment `H = ζ₁·L(χ₃)` (no pole), so
`‖H'/H‖ ≤ ‖ζ₁'/ζ₁‖ + ‖L'/L‖`; each is bounded in `L¹` by the half-band
estimates `exists_integral_norm_logDeriv_zeta₁_le237` and
`exists_integral_norm_logDeriv_L3_le237_halfBand` at the same `c`. -/
theorem exists_halfBand_verticalLogDerivBound237 {κ θ C : ℝ} (hθ : θ < 1)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - κ * x| ≤ C * x ^ θ)
    {c : ℝ} (hc : 0 < c) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧
      ∀ (σ₀ T : ℝ), 3 ≤ T → 1 / 2 < σ₀ → θ < σ₀ → σ₀ < 1 →
      1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ →
      StripSeparation236 c σ₀ T → ChiStripSeparation237 c σ₀ T →
      (∫ t in (-T)..T,
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨a, b, hab⟩ := exists_affine_exp_mul_riemannProductWeighted194
  obtain ⟨A, B, _hmult, hfact⟩ := xiChiAffineFactorization232_proved234
  obtain ⟨Cζ, hCζ0, hζ⟩ := exists_integral_norm_logDeriv_zeta₁_le237 hab hc
  obtain ⟨Cχ, hCχ0, hχ⟩ := exists_integral_norm_logDeriv_L3_le237_halfBand hfact hc
  refine ⟨Cζ + Cχ, by positivity, ?_⟩
  intro σ₀ T hT hσhalf hθσ hσ1 hσlower hsepζ hsepχ
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hLpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hσhalf0 : (1 / 2 : ℝ) ≤ σ₀ := hσhalf.le
  have hσhalf' : (0 : ℝ) < σ₀ := by linarith
  -- separation implies the zero-free segments
  have hzζ : ∀ t : ℝ, |t| ≤ T → riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t ht hzero
    have hρ : NontrivialZero189 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) :=
      ⟨by simpa using hσhalf', by simpa using hσ1, hzero⟩
    have h2T : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I) : ℂ).im| ≤ 2 * T := by
      have him : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him]
      linarith [abs_nonneg t]
    have hd := hsepζ ⟨_, hρ⟩ h2T
    have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
    rw [hre, sub_self, abs_zero] at hd
    have hpos : (0 : ℝ) < c / (2 * (Real.log (T + 2)) ^ 2) := by positivity
    linarith
  have hzχ : ∀ t : ℝ, |t| ≤ T →
      DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t ht hzero
    have hρ : NontrivialLZero232 ((σ₀ : ℂ) + (t : ℂ) * Complex.I) :=
      ⟨by simpa using hσhalf', by simpa using hσ1, hzero⟩
    have h2T : |(((σ₀ : ℂ) + (t : ℂ) * Complex.I) : ℂ).im| ≤ 2 * T := by
      have him : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him]
      linarith [abs_nonneg t]
    have hd := hsepχ ⟨_, hρ⟩ h2T
    have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
    rw [hre, sub_self, abs_zero] at hd
    have hpos : (0 : ℝ) < c / (2 * (Real.log (T + 2)) ^ 2) := by positivity
    linarith
  -- the log-derivative decomposition `H'/H = ζ₁'/ζ₁ + L'/L`
  have hdec : ∀ t : ℝ, |t| ≤ T →
      logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
        = logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
          + logDeriv (DirichletCharacter.LFunction chi3Dir226)
              ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t ht
    have hs1 : ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hH := logDeriv_zetaExtension_three237 hθ hκ hC hbound
      (s := (σ₀ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hθσ) hs1
      (hzζ t ht) (hzχ t ht)
    rw [hH, logDeriv_riemannZeta₁_eq_inv_sub_add237 hs1 (hzζ t ht)]
  -- integrability of each piece
  have hs1at : ∀ t₀ : ℝ, ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 1 := by
    intro t₀ h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hcontζ : ContinuousOn (fun t : ℝ =>
      ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) (Set.uIcc (-T) T) := by
    apply ContinuousOn.norm
    intro t₀ ht₀
    have ht₀' : |t₀| ≤ T := by
      rw [Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T)] at ht₀
      exact abs_le.mpr ⟨ht₀.1, ht₀.2⟩
    have hne : riemannZeta₁ ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 0 := by
      rw [riemannZeta₁_ne_zero_iff237 (hs1at t₀)]
      exact hzζ t₀ ht₀'
    have han : AnalyticAt ℂ riemannZeta₁ ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) :=
      differentiable_riemannZeta₁.analyticAt _
    have hd : ContinuousAt (deriv riemannZeta₁) ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) :=
      han.deriv.continuousAt
    have hc' : ContinuousAt riemannZeta₁ ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) :=
      han.continuousAt
    have hlog : ContinuousAt (fun z : ℂ => logDeriv riemannZeta₁ z)
        ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := hd.div hc' hne
    have hcont' : ContinuousAt (fun t : ℝ =>
        logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) t₀ := by fun_prop
    exact hcont'.continuousWithinAt
  have hcontχ : ContinuousOn (fun t : ℝ =>
      ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) (Set.uIcc (-T) T) := by
    apply ContinuousOn.norm
    intro t₀ ht₀
    have ht₀' : |t₀| ≤ T := by
      rw [Set.uIcc_of_le (by linarith : (-T : ℝ) ≤ T)] at ht₀
      exact abs_le.mpr ⟨ht₀.1, ht₀.2⟩
    have hne : DirichletCharacter.LFunction chi3Dir226 ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 0 :=
      hzχ t₀ ht₀'
    have han : AnalyticAt ℂ (DirichletCharacter.LFunction chi3Dir226)
        ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) :=
      (chi3Dir226_differentiable_LFunction.differentiableOn.analyticOnNhd
        isOpen_univ) _ (Set.mem_univ _)
    have hd : ContinuousAt (deriv (DirichletCharacter.LFunction chi3Dir226))
        ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := han.deriv.continuousAt
    have hc' : ContinuousAt (DirichletCharacter.LFunction chi3Dir226)
        ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := han.continuousAt
    have hlog : ContinuousAt (fun z : ℂ =>
        logDeriv (DirichletCharacter.LFunction chi3Dir226) z)
        ((σ₀ : ℂ) + (t₀ : ℂ) * Complex.I) := hd.div hc' hne
    have hcont' : ContinuousAt (fun t : ℝ =>
        logDeriv (DirichletCharacter.LFunction chi3Dir226)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) t₀ := by fun_prop
    exact hcont'.continuousWithinAt
  have hIntζ : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) volume (-T) T :=
    hcontζ.intervalIntegrable
  have hIntχ : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) volume (-T) T :=
    hcontχ.intervalIntegrable
  have hIntS : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
        + ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) volume (-T) T :=
    hIntζ.add hIntχ
  -- integrate the pointwise triangle inequality
  have hmono : (∫ t in (-T)..T,
      ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ∫ t in (-T)..T,
          (‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
                ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) :=
    intervalIntegral_mono_of_nonneg198 (by linarith) (fun t => norm_nonneg _)
      (fun t ht => by
        rw [hdec t (abs_le.mpr ⟨ht.1, ht.2⟩)]
        exact norm_add_le _ _) hIntS
  calc (∫ t in (-T)..T,
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) κ)
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ∫ t in (-T)..T,
          (‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
                ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) := hmono
    _ = (∫ t in (-T)..T, ‖logDeriv riemannZeta₁ ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        + (∫ t in (-T)..T, ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) :=
        intervalIntegral.integral_add hIntζ hIntχ
    _ ≤ Cζ * T * (Real.log (T + 2)) ^ 2 + Cχ * T * (Real.log (T + 2)) ^ 2 := by
        have h1 := hζ σ₀ T hσhalf0 hσlower hσ1 hT hzζ hsepζ
        have h2 := hχ σ₀ T hσhalf0 hσlower hσ1 hT hzχ hsepχ
        linarith
    _ = (Cζ + Cχ) * T * (Real.log (T + 2)) ^ 2 := by ring

/-! ## 3. The separated bound at the Phase 232 counting constant -/

/-- **The separated form holds for the Phase 232 counting constant
(Phase 237 common constants):** `∃ κ > 0, VerticalLogDerivBoundSeparated237 κ`.
The single pair of constants is `(Cv, c) = (Cζ + Cχ, 1)` of §2 (`c = 1` makes the
endpoint `σ₀ = 1/2` vacuous by `half_lt_of_lower237`). -/
theorem exists_verticalLogDerivBoundSeparated237 :
    ∃ κ : ℝ, 0 < κ ∧ VerticalLogDerivBoundSeparated237 κ := by
  obtain ⟨κ, C, hκ, hC, hbound, _hfac⟩ := zetaExtension_three_factor232
  obtain ⟨Cv, hCv, h⟩ :=
    exists_halfBand_verticalLogDerivBound237 (κ := κ) (θ := (1 : ℝ) / 2) (C := C)
      (by norm_num) hκ.le hC hbound (c := 1) (by norm_num)
  exact ⟨κ, hκ, Cv, 1, by norm_num, hCv,
    fun σ₀ T hT hhalf h1 hlower hsepζ hsepχ =>
      h σ₀ T hT (half_lt_of_lower237 (le_refl (1 : ℝ)) hT hhalf hlower)
        (half_lt_of_lower237 (le_refl (1 : ℝ)) hT hhalf hlower) h1 hlower hsepζ hsepχ⟩

/-! ## 4. Separation from the zero-free region

`PerronBandSeparationAll237 c` (`Phase237DedekindEdgeFinal` §1) asks for
`StripSeparation236 c σ₀ T ∧ ChiStripSeparation237 c σ₀ T` for *every* `σ₀` in
`[1 − c/(2 log²(T+2)), 1)`. This section records what the zero-free region
gives and what it cannot give:

* `stripSeparation236_of_zeroFreeRegion`, `chiStripSeparation237_of_zeroFreeRegion`:
  every zero in the zero-free region at `c` with height `≤ 2T` is separated by
  `c'/(2 log²(T+2))` whenever `4c' ≤ c` (because
  `log²(|Im ρ|+2) ≤ log²(2T+2) ≤ 4 log²(T+2)`);
* `perronBandSeparationAll237_of_zeroFreeRegion`: zero-free region at `c` +
  compact strip `⟹ PerronBandSeparationAll237 c'` for `4c' ≤ c`;
* `exists_perronBandSeparationAll237`: `∃ c > 0, PerronBandSeparationAll237 c`;
* `not_perronBandSeparationAll237_of_criticalZero`: `PerronBandSeparationAll237 c`
  is **false** for large `c` as soon as a zero on the critical line exists,
  because at `σ₀ = 1/2 = Re ρ` the required distance is `0`. Hence the
  `∀ c > 0` separation input of `exists_verticalLogDerivBound237_of_aboveBand`
  is unprovable. -/

/-- **Zeros of `ζ` in the zero-free region up to height `2T` are separated.**
Let `c > 0`, `c' > 0` with `4c' ≤ c`, and suppose `ζ` is zero-free on
`{Re s ≥ 1 − c/log²(|Im s|+2)}` above height `2`. Then for `T ≥ 3`,
`σ₀ ≥ 1 − c'/(2 log²(T+2))` and every nontrivial zero `ρ` with
`2 ≤ |Im ρ| ≤ 2T`,

`c'/(2 log²(T+2)) ≤ |σ₀ − Re ρ|`.

Proof: `Re ρ < 1 − c/log²(|Im ρ|+2)` (zero-free region) and
`log²(|Im ρ|+2) ≤ log²(2T+2) ≤ 4 log²(T+2)`, hence
`|σ₀ − Re ρ| ≥ σ₀ − Re ρ ≥ c/log²(|Im ρ|+2) − c'/(2 log²(T+2))
≥ c'/(log²(T+2)) − c'/(2 log²(T+2)) = c'/(2 log²(T+2))`. -/
theorem stripSeparation236_of_zeroFreeRegion {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hcc' : 4 * c' ≤ c)
    (hZFR : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re → riemannZeta s ≠ 0)
    {σ₀ T : ℝ} (hT : 3 ≤ T)
    (hσlower : 1 - c' / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀) :
    ∀ ρ : Zero190, 2 ≤ |(ρ : ℂ).im| → |(ρ : ℂ).im| ≤ 2 * T →
      c' / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re| := by
  intro ρ him2 himT
  have hLpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hL2pos : 0 < (Real.log (T + 2)) ^ 2 := pow_pos hLpos 2
  have hlogρpos : 0 < Real.log (|(ρ : ℂ).im| + 2) := Real.log_pos (by linarith)
  have hlogρ2pos : 0 < (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 := by positivity
  -- `log²(|Im ρ| + 2) ≤ 4 log²(T+2)`
  have hsq : (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 ≤ 4 * (Real.log (T + 2)) ^ 2 := by
    have h1 : Real.log (|(ρ : ℂ).im| + 2) ≤ Real.log ((T + 2) ^ 2) := by
      apply Real.log_le_log (by linarith)
      nlinarith
    have h2 : Real.log ((T + 2) ^ 2) = 2 * Real.log (T + 2) := Real.log_pow ..
    have h3 : Real.log (|(ρ : ℂ).im| + 2) ≤ 2 * Real.log (T + 2) := by rw [← h2]; exact h1
    calc (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 ≤ (2 * Real.log (T + 2)) ^ 2 :=
          pow_le_pow_left₀ hlogρpos.le h3 2
      _ = 4 * (Real.log (T + 2)) ^ 2 := by ring
  have hzero : riemannZeta ((ρ : ℂ)) = 0 := ρ.2.2.2
  -- the zero is left of the zero-free region: `Re ρ < 1 − c/log²(|Im ρ|+2)`
  have hre : (ρ : ℂ).re < 1 - c / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 := by
    by_contra hle
    exact hZFR (ρ : ℂ) him2 (not_lt.mp hle) hzero
  have hdiff : c / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2
      - c' / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ - (ρ : ℂ).re := by linarith
  have hmono : c' / (2 * (Real.log (T + 2)) ^ 2)
      ≤ c / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 - c' / (2 * (Real.log (T + 2)) ^ 2) := by
    have h1 : c / (4 * (Real.log (T + 2)) ^ 2) ≤ c / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 :=
      div_le_div_of_nonneg_left hc.le hlogρ2pos hsq
    have h2 : c' / (Real.log (T + 2)) ^ 2 ≤ c / (4 * (Real.log (T + 2)) ^ 2) := by
      rw [div_le_div_iff₀ hL2pos (by positivity)]
      nlinarith
    have hsplit : c' / (Real.log (T + 2)) ^ 2
        = c' / (2 * (Real.log (T + 2)) ^ 2) + c' / (2 * (Real.log (T + 2)) ^ 2) := by
      field_simp
      ring
    linarith
  exact le_trans hmono (le_trans hdiff (le_abs_self _))

/-- **Zeros of `L(χ₃)` in the zero-free region up to height `2T` are separated.**
`ZeroChi234` analogue of `stripSeparation236_of_zeroFreeRegion`. -/
theorem chiStripSeparation237_of_zeroFreeRegion {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hcc' : 4 * c' ≤ c)
    (hZFR : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re →
      DirichletCharacter.LFunction chi3Dir226 s ≠ 0)
    {σ₀ T : ℝ} (hT : 3 ≤ T)
    (hσlower : 1 - c' / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀) :
    ∀ ρ : ZeroChi234, 2 ≤ |(ρ : ℂ).im| → |(ρ : ℂ).im| ≤ 2 * T →
      c' / (2 * (Real.log (T + 2)) ^ 2) ≤ |σ₀ - (ρ : ℂ).re| := by
  intro ρ him2 himT
  have hLpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hL2pos : 0 < (Real.log (T + 2)) ^ 2 := pow_pos hLpos 2
  have hlogρpos : 0 < Real.log (|(ρ : ℂ).im| + 2) := Real.log_pos (by linarith)
  have hlogρ2pos : 0 < (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 := by positivity
  have hsq : (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 ≤ 4 * (Real.log (T + 2)) ^ 2 := by
    have h1 : Real.log (|(ρ : ℂ).im| + 2) ≤ Real.log ((T + 2) ^ 2) := by
      apply Real.log_le_log (by linarith)
      nlinarith
    have h2 : Real.log ((T + 2) ^ 2) = 2 * Real.log (T + 2) := Real.log_pow ..
    have h3 : Real.log (|(ρ : ℂ).im| + 2) ≤ 2 * Real.log (T + 2) := by rw [← h2]; exact h1
    calc (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 ≤ (2 * Real.log (T + 2)) ^ 2 :=
          pow_le_pow_left₀ hlogρpos.le h3 2
      _ = 4 * (Real.log (T + 2)) ^ 2 := by ring
  have hzero : DirichletCharacter.LFunction chi3Dir226 ((ρ : ℂ)) = 0 := ρ.2.2.2
  have hre : (ρ : ℂ).re < 1 - c / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 := by
    by_contra hle
    exact hZFR (ρ : ℂ) him2 (not_lt.mp hle) hzero
  have hdiff : c / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2
      - c' / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ - (ρ : ℂ).re := by linarith
  have hmono : c' / (2 * (Real.log (T + 2)) ^ 2)
      ≤ c / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 - c' / (2 * (Real.log (T + 2)) ^ 2) := by
    have h1 : c / (4 * (Real.log (T + 2)) ^ 2) ≤ c / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 :=
      div_le_div_of_nonneg_left hc.le hlogρ2pos hsq
    have h2 : c' / (Real.log (T + 2)) ^ 2 ≤ c / (4 * (Real.log (T + 2)) ^ 2) := by
      rw [div_le_div_iff₀ hL2pos (by positivity)]
      nlinarith
    have hsplit : c' / (Real.log (T + 2)) ^ 2
        = c' / (2 * (Real.log (T + 2)) ^ 2) + c' / (2 * (Real.log (T + 2)) ^ 2) := by
      field_simp
      ring
    linarith
  exact le_trans hmono (le_trans hdiff (le_abs_self _))

/-- **`PerronBandSeparationAll237 c'` from the zero-free region at `c ≥ 4c'` and
the compact strip.** For `c > 0`, `c' > 0` with `4c' ≤ c`, the combined
zero-free region at `c`, compact-strip widths `cζ`, `cχ` with `c' ≤ cζ`,
`c' ≤ cχ`, the separation conditions hold on the whole half-band:
`PerronBandSeparationAll237 c'`.

Proof: for a zero `ρ` with `|Im ρ| ≤ 2T`, either it is in the compact strip
`|Im ρ| < 2` (then `Re ρ < 1 − cζ` and `σ₀ ≥ 1 − c'/(2 log²(T+2))` give
`|σ₀ − Re ρ| ≥ cζ − c'/(2 log²) ≥ c'/(2 log²)`), or `2 ≤ |Im ρ|`, and then the
zero-free region gives `Re ρ < 1 − c/log²(|Im ρ|+2)` and
`stripSeparation236_of_zeroFreeRegion` applies. -/
theorem perronBandSeparationAll237_of_zeroFreeRegion {c c' cζ cχ : ℝ} (hc : 0 < c)
    (hc' : 0 < c') (hcc' : 4 * c' ≤ c)
    (hZFR : ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / (Real.log (|s.im| + 2)) ^ 2 ≤ s.re →
      riemannZeta s ≠ 0 ∧ DirichletCharacter.LFunction chi3Dir226 s ≠ 0)
    (hζstrip : SmallStripZeroFree200 cζ) (hχstrip : SmallStripLChi3ZeroFree237 cχ)
    (hcζ : c' ≤ cζ) (hcχ : c' ≤ cχ) :
    PerronBandSeparationAll237 c' := by
  intro σ₀ T hT hσhalf hσ1 hσlower
  constructor
  · -- the `ζ` separation
    intro ρ hIm
    by_cases hsmall : |(ρ : ℂ).im| < 2
    · -- compact strip
      have him2 : |(ρ : ℂ).im| ≤ 2 := hsmall.le
      have hne1 : ((ρ : ℂ)) ≠ 1 := by
        intro h
        have h1 := ρ.2.2.1
        rw [h] at h1
        simp at h1
      have hσζ : 1 - cζ ≤ σ₀ := by
        have hfrac : c' / (2 * (Real.log (T + 2)) ^ 2) ≤ cζ := by
          have h2 : (1 : ℝ) ≤ 2 * (Real.log (T + 2)) ^ 2 := by
            have hL1 : (1 : ℝ) ≤ Real.log (T + 2) := by
              rw [Real.le_log_iff_exp_le (by linarith)]
              linarith [Real.exp_one_lt_d9]
            nlinarith
          calc c' / (2 * (Real.log (T + 2)) ^ 2) ≤ c' / 1 :=
                div_le_div_of_nonneg_left hc'.le (by norm_num) h2
            _ = c' := div_one c'
            _ ≤ cζ := hcζ
        linarith
      have hre_lt : (ρ : ℂ).re < 1 - cζ := by
        by_contra hle
        exact hζstrip (ρ : ℂ) him2 (not_lt.mp hle) hne1 ρ.2.2.2
      have hhalf : c' / (2 * (Real.log (T + 2)) ^ 2) ≤ c' / 2 :=
        div_le_div_of_nonneg_left hc'.le (by norm_num) (by
          have hL1 : (1 : ℝ) ≤ Real.log (T + 2) := by
            rw [Real.le_log_iff_exp_le (by linarith)]
            linarith [Real.exp_one_lt_d9]
          nlinarith)
      have hmain : c' / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ - (ρ : ℂ).re := by linarith
      exact le_trans hmain (le_abs_self _)
    · have him2 : 2 ≤ |(ρ : ℂ).im| := not_lt.mp hsmall
      have hz := stripSeparation236_of_zeroFreeRegion hc hc' hcc'
        (fun s him hre => (hZFR s him hre).1) hT hσlower ρ him2 hIm
      exact hz
  · -- the `L(χ₃)` separation
    intro ρ hIm
    by_cases hsmall : |(ρ : ℂ).im| < 2
    · have him2 : |(ρ : ℂ).im| ≤ 2 := hsmall.le
      have hσχ : 1 - cχ ≤ σ₀ := by
        have hfrac : c' / (2 * (Real.log (T + 2)) ^ 2) ≤ cχ := by
          have h2 : (1 : ℝ) ≤ 2 * (Real.log (T + 2)) ^ 2 := by
            have hL1 : (1 : ℝ) ≤ Real.log (T + 2) := by
              rw [Real.le_log_iff_exp_le (by linarith)]
              linarith [Real.exp_one_lt_d9]
            nlinarith
          calc c' / (2 * (Real.log (T + 2)) ^ 2) ≤ c' / 1 :=
                div_le_div_of_nonneg_left hc'.le (by norm_num) h2
            _ = c' := div_one c'
            _ ≤ cχ := hcχ
        linarith
      have hre_lt : (ρ : ℂ).re < 1 - cχ := by
        by_contra hle
        exact hχstrip (ρ : ℂ) him2 (not_lt.mp hle) ρ.2.2.1.le ρ.2.2.2
      have hhalf : c' / (2 * (Real.log (T + 2)) ^ 2) ≤ c' / 2 :=
        div_le_div_of_nonneg_left hc'.le (by norm_num) (by
          have hL1 : (1 : ℝ) ≤ Real.log (T + 2) := by
            rw [Real.le_log_iff_exp_le (by linarith)]
            linarith [Real.exp_one_lt_d9]
          nlinarith)
      have hmain : c' / (2 * (Real.log (T + 2)) ^ 2) ≤ σ₀ - (ρ : ℂ).re := by linarith
      exact le_trans hmain (le_abs_self _)
    · have him2 : 2 ≤ |(ρ : ℂ).im| := not_lt.mp hsmall
      exact chiStripSeparation237_of_zeroFreeRegion hc hc' hcc'
        (fun s him hre => (hZFR s him hre).2) hT hσlower ρ him2 hIm

/-- **Some `c` satisfies `PerronBandSeparationAll237` (with `c ≤ 1`).** From the
combined zero-free region at `cZ` (`exists_verticalLogDerivBound_combined237`),
the compact-strip zero-free inputs at `cζ`, `cχ`
(`exists_smallStripZeroFree200_small237`,
`exists_smallStripLChi3ZeroFree237_zkr237`) and
`perronBandSeparationAll237_of_zeroFreeRegion` at
`c := min cZ (min cζ (min cχ 1))`, `c' := c/4 ≤ 1`. -/
theorem exists_perronBandSeparationAll237 :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ PerronBandSeparationAll237 c := by
  obtain ⟨-, cZ, hcZ, -, hZFR, -⟩ := exists_verticalLogDerivBound_combined237
  obtain ⟨cζ, hcζ, hζstrip⟩ := exists_smallStripZeroFree200_small237
  obtain ⟨cχ, hcχ, hχstrip⟩ := exists_smallStripLChi3ZeroFree237_zkr237
  set cmin : ℝ := min cZ (min cζ (min cχ 1)) with hcdef
  have hcmin0 : 0 < cmin := lt_min hcZ (lt_min hcζ (lt_min hcχ (by norm_num)))
  have hcminZ : cmin ≤ cZ := min_le_left _ _
  have hcminζ : cmin ≤ cζ := (min_le_right _ _).trans (min_le_left _ _)
  have hcminχ : cmin ≤ cχ := (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))
  have hcmin1 : cmin ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))
  refine ⟨cmin / 4, by positivity, by linarith, ?_⟩
  exact perronBandSeparationAll237_of_zeroFreeRegion (c := cmin) (c' := cmin / 4)
    hcmin0 (by positivity) (by linarith)
    (fun s him hre => hZFR s him (by
      have h : cmin / Real.log (|s.im| + 2) ^ 2 ≤ cZ / Real.log (|s.im| + 2) ^ 2 :=
        div_le_div_of_nonneg_right hcminZ (by positivity)
      linarith))
    hζstrip hχstrip (by linarith) (by linarith)

/-- **`PerronBandSeparationAll237 c` is false for large `c` at a critical-line
zero.** If `ρ` is a zero of `ζ` with `Re ρ = 1/2` and
`c ≥ log²(max 3 (|Im ρ|/2 + 1) + 2)`, then with `T := max 3 (|Im ρ|/2 + 1)`
(`3 ≤ T`, `|Im ρ| ≤ 2T`, `log²(T+2) ≤ c`) the point `σ₀ = 1/2` satisfies the
lower edge but `StripSeparation236 c (1/2) T` fails at `ρ` (the required
distance `c/(2 log²(T+2)) > 0` exceeds `|1/2 − 1/2| = 0`), so
`PerronBandSeparationAll237 c` is false. Zeros on the critical line exist
(Hardy's theorem), so `∀ c > 0, PerronBandSeparationAll237 c` fails: the
separation input of `exists_verticalLogDerivBound237_of_aboveBand` is not
provable. Compare `exists_perronBandSeparationAll237` (some `c` works) and
`exists_verticalLogDerivBound237` (§5, the input is provable as stated). -/
theorem not_perronBandSeparationAll237_of_criticalZero (ρ : Zero190)
    (hρ : (ρ : ℂ).re = 1 / 2) {c : ℝ}
    (hc : (Real.log (max 3 (|(ρ : ℂ).im| / 2 + 1) + 2)) ^ 2 ≤ c) :
    ¬ PerronBandSeparationAll237 c := by
  intro h
  set T : ℝ := max 3 (|(ρ : ℂ).im| / 2 + 1) with hTdef
  have hT3 : 3 ≤ T := le_max_left _ _
  have hTim : |(ρ : ℂ).im| ≤ 2 * T := by
    have h1 : |(ρ : ℂ).im| / 2 + 1 ≤ T := le_max_right _ _
    have h2 : |(ρ : ℂ).im| ≤ 2 * (|(ρ : ℂ).im| / 2 + 1) := by
      linarith [abs_nonneg (ρ : ℂ).im]
    linarith
  have hL2pos : 0 < (Real.log (T + 2)) ^ 2 := pow_pos (Real.log_pos (by linarith)) 2
  have hlower : 1 - c / (2 * (Real.log (T + 2)) ^ 2) ≤ 1 / 2 := by
    have h3 : (1 : ℝ) ≤ c / (Real.log (T + 2)) ^ 2 := by
      rw [le_div_iff₀ hL2pos]
      simpa using hc
    have h4 : (1 : ℝ) / 2 ≤ c / (2 * (Real.log (T + 2)) ^ 2) := by
      have h5 : c / (2 * (Real.log (T + 2)) ^ 2) = (c / (Real.log (T + 2)) ^ 2) / 2 := by
        ring
      rw [h5]
      linarith
    linarith
  have hsep := (h (1 / 2) T hT3 (by norm_num) (by norm_num) hlower).1
  have hd := hsep ρ hTim
  rw [hρ, sub_self, abs_zero] at hd
  have hpos : 0 < c / (2 * (Real.log (T + 2)) ^ 2) :=
    div_pos (lt_of_lt_of_le hL2pos hc) (mul_pos (by norm_num) hL2pos)
  linarith

/-! ## 5. The vertical input `VerticalLogDerivBound237` is provable

The original named input has `∃ c₀`; taking the small `c₀` of §4 (where the
separation holds by the zero-free region and the compact strip) and the band
edge forces `σ₀ > 1/2`, so the half-band bound of §2 applies to every `σ₀` in the
statement's range. -/

/-- **The vertical `L¹` input is provable at the Phase 232 counting constant:**
`∃ κ > 0, VerticalLogDerivBound237 κ`. The witness is `c₀` from
`exists_perronBandSeparationAll237` (with `c₀ ≤ 1`): for `T ≥ 3` and
`1/2 ≤ σ₀` with `1 − c₀/(2 log²(T+2)) ≤ σ₀`, `half_lt_of_lower237` gives
`σ₀ > 1/2`, the separation is `PerronBandSeparationAll237 c₀`, and
`exists_halfBand_verticalLogDerivBound237` bounds the integral. -/
theorem exists_verticalLogDerivBound237 :
    ∃ κ : ℝ, 0 < κ ∧ VerticalLogDerivBound237 κ := by
  obtain ⟨κ, C, hκ, hC, hbound, _hfac⟩ := zetaExtension_three_factor232
  obtain ⟨c0, hc0, hc01, hsep⟩ := exists_perronBandSeparationAll237
  obtain ⟨Cv, hCv, h⟩ :=
    exists_halfBand_verticalLogDerivBound237 (κ := κ) (θ := (1 : ℝ) / 2) (C := C)
      (by norm_num) hκ.le hC hbound hc0
  refine ⟨κ, hκ, Cv, c0, hc0, hCv, ?_⟩
  intro σ₀ T hT hhalf h1 hlower
  have hhalf' : 1 / 2 < σ₀ := half_lt_of_lower237 hc01 hT hhalf hlower
  obtain ⟨hsepζ, hsepχ⟩ := hsep σ₀ T hT hhalf h1 hlower
  exact h σ₀ T hT hhalf' hhalf' h1 hlower hsepζ hsepχ

end

end ProofGen.Erdos479
