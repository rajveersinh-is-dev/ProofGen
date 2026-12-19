module

public import ProofGen.Erdos479.Phase335KEdgeVertical
public import ProofGen.Erdos479.Phase333EdgeSeparation
public import ProofGen.Erdos479.Phase237LChi3Rate
public import ProofGen.Erdos479.Phase251M4Edge

/-!
# Erdős Problem 479: Phase 338KEdgeCorrected — the vertical edge bound for the
# counting constant and `c0` capped by the edge-separation constants

## What this file does

`KEdgeVertical237` (`Phase237DedekindEdgeFinal`) is the vertical half of the
Perron edge input `KEdgeBound237`.  The Phase 335 prover isolated the exact
obstruction: it is not provable with an *arbitrary* `κ` and for *all* `c0 > 0`,
because

1. every vertical `L¹` assembly in the tree needs a counting package
   `|idealSummatory K x − κ x| ≤ C x^θ`; only the specific constant of
   `zetaExtension_three_factor232` / `counting_three237` is available;
2. the edge abscissa `σ0 = 1 − c0/log(T+2)` lies below the zero-free region,
   so a zero can sit exactly at `Re ρ = σ0` unless `c0` is capped by the
   separation constants.

This file proves the corrected form:

* `exists_edgeSeparation237`: an explicit `cStar > 0` such that for every
  `0 < c0 ≤ cStar` and `T ≥ 3` both separations
  `StripSeparation236 (2 c0 log(T+2)) σ0 T`,
  `ChiStripSeparation237 (2 c0 log(T+2)) σ0 T` hold at
  `σ0 = 1 − c0/log(T+2)` (combining `stripSeparation236_edge237` with
  `chiStripSeparation237_of_im_le237`);
* `KEdgeVertical237_of_le_sep`: for a counting package `(κ, C)` of `ℚ(ω)` at
  `θ = 1/2`, separation at the edge for `c0 ≤ cStar`, there is `Ke ≥ 0` with the
  vertical edge integral `≤ Ke·X/(log X)²` eventually in `X`, for every
  `0 < c0 ≤ cStar`;
* `exists_KEdgeVertical237_capped`: the same with `κ` the Phase 232 counting
  constant and the separation discharged, i.e. fully unconditional in `c0 ≤ cStar`.

The full `KEdgeVertical237` (arbitrary `κ`, all `c0 > 0`) remains **OPEN**: the
uncapped `c0` edge is not separated from the zeros, and the lower cap is needed
in the proof because the pole integral `∫ ‖(s−1)⁻¹‖` is only controlled through
`1/|σ0−1| = log(T+2)/c0`.  No infinitude is proved, and Erdős 479 remains
**OPEN**.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction NumberField

noncomputable section

/-! ## 1. Separation at the edge with an explicit cap `cStar` -/

/-- **Both separations at the edge, for `c0` capped.**  There is `cStar > 0` such
that for every `0 < c0 ≤ cStar` and `T ≥ 3` the abscissa
`σ0 = 1 − c0/log(T+2)` is separated, at `c = 2 c0 log(T+2)`, from the real parts
of all nontrivial zeros of `ζ` and of `L(χ₃)` with `|Im ρ| ≤ 2T`.

The cap is the minimum of the constants of `stripSeparation236_edge237`
(`ζ`, `c/4`), `exists_Lchi3_zfr_log_width235` (`L(χ₃)`, `c/4`) and
`exists_smallStripLChi3ZeroFree237_zkr237` (compact strip, `c/2`). -/
theorem exists_edgeSeparation237 :
    ∃ cStar : ℝ, 0 < cStar ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ cStar → ∀ T : ℝ, 3 ≤ T →
      StripSeparation236 (2 * c0 * Real.log (T + 2)) (1 - c0 / Real.log (T + 2)) T ∧
      ChiStripSeparation237 (2 * c0 * Real.log (T + 2)) (1 - c0 / Real.log (T + 2)) T := by
  obtain ⟨czeta, hczeta, hzeta⟩ := stripSeparation236_edge237
  obtain ⟨cchiZ, hcchiZ, hchiZ⟩ := exists_Lchi3_zfr_log_width235
  obtain ⟨cchiS, hcchiS, hchiS⟩ := exists_smallStripLChi3ZeroFree237_zkr237
  refine ⟨min (czeta / 4) (min (cchiS / 2) (cchiZ / 4)), ?_, ?_⟩
  · exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  intro c0 hc0 hc0Star T hT
  have hc0zeta : 4 * c0 ≤ czeta := by
    have := le_trans hc0Star (min_le_left _ _); linarith
  have hc0chiS : c0 ≤ cchiS / 2 := by
    have := le_trans hc0Star (le_trans (min_le_right _ _) (min_le_left _ _)); linarith
  have hc0chiZ : 4 * c0 ≤ cchiZ := by
    have := le_trans hc0Star (le_trans (min_le_right _ _) (min_le_right _ _)); linarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hLpos : (0 : ℝ) < Real.log (T + 2) := Real.log_pos (by linarith)
  have hL1 : (1 : ℝ) ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hcpos : (0 : ℝ) < 2 * c0 * Real.log (T + 2) := by positivity
  constructor
  · exact hzeta c0 hc0 hc0zeta T hT
  · have hLc : 2 * c0 * Real.log (T + 2) ≤ cchiS * (Real.log (T + 2)) ^ 2 := by
      have h2 : 2 * c0 ≤ cchiS * Real.log (T + 2) := by
        have := mul_le_mul_of_nonneg_left hL1 hcchiS.le
        linarith
      calc 2 * c0 * Real.log (T + 2)
          ≤ (cchiS * Real.log (T + 2)) * Real.log (T + 2) :=
            mul_le_mul_of_nonneg_right h2 hLpos.le
        _ = cchiS * (Real.log (T + 2)) ^ 2 := by ring
    have hcchi : 2 * (2 * c0 * Real.log (T + 2)) ≤ cchiZ * Real.log (T + 2) := by
      have h : 2 * (2 * c0 * Real.log (T + 2)) = (4 * c0) * Real.log (T + 2) := by ring
      rw [h]
      exact mul_le_mul_of_nonneg_right hc0chiZ hLpos.le
    have h := chiStripSeparation237_of_im_le237 (cχ := cchiZ) (c0 := cchiS)
      (c := 2 * c0 * Real.log (T + 2)) (T := T) hchiZ hcchiS hchiS hcpos hT0 hLc hcchi
    have hsig : sigma199 (2 * c0 * Real.log (T + 2)) T = 1 - c0 / Real.log (T + 2) := by
      rw [sigma199, delta199]
      field_simp
    rwa [hsig] at h

/-! ## 2. The vertical edge bound for the counting constant and `c0 ≤ cStar`

The analytic content is the norm decomposition of the Perron integrand
(`norm_perronIntegrandK230_le251`), the `c`-uniform half-band `L¹` bound
`exists_halfBand_verticalLogDerivBound_uniform237`, and the crude pole bound
`1/‖s−1‖ ≤ 1/|σ0−1| = log(T+2)/c0`.  The super-polynomial decay
`X^{σ0−1} = exp(−c0 log X/log(T+2))` (`T = (log X)^4`) absorbs every power of
`log X` and `log(T+2)` (`eventually_const_mul_rpow_sigma_mul_log_pow_le_div251`). -/

/-- **Vertical edge bound, corrected: counting constant and `c0 ≤ cStar`.**
Let `(κ, C)` be a counting package of `ℚ(ω)` at `θ = 1/2` (`0 ≤ κ`), `cStar > 0`
and suppose both separations hold at the edge for every `0 < c0 ≤ cStar`.
Then there is `Ke ≥ 0` with
`∫_{−T}^{T} ‖perronIntegrandK230 ℚ(ω) κ X (σ0+it)‖ dt ≤ Ke·X/(log X)²`
eventually in `X`, for every `0 < c0 ≤ cStar`, `σ0 = 1 − c0/log(T+2)`,
`T = height199 X`.

This is the `c0`-capped (and `κ`-specific) form of `KEdgeVertical237`; the full
statement remains open. -/
theorem KEdgeVertical237_of_le_sep
    {kappa C : ℝ} (hkappa : 0 ≤ kappa) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x →
      |(idealSummatory (CyclotomicField 3 ℚ) x) - kappa * x| ≤ C * x ^ ((1 : ℝ) / 2))
    {cStar : ℝ} (hcStar : 0 < cStar)
    (hsep : ∀ c0 : ℝ, 0 < c0 → c0 ≤ cStar → ∀ T : ℝ, 3 ≤ T →
      StripSeparation236 (2 * c0 * Real.log (T + 2)) (1 - c0 / Real.log (T + 2)) T ∧
      ChiStripSeparation237 (2 * c0 * Real.log (T + 2)) (1 - c0 / Real.log (T + 2)) T) :
    ∃ Ke : ℝ, 0 ≤ Ke ∧ ∀ c0 : ℝ, 0 < c0 → c0 ≤ cStar → ∀ᶠ X : ℕ in atTop,
      (∫ t in (-(height199 X))..height199 X,
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) kappa X
            (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Ke * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨Cv, hCv, hCv'⟩ := exists_halfBand_verticalLogDerivBound_uniform237
    (κ := kappa) (θ := (1 : ℝ) / 2) (C := C) (by norm_num) hkappa hC hbound
  refine ⟨2, by norm_num, ?_⟩
  intro c0 hc0 hc0Star
  have hdecP := eventually_const_mul_rpow_sigma_mul_log_pow_le_div251
    (c := c0) hc0 (K := 4 / c0) (by positivity) (m := 6) (A := 1)
  have hdecH := eventually_const_mul_rpow_sigma_mul_log_pow_le_div251
    (c := c0) hc0 (K := 2 * Cv) (by positivity) (m := 6) (A := 2)
  have hLX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hBigEv : ∀ᶠ X : ℕ in atTop,
      max 3 (max (2 * c0) (max 1 (1 / (2 * c0))))
        < Real.log (Real.log (X : ℝ)) := by
    have hll : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hLX
    exact hll.eventually (eventually_gt_atTop _)
  filter_upwards [hdecP, hdecH, hBigEv, eventually_ge_atTop 8] with X hdecPX hdecHX hBigX hX8
  have hX3 : 3 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := by
    have := one_le_log_three237 hX3
    linarith
  have hL2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
    have h8 : Real.log 8 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hX8)
    have hlog8 : (2 : ℝ) ≤ Real.log 8 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hexp : Real.exp 2 < 8 := by
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        calc Real.exp 2 = (Real.exp 1) ^ 2 := hsq
          _ < (2.7182818286) ^ 2 :=
              pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
          _ < 8 := by norm_num
      exact hexp.le
    linarith
  have hTnonneg : (0 : ℝ) ≤ height199 X := by rw [height199]; positivity
  have hTpos : (0 : ℝ) < height199 X + 2 := by linarith
  have hlogTpos : (0 : ℝ) < Real.log (height199 X + 2) := Real.log_pos (by linarith)
  have hT3 : 3 ≤ height199 X := by
    rw [height199]
    calc (3 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ (Real.log (X : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
  -- `log(T+2) > 2c0`, `> 1`, `> 1/(2c0)`
  have hlogT4 : 4 * Real.log (Real.log (X : ℝ)) ≤ Real.log (height199 X + 2) := by
    rw [height199]
    have hpos : (0 : ℝ) < (Real.log (X : ℝ)) ^ 4 := by positivity
    have hle : (Real.log (X : ℝ)) ^ 4 ≤ (Real.log (X : ℝ)) ^ 4 + 2 := by linarith
    have h := Real.log_le_log hpos hle
    have h2 : Real.log ((Real.log (X : ℝ)) ^ 4) = 4 * Real.log (Real.log (X : ℝ)) := by
      rw [Real.log_pow]; push_cast; ring
    linarith [h2 ▸ h]
  have hlt2c : 2 * c0 < Real.log (height199 X + 2) := by
    have h : 2 * c0 ≤ max 3 (max (2 * c0) (max 1 (1 / (2 * c0)))) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h' : 2 * c0 < Real.log (Real.log (X : ℝ)) := lt_of_le_of_lt h hBigX
    linarith [hlogT4]
  have hltinv : 1 / (2 * c0) < Real.log (height199 X + 2) := by
    have h : 1 / (2 * c0) ≤ max 3 (max (2 * c0) (max 1 (1 / (2 * c0)))) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h' : 1 / (2 * c0) < Real.log (Real.log (X : ℝ)) := lt_of_le_of_lt h hBigX
    linarith [hlogT4]
  have hlt1 : 1 < Real.log (height199 X + 2) := by
    have h : 1 ≤ max 3 (max (2 * c0) (max 1 (1 / (2 * c0)))) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h' : 1 < Real.log (Real.log (X : ℝ)) := lt_of_le_of_lt h hBigX
    linarith [hlogT4]
  have hs1 : 1 - c0 / Real.log (height199 X + 2) < 1 := by
    have h : 0 < c0 / Real.log (height199 X + 2) := div_pos hc0 hlogTpos
    linarith
  have hshalf : (1 : ℝ) / 2 ≤ 1 - c0 / Real.log (height199 X + 2) := by
    have h : c0 / Real.log (height199 X + 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogTpos]; linarith
    linarith
  have hshalf' : (1 : ℝ) / 2 < 1 - c0 / Real.log (height199 X + 2) := by
    have h : c0 / Real.log (height199 X + 2) < 1 / 2 := by
      rw [div_lt_iff₀ hlogTpos]; linarith
    linarith
  have hspos : (0 : ℝ) < 1 - c0 / Real.log (height199 X + 2) := by linarith
  have hc1 : 1 ≤ 2 * c0 * Real.log (height199 X + 2) := by
    have h := mul_lt_mul_of_pos_left hltinv (by positivity : (0 : ℝ) < 2 * c0)
    have h1 : 2 * c0 * (1 / (2 * c0)) = 1 := by field_simp
    linarith [h1 ▸ h]
  have hsep' := hsep c0 hc0 hc0Star (height199 X) hT3
  have hsepzeta : StripSeparation236 (2 * c0 * Real.log (height199 X + 2))
      (1 - c0 / Real.log (height199 X + 2)) (height199 X) := hsep'.1
  have hsepchi : ChiStripSeparation237 (2 * c0 * Real.log (height199 X + 2))
      (1 - c0 / Real.log (height199 X + 2)) (height199 X) := hsep'.2
  -- zero-free segment from separation
  have hzzeta : ∀ t : ℝ, |t| ≤ height199 X →
      riemannZeta (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t ht hzero
    have hre : (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re
        = 1 - c0 / Real.log (height199 X + 2) := by simp
    have hρ : NontrivialZero189
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      ⟨by rw [hre]; linarith, by rw [hre]; linarith, hzero⟩
    have h2T : |((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) : ℂ).im|
        ≤ 2 * height199 X := by
      have him : (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him]
      linarith [abs_nonneg t, hTnonneg]
    have hd := hsepzeta ⟨_, hρ⟩ h2T
    rw [hre, sub_self, abs_zero] at hd
    have hpos : (0 : ℝ) < (2 * c0 * Real.log (height199 X + 2))
        / (2 * (Real.log (height199 X + 2)) ^ 2) := by positivity
    linarith
  have hzchi : ∀ t : ℝ, |t| ≤ height199 X →
      DirichletCharacter.LFunction chi3Dir226
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t ht hzero
    have hre : (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I).re
        = 1 - c0 / Real.log (height199 X + 2) := by simp
    have hρ : NontrivialLZero232
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      ⟨by rw [hre]; linarith, by rw [hre]; linarith, hzero⟩
    have h2T : |((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) : ℂ).im|
        ≤ 2 * height199 X := by
      have him : (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him]
      linarith [abs_nonneg t, hTnonneg]
    have hd := hsepchi ⟨_, hρ⟩ h2T
    rw [hre, sub_self, abs_zero] at hd
    have hpos : (0 : ℝ) < (2 * c0 * Real.log (height199 X + 2))
        / (2 * (Real.log (height199 X + 2)) ^ 2) := by positivity
    linarith
  -- `H` does not vanish on the segment
  have hs1at : ∀ t : ℝ,
      (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro t h
    have hre := congrArg Complex.re h
    simp at hre
    have hpos : 0 < c0 / Real.log (height199 X + 2) := div_pos hc0 hlogTpos
    have hzero : c0 / Real.log (height199 X + 2) = 0 := by simpa using hre
    exact (ne_of_gt hpos) hzero
  have hHne : ∀ t : ℝ, |t| ≤ height199 X →
      zetaExtension (CyclotomicField 3 ℚ) kappa
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t ht
    rw [zetaExtension_three_eq230 (θ := (1 : ℝ) / 2) (C := C) (by norm_num) hkappa hC hbound
      (s := ((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      (by simpa using hshalf')]
    refine mul_ne_zero ?_ ?_
    · rw [riemannZeta₁_ne_zero_iff237 (hs1at t)]
      exact hzzeta t ht
    · exact hzchi t ht
  -- interval integrability
  have hTT : (-(height199 X)) ≤ height199 X := by linarith
  have hIntH : IntervalIntegrable (fun t : ℝ =>
      ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    apply ContinuousOn.intervalIntegrable
    intro t0 ht0
    rw [Set.uIcc_of_le hTT] at ht0
    have ht0' : |t0| ≤ height199 X := abs_le.mpr ⟨ht0.1, ht0.2⟩
    have hHne0 := hHne t0 ht0'
    have hdiff : DifferentiableAt ℂ
        (fun z => deriv (zetaExtension (CyclotomicField 3 ℚ) kappa) z
          / zetaExtension (CyclotomicField 3 ℚ) kappa z)
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t0 : ℂ) * Complex.I) :=
      differentiableAt_logDerivH230 (K := CyclotomicField 3 ℚ) (κ := kappa) (θ := (1 : ℝ) / 2)
        (C := C) hC hbound (by simpa using hshalf') hHne0
    have hline : ContinuousAt (line199 (1 - c0 / Real.log (height199 X + 2))) t0 :=
      continuousAt_line199 _ t0
    have hcomp : ContinuousAt (fun t : ℝ =>
        logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) t0 := by
      have h4 : ContinuousAt
          ((fun z => deriv (zetaExtension (CyclotomicField 3 ℚ) kappa) z
            / zetaExtension (CyclotomicField 3 ℚ) kappa z)
            ∘ line199 (1 - c0 / Real.log (height199 X + 2))) t0 :=
        ContinuousAt.comp (f := fun t : ℝ =>
            ((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          (x := t0) hdiff.continuousAt (by fun_prop)
      have hfun : ((fun z => deriv (zetaExtension (CyclotomicField 3 ℚ) kappa) z
            / zetaExtension (CyclotomicField 3 ℚ) kappa z)
            ∘ line199 (1 - c0 / Real.log (height199 X + 2)))
          = fun t : ℝ => logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
              (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        funext t
        rfl
      rwa [hfun] at h4
    exact hcomp.norm.continuousWithinAt
  have hIntPole : IntervalIntegrable (fun t : ℝ =>
      1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖)
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    apply Continuous.intervalIntegrable
    have hne : ∀ t : ℝ,
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0 := by
      intro t h
      have h' : (1 - c0 / Real.log (height199 X + 2)) - 1 = 0 := by
        simpa using congrArg Complex.re h
      have hpos : 0 < c0 / Real.log (height199 X + 2) := div_pos hc0 hlogTpos
      linarith
    have hcont : Continuous (fun t : ℝ =>
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) := by
      fun_prop
    have h1 : Continuous (fun t : ℝ =>
        (‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖)⁻¹) :=
      hcont.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hne t))
    simpa [Pi.mul_def, one_div] using h1
  have hIntMajor : IntervalIntegrable (fun t : ℝ =>
      2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
        (1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖
          + ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
              (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖))
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    have h := (hIntPole.add hIntH).const_mul
      (2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)))
    simpa [smul_eq_mul] using h
  -- pointwise bound
  have hpoint : ∀ t : ℝ,
      ‖perronIntegrandK230 (CyclotomicField 3 ℚ) kappa X
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
          (1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖
            + ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
                (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := by
    intro t
    have h1 := norm_perronIntegrandK230_le251 (K := CyclotomicField 3 ℚ) (κ := kappa) (X := X)
      (by omega : 0 < X)
      (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    have hre : ((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
        = 1 - c0 / Real.log (height199 X + 2) := by simp
    rw [hre] at h1
    have hnorm : 1 - c0 / Real.log (height199 X + 2)
        ≤ ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have h := Complex.abs_re_le_norm
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      rw [hre, abs_of_pos hspos] at h
      exact h
    have hinv : 1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 := by
      calc 1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ 1 / (1 - c0 / Real.log (height199 X + 2)) :=
            one_div_le_one_div_of_le hspos hnorm
        _ ≤ 2 := by
            rw [div_le_iff₀ hspos]; linarith
    have h3 : (0 : ℝ) ≤ 1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖
          + ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
              (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      positivity
    have h4 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) :=
      Real.rpow_nonneg hXpos.le _
    calc ‖perronIntegrandK230 (CyclotomicField 3 ℚ) kappa X
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
            * (1 / ‖(((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
            * (1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖
              + ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := h1
      _ ≤ (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) * 2
            * (1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖
              + ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv h4) h3
      _ = 2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
            (1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖
              + ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := by
          ring
  have hIntPerron : IntervalIntegrable (fun t : ℝ =>
      ‖perronIntegrandK230 (CyclotomicField 3 ℚ) kappa X
        (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-(height199 X)) (height199 X) := by
    refine IntervalIntegrable.mono_fun' hIntMajor ?_ ?_
    · have hcontF : ContinuousOn (fun t : ℝ =>
          perronIntegrandK230 (CyclotomicField 3 ℚ) kappa X
            (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I))
          (Set.uIcc (-(height199 X)) (height199 X)) := by
        intro t0 ht0
        rw [Set.uIcc_of_le hTT] at ht0
        have ht0' : |t0| ≤ height199 X := abs_le.mpr ⟨ht0.1, ht0.2⟩
        have hs0 : (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t0 : ℂ) * Complex.I) ≠ 0 := by
          intro h
          have h' := congrArg Complex.re h
          simp at h'
          linarith [hspos]
        have hdiff := differentiableAt_perronK230 (K := CyclotomicField 3 ℚ) (κ := kappa)
          (θ := (1 : ℝ) / 2) (C := C) (X := X) (by omega : X ≠ 0) hC hbound
          (by simpa using hshalf') hs0 (hs1at t0) (hHne t0 ht0')
        have hcont : ContinuousAt (fun t : ℝ =>
            perronIntegrandK230 (CyclotomicField 3 ℚ) kappa X
              (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) t0 :=
          ContinuousAt.comp (f := fun t : ℝ =>
              ((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
            (x := t0) hdiff.continuousAt (by fun_prop)
        exact hcont.continuousWithinAt
      exact ((hcontF.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).norm
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hpoint t
  -- integral bound
  have hmain : (∫ t in (-(height199 X))..height199 X,
        ‖perronIntegrandK230 (CyclotomicField 3 ℚ) kappa X
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ 2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
          ((2 * height199 X * Real.log (height199 X + 2) / c0)
            + Cv * height199 X * (Real.log (height199 X + 2)) ^ 2) := by
    have hmono := intervalIntegral.integral_mono_on hTT hIntPerron hIntMajor (fun t _ => hpoint t)
    have hIntEq : (∫ t in (-(height199 X))..height199 X,
          2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
            (1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖
              + ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
                  (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖))
        = 2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
            ((∫ t in (-(height199 X))..height199 X,
                1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖)
              + (∫ t in (-(height199 X))..height199 X,
                  ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
                    (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hIntPole hIntH]
    have hPole : (∫ t in (-(height199 X))..height199 X,
        1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖)
        ≤ 2 * height199 X * Real.log (height199 X + 2) / c0 := by
      have hsm1 : |(1 - c0 / Real.log (height199 X + 2)) - 1|
          = c0 / Real.log (height199 X + 2) := by
        rw [show (1 - c0 / Real.log (height199 X + 2)) - 1
          = -(c0 / Real.log (height199 X + 2)) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      have hle : ∀ t : ℝ,
          1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖
            ≤ Real.log (height199 X + 2) / c0 := by
        intro t
        have hp1 : (1 : ℝ)
            / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖
            ≤ 1 / |(1 - c0 / Real.log (height199 X + 2)) - 1| := by
          apply one_div_le_one_div_of_le
          · rw [hsm1]; positivity
          · exact abs_sub_one_le_norm_sub_one251 _ _
        rw [hsm1, one_div_div] at hp1
        exact hp1
      calc (∫ t in (-(height199 X))..height199 X,
          1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖)
          ≤ ∫ t in (-(height199 X))..height199 X, (Real.log (height199 X + 2) / c0) :=
            intervalIntegral.integral_mono_on hTT hIntPole intervalIntegrable_const (fun x _ => hle x)
        _ = 2 * height199 X * Real.log (height199 X + 2) / c0 := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
    have hH : (∫ t in (-(height199 X))..height199 X,
        ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * height199 X * (Real.log (height199 X + 2)) ^ 2 := by
      have hslower : 1 - (2 * c0 * Real.log (height199 X + 2))
            / (2 * (Real.log (height199 X + 2)) ^ 2)
          ≤ 1 - c0 / Real.log (height199 X + 2) := by
        have hLne : Real.log (height199 X + 2) ≠ 0 := ne_of_gt hlogTpos
        rw [show 1 - (2 * c0 * Real.log (height199 X + 2))
              / (2 * (Real.log (height199 X + 2)) ^ 2)
            = 1 - c0 / Real.log (height199 X + 2) by
          field_simp]
      exact hCv' (2 * c0 * Real.log (height199 X + 2)) hc1
        (1 - c0 / Real.log (height199 X + 2)) (height199 X) hT3 hshalf'
        hshalf' hs1 hslower hsepzeta hsepchi
    calc (∫ t in (-(height199 X))..height199 X,
          ‖perronIntegrandK230 (CyclotomicField 3 ℚ) kappa X
            (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ ∫ t in (-(height199 X))..height199 X,
            2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
              (1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖
                + ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
                    (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := hmono
      _ = 2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
            ((∫ t in (-(height199 X))..height199 X,
                1 / ‖((((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1)‖)
              + (∫ t in (-(height199 X))..height199 X,
                  ‖logDeriv (zetaExtension (CyclotomicField 3 ℚ) kappa)
                    (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)) := hIntEq
      _ ≤ 2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
            ((2 * height199 X * Real.log (height199 X + 2) / c0)
              + Cv * height199 X * (Real.log (height199 X + 2)) ^ 2) := by
          apply mul_le_mul_of_nonneg_left (add_le_add hPole hH)
          positivity
  -- decay: the two terms fit in `X/(log X)²`
  have hT4 : height199 X = (Real.log (X : ℝ)) ^ 4 := rfl
  have hdecPX' : (4 / c0) * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
      * Real.log (height199 X + 2) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    simpa using hdecPX
  have hdecHX' : (2 * Cv) * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
      * (Real.log (height199 X + 2)) ^ 2 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
    simpa using hdecHX
  have htermP : (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
        * (4 * height199 X * Real.log (height199 X + 2) / c0)
      ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hdecPX' (pow_nonneg hLpos.le 4)
    have heq : (X : ℝ) / (Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ 4
        = (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      field_simp
    have heq2 : (4 / c0) * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
          * Real.log (height199 X + 2) * (Real.log (X : ℝ)) ^ 4
        = (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
          * (4 * height199 X * Real.log (height199 X + 2) / c0) := by
      rw [hT4]; ring
    rwa [heq, heq2] at hmul
  have htermH : (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
        * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2)
      ≤ (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hdecHX' (pow_nonneg hLpos.le 4)
    have heq : (X : ℝ) / (Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ 4
        = (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      field_simp
    have heq2 : (2 * Cv) * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
          * (Real.log (height199 X + 2)) ^ 2 * (Real.log (X : ℝ)) ^ 4
        = 2 * ((X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
          * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2)) := by
      rw [hT4]; ring
    rw [heq, heq2] at hmul
    have hhalf : (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2)
        = (X : ℝ) / (Real.log (X : ℝ)) ^ 2 / 2 := by
      rw [div_div, mul_comm 2]
    rw [hhalf]
    linarith [hmul]
  calc (∫ t in (-(height199 X))..height199 X,
        ‖perronIntegrandK230 (CyclotomicField 3 ℚ) kappa X
          (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ 2 * (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2)) *
          ((2 * height199 X * Real.log (height199 X + 2) / c0)
            + Cv * height199 X * (Real.log (height199 X + 2)) ^ 2) := hmain
    _ = 2 * ((X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
            * (4 * height199 X * Real.log (height199 X + 2) / c0) / 2
          + (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
            * (Cv * height199 X * (Real.log (height199 X + 2)) ^ 2)) := by ring
    _ ≤ 2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2 / 2
          + (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2)) := by
        have h1 : (X : ℝ) ^ (1 - c0 / Real.log (height199 X + 2))
              * (4 * height199 X * Real.log (height199 X + 2) / c0) / 2
            ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 / 2 := by
          apply div_le_div_of_nonneg_right htermP (by norm_num)
        linarith [h1, htermH]
    _ = 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        have h : (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2)
            = (X : ℝ) / (Real.log (X : ℝ)) ^ 2 / 2 := by
          rw [div_div, mul_comm 2]
        rw [h]; ring

/-! ## 3. Fully discharged `c0`-capped form at the Phase 232 counting constant -/

/-- **The corrected vertical edge bound at the Phase 232 counting constant.**
There are `κ > 0`, `cStar > 0` and `Ke ≥ 0` such that for every `0 < c0 ≤ cStar`,
eventually in `X`, the vertical edge integral of `perronIntegrandK230 ℚ(ω) κ` at
`σ0 = 1 − c0/log(T+2)`, `T = height199 X`, is `≤ Ke·X/(log X)²`.

This is `KEdgeVertical237` with `κ` the specific counting constant of
`zetaExtension_three_factor232` and `c0` capped by `exists_edgeSeparation237`;
the uncapped statement remains open. -/
theorem exists_KEdgeVertical237_capped :
    ∃ kappa : ℝ, 0 < kappa ∧ ∃ cStar : ℝ, 0 < cStar ∧ ∃ Ke : ℝ, 0 ≤ Ke ∧
      ∀ c0 : ℝ, 0 < c0 → c0 ≤ cStar → ∀ᶠ X : ℕ in atTop,
        (∫ t in (-(height199 X))..height199 X,
            ‖perronIntegrandK230 (CyclotomicField 3 ℚ) kappa X
              (((1 - c0 / Real.log (height199 X + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
          ≤ Ke * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨kappa, C, hkappa, hC, hbound, _hfac⟩ := zetaExtension_three_factor232
  obtain ⟨cStar, hcStar, hsep⟩ := exists_edgeSeparation237
  obtain ⟨Ke, hKe, hKe'⟩ := KEdgeVertical237_of_le_sep hkappa.le hC hbound hcStar hsep
  exact ⟨kappa, hkappa, cStar, hcStar, Ke, hKe, hKe'⟩

end

end ProofGen.Erdos479
