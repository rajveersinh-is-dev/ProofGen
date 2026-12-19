module

public import ProofGen.Erdos479.Phase251ChiStripLower
public import ProofGen.Erdos479.Phase339GoodHeightEdge
public import ProofGen.Erdos479.Phase341ChiLeftLogDeriv
public import ProofGen.Erdos479.Phase346ChiNarrowStrip

/-!
# Phase 347: a good-height left log-derivative bound for `L(·, χ₃)`

## Goal

`Phase251ChiStripLower.lean` records the sharp χ left-half input
`ChiLeftLogDerivSharp251` (`:603`) and the strip lower bound
`ChiStripLogLower251` (`:639`); Phase 346 has now proved the narrow-strip input
`ChiNarrowStripLower251` (`chiNarrowStripLower251`).  This file proves a
good-height version of the left log-derivative bound and documents the exact
obstruction to the fully unconditional form.

## What is proved

* §1 `exists_norm_logDeriv_LFunction_chi3_le_sq_of_good_height_narrow`: the
  unconditional `(log T)²` bound in the narrow strip that is actually available,
  `1 - width159 Cd2 T' ≤ σ ≤ 1`, at a good height separated from every
  `L(χ₃)`-zero height by `goodHeightChiConst339/log(T+2)`.  The lower bound `V`
  at the centre is Phase 346's narrow-strip lower bound; the upper bound and the
  zero-free disc are `log_norm_LFunction_chi3_le_disc251` and the separation.
* §2 `chiStripLogLower251_of_chiLeftLogDerivSharp251`: the sharp input plus
  Phase 346's narrow strip imply `ChiStripLogLower251` (this is
  `chiStripLogLower_of_leftLogDerivSharpChi251` applied to
  `chiNarrowStripLower251`).  So `ChiStripLogLower251` now has a *single* named
  input left, `ChiLeftLogDerivSharp251`.
* §3 `exists_norm_logDeriv_LFunction_chi3_le_sq_of_good_height_of_stripLower`:
  the exact target conclusion, with one added hypothesis of the missing
  analytic content (a strip lower bound at the same good-height separation).

## The obstruction for the fully unconditional target

The Borel–Carathéodory step `norm_logDeriv_le_of_ball_L251` (Phase 341) bounds
`‖L'/L s‖` by `8(U - V + 1)/R` where `U` is an upper bound of `log ‖L‖` on the
disc of radius `R` and `V` a *lower* bound of `log ‖L s‖` at the centre.  With
`R = goodHeightChiConst339/log(T+2)` and `U = O(log T)`, the target's
`K·(log T)²` is reached exactly when `V ≥ -A·log T`.  The tree contains no such
lower bound for `L(χ₃)` on the whole range `1/2 ≤ Re s ≤ 1`:

* Phase 346 gives it only on the narrow strip `Re s ≥ 1 - width159 Cd2 (Im s)`,
  and `width159 Cd2 t ≍ t^{-5/8}/(log t)^5`, so this covers a
  `T^{-5/8}`-neighbourhood of `Re s = 1`, not `Re s` down to `1/2`;
* the `1/log` zero-free region (`exists_Lchi3_zfr_log_width235`) is
  nonvanishing only, with no explicit lower bound for `‖L‖`, and it also only
  covers `Re s ≥ 1 - c/log T`;
* the Hadamard zero sum `norm_tsum_zeroSummandWeightChi251` gives, at
  `δ ≍ 1/log T`, only `O(T·(log T)³)` (it loses a factor `T` on the far zeros),
  and removing that factor is exactly the open local zero count
  (`LocalZeroCountHyp184`-analogue, cf. the Phase 341 report).

Hence the target's `(log T)²` bound on the *whole* segment `[1/2, 1]` is not
reachable from the current tree; §3 isolates the missing input.

This is a log-derivative bound on a strip away from zeros.  It does **not** by
itself give the horizontal edge and gives **no** infinitude statement.
Erdős 479 remains **OPEN**.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

/-! ## 1. Unconditional `(log T)²` bound in the narrow strip

At a good height the disc of radius `δ/4` (`δ = goodHeightChiConst339/log(T+2)`)
around `s` is zero-free and lies in `1/2 ≤ Re ≤ 2`, `|Im| ≥ 1`, so the disc
upper bound `log ‖L‖ ≤ log 3 + 8 log(‖z‖+2)` applies.  On the narrow strip
`1 - width159 Cd2 T' ≤ Re s` the value `log ‖L s‖` is bounded below by Phase
346's `strip_log_lower_narrow_chi251`.  The BC step then gives
`‖L'/L s‖ ≤ 32(U - V + 1)/δ = O((log T)²)`. -/

/-- **Good-height `(log T)²` log-derivative bound in the narrow strip.**  There
is `Cd2 ≥ 1` and `K > 0` such that for `T ≥ 3`, `T ≤ T' ≤ 2T`, `T'` at distance
`≥ goodHeightChiConst339/log(T+2)` from every `L(χ₃)`-zero height and
`1 - width159 Cd2 T' ≤ σ ≤ 1`,

`‖L'/L(σ + iT', χ₃)‖ ≤ K·(log (T+2))²`.

The strip restriction is essential: `width159 Cd2 t ≍ t^{-5/8}/(log t)^5`, and
no lower bound for `‖L(σ+iT', χ₃)‖` is available further to the left (see the
module docs). -/
theorem exists_norm_logDeriv_LFunction_chi3_le_sq_of_good_height_narrow :
    ∃ Cd2 : ℝ, 1 ≤ Cd2 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ T : ℝ, 3 ≤ T → ∀ T' : ℝ, T ≤ T' → T' ≤ 2 * T →
      (∀ ρ : ZeroChi234,
        goodHeightChiConst339 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)|) →
      ∀ σ : ℝ, 1 - width159 Cd2 T' ≤ σ → σ ≤ 1 →
        ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
          ≤ K * (Real.log (T + 2)) ^ 2 := by
  obtain ⟨Cd2, hCd1, h160⟩ := chiNarrowStripLower251
  obtain ⟨Cw, hCw0, hCw⟩ := exists_log_width_lower237 Cd2 hCd1
  have hK0 : 0 < 32 * (Real.log 3 + 17 + (3 * Cw + Real.log 196608 + 2) / 4)
      / goodHeightChiConst339 := by
    have h2 : (0 : ℝ) ≤ (3 * Cw + Real.log 196608 + 2) / 4 := by
      have h3 : (0 : ℝ) ≤ Real.log 196608 := Real.log_nonneg (by norm_num)
      linarith
    have h1 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    apply div_pos _ goodHeightChiConst339_pos
    nlinarith
  refine ⟨Cd2, hCd1,
    32 * (Real.log 3 + 17 + (3 * Cw + Real.log 196608 + 2) / 4) / goodHeightChiConst339,
    hK0, ?_⟩
  intro T hT T' hT1 hT2 hgood σ hσlo hσhi
  -- basic quantities
  have hlog1 : 1 ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hlogpos : 0 < Real.log (T + 2) := by linarith
  set L : ℝ := Real.log (T + 2) with hL
  set δ : ℝ := goodHeightChiConst339 / L with hδdef
  have hδ0 : 0 < δ := div_pos goodHeightChiConst339_pos hlogpos
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one hlogpos]
    exact le_trans goodHeightChiConst339_le_one (by rw [hL]; exact hlog1)
  have hT'3 : 3 ≤ T' := le_trans hT hT1
  have hT'pos : 0 < T' := by linarith
  have hT'abs : |T'| = T' := abs_of_nonneg hT'pos.le
  set s : ℂ := (σ : ℂ) + (T' : ℂ) * Complex.I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = T' := by simp [hs]
  have him1 : 1 ≤ |s.im| := by rw [hsim, hT'abs]; linarith
  have him2 : 2 ≤ |s.im| := by rw [hsim, hT'abs]; linarith
  have hwle : width159 Cd2 T' ≤ 1 / 4 :=
    width159_le_quarter hCd1 (by rw [hT'abs]; linarith)
  have hσ34 : (3 : ℝ) / 4 ≤ σ := by linarith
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
  -- `L s ≠ 0`
  have hLs : DirichletCharacter.LFunction chi3Dir226 s ≠ 0 :=
    LFunction_chi3_ne_zero_of_chiZeroSeparated251 hδ0 him1 hsep
  -- the narrow-strip lower bound gives the value `V` at `s`
  have hV : -(((3 * Cw + Real.log 196608 + 2) / 4) * L)
      ≤ Real.log ‖DirichletCharacter.LFunction chi3Dir226 s‖ := by
    have h := strip_log_lower_narrow_chi251 hCd1 hCw0 h160 hCw T T' σ hT hT1 hT2
      hσlo (by linarith)
    rw [hL]
    simpa [hs] using h
  -- the disc of radius `δ/4` around `s` is zero-free
  have hne : ∀ z ∈ Metric.ball s (δ / 4),
      DirichletCharacter.LFunction chi3Dir226 z ≠ 0 := by
    intro z hz hz0
    have hd : ‖z - s‖ < δ / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzre0 : 0 < z.re := by
      have h1 : -‖z - s‖ ≤ (z - s).re := (abs_le.mp (Complex.abs_re_le_norm (z - s))).1
      have h2 : z.re = σ + (z - s).re := by
        rw [hs]
        simp
      have h3 : σ - δ / 4 < z.re := by rw [h2]; linarith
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
  -- the upper bound `U` on the disc
  have hU : ∀ z ∈ Metric.ball s (δ / 4),
      Real.log ‖DirichletCharacter.LFunction chi3Dir226 z‖
        ≤ Real.log 3 + 8 * Real.log (‖s‖ + δ / 4 + 2) := by
    intro z hz
    have hd : ‖z - s‖ < δ / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzre0 : 1 / 2 ≤ z.re := by
      have h1 : -‖z - s‖ ≤ (z - s).re := (abs_le.mp (Complex.abs_re_le_norm (z - s))).1
      have h2 : z.re = σ + (z - s).re := by rw [hs]; simp
      have h3 : σ - δ / 4 < z.re := by rw [h2]; linarith
      have h4 : 1 / 2 ≤ σ - δ / 4 := by linarith
      linarith
    have hzre2 : z.re ≤ 2 := by
      have h1 : (z - s).re ≤ ‖z - s‖ := (abs_le.mp (Complex.abs_re_le_norm (z - s))).2
      have h2 : z.re = σ + (z - s).re := by rw [hs]; simp
      have h3 : z.re < σ + δ / 4 := by rw [h2]; linarith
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
      have h4 : |z.im - T'| < δ / 4 := lt_of_le_of_lt h2 hd
      rw [hT'abs] at htri
      linarith
    have hmain := log_norm_LFunction_chi3_le_disc251 hzre0 hzre2 hzim1
    have hnorm : ‖z‖ + 2 ≤ ‖s‖ + δ / 4 + 2 := by
      have : ‖z‖ ≤ ‖s‖ + ‖z - s‖ := by
        calc ‖z‖ = ‖s + (z - s)‖ := by ring_nf
          _ ≤ ‖s‖ + ‖z - s‖ := norm_add_le _ _
      linarith
    have harg1 : (0 : ℝ) < ‖z‖ + 2 := by linarith [norm_nonneg z]
    have harg2 : (0 : ℝ) < ‖s‖ + δ / 4 + 2 := by linarith [norm_nonneg s]
    linarith [Real.log_le_log harg1 hnorm]
  -- apply the BC step
  have hmain := norm_logDeriv_le_of_ball_L251 (c := s) (s := s) (R := δ / 4)
    (U := Real.log 3 + 8 * Real.log (‖s‖ + δ / 4 + 2))
    (V := -(((3 * Cw + Real.log 196608 + 2) / 4) * L))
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
  have hlog_arg : Real.log (‖s‖ + δ / 4 + 2) ≤ 2 * L := by
    have h1 : ‖s‖ + δ / 4 + 2 ≤ (T + 2) ^ 2 := by
      have hδq : δ / 4 ≤ 1 := by linarith
      nlinarith
    have harg : (0 : ℝ) < ‖s‖ + δ / 4 + 2 := by linarith [norm_nonneg s]
    calc Real.log (‖s‖ + δ / 4 + 2) ≤ Real.log ((T + 2) ^ 2) :=
          Real.log_le_log harg h1
      _ = 2 * L := by rw [hL, Real.log_pow]; push_cast; ring
  have hUle : Real.log 3 + 8 * Real.log (‖s‖ + δ / 4 + 2) ≤ Real.log 3 + 16 * L := by
    linarith
  have h3nonneg : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA1nonneg : (0 : ℝ) ≤ (3 * Cw + Real.log 196608 + 2) / 4 := by
    have h1 : (0 : ℝ) ≤ Real.log 196608 := Real.log_nonneg (by norm_num)
    linarith
  have hsum_le : Real.log 3 + 8 * Real.log (‖s‖ + δ / 4 + 2)
        + ((3 * Cw + Real.log 196608 + 2) / 4) * L + 1
      ≤ (Real.log 3 + 17 + (3 * Cw + Real.log 196608 + 2) / 4) * L := by
    nlinarith [hUle, hA1nonneg, hlog1, h3nonneg]
  have hstep : 8 * ((Real.log 3 + 8 * Real.log (‖s‖ + δ / 4 + 2))
        - (-(((3 * Cw + Real.log 196608 + 2) / 4) * L)) + 1) / (δ / 4)
      = 32 * (Real.log 3 + 8 * Real.log (‖s‖ + δ / 4 + 2)
          + ((3 * Cw + Real.log 196608 + 2) / 4) * L + 1) * L
        / goodHeightChiConst339 := by
    rw [hδdef]
    field_simp
    ring
  rw [hstep] at hmain
  have hL2 : (0 : ℝ) ≤ L := by linarith
  have hfin : 32 * (Real.log 3 + 8 * Real.log (‖s‖ + δ / 4 + 2)
        + ((3 * Cw + Real.log 196608 + 2) / 4) * L + 1) * L
        / goodHeightChiConst339
      ≤ 32 * ((Real.log 3 + 17 + (3 * Cw + Real.log 196608 + 2) / 4) * L) * L
          / goodHeightChiConst339 := by
    apply div_le_div_of_nonneg_right _ goodHeightChiConst339_pos.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) hL2
  refine hmain.trans (hfin.trans ?_)
  have heq : 32 * ((Real.log 3 + 17 + (3 * Cw + Real.log 196608 + 2) / 4) * L) * L
        / goodHeightChiConst339
      = 32 * (Real.log 3 + 17 + (3 * Cw + Real.log 196608 + 2) / 4)
          / goodHeightChiConst339 * L ^ 2 := by ring
  rw [heq]

/-! ## 2. The strip lower bound now has a single named input -/

/-- **`ChiStripLogLower251` from `ChiLeftLogDerivSharp251`.**  The sharp χ
left-half input together with Phase 346's narrow strip
(`chiNarrowStripLower251`) yields the strip lower bound
`ChiStripLogLower251` (`chiStripLogLower_of_leftLogDerivSharpChi251`).  This
leaves `ChiLeftLogDerivSharp251` as the only named input of
`ChiStripLogLower251`. -/
theorem chiStripLogLower251_of_chiLeftLogDerivSharp251
    (hsharp : ChiLeftLogDerivSharp251) : ChiStripLogLower251 :=
  chiStripLogLower_of_leftLogDerivSharpChi251 hsharp chiNarrowStripLower251

/-! ## 3. The exact target conclusion from a good-height strip lower bound

This is the nearest true form of the target: the target's conclusion with one
added hypothesis, a strip lower bound at the same `goodHeightChiConst339`
separation (the missing analytic content, cf. `ChiStripLogLower251`, which is
stated with the `ζ` margin `goodHeightConst235`).  The proof is the
Borel–Carathéodory argument of Phase 341 with `max goodHeightConst235
goodHeightChiConst339` specialised to `goodHeightChiConst339`. -/

/-- **`(log T)²` log-derivative bound at good heights from a strip lower bound.**
If `A ≥ 0` and at every good height (`goodHeightChiConst339/log(T+2)`
separation) `log ‖L(σ+iT', χ₃)‖ ≥ -A·log(T+2)` for `1/2 ≤ σ ≤ 2`, then there is
`K > 0` with `‖L'/L(σ+iT', χ₃)‖ ≤ K·(log(T+2))²` for
`1/2 + goodHeightChiConst339/(2 log(T+2)) ≤ σ ≤ 1`. -/
theorem exists_norm_logDeriv_LFunction_chi3_le_sq_of_good_height_of_stripLower
    (A : ℝ) (hA : 0 ≤ A)
    (hstrip : ∀ T : ℝ, 3 ≤ T → ∀ T' : ℝ, T ≤ T' → T' ≤ 2 * T →
      (∀ ρ : ZeroChi234,
        goodHeightChiConst339 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)|) →
      ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 →
        -A * Real.log (T + 2) ≤
          Real.log ‖DirichletCharacter.LFunction chi3Dir226
            ((σ : ℂ) + (T' : ℂ) * Complex.I)‖) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 3 ≤ T → ∀ T' : ℝ, T ≤ T' → T' ≤ 2 * T →
      (∀ ρ : ZeroChi234,
        goodHeightChiConst339 / Real.log (T + 2) ≤ |T' - ((ρ : ℂ).im)|) →
      ∀ σ : ℝ, 1 / 2 + goodHeightChiConst339 / (2 * Real.log (T + 2)) ≤ σ →
        σ ≤ 1 →
        ‖logDeriv (DirichletCharacter.LFunction chi3Dir226)
            ((σ : ℂ) + (T' : ℂ) * Complex.I)‖
          ≤ K * (Real.log (T + 2)) ^ 2 := by
  set cm : ℝ := goodHeightChiConst339 with hcm
  have hcm0 : 0 < cm := by rw [hcm]; exact goodHeightChiConst339_pos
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
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, hcm, div_le_one hlogpos]
    exact le_trans goodHeightChiConst339_le_one hlog1
  have hδ2nonneg : 0 ≤ δ / 2 := by linarith
  have hδhalf_eq : δ / 2 = cm / (2 * L) := by rw [hδdef]; ring
  have hσlo' : 1 / 2 + δ / 2 ≤ σ := by rw [hδhalf_eq]; exact hσlo
  have hσhalf : 1 / 2 ≤ σ := by linarith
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
      rw [hδdef, hcm, hL]
      exact hρ
    have h2 : |T' - ((ρ : ℂ).im)| = |(s - (ρ : ℂ)).im| := by
      rw [hs]
      simp
    rw [h2] at h1
    exact h1.trans (Complex.abs_im_le_norm _)
  -- the strip lower bound gives the value `V` at `s`
  have hV : -(A * L) ≤ Real.log ‖DirichletCharacter.LFunction chi3Dir226 s‖ := by
    have h := hstrip T hT T' hT1 hT2 hgood σ hσhalf (by linarith)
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
    nlinarith [hUle, hA, hlog1, h3nonneg]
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
      = 16 * (Real.log 3 + 17 + A) / cm * L ^ 2 := by ring
  rw [heq]

end

end ProofGen.Erdos479
