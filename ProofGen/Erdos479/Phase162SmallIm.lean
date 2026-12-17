module

public import ProofGen.Erdos479.Phase161MertensRate3

/-!
# Erdős Problem 479: Phase 162 — small-|Im| transfer for `T ≥ T0`

**Goal.** Discharge the small-|Im| piece left named in Phase 161
(`SmallImInvBoundHyp160`) on the *shifted* contour at height `T`,
for all sufficiently large `T`, by transferring the bound on
`Re = 1` leftwards via the entire function `G = riemannZeta₁`:
for `σ ∈ [1 - delta159 Cd2 T, 2]`, `|t| < 2`, `T ≥ T0`,

`‖G(σ+it)‖ ≥ c₁ - CG·(1-σ) ≥ c₁/2 > 0`,

where `c₁` is the positive minimum of `‖G‖` on `[1,2]×[-2,2]`,
`CG` bounds `‖G'‖` on `[1/2,3/2]×[-2,2]`, and `T0` is chosen so
that `CG·delta159 Cd2 T ≤ c₁/2` (possible since
`delta159 Cd2 T ≤ 1/(1536·log(T+2)) → 0`). Hence `ζ ≠ 0` there
and `‖invZeta‖ ≤ K0` uniformly. The assembly then only needs
height `T ≥ T0`, which holds eventually at the balance height
`T = (log N)^{4/3}`; the headline rate is under `PerronHyp157`
only (plus nonnegativity of its constant). No unconditional
claim: `PerronHyp157` remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- **Positive lower bound for `G = riemannZeta₁` on `[1,2]×[-2,2]`:**
there is `c₁ > 0` with `c₁ ≤ ‖G s‖` there. Extracted from Phase 161's
`exists_smallImInvBound_of_one_le_re`: `G ≠ 0` on the rectangle
(`G(1) = 1`; else `G(s) = (s-1)ζ(s)` with `ζ(s) ≠ 0` for `Re s ≥ 1`
by Mathlib), so `‖G‖` attains a positive minimum on the compact
rectangle. -/
theorem exists_norm_riemannZeta₁_ge_of_mem_rectangle :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 →
      c₁ ≤ ‖riemannZeta₁ s‖ := by
  set R : Set ℂ := (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) + Complex.I * ((p.2 : ℝ) : ℂ))
    '' (Set.Icc 1 2 ×ˢ Set.Icc (-2) 2) with hRdef
  have hcont : Continuous (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)
      + Complex.I * ((p.2 : ℝ) : ℂ)) := by fun_prop
  have hK : IsCompact R := (isCompact_Icc.prod isCompact_Icc).image hcont
  have hmem : ∀ z ∈ R, 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 2 := by
    intro z hz
    obtain ⟨p, hp, hpz⟩ := hz
    have hre : z.re = p.1 := by rw [← hpz]; simp
    have him : z.im = p.2 := by rw [← hpz]; simp
    refine ⟨by rw [hre]; exact hp.1.1, by rw [hre]; exact hp.1.2, ?_⟩
    rw [him]
    exact abs_le.mpr ⟨hp.2.1, hp.2.2⟩
  have hmem_of : ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 → s ∈ R := by
    intro s h1 h2 him
    have hz_eq : s = ((s.re : ℝ) : ℂ) + Complex.I * ((s.im : ℝ) : ℂ) := by
      rw [mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
      exact (Complex.re_add_im s).symm
    rw [hRdef]
    exact ⟨(s.re, s.im), ⟨⟨h1, h2⟩, ⟨(abs_le.mp him).1, (abs_le.mp him).2⟩⟩,
      hz_eq.symm⟩
  have hGcont : Continuous (fun z : ℂ => ‖riemannZeta₁ z‖) :=
    differentiable_riemannZeta₁.continuous.norm
  have hRne : R.Nonempty := ⟨1, hmem_of 1 (by norm_num) (by norm_num) (by simp)⟩
  obtain ⟨x, hxR, hxmin⟩ := hK.exists_isMinOn hRne hGcont.continuousOn
  have hxmem := hmem x hxR
  have hGxne : riemannZeta₁ x ≠ 0 := by
    by_cases hx1 : x = 1
    · rw [hx1, riemannZeta₁_one]; exact one_ne_zero
    · rw [riemannZeta₁_eq_sub_one_mul hx1]
      exact mul_ne_zero (sub_ne_zero.mpr hx1)
        (riemannZeta_ne_zero_of_one_le_re hxmem.1)
  set c : ℝ := ‖riemannZeta₁ x‖ with hcdef
  have hcpos : 0 < c := norm_pos_iff.mpr hGxne
  exact ⟨c, hcpos, fun s h1 h2 him => hxmin (hmem_of s h1 h2 him)⟩

/-- **Derivative bound for `G` on `[1/2,3/2]×[-2,2]`:** there is
`CG > 0` with `‖deriv G s‖ ≤ CG` there. `G` is entire, hence
`ContDiff` (Mathlib `Differentiable.contDiff`), so `deriv G` is
continuous (`ContDiff.continuous_deriv_one`) and bounded on the
compact rectangle. -/
theorem exists_norm_deriv_riemannZeta₁_le_of_mem_rectangle :
    ∃ CG : ℝ, 0 < CG ∧ ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re → s.re ≤ 3 / 2 →
      |s.im| ≤ 2 → ‖deriv riemannZeta₁ s‖ ≤ CG := by
  set R : Set ℂ := (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) + Complex.I * ((p.2 : ℝ) : ℂ))
    '' (Set.Icc (1 / 2) (3 / 2) ×ˢ Set.Icc (-2) 2) with hRdef
  have hcont : Continuous (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)
      + Complex.I * ((p.2 : ℝ) : ℂ)) := by fun_prop
  have hK : IsCompact R := (isCompact_Icc.prod isCompact_Icc).image hcont
  have hGcontdiff : ContDiff ℂ 1 riemannZeta₁ :=
    differentiable_riemannZeta₁.contDiff
  have hderivcont : Continuous (deriv riemannZeta₁) :=
    hGcontdiff.continuous_deriv_one
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hderivcont.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun s h1 h2 him => (hM s ?_).trans (le_max_right _ _)⟩
  have hz_eq : s = ((s.re : ℝ) : ℂ) + Complex.I * ((s.im : ℝ) : ℂ) := by
    have h := Complex.re_add_im s
    rw [mul_comm (((s.im : ℝ)) : ℂ) Complex.I] at h
    exact h.symm
  rw [hRdef]
  exact ⟨(s.re, s.im), ⟨⟨h1, h2⟩, ⟨(abs_le.mp him).1, (abs_le.mp him).2⟩⟩,
    hz_eq.symm⟩

/-- `D159 Cd t ≥ 1` for `Cd ≥ 1` (all `t`): each factor is `≥ 1`. -/
theorem D159_ge_one {Cd t : ℝ} (hCd : 1 ≤ Cd) : 1 ≤ D159 Cd t := by
  have hrpow1 : (1 : ℝ) ≤ (|t| + 3) ^ ((5 : ℝ) / 32) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  have hlog3 : (1 : ℝ) ≤ 4 + Real.log (|t| + 3) := by
    have hlog : (0 : ℝ) ≤ Real.log (|t| + 3) :=
      Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  rw [D159]
  calc (1 : ℝ) = 1 * (1 * 1) := by norm_num
    _ ≤ Cd * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3))) :=
        mul_le_mul hCd (mul_le_mul hrpow1 hlog3 (by norm_num)
          (Real.rpow_nonneg (by linarith [abs_nonneg t]) _))
          (by norm_num) (le_trans zero_le_one hCd)

/-- **Crude upper bound for the width:** for `Cd2 ≥ 1`, `T ≥ 0`,
`delta159 Cd2 T ≤ 1/(1536·log(T+2))`, since `(D159 Cd2 T)^4 ≥ 1`
in the denominator. In particular `delta159 Cd2 T → 0` as
`T → ∞`. -/
theorem delta159_le_one_div_log {Cd2 T : ℝ} (hCd2 : 1 ≤ Cd2) (hT : 0 ≤ T) :
    delta159 Cd2 T ≤ 1 / (1536 * Real.log (T + 2)) := by
  have hCdpos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have habs : |T| = T := abs_of_nonneg hT
  have hD1 : (1 : ℝ) ≤ D159 Cd2 T := D159_ge_one hCd2
  have hD4 : (1 : ℝ) ≤ (D159 Cd2 T) ^ 4 := one_le_pow₀ hD1
  have hlogpos : (0 : ℝ) < Real.log (T + 2) := Real.log_pos (by linarith)
  have hDenpos : (0 : ℝ) < 1536 * Real.log (T + 2) := by positivity
  have hDpos : (0 : ℝ) < D159 Cd2 T := D159_pos hCdpos
  have hDen_ge : 1536 * Real.log (T + 2)
      ≤ 1536 * Real.log (|T| + 2) * (D159 Cd2 T) ^ 4 := by
    rw [habs]
    calc 1536 * Real.log (T + 2) = (1536 * Real.log (T + 2)) * 1 := (mul_one _).symm
      _ ≤ (1536 * Real.log (T + 2)) * (D159 Cd2 T) ^ 4 :=
          mul_le_mul_of_nonneg_left hD4 hDenpos.le
  rw [delta159, width159]
  exact one_div_le_one_div_of_le hDenpos hDen_ge

/-- **Choice of `T0`:** for `Cd2 ≥ 1`, `c₁ > 0`, `CG > 0`, there is
`T0 ≥ 2` such that for all `T ≥ T0`, `CG·delta159 Cd2 T ≤ c₁/2`.
Explicitly `T0 = max 2 (exp(CG/(768·c₁)))`: for `T ≥ T0`,
`log(T+2) ≥ CG/(768·c₁)`, and with
`delta159 Cd2 T ≤ 1/(1536·log(T+2))` this gives the bound. -/
theorem exists_T0_CG_mul_delta159_le {Cd2 c₁ CG : ℝ} (hCd2 : 1 ≤ Cd2)
    (hc₁ : 0 < c₁) (hCG : 0 < CG) :
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T : ℝ, T0 ≤ T → CG * delta159 Cd2 T ≤ c₁ / 2 := by
  set Thr : ℝ := CG / (768 * c₁) with hThrdef
  have hThrpos : 0 < Thr := by
    rw [hThrdef]
    exact div_pos hCG (mul_pos (by norm_num) hc₁)
  refine ⟨max 2 (Real.exp Thr), le_max_left _ _, fun T hT => ?_⟩
  have hT2 : (2 : ℝ) ≤ T := le_trans (le_max_left _ _) hT
  have hTexp : Real.exp Thr ≤ T := le_trans (le_max_right _ _) hT
  have hlogge : Thr ≤ Real.log (T + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < T + 2)]
    linarith [hTexp]
  have hlogpos : (0 : ℝ) < Real.log (T + 2) := by linarith [hThrpos, hlogge]
  have hδle : delta159 Cd2 T ≤ 1 / (1536 * Real.log (T + 2)) :=
    delta159_le_one_div_log hCd2 (by linarith)
  calc CG * delta159 Cd2 T ≤ CG * (1 / (1536 * Real.log (T + 2))) :=
        mul_le_mul_of_nonneg_left hδle hCG.le
    _ = CG / (1536 * Real.log (T + 2)) := by rw [mul_one_div]
    _ ≤ c₁ / 2 := by
        rw [div_le_iff₀ (mul_pos (by norm_num) hlogpos)]
        have hmul := mul_le_mul_of_nonneg_right hlogge
          (show (0 : ℝ) ≤ 768 * c₁ by positivity)
        rw [hThrdef] at hmul
        have heq : CG / (768 * c₁) * (768 * c₁) = CG :=
          div_mul_cancel₀ CG (mul_pos (by norm_num) hc₁).ne'
        rw [heq] at hmul
        have heq2 : c₁ / 2 * (1536 * Real.log (T + 2))
            = Real.log (T + 2) * (768 * c₁) := by ring
        rw [heq2]
        exact hmul

/-- The rectangle `[1/2,3/2]×[-2,2]` (as a subset of `ℂ` via
`re`/`im`) is convex over `ℝ`. -/
theorem convex_rectangle_half :
    Convex ℝ {z : ℂ | (1 : ℝ) / 2 ≤ z.re ∧ z.re ≤ 3 / 2 ∧ |z.im| ≤ 2} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]
    have ha1 := mul_le_mul_of_nonneg_left hx1 ha
    have hb1 := mul_le_mul_of_nonneg_left hy1 hb
    have heq : a * ((1 : ℝ) / 2) + b * ((1 : ℝ) / 2) = 1 / 2 := by
      calc a * ((1 : ℝ) / 2) + b * ((1 : ℝ) / 2) = (a + b) * ((1 : ℝ) / 2) := by ring
        _ = 1 / 2 := by rw [hab]; norm_num
    linarith [ha1, hb1, heq]
  · rw [hre]
    have ha2 := mul_le_mul_of_nonneg_left hx2 ha
    have hb2 := mul_le_mul_of_nonneg_left hy2 hb
    have heq : a * ((3 : ℝ) / 2) + b * ((3 : ℝ) / 2) = 3 / 2 := by
      calc a * ((3 : ℝ) / 2) + b * ((3 : ℝ) / 2) = (a + b) * ((3 : ℝ) / 2) := by ring
        _ = 3 / 2 := by rw [hab]; norm_num
    linarith [ha2, hb2, heq]
  · rw [him]
    calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 2 + b * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx3 ha)
            (mul_le_mul_of_nonneg_left hy3 hb)
      _ = 2 := by
          have heq : a * (2 : ℝ) + b * 2 = (a + b) * 2 := by ring
          rw [heq, hab]; norm_num

/-- **Small-|Im| transfer (rectangle form):** there are `T0 ≥ 2`,
`K0 > 0` such that for all `T ≥ T0` and all `s` with
`1 - delta159 Cd2 T ≤ Re s ≤ 2`, `|Im s| < 2`, `ζ(s) ≠ 0` and
`‖invZeta s‖ ≤ K0`. For `Re s ≥ 1` this is Phase 161's compactness
bound (via `c₁`); for `Re s < 1` the mean value theorem on the
convex rectangle `[1/2,3/2]×[-2,2]` for `G = riemannZeta₁`
(`Convex.norm_image_sub_le_of_norm_deriv_le`, Mathlib
MeanValue.lean:750) gives
`‖G(s) - G(1+it)‖ ≤ CG·(1 - Re s) ≤ CG·delta159 Cd2 T ≤ c₁/2`,
hence `‖G(s)‖ ≥ c₁/2`, `ζ(s) ≠ 0` (via `G(s) = (s-1)ζ(s)`),
and `‖invZeta s‖ = ‖s-1‖/‖G s‖ ≤ 3/(c₁/2)` since
`‖s-1‖ ≤ |Re s - 1| + |Im s| ≤ 1 + 2`. -/
theorem exists_T0_smallIm_rectangle_bound {Cd2 : ℝ} (hCd2 : 1 ≤ Cd2) :
    ∃ T0 K0 : ℝ, 2 ≤ T0 ∧ 0 < K0 ∧ ∀ T : ℝ, T0 ≤ T → ∀ s : ℂ,
      1 - delta159 Cd2 T ≤ s.re → s.re ≤ 2 → |s.im| < 2 →
        riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K0 := by
  obtain ⟨c₁, hc₁pos, hc₁⟩ := exists_norm_riemannZeta₁_ge_of_mem_rectangle
  obtain ⟨CG, hCGpos, hCG⟩ :=
    exists_norm_deriv_riemannZeta₁_le_of_mem_rectangle
  obtain ⟨T0, hT0ge2, hT0⟩ :=
    exists_T0_CG_mul_delta159_le hCd2 hc₁pos hCGpos
  refine ⟨T0, 3 / (c₁ / 2), hT0ge2,
    div_pos (by norm_num) (by linarith [hc₁pos]),
    fun T hTT s hre1 hre2 him => ?_⟩
  have hCdpos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hT2 : (2 : ℝ) ≤ T := le_trans hT0ge2 hTT
  have hδle : delta159 Cd2 T ≤ 1 / 4 := delta159_le_quarter hCd2 hT2
  have hδpos : 0 < delta159 Cd2 T := width159_pos hCdpos
  have hCGδ : CG * delta159 Cd2 T ≤ c₁ / 2 := hT0 T hTT
  set w : ℂ := 1 + Complex.I * ((s.im : ℝ) : ℂ) with hwdef
  have hwre : w.re = 1 := by simp [hwdef]
  have hwim : w.im = s.im := by simp [hwdef]
  -- Lower bound `c₁/2 ≤ ‖G s‖`, by cases on `Re s ≥ 1`.
  have hGs_ge : c₁ / 2 ≤ ‖riemannZeta₁ s‖ := by
    by_cases hrege : 1 ≤ s.re
    · have h := hc₁ s hrege hre2 him.le
      linarith [h, hc₁pos]
    · push Not at hrege
      have hs_mem : s ∈ {z : ℂ | (1 : ℝ) / 2 ≤ z.re ∧ z.re ≤ 3 / 2 ∧ |z.im| ≤ 2} :=
        ⟨by linarith [hre1, hδle], by linarith [hrege], him.le⟩
      have hw_mem : w ∈ {z : ℂ | (1 : ℝ) / 2 ≤ z.re ∧ z.re ≤ 3 / 2 ∧ |z.im| ≤ 2} :=
        ⟨by rw [hwre]; norm_num, by rw [hwre]; norm_num,
          by rw [hwim]; exact him.le⟩
      have hderivbound : ∀ z ∈ {z : ℂ | (1 : ℝ) / 2 ≤ z.re ∧ z.re ≤ 3 / 2
            ∧ |z.im| ≤ 2}, ‖deriv riemannZeta₁ z‖ ≤ CG :=
        fun z hz => hCG z hz.1 hz.2.1 hz.2.2
      have hMVT : ‖riemannZeta₁ s - riemannZeta₁ w‖ ≤ CG * ‖s - w‖ :=
        convex_rectangle_half.norm_image_sub_le_of_norm_deriv_le
          (fun z _ => differentiable_riemannZeta₁ z)
          hderivbound hw_mem hs_mem
      have hdist : ‖s - w‖ ≤ delta159 Cd2 T := by
        have heq : s - w = (((s.re - 1 : ℝ)) : ℂ) := by
          apply Complex.ext <;> simp [hwdef]
        rw [heq, Complex.norm_real, Real.norm_eq_abs]
        have habs : |s.re - 1| = 1 - s.re := by
          rw [abs_of_nonpos (by linarith [hrege] : s.re - 1 ≤ 0)]
          ring
        rw [habs]
        linarith [hre1]
      have hGw_ge : c₁ ≤ ‖riemannZeta₁ w‖ :=
        hc₁ w (by rw [hwre]) (by rw [hwre]; norm_num)
          (by rw [hwim]; exact him.le)
      have htri : ‖riemannZeta₁ w‖
          ≤ ‖riemannZeta₁ s‖ + ‖riemannZeta₁ s - riemannZeta₁ w‖ := by
        have h := norm_sub_le (riemannZeta₁ s)
          (riemannZeta₁ s - riemannZeta₁ w)
        rwa [show riemannZeta₁ s - (riemannZeta₁ s - riemannZeta₁ w)
          = riemannZeta₁ w by ring] at h
      have hMVT2 : ‖riemannZeta₁ s - riemannZeta₁ w‖ ≤ c₁ / 2 :=
        (hMVT.trans (mul_le_mul_of_nonneg_left hdist hCGpos.le)).trans hCGδ
      linarith [hGw_ge, htri, hMVT2]
  -- Nonvanishing of `ζ(s)`.
  have hzne : riemannZeta s ≠ 0 := by
    by_cases hs1 : s = 1
    · subst hs1
      exact riemannZeta_ne_zero_of_one_le_re (by simp)
    · intro hζ0
      have hG0 : riemannZeta₁ s = 0 := by
        rw [riemannZeta₁_eq_sub_one_mul hs1, hζ0, mul_zero]
      rw [hG0, norm_zero] at hGs_ge
      linarith [hc₁pos, hGs_ge]
  refine ⟨hzne, ?_⟩
  by_cases hs1 : s = 1
  · subst hs1
    rw [invZeta_one, norm_zero]
    exact div_nonneg (by norm_num) (by linarith [hc₁pos])
  · have hnorm1 : ‖s - 1‖ ≤ 3 := by
      have heq : s - 1 = (((s.re - 1 : ℝ)) : ℂ)
          + Complex.I * ((s.im : ℝ) : ℂ) := by
        have h := Complex.re_add_im (s - 1)
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          sub_zero] at h
        rw [← h, mul_comm]
      have hre_abs : |s.re - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hre1, hδle], by linarith [hre2]⟩
      calc ‖s - 1‖ ≤ ‖(((s.re - 1 : ℝ)) : ℂ)‖
            + ‖Complex.I * ((s.im : ℝ) : ℂ)‖ := by
            rw [heq]
            exact norm_add_le _ _
        _ = |s.re - 1| + |s.im| := by
            rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
        _ ≤ 3 := by linarith [hre_abs, him.le]
    have hζn : ‖riemannZeta s‖ ≠ 0 := norm_ne_zero_iff.mpr hzne
    have hs1n : ‖s - 1‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact sub_ne_zero.mpr hs1
    have hGeq : ‖riemannZeta₁ s‖ = ‖s - 1‖ * ‖riemannZeta s‖ :=
      norm_riemannZeta₁_eq hs1
    have heq : ‖invZeta s‖ = ‖s - 1‖ / ‖riemannZeta₁ s‖ := by
      rw [invZeta_of_ne hs1, norm_inv, hGeq]
      field_simp
    rw [heq]
    exact div_le_div₀ (by norm_num : (0 : ℝ) ≤ 3) hnorm1
      (by linarith [hc₁pos]) hGs_ge

/-- **Segment form of the transfer:** there are `T0 ≥ 2`, `K0 > 0`
such that for all `T ≥ T0` and all `s` on the shifted vertical
segment `Re s = 1 - delta159 Cd2 T` with `|Im s| < 2`,
`ζ(s) ≠ 0` and `‖invZeta s‖ ≤ K0`. Corollary of the rectangle
form. -/
theorem exists_T0_smallIm_segment_bound {Cd2 : ℝ} (hCd2 : 1 ≤ Cd2) :
    ∃ T0 K0 : ℝ, 2 ≤ T0 ∧ 0 < K0 ∧ ∀ T : ℝ, T0 ≤ T → ∀ s : ℂ,
      s.re = 1 - delta159 Cd2 T → |s.im| < 2 →
        riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K0 := by
  obtain ⟨T0, K0, hT0ge2, hK0pos, hbound⟩ :=
    exists_T0_smallIm_rectangle_bound hCd2
  have hCdpos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  refine ⟨T0, K0, hT0ge2, hK0pos, fun T hTT s hre him => ?_⟩
  have hδpos : 0 < delta159 Cd2 T := width159_pos hCdpos
  exact hbound T hTT s hre.symm.le (by rw [hre]; linarith [hδpos]) him

/-- The Phase 162 three-term error expression: Phase 161's
`contourErr161` with `K0` the transfer constant. -/
noncomputable def contourErr162 (Cd2 K K0 Cp : ℝ) (N : ℕ) (T : ℝ) : ℝ :=
  contourErr161 Cd2 K K0 Cp N T

/-- **Conditional contour-shift assembly v4 (height `T ≥ T0`):**
under `ZetaInvBoundHyp160 Cd2 K 4` (discharged for `|Im s| ≥ 2`
by Phase 160), the Phase 162 transfer bound `hsmall` (for
`|Im s| < 2`, `1 - delta159 Cd2 T ≤ Re s ≤ 2`, at heights
`T ≥ T0`; see `exists_T0_smallIm_rectangle_bound`), and
`PerronHyp157 Cp`, `|M(N)| ≤ contourErr162 Cd2 K K0 Cp N T`
for all `N ≥ 3`, `T0 ≤ T`, `2 ≤ T`. Mirrors
`mertensReal_abs_le_contourErr161` with the `|Im s| < 2` branch
replaced by the transfer. -/
theorem mertensReal_abs_le_contourErr162 {Cd2 K K0 Cp T0 : ℝ} (hCd2 : 1 ≤ Cd2)
    (hK : 0 < K) (hK0 : 0 ≤ K0) (_hCp : 0 ≤ Cp)
    (hζ : ZetaInvBoundHyp160 Cd2 K 4)
    (hsmall : ∀ T : ℝ, T0 ≤ T → ∀ s : ℂ, 1 - delta159 Cd2 T ≤ s.re →
      s.re ≤ 2 → |s.im| < 2 → riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K0)
    (hP : PerronHyp157 Cp)
    {N : ℕ} (hN : 3 ≤ N) {T : ℝ} (hT0T : T0 ≤ T) (hT : 2 ≤ T) :
    |mertensReal N| ≤ contourErr162 Cd2 K K0 Cp N T := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h3 : (0 : ℝ) < 3 := by norm_num
    have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith [hN3r]
  have hexp28 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le hNpos).mpr (by linarith [hexp28, hN3r])
  have hlogNpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith [hlogN1]
  have hc1 : (1 : ℝ) < 1 + 1 / Real.log (N : ℝ) := by
    have h : (0 : ℝ) < 1 / Real.log (N : ℝ) := by positivity
    linarith
  have hc2 : 1 + 1 / Real.log (N : ℝ) ≤ 2 := by
    have h1log : (1 : ℝ) / Real.log (N : ℝ) ≤ 1 := by
      rw [div_le_one hlogNpos]
      exact hlogN1
    linarith
  have hδle : delta159 Cd2 T ≤ 1 / 4 := delta159_le_quarter hCd2 hT
  have hδpos : 0 < delta159 Cd2 T := width159_pos hCd2pos
  have hσ0ge : (3 : ℝ) / 4 ≤ 1 - delta159 Cd2 T := by linarith [hδle]
  have hσ0pos : (0 : ℝ) < 1 - delta159 Cd2 T := by linarith [hσ0ge]
  have hσcle : 1 - delta159 Cd2 T ≤ 1 + 1 / Real.log (N : ℝ) := by linarith [hc1, hσ0ge]
  have hKTnn : (0 : ℝ) ≤ KT161 K K0 T := KT161_nonneg hK0
  -- Rectangle facts: split at `|Im s| = 2`.
  have hrectfacts : ∀ s : ℂ, 1 - delta159 Cd2 T ≤ s.re →
      s.re ≤ 1 + 1 / Real.log (N : ℝ) → |s.im| ≤ T →
      riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ KT161 K K0 T := by
    intro s hre1 hre2 him
    have hmono : delta159 Cd2 T ≤ width159 Cd2 s.im :=
      delta159_le_width159 hCd2pos (by linarith) him
    have hge : 1 - width159 Cd2 s.im ≤ s.re := by linarith [hmono, hre1]
    have hre2' : s.re ≤ 2 := by linarith [hre2, hc2]
    by_cases hs2 : 2 ≤ |s.im|
    · obtain ⟨hzne, hbound⟩ := hζ s hs2 hge hre2'
      refine ⟨hzne, hbound.trans ?_⟩
      have hpowle : (|s.im| + 2) ^ ((15 : ℝ) / 32) ≤ (T + 2) ^ ((15 : ℝ) / 32) :=
        Real.rpow_le_rpow (by linarith [abs_nonneg s.im]) (by linarith [him])
          (by norm_num)
      have hlogle : Real.log (|s.im| + 2) ≤ Real.log (T + 2) :=
        Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith [him])
      have hbase1 : (0 : ℝ) ≤ 4 + Real.log (|s.im| + 2) := by
        have h := Real.log_nonneg (show (1 : ℝ) ≤ |s.im| + 2 by
          linarith [abs_nonneg s.im])
        linarith
      have hbase2 : 4 + Real.log (|s.im| + 2) ≤ 4 + Real.log (T + 2) := by
        linarith [hlogle]
      have hlogpowle : (4 + Real.log (|s.im| + 2)) ^ ((4 : ℝ))
          ≤ (4 + Real.log (T + 2)) ^ ((4 : ℝ)) :=
        Real.rpow_le_rpow hbase1 hbase2 (by norm_num)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hpowle hK.le) hlogpowle
        (Real.rpow_nonneg hbase1 _) (mul_nonneg hK.le
          (Real.rpow_nonneg (by linarith [abs_nonneg s.im]) _))).trans
        le_KT161_right
    · obtain ⟨hzne, hbound⟩ := hsmall T hT0T s hre1 hre2' (not_le.mp hs2)
      exact ⟨hzne, hbound.trans le_KT161_left⟩
  -- Rectangle contour identity.
  have hrectnorm := norm_integral_perronIntegrand157_c_le (x := (N : ℝ))
    (σ0 := 1 - delta159 Cd2 T) (c := 1 + 1 / Real.log (N : ℝ)) (T := T)
    hNpos hσ0pos hσcle (by linarith)
    (fun s h1 h2 h3 => (hrectfacts s h1 h2 h3).1)
  -- Vertical segment bound.
  have hvert := norm_integral_perronIntegrand157_vertical_le (x := (N : ℝ))
    (σ0 := 1 - delta159 Cd2 T) (T := T) (K := KT161 K K0 T)
    hNpos hσ0pos (by linarith) hKTnn (fun y hy => by
      have h := (hrectfacts (((1 - delta159 Cd2 T : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]; exact le_rfl)
        (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]; exact hσcle)
        (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
          Complex.ofReal_re, zero_add]; exact hy))
      exact h.2)
  -- Horizontal segment bounds, converted with `N^{1+1/log N} = e·N`.
  have hNcval : (N : ℝ) ^ (1 + 1 / Real.log (N : ℝ)) = Real.exp 1 * (N : ℝ) := by
    have hNpow : (N : ℝ) ^ ((1 : ℝ) / Real.log (N : ℝ)) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hNpos, mul_one_div_cancel hlogNpos.ne']
    rw [Real.rpow_add hNpos, Real.rpow_one, hNpow, mul_comm]
  have hHbound : ∀ t0 : ℝ, |t0| = T →
      ‖∫ u in (1 - delta159 Cd2 T)..(1 + 1 / Real.log (N : ℝ)),
        perronIntegrand157 (N : ℝ) ((u : ℂ) + (t0 : ℂ) * Complex.I)‖
        ≤ 2 * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T) := by
    intro t0 ht0
    have h := norm_integral_perronIntegrand157_horizontal_le (x := (N : ℝ))
      (σ0 := 1 - delta159 Cd2 T) (c := 1 + 1 / Real.log (N : ℝ)) (T := T) (t0 := t0)
      (K := KT161 K K0 T)
      hN1 hσcle (by linarith) ht0 hKTnn (fun u hu => by
        have h := (hrectfacts ((u : ℂ) + (t0 : ℂ) * Complex.I)
          (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
            Complex.ofReal_im, neg_zero, add_zero]; exact hu.1)
          (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
            Complex.ofReal_im, neg_zero, add_zero]; exact hu.2)
          (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
            Complex.ofReal_re, zero_add]; exact le_of_eq ht0))
        exact h.2)
    rw [hNcval] at h
    refine h.trans ?_
    have hlen : (1 + 1 / Real.log (N : ℝ)) - (1 - delta159 Cd2 T) ≤ 2 := by
      linarith [hc2, hσ0ge]
    have hnn : (0 : ℝ) ≤ Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T := by
      positivity
    calc ((1 + 1 / Real.log (N : ℝ)) - (1 - delta159 Cd2 T))
          * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T)
        ≤ 2 * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T) :=
          mul_le_mul_of_nonneg_right hlen hnn
      _ = 2 * (Real.exp 1 * (N : ℝ) * (KT161 K K0 T) / T) := rfl
  have hhlow := hHbound (-T) (by rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)])
  have hhigh := hHbound T (abs_of_nonneg (by linarith : (0 : ℝ) ≤ T))
  -- Perron input and triangle inequality.
  have hPerron := hP N T hN hT
  have hnormP : ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
        perronIntegrand157 (N : ℝ)
          (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
      = (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
        perronIntegrand157 (N : ℝ)
          (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
  have hMnorm : ‖(mertensReal N : ℂ)‖
      ≤ (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
          perronIntegrand157 (N : ℝ)
            (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
        + Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T := by
    calc ‖(mertensReal N : ℂ)‖
        = ‖((mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I))
          + (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖(mertensReal N : ℂ) - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
          + ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T
          + (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖ := by
          rw [hnormP]
          exact add_le_add hPerron le_rfl
      _ = (2 * Real.pi)⁻¹ * ‖∫ y in (-T)..T,
            perronIntegrand157 (N : ℝ)
              (↑(1 + 1 / Real.log (N : ℝ)) + (y : ℂ) * Complex.I)‖
          + Cp * (N : ℝ) * (1 + Real.log (N : ℝ)) / T := by ring
  have hMabs : ‖(mertensReal N : ℂ)‖ = |mertensReal N| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  show |mertensReal N| ≤ contourErr161 Cd2 K K0 Cp N T
  rw [contourErr161]
  rw [← hMabs]
  have hπnn : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hscale1 := mul_le_mul_of_nonneg_left hrectnorm hπnn
  have hscaleV := mul_le_mul_of_nonneg_left hvert hπnn
  have hscaleHl := mul_le_mul_of_nonneg_left hhlow hπnn
  have hscaleHh := mul_le_mul_of_nonneg_left hhigh hπnn
  linarith [hMnorm, hscale1, hscaleV, hscaleHl, hscaleHh]

/-- **Headline Mertens rate v4 (tier A, conditional on
`PerronHyp157` only):** given the height threshold `T0 ≥ 2` and
the transfer bound `hsmall` at heights `T ≥ T0`, the Phase 160
strip bound `hζ`, and `PerronHyp157 Cp`, there are `C`, `N0`
with `|mertensReal N| ≤ C·N/(log N)^{1/3}` for `N ≥ N0`. The
balance height `T(N) = (log N)^{4/3}` eventually exceeds `T0`
(absorbed into `N0` via `log N → ∞`), so the Phase 161 balance
`exists_contourErr161_le_div_log_rpow` applies verbatim. -/
theorem exists_mertensReal_abs_le_div_log_rpow_v3 {Cd2 K K0 Cp T0 : ℝ}
    (hCd2 : 1 ≤ Cd2) (hK : 0 < K) (hK0 : 0 ≤ K0) (hCp : 0 ≤ Cp)
    (hT0 : 2 ≤ T0)
    (hζ : ZetaInvBoundHyp160 Cd2 K 4)
    (hsmall : ∀ T : ℝ, T0 ≤ T → ∀ s : ℂ, 1 - delta159 Cd2 T ≤ s.re →
      s.re ≤ 2 → |s.im| < 2 → riemannZeta s ≠ 0 ∧ ‖invZeta s‖ ≤ K0)
    (hP : PerronHyp157 Cp) :
    ∃ C : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0,
      |mertensReal N| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨C, N0, hbal⟩ :=
    exists_contourErr161_le_div_log_rpow (Cd2 := Cd2) (K := K) (K0 := K0)
      (Cp := Cp) hCd2 hK hK0 hCp
  have hlogtend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := hlogtend.eventually_ge_atTop (max 8 T0)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev
  refine ⟨C, max (max N0 N1) 3, fun N hN => ?_⟩
  have hN0le : N0 ≤ N :=
    le_trans (le_trans (le_max_left N0 N1) (le_max_left _ _)) hN
  have hN1le : N1 ≤ N :=
    le_trans (le_trans (le_max_right N0 N1) (le_max_left _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hbalN := hbal N hN0le
  have hL8 : (8 : ℝ) ≤ Real.log (N : ℝ) := hbalN.1
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith [hL8]
  have hLge : max 8 T0 ≤ Real.log (N : ℝ) := hN1 N hN1le
  have hLT0 : T0 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hLge
  have hTgeT0 : T0 ≤ Real.log (N : ℝ) ^ ((4 : ℝ) / 3) :=
    hLT0.trans (by
      calc Real.log (N : ℝ) = Real.log (N : ℝ) ^ (1 : ℝ) :=
            (Real.rpow_one _).symm
        _ ≤ Real.log (N : ℝ) ^ ((4 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hTge2 : (2 : ℝ) ≤ Real.log (N : ℝ) ^ ((4 : ℝ) / 3) :=
    le_trans hT0 hTgeT0
  have hass := mertensReal_abs_le_contourErr162 hCd2 hK hK0 hCp hζ hsmall hP
    hN3 hTgeT0 hTge2
  have hErrEq : contourErr162 Cd2 K K0 Cp N
        (Real.log (N : ℝ) ^ ((4 : ℝ) / 3))
      = contourErr161 Cd2 K K0 Cp N (Real.log (N : ℝ) ^ ((4 : ℝ) / 3)) := rfl
  rw [hErrEq] at hass
  exact hass.trans hbalN.2

/-- **Corollary: all witnesses inserted — rate under
`PerronHyp157` only.** Under `0 ≤ Cp` and `PerronHyp157 Cp`
there are `Cd2 ≥ 1`, `K > 0`, `C`, `N0` with
`|mertensReal N| ≤ C·N/(log N)^{1/3}` for all `N ≥ N0`: the
strip bound is Phase 160's proved `zetaInvBoundHyp160_proved_four`
and the small-|Im| segment/rectangle bound is the proved
Phase 162 transfer (`exists_T0_smallIm_rectangle_bound`), so
`PerronHyp157` is the only remaining named input. -/
theorem exists_mertensReal_abs_le_div_log_rpow_v3_of_perron {Cp : ℝ}
    (hCp : 0 ≤ Cp) (hP : PerronHyp157 Cp) :
    ∃ Cd2 K C : ℝ, ∃ N0 : ℕ, 1 ≤ Cd2 ∧ 0 < K ∧ ∀ N ≥ N0,
      |mertensReal N| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨Cd2, K, hCd1, hKpos, hζ⟩ := zetaInvBoundHyp160_proved_four
  obtain ⟨T0, K0, hT0ge2, hK0pos, hseg⟩ :=
    exists_T0_smallIm_rectangle_bound hCd1
  obtain ⟨C, N0, hrate⟩ :=
    exists_mertensReal_abs_le_div_log_rpow_v3 hCd1 hKpos hK0pos.le hCp
      hT0ge2 hζ hseg hP
  exact ⟨Cd2, K, C, N0, hCd1, hKpos, hrate⟩

end ProofGen.Erdos479
