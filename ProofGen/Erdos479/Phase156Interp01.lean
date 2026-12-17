module

public import ProofGen.Erdos479.Phase155Interp12
public import ProofGen.Erdos479.Phase153MiddleStrip

/-!
# Erdős Problem 479: Phase 156 — `[0,1]` interpolation, derivative bound, MV discharge

**Route.** Mirror Phase 155 on the strip `0 ≤ Re z ≤ 1` for
`G = riemannZeta₁`: a priori bound from the Phase 153 strip pieces
(η on `(0,1/2]` and `[1/2,3/4]`, reflection on `[3/4,1]`, the
`Re = 0` line bound of Phase 151, compactness for `|Im| ≤ 2`), with
crude exponent `k = 7`. Boundary bounds for `G`: on `Re = 0`,
`‖G(it)‖ ≤ A₀·(|t|+2)²(4+log(|t|+2))` for `|t| ≥ 2` (Phase 151's
`√|t|(4+log)` times `‖it-1‖ ≤ |t|+2`), so `k₀ = 2` is the exponent
used there; on `Re = 1`, Phase 155's `A₁·(|t|+2)(4+log(|t|+2))`.
Damped Hadamard on `[0,1]` then gives
`‖ζ(z)‖ ≤ C·(|Im z|+2)^{1-Re z}(4+log(|Im z|+2))` for
`1 ≤ |Im z|`, `0 ≤ Re z ≤ 1`; in particular on `[3/4,1]` the
exponent is `≤ 1/4`.

**Derivative bound.** Cauchy's estimate on the sphere of radius
`1/16` around `w`, `3/4 ≤ Re w ≤ 5/4`, `|Im w| ≥ 2`
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, as in
Phase 151/153): sphere points have `Re ∈ [11/16, 21/16]`, so the
left piece contributes exponent `1 - 11/16 = 5/16` and the right
piece (`norm_riemannZeta_le_of_mem_one_le`, Phase 153) only a log
factor. Hence, for some `Cd ≥ 1`,
`‖ζ'(w)‖ ≤ Cd·(|Im w|+3)^{5/16}(4+log(|Im w|+3))` — the proved
`θ` is `5/16` (radius `1/16`; radius `1/4` would give `θ = 1/2`).

**MV discharge and ZFR.** Phase 151's `MVBoundHyp D` is a
Lipschitz bound on horizontal segments `β ≤ σ` in `[3/4,5/4]`
whenever `ζ(β+it) = 0`; the segment mean-value argument of
Phase 151/153 (`norm_image_sub_le_of_norm_deriv_le_segment'`)
fed by the derivative bound above discharges it for
`D t = Cd·(|t|+3)^{5/16}(4+log(|t|+3))`, and
`riemannZeta_ne_zero_of_MVBoundHyp` then gives the unconditional
zero-free region of width
`1/(1536·log(|t|+2)·(Cd·(|t|+3)^{5/16}(4+log(|t|+3)))⁴)`
`≍ 1/(|t|^{5/4}(log|t|)⁵)`, against Phase 153's
`≍ 1/(|t|²⁴ log|t|)`: an improvement by a factor
`≍ |t|^{24-5/4}/(log|t|)⁴` (constants aside). The sharp
`1/log|t|` width is *not* claimed (it would need `D t ≪ log|t|`).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- `‖z‖ ≤ |Re z| + |Im z|` for any complex `z`. -/
theorem norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖((z.re : ℝ) : ℂ) + Complex.I * ((z.im : ℝ) : ℂ)‖ := by
        rw [mul_comm Complex.I (((z.im : ℝ)) : ℂ), Complex.re_add_im]
    _ ≤ ‖((z.re : ℝ) : ℂ)‖ + ‖Complex.I * ((z.im : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by
        rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, one_mul]

/-- `‖z - 1‖ ≤ |Im z| + 2` for `0 ≤ Re z ≤ 1`, since `|Re z - 1| ≤ 1`. -/
theorem norm_sub_one_le_of_re_mem01 {z : ℂ} (h1 : 0 ≤ z.re) (h2 : z.re ≤ 1) :
    ‖z - 1‖ ≤ |z.im| + 2 := by
  refine (norm_le_abs_re_add_abs_im (z - 1)).trans ?_
  have hre : |(z - 1).re| = |z.re - 1| := by simp
  have him : |(z - 1).im| = |z.im| := by simp
  rw [hre, him]
  have habs : |z.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [habs]

/-- `‖z‖ ≤ |Im z| + 2` for `0 ≤ Re z ≤ 1`. -/
theorem norm_le_im_add_two_of_re_mem01 {z : ℂ} (h1 : 0 ≤ z.re) (h2 : z.re ≤ 1) :
    ‖z‖ ≤ |z.im| + 2 := by
  refine (norm_le_abs_re_add_abs_im z).trans ?_
  have habs : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [habs]

/-- **Compactness bound on `[0,1]`:** `G` is bounded on
`0 ≤ Re z ≤ 1`, `|Im z| ≤ 2` (Phase 155 rectangle pattern). -/
theorem exists_norm_riemannZeta₁_le_of_mem_rectangle01 :
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → |z.im| ≤ 2 →
      ‖riemannZeta₁ z‖ ≤ M := by
  set R : Set ℂ := (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) + Complex.I * ((p.2 : ℝ) : ℂ))
    '' (Set.Icc 0 1 ×ˢ Set.Icc (-2) 2) with hRdef
  have hcont : Continuous (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)
      + Complex.I * ((p.2 : ℝ) : ℂ)) := by fun_prop
  have hK : IsCompact R :=
    (isCompact_Icc.prod isCompact_Icc).image hcont
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  refine ⟨M, fun z h1 h2 him => hM z ?_⟩
  have hz_eq : z = ((z.re : ℝ) : ℂ) + Complex.I * ((z.im : ℝ) : ℂ) := by
    have h := Complex.re_add_im z
    rw [mul_comm (((z.im : ℝ)) : ℂ) Complex.I] at h
    exact h.symm
  rw [hRdef]
  exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, ⟨(abs_le.mp him).1, (abs_le.mp him).2⟩⟩, hz_eq.symm⟩

/-- **A priori polynomial bound for `G` on `[0,1]` with `k = 7`:**
there is `A` with `‖G(z)‖ ≤ A·((|Im z|+2)^7·(4+log(|Im z|+2)))` for
`0 ≤ Re z ≤ 1`. For `|Im z| ≥ 2` this is first proved as the uniform
`ζ` bound `‖ζ(z)‖ ≤ (480e³)·(|Im z|+2)^6·(4+log(|Im z|+2))` from the
four Phase 151/153 pieces (`Re = 0`: `norm_riemannZeta_I_mul_le`;
`0 < Re ≤ 1/2`: `norm_riemannZeta_le_of_eta`;
`1/2 ≤ Re ≤ 3/4`: `norm_riemannZeta_le_of_eta_mem`;
`3/4 ≤ Re ≤ 1`: `norm_riemannZeta_le_of_mem_three_quarter`), times
`‖z-1‖ ≤ |Im z|+2`; for `|Im z| ≤ 2` compactness. -/
theorem exists_norm_riemannZeta₁_le_strip01 :
    ∃ A : ℝ, (480 * Real.exp 3) ≤ A ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖riemannZeta₁ z‖
        ≤ A * (((|z.im| + 2) ^ 7) * (4 + Real.log (|z.im| + 2))) := by
  obtain ⟨M, hM⟩ := exists_norm_riemannZeta₁_le_of_mem_rectangle01
  set A : ℝ := max (480 * Real.exp 3) M with hAdef
  have hexp1 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp_iff.mpr (by norm_num)
  have hcoeff : (480 : ℝ) * Real.exp 3 ≥ 480 := by nlinarith [hexp1]
  refine ⟨A, le_max_left _ _, fun z h1 h2 => ?_⟩
  set P : ℝ := |z.im| + 2 with hPdef
  set L : ℝ := 4 + Real.log P with hLdef
  have hP2 : (2 : ℝ) ≤ P := by rw [hPdef]; linarith [abs_nonneg z.im]
  have hlognn : (0 : ℝ) ≤ Real.log P := Real.log_nonneg (by linarith [hP2])
  have hLnn : (0 : ℝ) ≤ L := by rw [hLdef]; linarith [hlognn]
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; linarith [hlognn]
  have hP1 : (1 : ℝ) ≤ P := by linarith [hP2]
  have hP2le6 : P ^ 2 ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by norm_num)
  have hPle6 : P ≤ P ^ 6 := by
    have h := pow_le_pow_right₀ hP1 (show 1 ≤ 6 by norm_num) (a := P)
    simpa using h
  have hP6nn : (0 : ℝ) ≤ P ^ 6 := by positivity
  have hfact1 : (1 : ℝ) ≤ P ^ 7 * L := by
    calc (1 : ℝ) ≤ P ^ 7 := one_le_pow₀ hP1
      _ ≤ P ^ 7 * L := le_mul_of_one_le_right (by positivity) hL1
  have hAnn : (0 : ℝ) ≤ A := le_trans (by positivity) (le_max_left _ _)
  by_cases ht : 2 ≤ |z.im|
  · have hP4' : (4 : ℝ) ≤ P := by rw [hPdef]; linarith [ht]
    -- Uniform ζ bound on [0,1], |Im| ≥ 2.
    have hζ : ‖riemannZeta z‖ ≤ (480 * Real.exp 3) * (P ^ 6 * L) := by
      have hnormz : ‖z‖ ≤ P := by
        simpa [hPdef] using norm_le_im_add_two_of_re_mem01 h1 h2
      have hsq : ‖z‖ ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnormz 2
      have hP2nn : (0 : ℝ) ≤ P ^ 2 := by positivity
      by_cases hre0 : z.re = 0
      · -- Re = 0: Phase 151 imaginary-axis bound (form (t:ℂ)*I).
        have hz_eq : z = ((z.im : ℝ) : ℂ) * Complex.I := by
          rw [← Complex.re_add_im z, hre0]
          simp
        have hI : ‖riemannZeta z‖ ≤ Real.sqrt |z.im| * L := by
          have h := norm_riemannZeta_I_mul_le (t := z.im) ht
          rw [← hz_eq] at h
          simpa [hLdef, hPdef] using h
        have hsqrt : Real.sqrt |z.im| ≤ P := by
          calc Real.sqrt |z.im| ≤ Real.sqrt (P ^ 2) :=
                Real.sqrt_le_sqrt (by
                  have h1' : |z.im| ≤ P := by rw [hPdef]; linarith [abs_nonneg z.im]
                  nlinarith [h1', hP4', abs_nonneg z.im])
            _ = P := Real.sqrt_sq (by linarith [hP4'])
        refine hI.trans ?_
        calc Real.sqrt |z.im| * L ≤ P * L :=
              mul_le_mul_of_nonneg_right hsqrt hLnn
          _ ≤ (480 * Real.exp 3) * (P ^ 6 * L) := by
              have hstep : P * L ≤ P ^ 6 * L :=
                mul_le_mul_of_nonneg_right hPle6 hLnn
              refine hstep.trans ?_
              have hcc : (1 : ℝ) ≤ 480 * Real.exp 3 := by nlinarith [hexp1]
              calc P ^ 6 * L = 1 * (P ^ 6 * L) := (one_mul _).symm
                _ ≤ (480 * Real.exp 3) * (P ^ 6 * L) :=
                    mul_le_mul_of_nonneg_right hcc (mul_nonneg hP6nn hLnn)
      · by_cases hre2 : z.re ≤ 1 / 2
        · have hη : ‖riemannZeta z‖ ≤ 30 * (1 + ‖z‖ ^ 2) :=
            norm_riemannZeta_le_of_eta (lt_of_le_of_ne h1 (Ne.symm hre0)) hre2
          refine hη.trans ?_
          calc 30 * (1 + ‖z‖ ^ 2) ≤ 60 * P ^ 2 := by nlinarith [hsq, hP2le6, hP2nn]
            _ ≤ (480 * Real.exp 3) * (P ^ 6 * L) := by
                have hcc : (60 : ℝ) ≤ 480 * Real.exp 3 := by nlinarith [hexp1]
                have hstep : (60 : ℝ) * P ^ 2 ≤ (480 * Real.exp 3) * P ^ 6 := by
                  calc (60 : ℝ) * P ^ 2 ≤ (480 * Real.exp 3) * P ^ 2 :=
                        mul_le_mul_of_nonneg_right hcc hP2nn
                    _ ≤ (480 * Real.exp 3) * P ^ 6 :=
                        mul_le_mul_of_nonneg_left hP2le6 (by nlinarith [hexp1])
                refine hstep.trans ?_
                calc (480 * Real.exp 3) * P ^ 6
                    = ((480 * Real.exp 3) * P ^ 6) * 1 := (mul_one _).symm
                  _ ≤ ((480 * Real.exp 3) * P ^ 6) * L :=
                      mul_le_mul_of_nonneg_left hL1 (by positivity)
                  _ = (480 * Real.exp 3) * (P ^ 6 * L) := by ring
        · by_cases hre3 : z.re ≤ 3 / 4
          · have hη : ‖riemannZeta z‖ ≤ 60 * (1 + ‖z‖ ^ 2) :=
              norm_riemannZeta_le_of_eta_mem (by linarith [hre2]) hre3
            refine hη.trans ?_
            calc 60 * (1 + ‖z‖ ^ 2) ≤ 120 * P ^ 2 := by nlinarith [hsq, hP2nn]
              _ ≤ (480 * Real.exp 3) * (P ^ 6 * L) := by
                  have hcc : (120 : ℝ) ≤ 480 * Real.exp 3 := by nlinarith [hexp1]
                  have hstep : (120 : ℝ) * P ^ 2 ≤ (480 * Real.exp 3) * P ^ 6 := by
                    calc (120 : ℝ) * P ^ 2 ≤ (480 * Real.exp 3) * P ^ 2 :=
                          mul_le_mul_of_nonneg_right hcc hP2nn
                      _ ≤ (480 * Real.exp 3) * P ^ 6 :=
                          mul_le_mul_of_nonneg_left hP2le6 (by nlinarith [hexp1])
                  refine hstep.trans ?_
                  calc (480 * Real.exp 3) * P ^ 6
                      = ((480 * Real.exp 3) * P ^ 6) * 1 := (mul_one _).symm
                    _ ≤ ((480 * Real.exp 3) * P ^ 6) * L :=
                        mul_le_mul_of_nonneg_left hL1 (by positivity)
                    _ = (480 * Real.exp 3) * (P ^ 6 * L) := by ring
          · have hFE : ‖riemannZeta z‖ ≤ (480 * Real.exp 3) * P ^ 6 := by
              simpa [hPdef] using norm_riemannZeta_le_of_mem_three_quarter
                (by linarith [hre3]) h2 (by linarith [ht])
            refine hFE.trans ?_
            calc (480 * Real.exp 3) * P ^ 6
                = ((480 * Real.exp 3) * P ^ 6) * 1 := (mul_one _).symm
              _ ≤ ((480 * Real.exp 3) * P ^ 6) * L :=
                  mul_le_mul_of_nonneg_left hL1 (by positivity)
              _ = (480 * Real.exp 3) * (P ^ 6 * L) := by ring
    have hzne : z ≠ 1 := by
      intro h
      have h2imp := congrArg Complex.im h
      simp at h2imp
      rw [h2imp] at ht
      norm_num at ht
    have hnorm1 : ‖z - 1‖ ≤ P := by
      simpa [hPdef] using norm_sub_one_le_of_re_mem01 h1 h2
    have hAle : (480 : ℝ) * Real.exp 3 ≤ A := le_max_left _ _
    rw [norm_riemannZeta₁_eq hzne]
    calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ P * ((480 * Real.exp 3) * (P ^ 6 * L)) :=
          mul_le_mul hnorm1 hζ (norm_nonneg _) (by linarith [hP4'])
      _ = (480 * Real.exp 3) * (P ^ 7 * L) := by ring
      _ ≤ A * (P ^ 7 * L) := mul_le_mul_of_nonneg_right hAle (by positivity)
  · have ht2 : |z.im| ≤ 2 := le_of_not_ge ht
    calc ‖riemannZeta₁ z‖ ≤ M := hM z h1 h2 ht2
      _ ≤ A := le_max_right _ _
      _ = A * 1 := (mul_one _).symm
      _ ≤ A * (P ^ 7 * L) := mul_le_mul_of_nonneg_left hfact1 hAnn

/-- **Boundary bound for `G` on `Re = 0` with `k₀ = 2`:** there is
`A0 ≥ 1` with `‖G(I·t)‖ ≤ A0·((|t|+2)^2·(4+log(|t|+2)))` for all
real `t`. For `|t| ≥ 2`: `‖it-1‖ ≤ |t|+2` times Phase 151's
`‖ζ(it)‖ ≤ √|t|·(4+log(|t|+2)) ≤ (|t|+2)(4+log(|t|+2))`; for
`|t| ≤ 2`, compactness on `[0,1]`. -/
theorem exists_norm_riemannZeta₁_zero_add_I_le :
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ t : ℝ,
      ‖riemannZeta₁ (Complex.I * (t : ℂ))‖
        ≤ A0 * (((|t| + 2) ^ 2) * (4 + Real.log (|t| + 2))) := by
  obtain ⟨M, hM⟩ := exists_norm_riemannZeta₁_le_of_mem_rectangle01
  refine ⟨max 1 M, le_max_left _ _, fun t => ?_⟩
  set z : ℂ := Complex.I * (t : ℂ) with hzdef
  set P : ℝ := |t| + 2 with hPdef
  set L : ℝ := 4 + Real.log P with hLdef
  have hre : z.re = 0 := by simp [hzdef]
  have him : z.im = t := by simp [hzdef]
  have hlognn : (0 : ℝ) ≤ Real.log P := Real.log_nonneg (by rw [hPdef]; linarith [abs_nonneg t])
  have hLnn : (0 : ℝ) ≤ L := by rw [hLdef]; linarith [hlognn]
  have hP2 : (2 : ℝ) ≤ P := by rw [hPdef]; linarith [abs_nonneg t]
  have hfact1 : (1 : ℝ) ≤ P ^ 2 * L := by
    calc (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ (by linarith [hP2])
      _ ≤ P ^ 2 * L := le_mul_of_one_le_right (by positivity) (by rw [hLdef]; linarith [hlognn])
  have hAnn : (0 : ℝ) ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
  by_cases ht : 2 ≤ |t|
  · have ht0 : t ≠ 0 := by
      intro h; rw [h] at ht; norm_num at ht
    have hzne : z ≠ 1 := by
      intro h
      have h2imp := congrArg Complex.im h
      rw [him] at h2imp
      simp at h2imp
      exact ht0 h2imp
    have hζ : ‖riemannZeta z‖ ≤ Real.sqrt |t| * L := by
      have h := norm_riemannZeta_I_mul_le (t := t) ht
      have he : ((t : ℂ) * Complex.I) = Complex.I * (t : ℂ) := mul_comm _ _
      rw [he] at h
      have hLP : (4 : ℝ) + Real.log (|t| + 2) = L := rfl
      rwa [hLP] at h
    have hsqrt : Real.sqrt |t| ≤ P := by
      calc Real.sqrt |t| ≤ Real.sqrt (P ^ 2) :=
            Real.sqrt_le_sqrt (by
              have h1' : |t| ≤ P := by rw [hPdef]; linarith [abs_nonneg t]
              nlinarith [h1', hP2, abs_nonneg t])
        _ = P := Real.sqrt_sq (by linarith [hP2])
    have hnorm1 : ‖z - 1‖ ≤ P := by
      simpa [hPdef, him] using
        norm_sub_one_le_of_re_mem01 (z := z) (by rw [hre]) (by rw [hre]; norm_num)
    rw [norm_riemannZeta₁_eq hzne]
    calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ P * (P * L) :=
          mul_le_mul hnorm1
            (hζ.trans (mul_le_mul_of_nonneg_right hsqrt hLnn)) (norm_nonneg _)
            (by linarith [hP2])
      _ = P ^ 2 * L := by ring
      _ = 1 * (P ^ 2 * L) := (one_mul _).symm
      _ ≤ max 1 M * (P ^ 2 * L) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have ht2 : |t| ≤ 2 := le_of_not_ge ht
    have hbound : ‖riemannZeta₁ z‖ ≤ M := by
      refine hM z (by rw [hre]) (by rw [hre]; norm_num) ?_
      rw [him]; exact ht2
    calc ‖riemannZeta₁ z‖ ≤ M := hbound
      _ ≤ max 1 M := le_max_right _ _
      _ = max 1 M * 1 := (mul_one _).symm
      _ ≤ max 1 M * (P ^ 2 * L) := mul_le_mul_of_nonneg_left hfact1 hAnn

/-- **Localized Hadamard interpolation on `[0,1]` with distinct
constants:** there are `K0 = 48e·A0` (`A0` from the `Re = 0`
boundary lemma, `k₀ = 2`) and `K1 = 8e·A1` (`A1` from Phase 155's
`Re = 1` boundary lemma) such that for `0 ≤ Re z₀ ≤ 1`,
`‖G(z₀)‖ ≤ (K0·(|t₀|+2)²(4+log(|t₀|+2)))^{1-σ₀}
· (K1·(|t₀|+2)(4+log(|t₀|+2)))^{σ₀}`, by Mathlib's Hadamard
three-lines theorem applied to `g(z) = G(z)·exp((z-z₀)²)`
(Phase 155 pattern with `l = 0`, `u = 1`; `sq_sub_le_one` from
Phase 154). No height restriction on `z₀` is needed. -/
theorem exists_norm_riemannZeta₁_le_rpow_interp01 :
    ∃ K0 K1 : ℝ, 0 < K0 ∧ 0 < K1 ∧ ∀ z0 : ℂ, 0 ≤ z0.re → z0.re ≤ 1 →
      ‖riemannZeta₁ z0‖
        ≤ (K0 * (((|z0.im| + 2) ^ 2) * (4 + Real.log (|z0.im| + 2)))) ^ (1 - z0.re)
          * (K1 * ((|z0.im| + 2) * (4 + Real.log (|z0.im| + 2)))) ^ (z0.re) := by
  obtain ⟨A0, hA0ge1, hA0⟩ := exists_norm_riemannZeta₁_zero_add_I_le
  obtain ⟨A1, hA1ge1, hA1⟩ := exists_norm_riemannZeta₁_one_add_I_le
  obtain ⟨A, hAge, hA⟩ := exists_norm_riemannZeta₁_le_strip01
  have hA0pos : (0 : ℝ) < A0 := by linarith
  have hA1pos : (0 : ℝ) < A1 := by linarith
  have hApos : (0 : ℝ) < A := lt_of_lt_of_le (by positivity) hAge
  refine ⟨A0 * Real.exp 1 * 48, A1 * Real.exp 1 * 8,
    by positivity, by positivity, fun z0 hz01 hz02 => ?_⟩
  set P0 : ℝ := |z0.im| + 2 with hP0def
  set L0 : ℝ := 4 + Real.log P0 with hL0def
  set F0 : ℝ := P0 * L0 with hF0def
  set g : ℂ → ℂ := fun z => riemannZeta₁ z * Complex.exp ((z - z0) ^ 2) with hgdef
  set aB : ℝ := (A0 * Real.exp 1 * 48) * (P0 ^ 2 * L0) with haBdef
  set bB : ℝ := (A1 * Real.exp 1 * 8) * F0 with hbBdef
  have hgnorm : ∀ z : ℂ, ‖g z‖
      = ‖riemannZeta₁ z‖
        * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2) := by
    intro z
    show ‖riemannZeta₁ z * Complex.exp ((z - z0) ^ 2)‖ = _
    rw [norm_mul, norm_exp_sq_sub]
  have hgD : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip 0 1) := by
    apply Differentiable.diffContOnCl
    exact differentiable_riemannZeta₁.mul (Complex.differentiable_exp.comp
      ((differentiable_id.sub_const z0).pow 2))
  have hzmem : z0 ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
    ⟨hz01, hz02⟩
  -- BddAbove from the a priori bound (k = 7) times Gaussian decay.
  set Bnd : ℝ := A * Real.exp 1 * 10321920 * (P0 ^ 7 * L0) with hBnddef
  have hB : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨Bnd, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage,
      Set.mem_Icc] at hz
    have hσdiff : (z.re - z0.re) ^ 2 ≤ 1 :=
      sq_sub_le_one hz.1 hz.2 hz01 hz02
    have hGz : ‖riemannZeta₁ z‖
        ≤ A * (((|z.im| + 2) ^ 7) * (4 + Real.log (|z.im| + 2))) := hA z hz.1 hz.2
    have hpoly := pow_add_two_mul_four_add_log_mul_exp_neg_sq_le (t := z.im)
      (t₀ := z0.im) 7
    have hpoly' : ((|z.im| + 2) ^ 7) * (4 + Real.log (|z.im| + 2))
        * Real.exp (-(z.im - z0.im) ^ 2) ≤ 10321920 * (P0 ^ 7 * L0) := by
      have h := hpoly
      norm_num [Nat.factorial] at h
      simpa [hP0def, hL0def] using h
    have hLnnz : (0 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by
        linarith [abs_nonneg z.im])
      linarith
    show ‖g z‖ ≤ Bnd
    rw [hgnorm]
    calc ‖riemannZeta₁ z‖
          * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ (A * (((|z.im| + 2) ^ 7) * (4 + Real.log (|z.im| + 2))))
          * Real.exp (1 - (z.im - z0.im) ^ 2) :=
          mul_le_mul hGz (Real.exp_le_exp.mpr (by linarith [hσdiff]))
            (Real.exp_pos _).le
            (mul_nonneg hApos.le (mul_nonneg (by positivity) hLnnz))
      _ = (A * Real.exp 1)
          * (((|z.im| + 2) ^ 7) * (4 + Real.log (|z.im| + 2))
            * Real.exp (-(z.im - z0.im) ^ 2)) := by
          rw [show (1 : ℝ) - (z.im - z0.im) ^ 2
              = 1 + (-(z.im - z0.im) ^ 2) by ring, Real.exp_add]
          ring
      _ ≤ (A * Real.exp 1) * (10321920 * (P0 ^ 7 * L0)) :=
          mul_le_mul_of_nonneg_left hpoly'
            (mul_nonneg hApos.le (Real.exp_pos _).le)
      _ = Bnd := by rw [hBnddef]; ring
  -- Boundary bound on Re = 0 (k₀ = 2).
  have ha : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖g z‖ ≤ aB := by
    intro z hz
    have hzre : z.re = 0 := by simpa using hz
    have hz_eq : z = (0 : ℂ) + Complex.I * ((z.im : ℝ) : ℂ) := by
      have h := Complex.re_add_im z
      rw [hzre, mul_comm (((z.im : ℝ)) : ℂ) Complex.I] at h
      simpa using h.symm
    have hGz : ‖riemannZeta₁ z‖
        ≤ A0 * (((|z.im| + 2) ^ 2) * (4 + Real.log (|z.im| + 2))) := by
      rw [hz_eq]
      simpa using hA0 z.im
    have hσdiff : (z.re - z0.re) ^ 2 ≤ 1 :=
      sq_sub_le_one (by rw [hzre]) (by rw [hzre]; norm_num) hz01 hz02
    have hpoly := pow_add_two_mul_four_add_log_mul_exp_neg_sq_le (t := z.im)
      (t₀ := z0.im) 2
    have hpoly' : ((|z.im| + 2) ^ 2) * (4 + Real.log (|z.im| + 2))
        * Real.exp (-(z.im - z0.im) ^ 2) ≤ 48 * (P0 ^ 2 * L0) := by
      have h := hpoly
      norm_num [Nat.factorial] at h
      simpa [hP0def, hL0def] using h
    have hLnnz : (0 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by
        linarith [abs_nonneg z.im])
      linarith
    rw [hgnorm]
    calc ‖riemannZeta₁ z‖
          * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ (A0 * (((|z.im| + 2) ^ 2) * (4 + Real.log (|z.im| + 2))))
          * Real.exp (1 - (z.im - z0.im) ^ 2) :=
          mul_le_mul hGz (Real.exp_le_exp.mpr (by linarith [hσdiff]))
            (Real.exp_pos _).le
            (mul_nonneg hA0pos.le
              (mul_nonneg (by positivity) hLnnz))
      _ = (A0 * Real.exp 1)
          * (((|z.im| + 2) ^ 2) * (4 + Real.log (|z.im| + 2))
            * Real.exp (-(z.im - z0.im) ^ 2)) := by
          rw [show (1 : ℝ) - (z.im - z0.im) ^ 2
              = 1 + (-(z.im - z0.im) ^ 2) by ring, Real.exp_add]
          ring
      _ ≤ (A0 * Real.exp 1) * (48 * (P0 ^ 2 * L0)) :=
          mul_le_mul_of_nonneg_left hpoly'
            (mul_nonneg hA0pos.le (Real.exp_pos _).le)
      _ = aB := by rw [haBdef]; ring
  -- Boundary bound on Re = 1 (Phase 155).
  have hb : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖g z‖ ≤ bB := by
    intro z hz
    have hzre : z.re = 1 := by simpa using hz
    have hz_eq : z = (1 : ℂ) + Complex.I * ((z.im : ℝ) : ℂ) := by
      have h := Complex.re_add_im z
      rw [hzre, mul_comm (((z.im : ℝ)) : ℂ) Complex.I] at h
      simpa using h.symm
    have hGz : ‖riemannZeta₁ z‖
        ≤ A1 * ((|z.im| + 2) * (4 + Real.log (|z.im| + 2))) := by
      have h := hA1 z.im
      rwa [← hz_eq] at h
    have hσdiff : (z.re - z0.re) ^ 2 ≤ 1 :=
      sq_sub_le_one (by rw [hzre]; norm_num) (by rw [hzre]) hz01 hz02
    have hpoly := pow_add_two_mul_four_add_log_mul_exp_neg_sq_le (t := z.im)
      (t₀ := z0.im) 1
    have hpoly' : (|z.im| + 2) * (4 + Real.log (|z.im| + 2))
        * Real.exp (-(z.im - z0.im) ^ 2) ≤ 8 * F0 := by
      have h := hpoly
      norm_num [Nat.factorial] at h
      simpa [pow_one, hF0def, hP0def, hL0def] using h
    have hLnnz : (0 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by
        linarith [abs_nonneg z.im])
      linarith
    rw [hgnorm]
    calc ‖riemannZeta₁ z‖
          * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ (A1 * ((|z.im| + 2) * (4 + Real.log (|z.im| + 2))))
          * Real.exp (1 - (z.im - z0.im) ^ 2) :=
          mul_le_mul hGz (Real.exp_le_exp.mpr (by linarith [hσdiff]))
            (Real.exp_pos _).le
            (mul_nonneg hA1pos.le
              (mul_nonneg (by linarith [abs_nonneg z.im]) hLnnz))
      _ = (A1 * Real.exp 1)
          * ((|z.im| + 2) * (4 + Real.log (|z.im| + 2))
            * Real.exp (-(z.im - z0.im) ^ 2)) := by
          rw [show (1 : ℝ) - (z.im - z0.im) ^ 2
              = 1 + (-(z.im - z0.im) ^ 2) by ring, Real.exp_add]
          ring
      _ ≤ (A1 * Real.exp 1) * (8 * F0) :=
          mul_le_mul_of_nonneg_left hpoly'
            (mul_nonneg hA1pos.le (Real.exp_pos _).le)
      _ = bB := by rw [hbBdef]; ring
  have hHad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := g) (z := z0) (a := aB) (b := bB) (l := 0) (u := 1)
    (by norm_num) hzmem hgD hB ha hb
  have hg0 : g z0 = riemannZeta₁ z0 := by simp [hgdef]
  rw [hg0] at hHad
  have e1 : (1 : ℝ) - (z0.re - 0) / (1 - 0) = 1 - z0.re := by ring
  have e2 : (z0.re - 0) / (1 - 0) = z0.re := by ring
  rw [e1, e2] at hHad
  exact hHad

/-- **Interpolated `ζ` bound on `[0,1]`:** there is `C ≥ 0` with
`‖ζ(z)‖ ≤ C·(|Im z|+2)^{1-Re z}(4+log(|Im z|+2))` for
`0 ≤ Re z ≤ 1`, `1 ≤ |Im z|`. Dividing the `G`-interpolation
(exponents `2` at `Re = 0` and `1` at `Re = 1`) by `‖z-1‖ ≥ |Im z|`
leaves `(|Im z|+2)^{1-σ}(4+log(|Im z|+2))`: the log exponent is `1`
(both boundaries carry one log factor) and the polynomial exponent
is `θ(σ) = 1-σ`, computed honestly from `k₀ = 2`, `k₁ = 1`. -/
theorem exists_norm_riemannZeta_le_rpow_interp01 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 1 ≤ |z.im| →
      ‖riemannZeta z‖
        ≤ C * (((|z.im| + 2) ^ (1 - z.re)) * (4 + Real.log (|z.im| + 2))) := by
  obtain ⟨K0, K1, hK0, hK1, hinterp⟩ := exists_norm_riemannZeta₁_le_rpow_interp01
  refine ⟨3 * max K0 K1, by positivity, fun z h1 h2 ht => ?_⟩
  have hG := hinterp z h1 h2
  set σ : ℝ := z.re with hσdef
  set P : ℝ := |z.im| + 2 with hPdef
  set L : ℝ := 4 + Real.log P with hLdef
  set M : ℝ := max K0 K1 with hMdef
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hK0 (le_max_left _ _)
  have hPpos : (0 : ℝ) < P := by rw [hPdef]; linarith [ht]
  have hLnn : (0 : ℝ) ≤ L := by
    rw [hLdef]
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by linarith [hPpos, ht, hPdef])
    linarith
  have hLpos : (0 : ℝ) < L := by
    rw [hLdef]
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by
      rw [hPdef]; linarith [abs_nonneg z.im])
    linarith
  have hzne : z ≠ 1 := by
    intro h
    have h2imp := congrArg Complex.im h
    simp at h2imp
    rw [h2imp] at ht
    norm_num at ht
  have htpos : (0 : ℝ) < |z.im| := by linarith
  have himnorm : |z.im| ≤ ‖z - 1‖ := abs_im_le_norm_sub_one z
  have hζeq : ‖riemannZeta z‖ = ‖riemannZeta₁ z‖ / ‖z - 1‖ := by
    have hpos : (0 : ℝ) < ‖z - 1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
    rw [eq_div_iff hpos.ne', norm_riemannZeta₁_eq hzne]
    ring
  have hcoeff : K0 ^ (1 - σ) * K1 ^ σ ≤ M := by
    calc K0 ^ (1 - σ) * K1 ^ σ ≤ M ^ (1 - σ) * M ^ σ :=
          mul_le_mul
            (Real.rpow_le_rpow hK0.le (le_max_left _ _) (by linarith))
            (Real.rpow_le_rpow hK1.le (le_max_right _ _) (by linarith))
            (Real.rpow_nonneg hK1.le _) (Real.rpow_nonneg hMpos.le _)
      _ = M := by
          rw [← Real.rpow_add hMpos, show (1 - σ) + σ = (1 : ℝ) by ring,
            Real.rpow_one]
  have hP2r : (P ^ 2) ^ (1 - σ) = P ^ (2 * (1 - σ)) := by
    rw [← Real.rpow_natCast P 2, ← Real.rpow_mul hPpos.le]
    congr 1
  have hPprod : (P ^ 2) ^ (1 - σ) * P ^ σ = P ^ (2 - σ) := by
    rw [hP2r, ← Real.rpow_add hPpos]
    congr 1
    ring
  have hLprod : L ^ (1 - σ) * L ^ σ = L := by
    rw [← Real.rpow_add hLpos, show (1 - σ) + σ = (1 : ℝ) by ring, Real.rpow_one]
  have hPsplit : P ^ (2 - σ) = P ^ (1 - σ) * P := by
    rw [show (2 - σ) = (1 - σ) + 1 by ring, Real.rpow_add hPpos, Real.rpow_one]
  have hGle : ‖riemannZeta₁ z‖ ≤ M * (P ^ (2 - σ) * L) := by
    have hPnn : (0 : ℝ) ≤ P := hPpos.le
    have hP2Lnn : (0 : ℝ) ≤ P ^ 2 * L := mul_nonneg (by positivity) hLnn
    have hPLnn : (0 : ℝ) ≤ P * L := mul_nonneg hPnn hLnn
    calc ‖riemannZeta₁ z‖
        ≤ (K0 * (P ^ 2 * L)) ^ (1 - σ) * (K1 * (P * L)) ^ σ := hG
      _ = (K0 ^ (1 - σ) * K1 ^ σ) * (P ^ (2 - σ) * L) := by
          rw [Real.mul_rpow hK0.le hP2Lnn, Real.mul_rpow hK1.le hPLnn,
            Real.mul_rpow (show (0 : ℝ) ≤ P ^ 2 by positivity) hLnn,
            Real.mul_rpow hPnn hLnn]
          have hprod : K0 ^ (1 - σ) * ((P ^ 2) ^ (1 - σ) * L ^ (1 - σ))
                * (K1 ^ σ * (P ^ σ * L ^ σ))
              = (K0 ^ (1 - σ) * K1 ^ σ)
                * (((P ^ 2) ^ (1 - σ) * P ^ σ) * (L ^ (1 - σ) * L ^ σ)) := by ring
          rw [hprod, hPprod, hLprod]
      _ ≤ M * (P ^ (2 - σ) * L) :=
          mul_le_mul_of_nonneg_right hcoeff
            (mul_nonneg (Real.rpow_nonneg hPnn _) hLnn)
  have hPdiv : P / |z.im| ≤ 3 := by
    rw [hPdef, div_le_iff₀ htpos]
    linarith [ht]
  calc ‖riemannZeta z‖ = ‖riemannZeta₁ z‖ / ‖z - 1‖ := hζeq
    _ ≤ ‖riemannZeta₁ z‖ / |z.im| :=
        div_le_div_of_nonneg_left (norm_nonneg _) htpos himnorm
    _ ≤ (M * (P ^ (2 - σ) * L)) / |z.im| :=
        (div_le_div_iff_of_pos_right htpos).mpr hGle
    _ = (M * (P ^ (1 - σ) * L)) * (P / |z.im|) := by
        rw [hPsplit]; ring
    _ ≤ (M * (P ^ (1 - σ) * L)) * 3 :=
        mul_le_mul_of_nonneg_left hPdiv
          (mul_nonneg hMpos.le
            (mul_nonneg (Real.rpow_nonneg hPpos.le _) hLnn))
    _ = 3 * M * (P ^ (1 - σ) * L) := by ring

/-- **Headline bound on `[3/4,1]`:** there is `C ≥ 0` with
`‖ζ(z)‖ ≤ C·(|Im z|+2)^{1/4}(4+log(|Im z|+2))` for
`3/4 ≤ Re z ≤ 1`, `2 ≤ |Im z|` (since `1 - Re z ≤ 1/4`). -/
theorem exists_norm_riemannZeta_le_rpow_quarter_interp01 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, (3 : ℝ) / 4 ≤ z.re → z.re ≤ 1 → 2 ≤ |z.im| →
      ‖riemannZeta z‖
        ≤ C * (((|z.im| + 2) ^ ((1 : ℝ) / 4)) * (4 + Real.log (|z.im| + 2))) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_riemannZeta_le_rpow_interp01
  refine ⟨C, hC, fun z h1 h2 ht => ?_⟩
  have hP1 : (1 : ℝ) ≤ |z.im| + 2 := by linarith [abs_nonneg z.im]
  have hpow : (|z.im| + 2) ^ (1 - z.re) ≤ (|z.im| + 2) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hLnn : (0 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by linarith [abs_nonneg z.im])
    linarith
  refine (hbound z (by linarith) h2 (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpow hLnn) hC

/-- **Derivative bound on `[3/4,5/4]` with `θ = 5/16`:** there is
`Cd ≥ 1` with `‖ζ'(w)‖ ≤ Cd·(|Im w|+3)^{5/16}(4+log(|Im w|+3))`
for `3/4 ≤ Re w ≤ 5/4`, `|Im w| ≥ 2`, by Cauchy's estimate
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, Phase 151
pattern) on the sphere of radius `1/16` around `w`: sphere points
have `Re ∈ [11/16, 21/16]` and `|Im| ≥ 31/16 ≥ 1`; the left part
uses the `[0,1]` interpolation above (exponent
`1 - Re z ≤ 5/16`), the right part Phase 153's
`norm_riemannZeta_le_of_mem_one_le` (log only). -/
theorem exists_norm_deriv_riemannZeta_le_interp01 :
    ∃ Cd : ℝ, 1 ≤ Cd ∧ ∀ w : ℂ, (3 : ℝ) / 4 ≤ w.re → w.re ≤ (5 : ℝ) / 4 →
      2 ≤ |w.im| →
      ‖deriv riemannZeta w‖
        ≤ Cd * (((|w.im| + 3) ^ ((5 : ℝ) / 16)) * (4 + Real.log (|w.im| + 3))) := by
  obtain ⟨Cz, hCznn, hCz⟩ := exists_norm_riemannZeta_le_rpow_interp01
  set Csph : ℝ := max Cz 2 with hCsphdef
  have hCsphnn : (0 : ℝ) ≤ Csph := le_trans (by norm_num) (le_max_right _ _)
  have hCzle : Cz ≤ Csph := le_max_left _ _
  have h2le : (2 : ℝ) ≤ Csph := le_max_right _ _
  refine ⟨max (16 * Csph) 1, le_max_right _ _, fun w h1 h2 h3 => ?_⟩
  set pw : ℝ := |w.im| + 3 with hpwdef
  set Lw : ℝ := 4 + Real.log pw with hLwdef
  have hpw5 : (5 : ℝ) ≤ pw := by rw [hpwdef]; linarith [h3]
  have hpw1 : (1 : ℝ) ≤ pw := by linarith [hpw5]
  have hlogpw : (0 : ℝ) ≤ Real.log pw := Real.log_nonneg (by linarith [hpw1])
  have hLwnn : (0 : ℝ) ≤ Lw := by rw [hLwdef]; linarith [hlogpw]
  have hrpow1 : (1 : ℝ) ≤ pw ^ ((5 : ℝ) / 16) :=
    Real.one_le_rpow (by linarith [abs_nonneg w.im]) (by norm_num)
  have hCbound : ∀ z ∈ Metric.sphere w ((1 : ℝ) / 16),
      ‖riemannZeta z‖ ≤ Csph * (pw ^ ((5 : ℝ) / 16) * Lw) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hdist : ‖z - w‖ = 1 / 16 := by rw [dist_eq_norm] at hz; exact hz
    have hre : (11 : ℝ) / 16 ≤ z.re ∧ z.re ≤ (21 : ℝ) / 16 := by
      have h := Complex.abs_re_le_norm (z - w)
      have hre2 : |(z - w).re| ≤ 1 / 16 := by rw [hdist] at h; exact h
      have hzi : (z - w).re = z.re - w.re := by simp
      rw [hzi] at hre2
      constructor <;> linarith [abs_le.mp hre2, h1, h2]
    have himpw : |z.im| + 2 ≤ pw := by
      have h := Complex.abs_im_le_norm (z - w)
      rw [hdist] at h
      have hzi : (z - w).im = z.im - w.im := by simp
      rw [hzi] at h
      have hle : z.im ≤ |w.im| + 1 / 16 := by
        linarith [(abs_le.mp h).2, le_abs_self w.im]
      have hge : -z.im ≤ |w.im| + 1 / 16 := by
        linarith [(abs_le.mp h).1, neg_le_abs w.im]
      have habs : |z.im| ≤ |w.im| + 1 / 16 :=
        abs_le.mpr ⟨by linarith, hle⟩
      rw [hpwdef]
      linarith [habs]
    have him1 : (1 : ℝ) ≤ |z.im| := by
      have h := Complex.abs_im_le_norm (z - w)
      rw [hdist] at h
      have hzi : (z - w).im = z.im - w.im := by simp
      rw [hzi] at h
      have htri : |w.im| ≤ |z.im| + |(z.im - w.im)| := by
        calc |w.im| = |z.im + (w.im - z.im)| := by congr 1; ring
          _ ≤ |z.im| + |w.im - z.im| := abs_add_le _ _
          _ = |z.im| + |(z.im - w.im)| := by rw [abs_sub_comm]
      linarith [htri, h, h3]
    have hpznn : (0 : ℝ) ≤ |z.im| + 2 := by linarith [abs_nonneg z.im]
    have hpz1 : (1 : ℝ) ≤ |z.im| + 2 := by linarith [abs_nonneg z.im]
    have hLznn : (0 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by linarith [abs_nonneg z.im])
      linarith
    have hLzle : 4 + Real.log (|z.im| + 2) ≤ Lw := by
      rw [hLwdef]
      have hlogle : Real.log (|z.im| + 2) ≤ Real.log pw :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) himpw
      linarith [hlogle]
    by_cases hleft : z.re ≤ 1
    · have hζz := hCz z (by linarith [hre.1]) hleft him1
      have hpow1 : (|z.im| + 2) ^ (1 - z.re) ≤ (|z.im| + 2) ^ ((5 : ℝ) / 16) :=
        Real.rpow_le_rpow_of_exponent_le hpz1 (by linarith [hre.1])
      have hpow2 : (|z.im| + 2) ^ ((5 : ℝ) / 16) ≤ pw ^ ((5 : ℝ) / 16) :=
        Real.rpow_le_rpow hpznn himpw (by norm_num)
      refine hζz.trans ?_
      apply mul_le_mul hCzle _ _ hCsphnn
      · exact mul_le_mul (hpow1.trans hpow2) hLzle hLznn
          (Real.rpow_nonneg (by linarith [hpw1] : (0 : ℝ) ≤ pw) _)
      · exact mul_nonneg (Real.rpow_nonneg hpznn _) hLznn
    · have hre1 : (1 : ℝ) ≤ z.re := le_of_not_ge hleft
      have hζz := norm_riemannZeta_le_of_mem_one_le hre1 (by linarith [hre.2]) him1
      have hlogle : Real.log (|z.im| + 2) ≤ Real.log pw :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) himpw
      refine hζz.trans ?_
      calc 8 + Real.log (|z.im| + 2) ≤ 2 * Lw := by
            rw [hLwdef]; linarith [hlogle, hlogpw]
        _ ≤ Csph * (pw ^ ((5 : ℝ) / 16) * Lw) := by
            have hstep : Lw ≤ pw ^ ((5 : ℝ) / 16) * Lw :=
              le_mul_of_one_le_left hLwnn hrpow1
            calc 2 * Lw ≤ Csph * Lw := mul_le_mul_of_nonneg_right h2le hLwnn
              _ ≤ Csph * (pw ^ ((5 : ℝ) / 16) * Lw) :=
                  mul_le_mul_of_nonneg_left hstep hCsphnn
  have hne1 : ∀ z ∈ Metric.closedBall w ((1 : ℝ) / 16), z ≠ 1 := by
    intro z hz hzi
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him := Complex.abs_im_le_norm (z - w)
    have hzi2 : (z - w).im = -w.im := by rw [hzi]; simp
    rw [hzi2, abs_neg] at him
    have hle : |w.im| ≤ 1 / 16 := him.trans hz
    linarith [h3, hle]
  have hdiff : DiffContOnCl ℂ riemannZeta (Metric.ball w ((1 : ℝ) / 16)) := by
    have h1' : DifferentiableOn ℂ riemannZeta (Metric.ball w ((1 : ℝ) / 16)) := by
      intro z hz
      exact (differentiableAt_riemannZeta (hne1 z (Metric.ball_subset_closedBall hz))).differentiableWithinAt
    have h2' : ContinuousOn riemannZeta (closure (Metric.ball w ((1 : ℝ) / 16))) := by
      have hcont : ContinuousOn riemannZeta (Metric.closedBall w ((1 : ℝ) / 16)) :=
        fun z hz => (differentiableAt_riemannZeta (hne1 z hz)).continuousAt.continuousWithinAt
      exact hcont.mono Metric.closure_ball_subset_closedBall
    exact ⟨h1', h2'⟩
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := riemannZeta)
    (c := w) (R := 1 / 16) (C := Csph * (pw ^ ((5 : ℝ) / 16) * Lw)) (by norm_num)
    hdiff hCbound
  refine h.trans ?_
  have heq : (Csph * (pw ^ ((5 : ℝ) / 16) * Lw)) / (1 / 16)
      = (16 * Csph) * (pw ^ ((5 : ℝ) / 16) * Lw) := by
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (Real.rpow_nonneg (by linarith [hpw1] : (0 : ℝ) ≤ pw) _) hLwnn)

/-- **MVBoundHyp from the derivative bound:** segment mean-value
argument of Phase 151/153 fed by
`exists_norm_deriv_riemannZeta_le_interp01`, giving
`MVBoundHyp (fun t => Cd·(|t|+3)^{5/16}(4+log(|t|+3)))`. -/
theorem mvBoundHyp_of_deriv_bound_interp01 {Cd : ℝ}
    (hderiv : ∀ w : ℂ, (3 : ℝ) / 4 ≤ w.re → w.re ≤ (5 : ℝ) / 4 → 2 ≤ |w.im| →
      ‖deriv riemannZeta w‖
        ≤ Cd * (((|w.im| + 3) ^ ((5 : ℝ) / 16)) * (4 + Real.log (|w.im| + 3)))) :
    MVBoundHyp (fun t => Cd * (((|t| + 3) ^ ((5 : ℝ) / 16))
      * (4 + Real.log (|t| + 3)))) := by
  intro β t σ ht hβ34 hβσ hσ54 hz
  have hf : ∀ u ∈ Set.Icc β σ,
      HasDerivWithinAt (fun u : ℝ => riemannZeta ((u : ℂ) + Complex.I * (t : ℂ)))
        (deriv riemannZeta ((u : ℂ) + Complex.I * (t : ℂ))) (Set.Icc β σ) u := by
    intro u hu
    have hwne : ((u : ℂ) + Complex.I * (t : ℂ)) ≠ 1 := by
      intro hcon
      have him := congrArg Complex.im hcon
      simp at him
      rw [him] at ht; norm_num at ht
    have h1 : HasDerivAt (fun u : ℝ => ((u : ℂ) + Complex.I * (t : ℂ))) 1 u := by
      have h := ((hasDerivAt_id u).ofReal_comp).add_const (Complex.I * (t : ℂ))
      simpa using h
    have h2 := (differentiableAt_riemannZeta hwne).hasDerivAt
    have h3 := h2.comp u h1
    rw [mul_one] at h3
    exact h3.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ico β σ,
      ‖deriv riemannZeta ((u : ℂ) + Complex.I * (t : ℂ))‖
        ≤ Cd * (((|t| + 3) ^ ((5 : ℝ) / 16)) * (4 + Real.log (|t| + 3))) := by
    intro u hu
    rw [Set.mem_Ico] at hu
    have h := hderiv ((u : ℂ) + Complex.I * (t : ℂ)) (by simp; linarith [hu.1, hβ34])
      (by simp; linarith [hu.2.le, hβσ, hσ54]) (by simp; linarith [ht])
    simpa using h
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound σ
    (Set.right_mem_Icc.mpr hβσ)
  simp only [hz, sub_zero] at h
  exact h.trans_eq (mul_comm _ _)

/-- **Unconditional zero-free region with improved width:** for
some explicit-in-`Cd` constant `Cd ≥ 1` (from the derivative
bound above), `ζ(s) ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - 1/(1536·log(|Im s|+2)·(Cd·(|Im s|+3)^{5/16}
·(4+log(|Im s|+3)))⁴)`, via Phase 151's
`riemannZeta_ne_zero_of_MVBoundHyp`. Width
`≍ 1/(|t|^{5/4}(log|t|)⁵)` versus Phase 153's
`≍ 1/(|t|²⁴ log|t|)`: improvement factor
`≍ |t|^{24-5/4}/(log|t|)⁴` (constants aside). -/
theorem exists_riemannZeta_ne_zero_interp01 :
    ∃ Cd : ℝ, 1 ≤ Cd ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - 1 / (1536 * Real.log (|s.im| + 2)
        * (Cd * (((|s.im| + 3) ^ ((5 : ℝ) / 16))
          * (4 + Real.log (|s.im| + 3)))) ^ 4) ≤ s.re →
      riemannZeta s ≠ 0 := by
  obtain ⟨Cd, hCd1, hderiv⟩ := exists_norm_deriv_riemannZeta_le_interp01
  refine ⟨Cd, hCd1, fun s ht hreg => ?_⟩
  refine riemannZeta_ne_zero_of_MVBoundHyp (mvBoundHyp_of_deriv_bound_interp01 hderiv)
    ?_ ht hreg
  intro t ht'
  have hrpow1 : (1 : ℝ) ≤ (|t| + 3) ^ ((5 : ℝ) / 16) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  have hL1 : (1 : ℝ) ≤ 4 + Real.log (|t| + 3) := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |t| + 3 by linarith [abs_nonneg t])
    linarith
  have hprod : (1 : ℝ) * 1
      ≤ ((|t| + 3) ^ ((5 : ℝ) / 16)) * (4 + Real.log (|t| + 3)) :=
    mul_le_mul hrpow1 hL1 zero_le_one
      (Real.rpow_nonneg (by linarith [abs_nonneg t] : (0 : ℝ) ≤ |t| + 3) _)
  have hfinal := mul_le_mul hCd1 hprod (by norm_num : (0 : ℝ) ≤ 1 * 1)
    (le_trans zero_le_one hCd1)
  simpa using hfinal

end ProofGen.Erdos479
