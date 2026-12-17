module

public import ProofGen.Erdos479.Phase156Interp01

/-!
# Erdős Problem 479: Phase 158 — sharp zero-free width exponent `β = 5/8 < 1`

**Route.** Phase 156's `[0,1]` interpolation used the crude `Re = 0`
boundary exponent `k₀ = 2`, giving `θ(σ) = 1 - σ` and, with Cauchy
radius `1/16`, the derivative exponent `θ = 5/16`, hence width
exponent `β = 4θ = 5/4 > 1` (Phase 157's obstruction). This phase
sharpens the boundary exponent to the exact `3/2` and recomputes:

* **Exact `Re = 0` boundary** (step 1): there is `A0 ≥ 1` with
  `‖G(it)‖ ≤ A0·(|t|+2)·√(|t|+2)·(4+log(|t|+2))` for all real `t`,
  where `G = riemannZeta₁`: for `|t| ≥ 2`,
  `‖ζ(it)‖ ≤ √|t|·(4+log(|t|+2))` (Phase 151,
  `norm_riemannZeta_I_mul_le`) times `‖it-1‖ ≤ |t|+2`, with
  `√|t| ≤ √(|t|+2)`; for `|t| ≤ 2`, compactness on `[0,1]`
  (Phase 156). The form `(|t|+2)·√(|t|+2)` is `(·)^{3/2}` written
  without `rpow`, and is used consistently throughout.
* **Gaussian sup for `3/2`** (step 2): the Phase 155 pattern
  generalized: `(|t|+2) ≤ (|t₀|+2)(1+|y|)`,
  `√(|t|+2) ≤ √(|t₀|+2)·(1+|y|)`, and the log factor costs one more
  `(1+|y|)`, so `(1+|y|)³·exp(-y²) ≤ 2³·3! = 48` absorbs everything.
* **`[0,1]` interpolation v2** (step 3): localized Hadamard on
  `[0,1]` (Phase 156 step 3 mirrored, `Re = 0` boundary `3/2`,
  `Re = 1` boundary `1` from Phase 155) gives, for `0 ≤ Re z ≤ 1`,
  `1 ≤ |Im z|`,
  `‖ζ(z)‖ ≤ C·(|Im z|+2)^{(1-Re z)/2}·(4+log(|Im z|+2))`:
  the polynomial exponent is genuinely `θ(σ) = (1-σ)/2` (half of
  Phase 156's `1-σ`, because the boundary exponents `3/2, 1` average
  to `3/2 - σ/2` for `G`, and dividing by `‖z-1‖ ≥ |Im z|` removes
  one full power). In particular on `[3/4,1]` the exponent is
  `≤ 1/8`.
* **Derivative `θ = 5/32`** (step 4): Cauchy's estimate on the
  sphere of radius `1/16` around `w`, `3/4 ≤ Re w ≤ 5/4`,
  `|Im w| ≥ 2` (Phase 156 step 4 mirrored verbatim except the
  exponent): sphere points have `Re ∈ [11/16, 21/16]`, so the left
  piece contributes `(1-11/16)/2 = 5/32` and the right piece only a
  log factor. Hence
  `‖ζ'(w)‖ ≤ Cd2·(|Im w|+3)^{5/32}(4+log(|Im w|+3))`.
  A variable radius `r_t ≍ 1/log|t|` would give `θ → 1/8`, but the
  fixed radius `1/16` already yields `θ = 5/32 < 1/4`, i.e.
  `β = 5/8 < 1`, by the simplest route (the scout's `r = 1/32`
  variant would give `9/64`; not needed).
* **MV discharge v2 + ZFR v2** (step 5): Phase 151's segment
  mean-value argument fed by the derivative bound gives
  `MVBoundHyp D2` with
  `D2 t = Cd2·(|t|+3)^{5/32}(4+log(|t|+3))`, and hence the
  unconditional zero-free region of width
  `1/(1536·log(|t|+2)·(D2 t)⁴) ≍ 1/(|t|^{5/8}(log|t|)⁵)`:
  the width exponent is `β = 5/8 < 1` (polynomial part
  `(|t|+3)^{4·(5/32)} = (|t|+3)^{5/8}`), against Phase 156's
  `≍ 1/(|t|^{5/4}(log|t|)⁵)` and Phase 157's obstruction at
  `β = 5/4 > 1`. The contour-balance/Mertens-rate corollary is
  *not* claimed here (deferred; `PerronHyp157`/`ZetaInvBoundHyp157`
  of Phase 157 remain named hypotheses).
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- **Polynomial–sqrt–log–Gaussian bound (exact `3/2` boundary):**
`((|t|+2)·√(|t|+2))·(4+log(|t|+2))·exp(-(t-t₀)²)`
`≤ (2³·3!)·[((|t₀|+2)·√(|t₀|+2))·(4+log(|t₀|+2))]`, by
`(|t|+2) ≤ (|t₀|+2)(1+|y|)`, `√(|t|+2) ≤ √(|t₀|+2)·(1+|y|)`,
`4+log(|t|+2) ≤ (4+log(|t₀|+2))(1+|y|)`, and
`(1+|y|)³exp(-y²) ≤ 2³·3!` (Phase 155 pattern). -/
theorem add_two_mul_sqrt_add_two_mul_four_add_log_mul_exp_neg_sq_le {t t₀ : ℝ} :
    (((|t| + 2) * Real.sqrt (|t| + 2)) * (4 + Real.log (|t| + 2)))
      * Real.exp (-(t - t₀) ^ 2)
    ≤ (2 ^ 3 * ((Nat.factorial 3 : ℕ) : ℝ))
      * (((|t₀| + 2) * Real.sqrt (|t₀| + 2)) * (4 + Real.log (|t₀| + 2))) := by
  set y : ℝ := t - t₀ with hydef
  have hP0nn : (0 : ℝ) ≤ |t₀| + 2 := by linarith [abs_nonneg t₀]
  have hfac1 : (0 : ℝ) ≤ 4 + Real.log (|t₀| + 2) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |t₀| + 2 by linarith [abs_nonneg t₀])
    linarith
  have hfac2 : (0 : ℝ) ≤ 4 + Real.log (|t| + 2) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
    linarith
  have hsqrt1 : Real.sqrt (1 + |y|) ≤ 1 + |y| := by
    calc Real.sqrt (1 + |y|) ≤ Real.sqrt ((1 + |y|) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have h := abs_nonneg y
            nlinarith [sq_nonneg (|y|), h])
      _ = 1 + |y| := Real.sqrt_sq (by positivity)
  have hsqrt_le : Real.sqrt (|t| + 2) ≤ Real.sqrt (|t₀| + 2) * (1 + |y|) := by
    calc Real.sqrt (|t| + 2)
        ≤ Real.sqrt ((|t₀| + 2) * (1 + |y|)) :=
          Real.sqrt_le_sqrt abs_add_two_le_mul
      _ = Real.sqrt (|t₀| + 2) * Real.sqrt (1 + |y|) :=
          Real.sqrt_mul hP0nn _
      _ ≤ Real.sqrt (|t₀| + 2) * (1 + |y|) :=
          mul_le_mul_of_nonneg_left hsqrt1 (Real.sqrt_nonneg _)
  have hprod_le : ((|t| + 2) * Real.sqrt (|t| + 2)) * (4 + Real.log (|t| + 2))
      ≤ ((((|t₀| + 2) * Real.sqrt (|t₀| + 2)) * (4 + Real.log (|t₀| + 2))))
        * (1 + |y|) ^ 3 := by
    have h1 : (|t| + 2) * Real.sqrt (|t| + 2)
        ≤ ((|t₀| + 2) * Real.sqrt (|t₀| + 2)) * (1 + |y|) ^ 2 := by
      calc (|t| + 2) * Real.sqrt (|t| + 2)
          ≤ ((|t₀| + 2) * (1 + |y|)) * (Real.sqrt (|t₀| + 2) * (1 + |y|)) :=
            mul_le_mul abs_add_two_le_mul hsqrt_le (Real.sqrt_nonneg _)
              (by positivity)
        _ = ((|t₀| + 2) * Real.sqrt (|t₀| + 2)) * (1 + |y|) ^ 2 := by ring
    have hlog := four_add_log_le_mul (t := t) (t₀ := t₀)
    calc ((|t| + 2) * Real.sqrt (|t| + 2)) * (4 + Real.log (|t| + 2))
        ≤ (((|t₀| + 2) * Real.sqrt (|t₀| + 2)) * (1 + |y|) ^ 2)
            * ((4 + Real.log (|t₀| + 2)) * (1 + |y|)) :=
          mul_le_mul h1 hlog hfac2 (by positivity)
      _ = ((((|t₀| + 2) * Real.sqrt (|t₀| + 2)) * (4 + Real.log (|t₀| + 2))))
          * (1 + |y|) ^ 3 := by ring
  calc (((|t| + 2) * Real.sqrt (|t| + 2)) * (4 + Real.log (|t| + 2)))
        * Real.exp (-(t - t₀) ^ 2)
      ≤ ((((|t₀| + 2) * Real.sqrt (|t₀| + 2)) * (4 + Real.log (|t₀| + 2)))
          * (1 + |y|) ^ 3) * Real.exp (-y ^ 2) :=
        mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
    _ = (((|t₀| + 2) * Real.sqrt (|t₀| + 2)) * (4 + Real.log (|t₀| + 2)))
          * ((1 + |y|) ^ 3 * Real.exp (-y ^ 2)) := by ring
    _ ≤ (((|t₀| + 2) * Real.sqrt (|t₀| + 2)) * (4 + Real.log (|t₀| + 2)))
          * (2 ^ 3 * ((Nat.factorial 3 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_add_abs_pow_mul_exp_neg_sq_le 3 y)
          (mul_nonneg (mul_nonneg hP0nn (Real.sqrt_nonneg _)) hfac1)
    _ = (2 ^ 3 * ((Nat.factorial 3 : ℕ) : ℝ))
          * (((|t₀| + 2) * Real.sqrt (|t₀| + 2)) * (4 + Real.log (|t₀| + 2))) := by
        ring

/-- **Exact boundary bound for `G` on `Re = 0`, exponent `3/2`:**
there is `A0 ≥ 1` with
`‖G(I·t)‖ ≤ A0·((|t|+2)·√(|t|+2)·(4+log(|t|+2)))` for all real `t`.
For `|t| ≥ 2`: `‖it-1‖ ≤ |t|+2` times Phase 151's
`‖ζ(it)‖ ≤ √|t|·(4+log(|t|+2)) ≤ √(|t|+2)·(4+log(|t|+2))`; for
`|t| ≤ 2`, compactness on `[0,1]` (Phase 156). -/
theorem exists_norm_riemannZeta₁_zero_add_I_le_v2 :
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ t : ℝ,
      ‖riemannZeta₁ (Complex.I * (t : ℂ))‖
        ≤ A0 * ((((|t| + 2) * Real.sqrt (|t| + 2))
          * (4 + Real.log (|t| + 2)))) := by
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
  have hsqrtP1 : (1 : ℝ) ≤ Real.sqrt P := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt P := Real.sqrt_le_sqrt (by linarith [hP2])
  have hfact1 : (1 : ℝ) ≤ (P * Real.sqrt P) * L := by
    calc (1 : ℝ) ≤ P := by linarith [hP2]
      _ ≤ P * Real.sqrt P :=
          le_mul_of_one_le_right (by linarith [hP2]) hsqrtP1
      _ ≤ (P * Real.sqrt P) * L :=
          le_mul_of_one_le_right
            (mul_nonneg (by linarith [hP2]) (Real.sqrt_nonneg _))
            (by rw [hLdef]; linarith [hlognn])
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
    have hsqrt : Real.sqrt |t| ≤ Real.sqrt P :=
      Real.sqrt_le_sqrt (by rw [hPdef]; linarith [abs_nonneg t])
    have hnorm1 : ‖z - 1‖ ≤ P := by
      simpa [hPdef, him] using
        norm_sub_one_le_of_re_mem01 (z := z) (by rw [hre]) (by rw [hre]; norm_num)
    rw [norm_riemannZeta₁_eq hzne]
    calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ P * (Real.sqrt P * L) :=
          mul_le_mul hnorm1
            (hζ.trans (mul_le_mul_of_nonneg_right hsqrt hLnn)) (norm_nonneg _)
            (by linarith [hP2])
      _ = (P * Real.sqrt P) * L := by ring
      _ = 1 * ((P * Real.sqrt P) * L) := (one_mul _).symm
      _ ≤ max 1 M * ((P * Real.sqrt P) * L) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (mul_nonneg (by linarith [hP2]) (Real.sqrt_nonneg _)) hLnn)
  · have ht2 : |t| ≤ 2 := le_of_not_ge ht
    have hbound : ‖riemannZeta₁ z‖ ≤ M := by
      refine hM z (by rw [hre]) (by rw [hre]; norm_num) ?_
      rw [him]; exact ht2
    calc ‖riemannZeta₁ z‖ ≤ M := hbound
      _ ≤ max 1 M := le_max_right _ _
      _ = max 1 M * 1 := (mul_one _).symm
      _ ≤ max 1 M * ((P * Real.sqrt P) * L) :=
          mul_le_mul_of_nonneg_left hfact1 hAnn

/-- **Localized Hadamard interpolation on `[0,1]` v2, `σ₀`-exponent
`3/2`:** there are `K0 = 48e·A0` (`A0` from the exact `Re = 0`
boundary lemma above) and `K1 = 8e·A1` (`A1` from Phase 155's
`Re = 1` boundary lemma) such that for `0 ≤ Re z₀ ≤ 1`,
`‖G(z₀)‖ ≤ (K0·(|t₀|+2)√(|t₀|+2)(4+log(|t₀|+2)))^{1-σ₀}
· (K1·(|t₀|+2)(4+log(|t₀|+2)))^{σ₀}`, by Mathlib's Hadamard
three-lines theorem applied to `g(z) = G(z)·exp((z-z₀)²)`
(Phase 156 pattern with `l = 0`, `u = 1`; `sq_sub_le_one` from
Phase 154). No height restriction on `z₀` is needed. -/
theorem exists_norm_riemannZeta₁_le_rpow_interp01_v2 :
    ∃ K0 K1 : ℝ, 0 < K0 ∧ 0 < K1 ∧ ∀ z0 : ℂ, 0 ≤ z0.re → z0.re ≤ 1 →
      ‖riemannZeta₁ z0‖
        ≤ (K0 * ((((|z0.im| + 2) * Real.sqrt (|z0.im| + 2))
            * (4 + Real.log (|z0.im| + 2))))) ^ (1 - z0.re)
          * (K1 * ((|z0.im| + 2) * (4 + Real.log (|z0.im| + 2)))) ^ (z0.re) := by
  obtain ⟨A0, hA0ge1, hA0⟩ := exists_norm_riemannZeta₁_zero_add_I_le_v2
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
  set Fs0 : ℝ := (P0 * Real.sqrt P0) * L0 with hFs0def
  set g : ℂ → ℂ := fun z => riemannZeta₁ z * Complex.exp ((z - z0) ^ 2) with hgdef
  set aB : ℝ := (A0 * Real.exp 1 * 48) * Fs0 with haBdef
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
  -- Boundary bound on Re = 0 (exact 3/2).
  have ha : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖g z‖ ≤ aB := by
    intro z hz
    have hzre : z.re = 0 := by simpa using hz
    have hz_eq : z = (0 : ℂ) + Complex.I * ((z.im : ℝ) : ℂ) := by
      have h := Complex.re_add_im z
      rw [hzre, mul_comm (((z.im : ℝ)) : ℂ) Complex.I] at h
      simpa using h.symm
    have hGz : ‖riemannZeta₁ z‖
        ≤ A0 * ((((|z.im| + 2) * Real.sqrt (|z.im| + 2))
          * (4 + Real.log (|z.im| + 2)))) := by
      rw [hz_eq]
      simpa using hA0 z.im
    have hσdiff : (z.re - z0.re) ^ 2 ≤ 1 :=
      sq_sub_le_one (by rw [hzre]) (by rw [hzre]; norm_num) hz01 hz02
    have hpoly' : (((|z.im| + 2) * Real.sqrt (|z.im| + 2))
          * (4 + Real.log (|z.im| + 2))) * Real.exp (-(z.im - z0.im) ^ 2)
        ≤ 48 * Fs0 := by
      have h := add_two_mul_sqrt_add_two_mul_four_add_log_mul_exp_neg_sq_le
        (t := z.im) (t₀ := z0.im)
      norm_num [Nat.factorial] at h
      simpa [hFs0def, hP0def, hL0def] using h
    have hLnnz : (0 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by
        linarith [abs_nonneg z.im])
      linarith
    rw [hgnorm]
    calc ‖riemannZeta₁ z‖
          * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ (A0 * ((((|z.im| + 2) * Real.sqrt (|z.im| + 2))
            * (4 + Real.log (|z.im| + 2)))))
          * Real.exp (1 - (z.im - z0.im) ^ 2) :=
          mul_le_mul hGz (Real.exp_le_exp.mpr (by linarith [hσdiff]))
            (Real.exp_pos _).le
            (mul_nonneg hA0pos.le
              (mul_nonneg (mul_nonneg (by linarith [abs_nonneg z.im])
                (Real.sqrt_nonneg _)) hLnnz))
      _ = (A0 * Real.exp 1)
          * ((((|z.im| + 2) * Real.sqrt (|z.im| + 2))
              * (4 + Real.log (|z.im| + 2))) * Real.exp (-(z.im - z0.im) ^ 2)) := by
          rw [show (1 : ℝ) - (z.im - z0.im) ^ 2
              = 1 + (-(z.im - z0.im) ^ 2) by ring, Real.exp_add]
          ring
      _ ≤ (A0 * Real.exp 1) * (48 * Fs0) :=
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

/-- **Interpolated `ζ` bound on `[0,1]` v2:** there is `C ≥ 0` with
`‖ζ(z)‖ ≤ C·(|Im z|+2)^{(1-Re z)/2}(4+log(|Im z|+2))` for
`0 ≤ Re z ≤ 1`, `1 ≤ |Im z|`. Dividing the `G`-interpolation
(exponents `3/2` at `Re = 0` and `1` at `Re = 1`, hence
`3/2 - σ/2` for `G`) by `‖z-1‖ ≥ |Im z|` leaves polynomial exponent
`θ(σ) = (1-σ)/2`: half of Phase 156's `1-σ`, computed honestly
from the exact boundary exponents. The log exponent is `1` (both
boundaries carry one log factor). -/
theorem exists_norm_riemannZeta_le_rpow_interp01_v2 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 1 ≤ |z.im| →
      ‖riemannZeta z‖
        ≤ C * (((|z.im| + 2) ^ ((1 - z.re) / 2))
          * (4 + Real.log (|z.im| + 2))) := by
  obtain ⟨K0, K1, hK0, hK1, hinterp⟩ := exists_norm_riemannZeta₁_le_rpow_interp01_v2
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
  have hPnn : (0 : ℝ) ≤ P := hPpos.le
  have hFsnn : (0 : ℝ) ≤ (P * Real.sqrt P) * L :=
    mul_nonneg (mul_nonneg hPnn (Real.sqrt_nonneg _)) hLnn
  have hFnn : (0 : ℝ) ≤ P * L := mul_nonneg hPnn hLnn
  have hFs_rpow : (((P * Real.sqrt P) * L) ^ (1 - σ)) * ((P * L) ^ σ)
      = P ^ ((3 : ℝ) / 2 - σ / 2) * L := by
    have hsqrtP : Real.sqrt P = P ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow P
    have hPcomb : P ^ (1 - σ) * P ^ ((1 : ℝ) / 2 * (1 - σ)) * P ^ σ
        = P ^ ((3 : ℝ) / 2 - σ / 2) := by
      rw [← Real.rpow_add hPpos, ← Real.rpow_add hPpos]
      congr 1
      ring
    have hLcomb : L ^ (1 - σ) * L ^ σ = L := by
      rw [← Real.rpow_add hLpos, show (1 - σ) + σ = (1 : ℝ) by ring, Real.rpow_one]
    calc (((P * Real.sqrt P) * L) ^ (1 - σ)) * ((P * L) ^ σ)
        = (P ^ (1 - σ) * P ^ ((1 : ℝ) / 2 * (1 - σ)) * P ^ σ)
            * (L ^ (1 - σ) * L ^ σ) := by
          rw [Real.mul_rpow (mul_nonneg hPnn (Real.sqrt_nonneg _)) hLnn,
            Real.mul_rpow hPnn (Real.sqrt_nonneg _), Real.mul_rpow hPnn hLnn,
            hsqrtP, ← Real.rpow_mul hPpos.le]
          ring
      _ = P ^ ((3 : ℝ) / 2 - σ / 2) * L := by rw [hPcomb, hLcomb]
  have hPsplit : P ^ ((3 : ℝ) / 2 - σ / 2) = P ^ ((1 - σ) / 2) * P := by
    rw [show (3 : ℝ) / 2 - σ / 2 = (1 - σ) / 2 + 1 by ring,
      Real.rpow_add hPpos, Real.rpow_one]
  have hGle : ‖riemannZeta₁ z‖ ≤ M * (P ^ ((3 : ℝ) / 2 - σ / 2) * L) := by
    calc ‖riemannZeta₁ z‖
        ≤ (K0 * ((P * Real.sqrt P) * L)) ^ (1 - σ) * (K1 * (P * L)) ^ σ := hG
      _ = (K0 ^ (1 - σ) * K1 ^ σ) * (P ^ ((3 : ℝ) / 2 - σ / 2) * L) := by
          rw [Real.mul_rpow hK0.le hFsnn, Real.mul_rpow hK1.le hFnn]
          have hprod : K0 ^ (1 - σ) * (((P * Real.sqrt P) * L) ^ (1 - σ))
                * (K1 ^ σ * (P * L) ^ σ)
              = (K0 ^ (1 - σ) * K1 ^ σ)
                * ((((P * Real.sqrt P) * L) ^ (1 - σ)) * ((P * L) ^ σ)) := by ring
          rw [hprod, hFs_rpow]
      _ ≤ M * (P ^ ((3 : ℝ) / 2 - σ / 2) * L) :=
          mul_le_mul_of_nonneg_right hcoeff
            (mul_nonneg (Real.rpow_nonneg hPnn _) hLnn)
  have hPdiv : P / |z.im| ≤ 3 := by
    rw [hPdef, div_le_iff₀ htpos]
    linarith [ht]
  calc ‖riemannZeta z‖ = ‖riemannZeta₁ z‖ / ‖z - 1‖ := hζeq
    _ ≤ ‖riemannZeta₁ z‖ / |z.im| :=
        div_le_div_of_nonneg_left (norm_nonneg _) htpos himnorm
    _ ≤ (M * (P ^ ((3 : ℝ) / 2 - σ / 2) * L)) / |z.im| :=
        (div_le_div_iff_of_pos_right htpos).mpr hGle
    _ = (M * (P ^ ((1 - σ) / 2) * L)) * (P / |z.im|) := by
        rw [hPsplit]; ring
    _ ≤ (M * (P ^ ((1 - σ) / 2) * L)) * 3 :=
        mul_le_mul_of_nonneg_left hPdiv
          (mul_nonneg hMpos.le
            (mul_nonneg (Real.rpow_nonneg hPpos.le _) hLnn))
    _ = 3 * M * (P ^ ((1 - σ) / 2) * L) := by ring

/-- **Headline bound on `[3/4,1]` v2:** there is `C ≥ 0` with
`‖ζ(z)‖ ≤ C·(|Im z|+2)^{1/8}(4+log(|Im z|+2))` for
`3/4 ≤ Re z ≤ 1`, `2 ≤ |Im z|` (since `(1-Re z)/2 ≤ 1/8`). -/
theorem exists_norm_riemannZeta_le_rpow_eighth_interp01_v2 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, (3 : ℝ) / 4 ≤ z.re → z.re ≤ 1 → 2 ≤ |z.im| →
      ‖riemannZeta z‖
        ≤ C * (((|z.im| + 2) ^ ((1 : ℝ) / 8)) * (4 + Real.log (|z.im| + 2))) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_riemannZeta_le_rpow_interp01_v2
  refine ⟨C, hC, fun z h1 h2 ht => ?_⟩
  have hP1 : (1 : ℝ) ≤ |z.im| + 2 := by linarith [abs_nonneg z.im]
  have hpow : (|z.im| + 2) ^ ((1 - z.re) / 2) ≤ (|z.im| + 2) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hLnn : (0 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by linarith [abs_nonneg z.im])
    linarith
  refine (hbound z (by linarith) h2 (by linarith)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpow hLnn) hC

/-- **Derivative bound on `[3/4,5/4]` v2 with `θ = 5/32`:** there is
`Cd2 ≥ 1` with
`‖ζ'(w)‖ ≤ Cd2·(|Im w|+3)^{5/32}(4+log(|Im w|+3))` for
`3/4 ≤ Re w ≤ 5/4`, `|Im w| ≥ 2`, by Cauchy's estimate
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, Phase 156
pattern) on the sphere of radius `1/16` around `w`: sphere points
have `Re ∈ [11/16, 21/16]` and `|Im| ≥ 31/16 ≥ 1`; the left part
uses the v2 `[0,1]` interpolation above (exponent
`(1-Re z)/2 ≤ 5/32` there), the right part Phase 153's
`norm_riemannZeta_le_of_mem_one_le` (log only). The fixed radius
`1/16` already gives `θ = 5/32 < 1/4` from the exact boundary;
no variable radius is needed for `β = 4θ = 5/8 < 1`. -/
theorem exists_norm_deriv_riemannZeta_le_interp01_v2 :
    ∃ Cd2 : ℝ, 1 ≤ Cd2 ∧ ∀ w : ℂ, (3 : ℝ) / 4 ≤ w.re → w.re ≤ (5 : ℝ) / 4 →
      2 ≤ |w.im| →
      ‖deriv riemannZeta w‖
        ≤ Cd2 * (((|w.im| + 3) ^ ((5 : ℝ) / 32))
          * (4 + Real.log (|w.im| + 3))) := by
  obtain ⟨Cz, hCznn, hCz⟩ := exists_norm_riemannZeta_le_rpow_interp01_v2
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
  have hrpow1 : (1 : ℝ) ≤ pw ^ ((5 : ℝ) / 32) :=
    Real.one_le_rpow (by linarith [abs_nonneg w.im]) (by norm_num)
  have hCbound : ∀ z ∈ Metric.sphere w ((1 : ℝ) / 16),
      ‖riemannZeta z‖ ≤ Csph * (pw ^ ((5 : ℝ) / 32) * Lw) := by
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
      have hpow1 : (|z.im| + 2) ^ ((1 - z.re) / 2)
          ≤ (|z.im| + 2) ^ ((5 : ℝ) / 32) :=
        Real.rpow_le_rpow_of_exponent_le hpz1 (by linarith [hre.1])
      have hpow2 : (|z.im| + 2) ^ ((5 : ℝ) / 32) ≤ pw ^ ((5 : ℝ) / 32) :=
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
        _ ≤ Csph * (pw ^ ((5 : ℝ) / 32) * Lw) := by
            have hstep : Lw ≤ pw ^ ((5 : ℝ) / 32) * Lw :=
              le_mul_of_one_le_left hLwnn hrpow1
            calc 2 * Lw ≤ Csph * Lw := mul_le_mul_of_nonneg_right h2le hLwnn
              _ ≤ Csph * (pw ^ ((5 : ℝ) / 32) * Lw) :=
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
    (c := w) (R := 1 / 16) (C := Csph * (pw ^ ((5 : ℝ) / 32) * Lw)) (by norm_num)
    hdiff hCbound
  refine h.trans ?_
  have heq : (Csph * (pw ^ ((5 : ℝ) / 32) * Lw)) / (1 / 16)
      = (16 * Csph) * (pw ^ ((5 : ℝ) / 32) * Lw) := by
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (Real.rpow_nonneg (by linarith [hpw1] : (0 : ℝ) ≤ pw) _) hLwnn)

/-- **MVBoundHyp v2 from the derivative bound:** segment mean-value
argument of Phase 151/153 fed by
`exists_norm_deriv_riemannZeta_le_interp01_v2`, giving
`MVBoundHyp (fun t => Cd2·(|t|+3)^{5/32}(4+log(|t|+3)))`. -/
theorem mvBoundHyp_of_deriv_bound_interp01_v2 {Cd2 : ℝ}
    (hderiv : ∀ w : ℂ, (3 : ℝ) / 4 ≤ w.re → w.re ≤ (5 : ℝ) / 4 → 2 ≤ |w.im| →
      ‖deriv riemannZeta w‖
        ≤ Cd2 * (((|w.im| + 3) ^ ((5 : ℝ) / 32))
          * (4 + Real.log (|w.im| + 3)))) :
    MVBoundHyp (fun t => Cd2 * (((|t| + 3) ^ ((5 : ℝ) / 32))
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
        ≤ Cd2 * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3))) := by
    intro u hu
    rw [Set.mem_Ico] at hu
    have h := hderiv ((u : ℂ) + Complex.I * (t : ℂ)) (by simp; linarith [hu.1, hβ34])
      (by simp; linarith [hu.2.le, hβσ, hσ54]) (by simp; linarith [ht])
    simpa using h
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound σ
    (Set.right_mem_Icc.mpr hβσ)
  simp only [hz, sub_zero] at h
  exact h.trans_eq (mul_comm _ _)

/-- **Unconditional zero-free region v2 with width exponent
`β = 5/8 < 1`:** for some explicit-in-`Cd2` constant `Cd2 ≥ 1`
(from the derivative bound above), `ζ(s) ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - 1/(1536·log(|Im s|+2)·(Cd2·(|Im s|+3)^{5/32}
·(4+log(|Im s|+3)))⁴)`, via Phase 151's
`riemannZeta_ne_zero_of_MVBoundHyp`. The polynomial part of the
width is `(|Im s|+3)^{-5/8}` (up to the polylog factor
`(4+log)⁴·log`): width exponent `β = 4θ = 5/8 < 1`, against
Phase 156's `β = 5/4` and Phase 157's obstruction. No quantitative
Mertens rate is claimed (the contour balance needs the named
`PerronHyp157`/`ZetaInvBoundHyp157`; deferred). -/
theorem exists_riemannZeta_ne_zero_interp01_v2 :
    ∃ Cd2 : ℝ, 1 ≤ Cd2 ∧ ∀ s : ℂ, 2 ≤ |s.im| →
      1 - 1 / (1536 * Real.log (|s.im| + 2)
        * (Cd2 * (((|s.im| + 3) ^ ((5 : ℝ) / 32))
          * (4 + Real.log (|s.im| + 3)))) ^ 4) ≤ s.re →
      riemannZeta s ≠ 0 := by
  obtain ⟨Cd2, hCd1, hderiv⟩ := exists_norm_deriv_riemannZeta_le_interp01_v2
  refine ⟨Cd2, hCd1, fun s ht hreg => ?_⟩
  refine riemannZeta_ne_zero_of_MVBoundHyp (mvBoundHyp_of_deriv_bound_interp01_v2 hderiv)
    ?_ ht hreg
  intro t ht'
  have hrpow1 : (1 : ℝ) ≤ (|t| + 3) ^ ((5 : ℝ) / 32) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  have hL1 : (1 : ℝ) ≤ 4 + Real.log (|t| + 3) := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |t| + 3 by linarith [abs_nonneg t])
    linarith
  have hprod : (1 : ℝ) * 1
      ≤ ((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3)) :=
    mul_le_mul hrpow1 hL1 zero_le_one
      (Real.rpow_nonneg (by linarith [abs_nonneg t] : (0 : ℝ) ≤ |t| + 3) _)
  have hfinal := mul_le_mul hCd1 hprod (by norm_num : (0 : ℝ) ≤ 1 * 1)
    (le_trans zero_le_one hCd1)
  simpa using hfinal

end ProofGen.Erdos479
