module

public import ProofGen.Erdos479.Phase251ChiStripLower
public import ProofGen.Erdos479.Phase342ChiDirectLower
public import ProofGen.Erdos479.Phase345ChiDeriv

/-!
# Erdős Problem 479: Phase 346 — the χ narrow-strip lower bound

**Scope (read first).** This file proves `ChiNarrowStripLower251`
(`Phase251ChiStripLower.lean`), the `L(·, χ₃)` analogue of Phase 160's headline
`exists_riemannZeta_pow_four_ge_strip160`: there is `Cd2 ≥ 1` such that for
`2 ≤ |Im s|` and `1 - width159 Cd2 (Im s) ≤ Re s ≤ 2`, `L(s, χ₃) ≠ 0` and

`(width159 Cd2 (Im s))³/(196608·log(|Im s|+2)) ≤ ‖L(s, χ₃)‖⁴`.

It is a *strip lower bound only*. It does **not** prove `ChiStripLogLower251`
(that needs `ChiLeftLogDerivSharp251` as well, see
`chiStripLogLower_of_leftLogDerivSharpChi251`) and it gives **no** infinitude
statement. Erdős 479 remains **OPEN**.

**Route (mirror of Phase 160, with the χ inputs of Phases 342/345).** Fix
`|t| ≥ 2`, `w = width159 Cd2 t`, `ℓ = log(|t|+2)`, and take `σ₁ = 1 + w`.

* At `σ₁`, the χ 3-4-1 bound `width159_pow_three_div_le_norm_LFunction_chi3_pow_four`
  (Phase 342) gives `‖L(σ₁+it)‖⁴ ≥ w³/(96ℓ)` (the constant is `96 = 8·12`, twice
  the ζ constant `48`).
* For `σ ∈ [1-w, 1+w]`, the segment stays in `[3/4, 5/4]`, so the Phase 345
  derivative bound `‖L'‖ ≤ C·(|t|+3)^{5/32}(4+log(|t|+3))` and the mean-value
  lemma give `‖L(σ₁+it)‖ ≤ ‖L(σ+it)‖ + (σ₁-σ)·C·F` with
  `F = (|t|+3)^{5/32}(4+log(|t|+3))`.
* Choosing `Cd2 ≥ 2C` makes the derivative error at most `w·D159 Cd2 t`
  (since `w·D⁴ = 1/(1536ℓ)`), and `(w·D)⁴ = w³/(1536ℓ) = (1/16)·w³/(96ℓ)` is
  exactly one sixteenth of the fourth power of the 3-4-1 lower bound. Hence
  `‖L(σ+it)‖ ≥ ‖L(σ₁+it)‖/2` and `‖L(σ+it)‖⁴ ≥ w³/(1536ℓ) ≥ w³/(196608ℓ)`.
* For `σ ∈ [1+w, 2]` the Phase 342 bound applies directly.

The width is the same `width159` as in Phase 160; no width is lost. (The
factor `1/16` above is why the χ derivative constant must be absorbed in
`Cd2` rather than reused verbatim: the χ 3-4-1 constant `96` leaves no slack
for an error of size `2wD`.)

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Metric

noncomputable section

set_option maxHeartbeats 1000000

/-! ## 1. Derivative transfer for `L(·, χ₃)` -/

/-- **Derivative transfer:** for `σ ∈ [1-w, 1+w]` (`w = width159 Cd2 t`),
`‖L(σ₁+it)‖ ≤ ‖L(σ+it)‖ + (σ₁-σ)·C·F(t)` where `σ₁ = 1+w`,
`F(t) = (|t|+3)^{5/32}(4+log(|t|+3))`, by the segment mean-value lemma applied
to `u ↦ L(u+it, χ₃)` with the Phase 345 derivative bound (the segment lies in
`Re ∈ [3/4, 5/4]` since `w ≤ 1/4`). -/
theorem norm_LFunction_chi3_one_add_width_add_I_le {C Cd2 t σ : ℝ}
    (hCd2 : 1 ≤ Cd2) (ht : 2 ≤ |t|)
    (hderiv : ∀ z : ℂ, (3 : ℝ) / 4 ≤ z.re → z.re ≤ (5 : ℝ) / 4 → 2 ≤ |z.im| →
      ‖deriv (DirichletCharacter.LFunction chi3Dir226) z‖
        ≤ C * ((|z.im| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|z.im| + 3)))
    (hσlo : 1 - width159 Cd2 t ≤ σ) (hσhi : σ ≤ 1 + width159 Cd2 t) :
    ‖DirichletCharacter.LFunction chi3Dir226
        (((1 + width159 Cd2 t : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        + (1 + width159 Cd2 t - σ)
          * (C * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3)))) := by
  set w : ℝ := width159 Cd2 t with hwdef
  set σ₁ : ℝ := 1 + w with hσ₁def
  have hwle : w ≤ 1 / 4 := width159_le_quarter hCd2 ht
  have hf : ∀ u ∈ Set.Icc σ σ₁,
      HasDerivWithinAt (fun u : ℝ =>
          DirichletCharacter.LFunction chi3Dir226 ((u : ℂ) + (t : ℂ) * Complex.I))
        (deriv (DirichletCharacter.LFunction chi3Dir226)
          ((u : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc σ σ₁) u := by
    intro u _hu
    have h1 : HasDerivAt (fun u : ℝ => ((u : ℂ) + (t : ℂ) * Complex.I)) 1 u := by
      have h := ((hasDerivAt_id u).ofReal_comp).add_const ((t : ℂ) * Complex.I)
      simpa using h
    have h2 := (chi3Dir226_differentiable_LFunction
      ((u : ℂ) + (t : ℂ) * Complex.I)).hasDerivAt
    have h3 := h2.comp u h1
    rw [mul_one] at h3
    exact h3.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ico σ σ₁,
      ‖deriv (DirichletCharacter.LFunction chi3Dir226)
        ((u : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3))) := by
    intro u hu
    rw [Set.mem_Ico] at hu
    have h := hderiv ((u : ℂ) + (t : ℂ) * Complex.I)
      (by simp; linarith [hu.1, hσlo, hwle])
      (by simp; linarith [hu.2.le, hσhi, hwle, hwdef.le])
      (by simp; linarith [ht])
    simpa [mul_assoc] using h
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound σ₁
    (Set.right_mem_Icc.mpr hσhi)
  have htri := norm_le_norm_sub_add
    (DirichletCharacter.LFunction chi3Dir226 (((σ₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    (DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I))
  simp only [hσ₁def] at htri ⊢
  rw [hσ₁def] at h
  linarith [htri, h]

/-! ## 2. The narrow-strip fourth-power lower bound -/

/-- **Unified strip lower bound in fourth-power form for `L(χ₃)`:** for
`Cd2 ≥ 2C`, `|t| ≥ 2`, `w = width159 Cd2 t`, `ℓ = log(|t|+2)` and
`σ ∈ [1-w, 2]`, `w³/(196608·ℓ) ≤ ‖L(σ+it, χ₃)‖⁴`.

For `σ ≤ 1+w` this is the derivative transfer: the error fourth power is at
most `w³/(1536ℓ)`, one sixteenth of the 3-4-1 lower bound `w³/(96ℓ)`; for
`σ ≥ 1+w` it is the Phase 342 bound directly. -/
theorem width159_pow_three_div_le_norm_LFunction_chi3_pow_four_strip {C Cd2 t σ : ℝ}
    (hCpos : 0 < C) (hCd2 : 1 ≤ Cd2) (hC2 : 2 * C ≤ Cd2) (ht : 2 ≤ |t|)
    (hderiv : ∀ z : ℂ, (3 : ℝ) / 4 ≤ z.re → z.re ≤ (5 : ℝ) / 4 → 2 ≤ |z.im| →
      ‖deriv (DirichletCharacter.LFunction chi3Dir226) z‖
        ≤ C * ((|z.im| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|z.im| + 3)))
    (hσlo : 1 - width159 Cd2 t ≤ σ) (hσhi : σ ≤ 2) :
    (width159 Cd2 t) ^ 3 / (196608 * Real.log (|t| + 2))
      ≤ ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := by
  have hCd2pos : 0 < Cd2 := lt_of_lt_of_le zero_lt_one hCd2
  set w : ℝ := width159 Cd2 t with hwdef
  set ℓ : ℝ := Real.log (|t| + 2) with hℓdef
  have hwpos : 0 < w := width159_pos hCd2pos
  have hwquarter : w ≤ 1 / 4 := width159_le_quarter hCd2 ht
  have hℓpos : 0 < ℓ := log_abs_add_two_pos t
  set D : ℝ := D159 Cd2 t with hDdef
  have hDnn : 0 ≤ D := D159_nonneg hCd2pos.le
  set σ₁ : ℝ := 1 + w with hσ₁def
  have hσ₁le2 : σ₁ ≤ 2 := by linarith [hσ₁def, hwquarter]
  have hA4σ₁ : w ^ 3 / (96 * ℓ)
      ≤ ‖DirichletCharacter.LFunction chi3Dir226 ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 :=
    width159_pow_three_div_le_norm_LFunction_chi3_pow_four (Cd := Cd2) (σ := σ₁)
      (t := t) hCd2 ht le_rfl hσ₁le2
  by_cases hσhi2 : σ ≤ σ₁
  · -- Derivative transfer case `σ ∈ [1-w, 1+w]`.
    have htr := norm_LFunction_chi3_one_add_width_add_I_le (C := C) (Cd2 := Cd2)
      (t := t) (σ := σ) hCd2 ht hderiv hσlo (hσhi2.trans (le_of_eq hσ₁def))
    rw [← hwdef] at htr
    set y : ℂ := (σ₁ : ℂ) + (t : ℂ) * Complex.I with hydef
    have hA4y : w ^ 3 / (96 * ℓ)
        ≤ ‖DirichletCharacter.LFunction chi3Dir226 y‖ ^ 4 := by rw [hydef]; exact hA4σ₁
    have htry : ‖DirichletCharacter.LFunction chi3Dir226 y‖
        ≤ ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          + (σ₁ - σ)
            * (C * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3)))) :=
      htr
    have hFnn : (0 : ℝ) ≤ ((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3)) :=
      mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)
        (by have := Real.log_nonneg (show (1 : ℝ) ≤ |t| + 3 by linarith [abs_nonneg t])
            linarith)
    have hdist : σ₁ - σ ≤ 2 * w := by rw [hσ₁def]; linarith
    have herrD : (σ₁ - σ)
          * (C * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3))))
        ≤ w * D := by
      have hstep1 : (σ₁ - σ)
            * (C * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3))))
          ≤ (2 * w)
            * (C * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3)))) :=
        mul_le_mul_of_nonneg_right hdist (mul_nonneg hCpos.le hFnn)
      have h2 : 2 * (C * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3))))
          ≤ D := by
        rw [hDdef, D159]
        nlinarith [mul_le_mul_of_nonneg_right hC2 hFnn]
      have hstep2 : (2 * w)
            * (C * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3))))
          ≤ w * D := by
        calc (2 * w)
              * (C * (((|t| + 3) ^ ((5 : ℝ) / 32)) * (4 + Real.log (|t| + 3))))
            = w * (2 * (C * (((|t| + 3) ^ ((5 : ℝ) / 32))
                * (4 + Real.log (|t| + 3))))) := by ring
          _ ≤ w * D := mul_le_mul_of_nonneg_left h2 hwpos.le
      exact hstep1.trans hstep2
    have hwD4 : w * (D ^ 4) = 1 / (1536 * ℓ) := by
      rw [hwdef, hDdef, hℓdef, width159]
      have hDpos : (0 : ℝ) < D159 Cd2 t := D159_pos hCd2pos
      have hℓne : Real.log (|t| + 2) ≠ 0 := (log_abs_add_two_pos t).ne'
      field_simp [hDpos.ne', hℓne]
    have hwDpow : (w * D) ^ 4 = w ^ 3 / (1536 * ℓ) := by
      calc (w * D) ^ 4 = w ^ 3 * (w * D ^ 4) := by ring
        _ = w ^ 3 * (1 / (1536 * ℓ)) := by rw [hwD4]
        _ = w ^ 3 / (1536 * ℓ) := by rw [mul_one_div]
    have hle : w * D ≤ (1 / 2) * ‖DirichletCharacter.LFunction chi3Dir226 y‖ := by
      apply (pow_le_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ w * D)
        (by positivity : (0 : ℝ) ≤ (1 / 2)
          * ‖DirichletCharacter.LFunction chi3Dir226 y‖)
        (by norm_num : (4 : ℕ) ≠ 0)).mp
      rw [hwDpow]
      have hhalf : ((1 / 2) * ‖DirichletCharacter.LFunction chi3Dir226 y‖) ^ 4
          = (1 / 16) * ‖DirichletCharacter.LFunction chi3Dir226 y‖ ^ 4 := by ring
      rw [hhalf]
      calc w ^ 3 / (1536 * ℓ) = (1 / 16) * (w ^ 3 / (96 * ℓ)) := by
            field_simp [hℓpos.ne']
            ring
        _ ≤ (1 / 16) * ‖DirichletCharacter.LFunction chi3Dir226 y‖ ^ 4 :=
            mul_le_mul_of_nonneg_left hA4y (by norm_num)
    have hya : ‖DirichletCharacter.LFunction chi3Dir226 y‖ / 2
        ≤ ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      linarith [htry, herrD, hle]
    have hy4 : (‖DirichletCharacter.LFunction chi3Dir226 y‖ / 2) ^ 4
        ≤ ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hya 4
    calc w ^ 3 / (196608 * ℓ)
        ≤ w ^ 3 / (1536 * ℓ) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith [hℓpos]
      _ = (1 / 16) * (w ^ 3 / (96 * ℓ)) := by
          field_simp [hℓpos.ne']
          ring
      _ ≤ (1 / 16) * ‖DirichletCharacter.LFunction chi3Dir226 y‖ ^ 4 :=
          mul_le_mul_of_nonneg_left hA4y (by norm_num)
      _ = (‖DirichletCharacter.LFunction chi3Dir226 y‖ / 2) ^ 4 := by ring
      _ ≤ ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := hy4
  · -- Direct 3-4-1 case `σ ≥ 1+w`.
    have hσge : σ₁ ≤ σ := le_of_not_ge hσhi2
    have h := width159_pow_three_div_le_norm_LFunction_chi3_pow_four (Cd := Cd2)
      (σ := σ) (t := t) hCd2 ht hσge hσhi
    refine (div_le_div_of_nonneg_left (pow_nonneg hwpos.le 3)
      (by positivity : (0 : ℝ) < 96 * ℓ) ?_).trans h
    exact mul_le_mul_of_nonneg_right (by norm_num : (96 : ℝ) ≤ 196608) hℓpos.le

/-! ## 3. Headline: `ChiNarrowStripLower251` -/

/-- **The χ narrow-strip lower bound `ChiNarrowStripLower251`** (`Phase251ChiStripLower.lean`):
there is `Cd2 ≥ 1` such that for `2 ≤ |Im s|` and
`1 - width159 Cd2 (Im s) ≤ Re s ≤ 2`, `L(s, χ₃) ≠ 0` and
`(width159 Cd2 (Im s))³/(196608·log(|Im s|+2)) ≤ ‖L(s, χ₃)‖⁴`.

This is the χ analogue of Phase 160's `exists_riemannZeta_pow_four_ge_strip160`,
proved with the same width `width159`: the Phase 342 direct 3-4-1 bound and the
Phase 345 derivative bound absorbed into `Cd2 = max 1 (2C)`. -/
theorem chiNarrowStripLower251 : ChiNarrowStripLower251 := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_deriv_LFunction_chi3_le_interp232
  refine ⟨max 1 (2 * C), le_max_left _ _, fun s hs hlo hhi => ?_⟩
  have hCd1 : 1 ≤ max 1 (2 * C) := le_max_left _ _
  have hCd2pos : 0 < max 1 (2 * C) := lt_of_lt_of_le zero_lt_one hCd1
  have hC2 : 2 * C ≤ max 1 (2 * C) := le_max_right _ _
  have hY4 : (width159 (max 1 (2 * C)) s.im) ^ 3 / (196608 * Real.log (|s.im| + 2))
      ≤ ‖DirichletCharacter.LFunction chi3Dir226 s‖ ^ 4 := by
    have hmain := width159_pow_three_div_le_norm_LFunction_chi3_pow_four_strip
      (C := C) (Cd2 := max 1 (2 * C)) (t := s.im) (σ := s.re)
      hCpos hCd1 hC2 hs hC hlo hhi
    have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
    calc (width159 (max 1 (2 * C)) s.im) ^ 3 / (196608 * Real.log (|s.im| + 2))
        ≤ ‖DirichletCharacter.LFunction chi3Dir226 ((s.re : ℂ) + (s.im : ℂ) * Complex.I)‖ ^ 4 :=
          hmain
      _ = ‖DirichletCharacter.LFunction chi3Dir226 s‖ ^ 4 := by rw [hs_eq]; simp
  have hdivpos : 0 < (width159 (max 1 (2 * C)) s.im) ^ 3
      / (196608 * Real.log (|s.im| + 2)) :=
    div_pos (pow_pos (width159_pos hCd2pos) 3)
      (mul_pos (by norm_num) (log_abs_add_two_pos s.im))
  have hzne : DirichletCharacter.LFunction chi3Dir226 s ≠ 0 := by
    intro hz
    rw [hz] at hY4
    simp at hY4
    linarith [hdivpos, hY4]
  exact ⟨hzne, hY4⟩

end

end ProofGen.Erdos479
