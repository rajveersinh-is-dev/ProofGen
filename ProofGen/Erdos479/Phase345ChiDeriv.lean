module

public import ProofGen.Erdos479.Phase344ChiInterp
public import ProofGen.Erdos479.Phase343ChiOneValue

/-!
# Erdős Problem 479: Phase 345 — a derivative bound for `L(s, χ₃)`

**Scope (read first).** This file proves exactly one *derivative bound*:

`∃ C > 0, ∀ w, 3/4 ≤ Re w → Re w ≤ 5/4 → 2 ≤ |Im w| →`
`‖L'(w, χ₃)‖ ≤ C·(|Im w|+3)^{5/32}·(4+log(|Im w|+3))`

for `χ₃ = chi3Dir226`, by Cauchy's estimate on the circle of radius `1/16`
around `w`.  It is the `L(χ₃)` analogue of
`exists_norm_deriv_riemannZeta_le_interp01_v2` (`Phase158SharpWidth.lean:528`).

It does **not** prove `ChiNarrowStripLower251`, does not prove a zero-free
region for `L(χ₃)`, and gives **no** infinitude statement.  Erdős 479 remains
**OPEN**.

**Route.**  Sphere points `z` of radius `1/16` around `w` have
`11/16 ≤ Re z ≤ 21/16` and `|Im z| ≥ 31/16 ≥ 1`.

* Left arc `Re z ≤ 1`: the three-lines value bound
  `exists_norm_LFunction_chi3_le_rpow_interp232` (exponent `(1-Re z)/2`)
  when `2 ≤ |Im z|`, giving `(1-Re z)/2 ≤ (1-11/16)/2 = 5/32`; the compact
  rectangle bound `exists_norm_LFunction_chi3_le_of_mem_rectangle344`
  otherwise.
* Right arc `Re z > 1`: the right-half logarithmic bound
  `norm_LFunction_chi3_le_log` (`‖L‖ ≤ 8 log(|Im z|+2)`, exponent `0`).

Cauchy's estimate then gives `θ = 5/32` exactly from the left boundary, as
for `ζ`.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Metric

noncomputable section

/-- **Derivative bound on `[3/4,5/4]` for `L(·, χ₃)` with `θ = 5/32`:** there is
`C > 0` with
`‖L'(w, χ₃)‖ ≤ C·(|Im w|+3)^{5/32}(4+log(|Im w|+3))` for `3/4 ≤ Re w ≤ 5/4`,
`|Im w| ≥ 2`, by Cauchy's estimate on the sphere of radius `1/16` around `w`.
Sphere points have `Re ∈ [11/16, 21/16]` and `|Im| ≥ 31/16 ≥ 1`: the left arc
uses the `[0,1]` interpolation bound (exponent `(1-Re z)/2 ≤ 5/32` there), the
right arc the right-half logarithmic bound `norm_LFunction_chi3_le_log`. -/
theorem exists_norm_deriv_LFunction_chi3_le_interp232 :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, (3 : ℝ) / 4 ≤ w.re → w.re ≤ (5 : ℝ) / 4 →
      2 ≤ |w.im| →
      ‖deriv (DirichletCharacter.LFunction chi3Dir226) w‖
        ≤ C * ((|w.im| + 3) ^ ((5 : ℝ) / 32))
          * (4 + Real.log (|w.im| + 3)) := by
  obtain ⟨Ci, hCipos, hCi⟩ := exists_norm_LFunction_chi3_le_rpow_interp232
  obtain ⟨M, hM⟩ := exists_norm_LFunction_chi3_le_of_mem_rectangle344
  set Csph : ℝ := max (max Ci M) 8 with hCsphdef
  have hCspos : (0 : ℝ) < Csph :=
    lt_of_lt_of_le hCipos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCinn : (0 : ℝ) ≤ Csph := hCspos.le
  have hCile : Ci ≤ Csph := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMle : M ≤ Csph := le_trans (le_max_right _ _) (le_max_left _ _)
  have h8le : (8 : ℝ) ≤ Csph := le_max_right _ _
  refine ⟨16 * Csph, by positivity, fun w h1 h2 h3 => ?_⟩
  set pw : ℝ := |w.im| + 3 with hpwdef
  set Lw : ℝ := 4 + Real.log pw with hLwdef
  have hpw5 : (5 : ℝ) ≤ pw := by rw [hpwdef]; linarith [h3]
  have hpw1 : (1 : ℝ) ≤ pw := by linarith [hpw5]
  have hpwpos : (0 : ℝ) < pw := by linarith
  have hlogpw : (0 : ℝ) ≤ Real.log pw := Real.log_nonneg hpw1
  have hLwnn : (0 : ℝ) ≤ Lw := by rw [hLwdef]; linarith [hlogpw]
  have hLw1 : (1 : ℝ) ≤ Lw := by rw [hLwdef]; linarith [hlogpw]
  have hrpow1 : (1 : ℝ) ≤ pw ^ ((5 : ℝ) / 32) := Real.one_le_rpow hpw1 (by norm_num)
  have hX1 : (1 : ℝ) ≤ pw ^ ((5 : ℝ) / 32) * Lw := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ pw ^ ((5 : ℝ) / 32) * Lw :=
          mul_le_mul hrpow1 hLw1 (by norm_num) (Real.rpow_nonneg hpwpos.le _)
  have hCbound : ∀ z ∈ Metric.sphere w ((1 : ℝ) / 16),
      ‖DirichletCharacter.LFunction chi3Dir226 z‖
        ≤ Csph * (pw ^ ((5 : ℝ) / 32) * Lw) := by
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
    have hpzpos : (0 : ℝ) < |z.im| + 2 := by linarith [abs_nonneg z.im]
    have hpz1 : (1 : ℝ) ≤ |z.im| + 2 := by linarith [abs_nonneg z.im]
    have hLznn : (0 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
      have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by linarith [abs_nonneg z.im])
      linarith
    have hLzle : 4 + Real.log (|z.im| + 2) ≤ Lw := by
      rw [hLwdef]
      have hlogle : Real.log (|z.im| + 2) ≤ Real.log pw :=
        Real.log_le_log hpzpos himpw
      linarith [hlogle]
    by_cases hleft : z.re ≤ 1
    · by_cases him2 : 2 ≤ |z.im|
      · -- Left arc, `|Im z| ≥ 2`: three-lines interpolation.
        have hCiz := hCi z (by linarith [hre.1]) hleft him2
        rw [mul_assoc] at hCiz
        have hpow1 : (|z.im| + 2) ^ ((1 - z.re) / 2)
            ≤ (|z.im| + 2) ^ ((5 : ℝ) / 32) :=
          Real.rpow_le_rpow_of_exponent_le hpz1 (by linarith [hre.1])
        have hpow2 : (|z.im| + 2) ^ ((5 : ℝ) / 32)
            ≤ pw ^ ((5 : ℝ) / 32) :=
          Real.rpow_le_rpow hpznn himpw (by norm_num)
        refine hCiz.trans ?_
        apply mul_le_mul hCile _ _ hCinn
        · exact mul_le_mul (hpow1.trans hpow2) hLzle hLznn
            (Real.rpow_nonneg hpwpos.le _)
        · exact mul_nonneg (Real.rpow_nonneg hpznn _) hLznn
      · -- Left arc, `|Im z| < 2`: compact rectangle.
        push Not at him2
        have hle4 : |z.im| ≤ 4 := by linarith
        have hMz := hM z (by linarith [hre.1]) hleft hle4
        refine hMz.trans ?_
        calc M ≤ Csph := hMle
          _ = Csph * 1 := (mul_one _).symm
          _ ≤ Csph * (pw ^ ((5 : ℝ) / 32) * Lw) :=
              mul_le_mul_of_nonneg_left hX1 hCinn
    · -- Right arc `Re z > 1`: right-half logarithmic bound.
      have hre1 : (1 : ℝ) < z.re := lt_of_not_ge hleft
      have hlogz := norm_LFunction_chi3_le_log hre1 (by linarith [hre.2]) him1
      refine hlogz.trans ?_
      have hlogle : Real.log (|z.im| + 2) ≤ Real.log pw :=
        Real.log_le_log hpzpos himpw
      calc 8 * Real.log (|z.im| + 2) ≤ 8 * Lw := by
            rw [hLwdef]; linarith [hlogle, hlogpw]
        _ ≤ Csph * (pw ^ ((5 : ℝ) / 32) * Lw) := by
            have hstep : Lw ≤ pw ^ ((5 : ℝ) / 32) * Lw :=
              le_mul_of_one_le_left hLwnn hrpow1
            calc 8 * Lw ≤ Csph * Lw := mul_le_mul_of_nonneg_right h8le hLwnn
              _ ≤ Csph * (pw ^ ((5 : ℝ) / 32) * Lw) :=
                  mul_le_mul_of_nonneg_left hstep hCinn
  have hdiff : DiffContOnCl ℂ (DirichletCharacter.LFunction chi3Dir226)
      (Metric.ball w ((1 : ℝ) / 16)) :=
    chi3Dir226_differentiable_LFunction.diffContOnCl
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (f := DirichletCharacter.LFunction chi3Dir226) (c := w) (R := 1 / 16)
    (C := Csph * (pw ^ ((5 : ℝ) / 32) * Lw)) (by norm_num) hdiff hCbound
  have heq : (Csph * (pw ^ ((5 : ℝ) / 32) * Lw)) / (1 / 16)
      = 16 * Csph * (pw ^ ((5 : ℝ) / 32) * Lw) := by
    field_simp
  rw [heq] at h
  calc ‖deriv (DirichletCharacter.LFunction chi3Dir226) w‖
      ≤ 16 * Csph * (pw ^ ((5 : ℝ) / 32) * Lw) := h
    _ = (16 * Csph) * pw ^ ((5 : ℝ) / 32) * Lw := by ring

end

end ProofGen.Erdos479
