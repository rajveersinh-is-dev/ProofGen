module

public import ProofGen.Erdos479.Phase154SharpZFR
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Analysis.Complex.Hadamard

/-!
# Erdős Problem 479: Phase 155 — Localized Hadamard interpolation on `[1,2]`

**Gate outcome (read first).** Steps 1–3 of the scout route are proved:
entire `G = riemannZeta₁` (`G(z) = (z-1)ζ(z)` for `z ≠ 1`, `G(1)=1`);
an a priori polynomial bound for `G` on `1 ≤ Re z ≤ 2`; and, by
Mathlib's Hadamard three-lines theorem
(`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`,
Hadamard.lean:611) applied to the Gaussian-damped `g(z)=G(z)exp((z-z₀)²)`
(damping supplies the `BddAbove` hypothesis, Phase 154 pattern), the
distinct-constant interpolation
`‖G(z₀)‖ ≤ a^{2-σ₀}b^{σ₀-1}` with `a ≍ (|t₀|+2)(4+log(|t₀|+2))` on
`Re = 1` and `b ≍ (|t₀|+2)` on `Re = 2`. Dividing by `‖z₀-1‖ ≥ |t₀|`
gives the sharp interpolated bound
`‖ζ(σ+it)‖ ≤ C·(4+log(|t|+2))^{2-σ}` for `1 ≤ σ ≤ 2`, `|t| ≥ 2`
(`norm_riemannZeta_le_rpow_log_interp`), hence in particular
`‖ζ(σ+it)‖ ≤ C·(4+log(|t|+2))` there.

**ZFR assembly gap (honest; step 4 does not fit).** Phase 151's
`MVBoundHyp D` quantifies over horizontal segments `β ≤ σ` in
`3/4 ≤ Re ≤ 5/4` *including* `Re < 1`, and requires the vanishing
factor `‖ζ(σ+it)‖ ≤ (σ-β)·D t` at a zero `β+it`. The interpolation
bound above is (i) proved only for `σ ≥ 1`, and (ii) an absolute bound
`≍ (log|t|)^{2-σ}`, not `O((σ-β)·D t)`: at `σ = 1+η` it is
`≍ log|t|`, which fed into the 3-4-1 product *grows* rather than
contradicts. A zero-free width improvement would additionally need a
derivative bound `‖ζ'‖ ≪ (log|t|)²` on `[3/4,5/4]` (Cauchy discs
there meet `Re < 1`, where no log bound is proved here), or a
Borel–Carathéodory interpolation-with-zero on `[0,1]`. Sharp
`1/log|t|` width is not claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- **`(1+|y|)^m·exp(-y²) ≤ 2^m·m!`** (Phase 154's `hgauss`, extracted). -/
theorem one_add_abs_pow_mul_exp_neg_sq_le (m : ℕ) (y : ℝ) :
    (1 + |y|) ^ m * Real.exp (-y ^ 2) ≤ 2 ^ m * (m.factorial : ℝ) := by
  by_cases hy1 : |y| ≤ 1
  · calc (1 + |y|) ^ m * Real.exp (-y ^ 2)
        ≤ (2 : ℝ) ^ m * 1 := by
          apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
          · exact pow_le_pow_left₀ (by positivity) (by linarith [hy1]) m
          · rw [Real.exp_le_one_iff]
            nlinarith [sq_nonneg y]
      _ ≤ 2 ^ m * (m.factorial : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast Nat.factorial_pos m
  · push Not at hy1
    have hfact : (y ^ 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (y ^ 2) :=
      Real.pow_div_factorial_le_exp (y ^ 2) (sq_nonneg y) m
    have hfact' : (y ^ 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (y ^ 2) := by
      have hpos : (0 : ℝ) < (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos m
      exact ((div_le_iff₀ hpos).mp hfact).trans_eq (mul_comm _ _)
    have hpowle : |y| ^ m ≤ (y ^ 2) ^ m := by
      calc |y| ^ m ≤ |y| ^ (2 * m) :=
            pow_le_pow_right₀ hy1.le (by omega)
        _ = (y ^ 2) ^ m := by rw [pow_mul, sq_abs]
    have hkey : |y| ^ m * Real.exp (-y ^ 2) ≤ (m.factorial : ℝ) := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      have h := hpowle.trans hfact'
      linarith [h]
    calc (1 + |y|) ^ m * Real.exp (-y ^ 2)
        ≤ (2 * |y|) ^ m * Real.exp (-y ^ 2) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by linarith [hy1.le]) m)
            (Real.exp_pos _).le
      _ = 2 ^ m * (|y| ^ m * Real.exp (-y ^ 2)) := by
          rw [mul_pow]; ring
      _ ≤ 2 ^ m * (m.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)

/-- `|t|+2 ≤ (|t₀|+2)(1+|t-t₀|)` (Phase 154's `hbase`, extracted). -/
theorem abs_add_two_le_mul {t t₀ : ℝ} :
    |t| + 2 ≤ (|t₀| + 2) * (1 + |t - t₀|) := by
  have h1 : |t| ≤ |t₀| + |t - t₀| := by
    have h := abs_add_le t₀ (t - t₀)
    simpa using h
  have h2 : |t - t₀| ≤ |t - t₀| * (|t₀| + 2) := by
    have h3 : (1 : ℝ) ≤ |t₀| + 2 := by
      linarith [abs_nonneg t₀]
    calc |t - t₀| = |t - t₀| * 1 := (mul_one _).symm
      _ ≤ |t - t₀| * (|t₀| + 2) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  nlinarith [h1, h2, abs_nonneg t₀]

/-- `4 + log(|t|+2) ≤ (4 + log(|t₀|+2))·(1+|t-t₀|)`: from
`|t|+2 ≤ (|t₀|+2)(1+|y|)`, `log(|t₀|+2) ≥ 0` and `log(1+|y|) ≤ |y|`. -/
theorem four_add_log_le_mul {t t₀ : ℝ} :
    4 + Real.log (|t| + 2) ≤ (4 + Real.log (|t₀| + 2)) * (1 + |t - t₀|) := by
  have hbase := abs_add_two_le_mul (t := t) (t₀ := t₀)
  have hpos : (0 : ℝ) < |t₀| + 2 := by linarith [abs_nonneg t₀]
  have hlogle : Real.log (|t| + 2) ≤ Real.log (|t₀| + 2) + |t - t₀| := by
    calc Real.log (|t| + 2) ≤ Real.log ((|t₀| + 2) * (1 + |t - t₀|)) :=
          Real.log_le_log (by linarith [abs_nonneg t]) hbase
      _ = Real.log (|t₀| + 2) + Real.log (1 + |t - t₀|) := by
          rw [Real.log_mul hpos.ne' (by positivity)]
      _ ≤ Real.log (|t₀| + 2) + |t - t₀| := by
          have h := Real.log_le_sub_one_of_pos
            (show (0 : ℝ) < 1 + |t - t₀| by positivity)
          linarith [h]
  have hlog0 : (0 : ℝ) ≤ Real.log (|t₀| + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg t₀])
  have h4 : (1 : ℝ) ≤ 4 + Real.log (|t₀| + 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_right h4 (abs_nonneg (t - t₀))
  nlinarith [hlogle, hmul]

/-- **Polynomial–log–Gaussian bound:**
`(|t|+2)^k·(4+log(|t|+2))·exp(-(t-t₀)²) ≤ (2^{k+1}·(k+1)!)·[(|t₀|+2)^k·(4+log(|t₀|+2))]`.
The extra `(1+|y|)` from the log factor is absorbed by the Gaussian
via `one_add_abs_pow_mul_exp_neg_sq_le` at `m = k+1`. -/
theorem pow_add_two_mul_four_add_log_mul_exp_neg_sq_le {t t₀ : ℝ} (k : ℕ) :
    (|t| + 2) ^ k * (4 + Real.log (|t| + 2)) * Real.exp (-(t - t₀) ^ 2)
      ≤ (2 ^ (k + 1) * ((k + 1).factorial : ℝ))
        * ((|t₀| + 2) ^ k * (4 + Real.log (|t₀| + 2))) := by
  set y : ℝ := t - t₀ with hydef
  have hfac1 : (0 : ℝ) ≤ 4 + Real.log (|t₀| + 2) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |t₀| + 2 by linarith [abs_nonneg t₀])
    linarith
  have hfac2 : (0 : ℝ) ≤ 4 + Real.log (|t| + 2) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t])
    linarith
  have hprod_le : (|t| + 2) ^ k * (4 + Real.log (|t| + 2))
      ≤ ((|t₀| + 2) ^ k * (4 + Real.log (|t₀| + 2))) * (1 + |y|) ^ (k + 1) := by
    have hpow : (|t| + 2) ^ k ≤ (|t₀| + 2) ^ k * (1 + |y|) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) abs_add_two_le_mul k
    have hlog := four_add_log_le_mul (t := t) (t₀ := t₀)
    calc (|t| + 2) ^ k * (4 + Real.log (|t| + 2))
        ≤ ((|t₀| + 2) ^ k * (1 + |y|) ^ k)
            * ((4 + Real.log (|t₀| + 2)) * (1 + |y|)) :=
          mul_le_mul hpow hlog hfac2 (by positivity)
      _ = ((|t₀| + 2) ^ k * (4 + Real.log (|t₀| + 2))) * (1 + |y|) ^ (k + 1) := by
          rw [pow_succ]; ring
  calc (|t| + 2) ^ k * (4 + Real.log (|t| + 2)) * Real.exp (-(t - t₀) ^ 2)
      ≤ (((|t₀| + 2) ^ k * (4 + Real.log (|t₀| + 2))) * (1 + |y|) ^ (k + 1))
          * Real.exp (-y ^ 2) :=
        mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
    _ = ((|t₀| + 2) ^ k * (4 + Real.log (|t₀| + 2)))
          * ((1 + |y|) ^ (k + 1) * Real.exp (-y ^ 2)) := by ring
    _ ≤ ((|t₀| + 2) ^ k * (4 + Real.log (|t₀| + 2)))
          * (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_add_abs_pow_mul_exp_neg_sq_le (k + 1) y)
          (by positivity)
    _ = (2 ^ (k + 1) * ((k + 1).factorial : ℝ))
          * ((|t₀| + 2) ^ k * (4 + Real.log (|t₀| + 2))) := by ring

/-- `(σ-σ₀)² ≤ 1` for `σ, σ₀ ∈ [1,2]`. -/
theorem sq_sub_le_one_of_mem_Icc12 {σ σ₀ : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hσ₀ : 1 ≤ σ₀) (hσ₀2 : σ₀ ≤ 2) : (σ - σ₀) ^ 2 ≤ 1 := by
  have h : |σ - σ₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc (σ - σ₀) ^ 2 = |σ - σ₀| ^ 2 := (sq_abs _).symm
    _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 1 := by norm_num

/-- `G(z) = (z-1)·ζ(z)` for `z ≠ 1`, from Mathlib's
`riemannZeta_eq_inv_sub_mul` (`ζ(z) = (z-1)⁻¹·G(z)`). -/
theorem riemannZeta₁_eq_sub_one_mul {z : ℂ} (hz : z ≠ 1) :
    riemannZeta₁ z = (z - 1) * riemannZeta z := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [riemannZeta_eq_inv_sub_mul hz]
  field_simp

/-- `‖G(z)‖ = ‖z-1‖·‖ζ(z)‖` for `z ≠ 1`. -/
theorem norm_riemannZeta₁_eq {z : ℂ} (hz : z ≠ 1) :
    ‖riemannZeta₁ z‖ = ‖z - 1‖ * ‖riemannZeta z‖ := by
  rw [riemannZeta₁_eq_sub_one_mul hz, norm_mul]

/-- `‖z-1‖ ≤ |Im z| + 2` for `1 ≤ Re z ≤ 2`, via
`z - 1 = (Re z - 1) + i·Im z` and `|Re z - 1| ≤ 1`. -/
theorem norm_sub_one_le {z : ℂ} (h1 : 1 ≤ z.re) (h2 : z.re ≤ 2) :
    ‖z - 1‖ ≤ |z.im| + 2 := by
  have heq : z - 1 = (((z.re - 1 : ℝ)) : ℂ) + Complex.I * ((z.im : ℝ) : ℂ) := by
    have h := Complex.re_add_im (z - 1)
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero] at h
    rw [← h, mul_comm]
  calc ‖z - 1‖ ≤ ‖(((z.re - 1 : ℝ)) : ℂ)‖ + ‖Complex.I * ((z.im : ℝ) : ℂ)‖ := by
        rw [heq]
        exact norm_add_le _ _
    _ = |z.re - 1| + |z.im| := by
        rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    _ ≤ |z.im| + 2 := by
        have habs : |z.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith

/-- `|Im z| ≤ ‖z-1‖` (imaginary part of `z-1` is `Im z`). -/
theorem abs_im_le_norm_sub_one (z : ℂ) : |z.im| ≤ ‖z - 1‖ := by
  have h := Complex.abs_im_le_norm (z - 1)
  have him : (z - 1).im = z.im := by simp
  rwa [him] at h

/-- **Boundary bound on `Re = 2`:** `‖G(2+it)‖ ≤ 3·(|t|+2)` for all real
`t`, from `‖ζ‖ ≤ 3` at `Re ≥ 3/2`
(Phase 151 `norm_riemannZeta_le_three_of_three_half_le_re`) and
`‖z-1‖ ≤ |t|+2`. No log factor on this boundary. -/
theorem norm_riemannZeta₁_two_add_I_le (t : ℝ) :
    ‖riemannZeta₁ (2 + Complex.I * (t : ℂ))‖ ≤ 3 * (|t| + 2) := by
  set z : ℂ := 2 + Complex.I * (t : ℂ) with hzdef
  have hre : z.re = 2 := by simp [hzdef]
  have him : z.im = t := by simp [hzdef]
  have hzne : z ≠ 1 := by
    intro h
    have h2 := congrArg Complex.re h
    rw [hre] at h2
    simp at h2
  have hζ : ‖riemannZeta z‖ ≤ 3 :=
    norm_riemannZeta_le_three_of_three_half_le_re (by rw [hre]; norm_num)
  have hnorm1 : ‖z - 1‖ ≤ |t| + 2 := by
    have h := norm_sub_one_le (z := z) (by rw [hre]; norm_num) (by rw [hre])
    rwa [him] at h
  rw [norm_riemannZeta₁_eq hzne]
  calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ (|t| + 2) * 3 :=
        mul_le_mul hnorm1 hζ (norm_nonneg _) (by linarith [abs_nonneg t])
    _ = 3 * (|t| + 2) := by ring

/-- **Compactness bound:** `G` is bounded on the compact rectangle
`1 ≤ Re z ≤ 2`, `|Im z| ≤ 2` (image of `Icc 1 2 ×ˢ Icc (-2) 2` under
`(σ,t) ↦ σ + it`), since `G` is entire. -/
theorem exists_norm_riemannZeta₁_le_of_mem_rectangle :
    ∃ M : ℝ, ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 2 →
      ‖riemannZeta₁ z‖ ≤ M := by
  set R : Set ℂ := (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) + Complex.I * ((p.2 : ℝ) : ℂ))
    '' (Set.Icc 1 2 ×ˢ Set.Icc (-2) 2) with hRdef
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

/-- **Boundary bound on `Re = 1` (all heights):** there is `A1 ≥ 1` with
`‖G(1+it)‖ ≤ A1·(|t|+2)(4+log(|t|+2))` for all real `t`. For `|t| ≥ 2`
this is `|t|·‖ζ(1+it)‖ ≤ |t|(4+log(|t|+2))` (Phase 150); for `|t| ≤ 2`
it is absorbed by the compactness bound. -/
theorem exists_norm_riemannZeta₁_one_add_I_le :
    ∃ A1 : ℝ, 1 ≤ A1 ∧ ∀ t : ℝ,
      ‖riemannZeta₁ (1 + Complex.I * (t : ℂ))‖
        ≤ A1 * ((|t| + 2) * (4 + Real.log (|t| + 2))) := by
  obtain ⟨M, hM⟩ := exists_norm_riemannZeta₁_le_of_mem_rectangle
  refine ⟨max 1 M, le_max_left _ _, fun t => ?_⟩
  set z : ℂ := 1 + Complex.I * (t : ℂ) with hzdef
  have hre : z.re = 1 := by simp [hzdef]
  have him : z.im = t := by simp [hzdef]
  have hlognn : (0 : ℝ) ≤ Real.log (|t| + 2) :=
    Real.log_nonneg (by linarith [abs_nonneg t])
  have hLnn : (0 : ℝ) ≤ 4 + Real.log (|t| + 2) := by linarith
  have hF1 : (1 : ℝ) ≤ (|t| + 2) * (4 + Real.log (|t| + 2)) := by
    have h1 : (2 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
    have h2 : (4 : ℝ) ≤ 4 + Real.log (|t| + 2) := by linarith
    calc (1 : ℝ) ≤ 2 * 4 := by norm_num
      _ ≤ (|t| + 2) * (4 + Real.log (|t| + 2)) :=
          mul_le_mul h1 h2 (by norm_num) (by linarith)
  have hA1nn : (0 : ℝ) ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
  by_cases ht : 2 ≤ |t|
  · have ht0 : t ≠ 0 := by
      intro h; rw [h] at ht; norm_num at ht
    have hzne : z ≠ 1 := by
      intro h
      have h2 := congrArg Complex.im h
      rw [him] at h2
      simp at h2
      exact ht0 h2
    have hζ : ‖riemannZeta z‖ ≤ 4 + Real.log (|t| + 2) := by
      have h := norm_riemannZeta_one_add_I_le (t := t) ht
      rwa [hzdef]
    have hzm1 : ‖z - 1‖ = |t| := by
      have he : z - 1 = Complex.I * (t : ℂ) := by rw [hzdef]; ring
      rw [he, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    rw [norm_riemannZeta₁_eq hzne, hzm1]
    calc |t| * ‖riemannZeta z‖ ≤ |t| * (4 + Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_left hζ (abs_nonneg t)
      _ ≤ (|t| + 2) * (4 + Real.log (|t| + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) hLnn
      _ = 1 * ((|t| + 2) * (4 + Real.log (|t| + 2))) := (one_mul _).symm
      _ ≤ max 1 M * ((|t| + 2) * (4 + Real.log (|t| + 2))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (by linarith [abs_nonneg t]) hLnn)
  · have ht2 : |t| ≤ 2 := le_of_not_ge ht
    have hbound : ‖riemannZeta₁ z‖ ≤ M := by
      refine hM z (by rw [hre]) (by rw [hre]; norm_num) ?_
      rw [him]; exact ht2
    calc ‖riemannZeta₁ z‖ ≤ M := hbound
      _ ≤ max 1 M := le_max_right _ _
      _ = max 1 M * 1 := (mul_one _).symm
      _ ≤ max 1 M * ((|t| + 2) * (4 + Real.log (|t| + 2))) :=
          mul_le_mul_of_nonneg_left hF1 hA1nn

/-- **A priori polynomial bound for `G` on `[1,2]`:** there is `A ≥ 3` with
`‖G(z)‖ ≤ A·(|Im z|+2)²·(4+log(|Im z|+2))` for `1 ≤ Re z ≤ 2`. For
`|Im z| ≥ 2`: `‖G‖ = ‖z-1‖‖ζ(z)‖` with `‖ζ‖ ≤ 3` if `Re ≥ 3/2` and
`‖ζ‖ ≤ 4+log` (Phase 151) if `Re ≤ 3/2`; for `|Im z| ≤ 2` compactness. -/
theorem exists_norm_riemannZeta₁_le_strip :
    ∃ A : ℝ, 3 ≤ A ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
      ‖riemannZeta₁ z‖
        ≤ A * ((|z.im| + 2) ^ 2 * (4 + Real.log (|z.im| + 2))) := by
  obtain ⟨M, hM⟩ := exists_norm_riemannZeta₁_le_of_mem_rectangle
  refine ⟨max 3 M, le_max_left _ _, fun z h1 h2 => ?_⟩
  set P : ℝ := |z.im| + 2 with hPdef
  have hP2 : (2 : ℝ) ≤ P := by rw [hPdef]; linarith [abs_nonneg z.im]
  have hlognn : (0 : ℝ) ≤ Real.log P := Real.log_nonneg (by linarith)
  have hLnn : (0 : ℝ) ≤ 4 + Real.log P := by linarith
  have hL1 : (1 : ℝ) ≤ 4 + Real.log P := by linarith
  have hAnn : (0 : ℝ) ≤ max 3 M := le_trans (by norm_num) (le_max_left _ _)
  have hP2le : P ≤ P ^ 2 * (4 + Real.log P) := by
    calc P = P * 1 := (mul_one _).symm
      _ ≤ P * (P * (4 + Real.log P)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          calc (1 : ℝ) ≤ P := by linarith
            _ ≤ P * (4 + Real.log P) :=
                le_mul_of_one_le_right (by linarith) hL1
      _ = P ^ 2 * (4 + Real.log P) := by ring
  have hfactor1 : (1 : ℝ) ≤ P ^ 2 * (4 + Real.log P) := by
    calc (1 : ℝ) ≤ P := by linarith
      _ ≤ P ^ 2 * (4 + Real.log P) := hP2le
  by_cases ht : 2 ≤ |z.im|
  · have hzne : z ≠ 1 := by
      intro h
      have h2 := congrArg Complex.im h
      simp at h2
      rw [h2] at ht
      norm_num at ht
    have hnorm1 : ‖z - 1‖ ≤ P := norm_sub_one_le h1 h2
    by_cases hre : (3 : ℝ) / 2 ≤ z.re
    · have hζ : ‖riemannZeta z‖ ≤ 3 :=
        norm_riemannZeta_le_three_of_three_half_le_re hre
      rw [norm_riemannZeta₁_eq hzne]
      calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ P * 3 :=
            mul_le_mul hnorm1 hζ (norm_nonneg _) (by linarith)
        _ ≤ P * max 3 M :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
        _ ≤ (P ^ 2 * (4 + Real.log P)) * max 3 M :=
            mul_le_mul_of_nonneg_right hP2le hAnn
        _ = max 3 M * (P ^ 2 * (4 + Real.log P)) := by ring
    · have hre2 : z.re ≤ 2 := h2
      have hζ : ‖riemannZeta z‖ ≤ 4 + Real.log P :=
        norm_riemannZeta_le_log_of_mem h1 hre2 ht
      rw [norm_riemannZeta₁_eq hzne]
      calc ‖z - 1‖ * ‖riemannZeta z‖ ≤ P * (4 + Real.log P) :=
            mul_le_mul hnorm1 hζ (norm_nonneg _) (by linarith)
        _ ≤ (P ^ 2 * (4 + Real.log P)) * max 3 M := by
            have hstep : P * (4 + Real.log P) ≤ P ^ 2 * (4 + Real.log P) := by
              have hPP : P ≤ P * P := le_mul_of_one_le_right (by linarith) (by linarith)
              calc P * (4 + Real.log P) ≤ (P * P) * (4 + Real.log P) :=
                    mul_le_mul_of_nonneg_right hPP hLnn
                _ = P ^ 2 * (4 + Real.log P) := by ring
            calc P * (4 + Real.log P) ≤ P ^ 2 * (4 + Real.log P) := hstep
              _ = 1 * (P ^ 2 * (4 + Real.log P)) := (one_mul _).symm
              _ ≤ max 3 M * (P ^ 2 * (4 + Real.log P)) :=
                  mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_max_left _ _))
                    (by positivity)
              _ = (P ^ 2 * (4 + Real.log P)) * max 3 M := by ring
        _ = max 3 M * (P ^ 2 * (4 + Real.log P)) := by ring
  · have ht2 : |z.im| ≤ 2 := le_of_not_ge ht
    calc ‖riemannZeta₁ z‖ ≤ M := hM z h1 h2 ht2
      _ ≤ max 3 M := le_max_right _ _
      _ = max 3 M * 1 := (mul_one _).symm
      _ ≤ max 3 M * (P ^ 2 * (4 + Real.log P)) :=
          mul_le_mul_of_nonneg_left hfactor1 hAnn

/-- **Localized Hadamard interpolation with distinct constants:**
there are explicit `K1 = 8e·A1`, `K2 = 6e` (`A1` from the Re=1 boundary
lemma) such that for `1 ≤ Re z₀ ≤ 2`, `|Im z₀| ≥ 2`,
`‖G(z₀)‖ ≤ (K1·(|t₀|+2)(4+log(|t₀|+2)))^{2-σ₀} · (K2·(|t₀|+2))^{σ₀-1}`,
by Mathlib's Hadamard three-lines theorem applied to the damped
`g(z) = G(z)·exp((z-z₀)²)`. Damping supplies `BddAbove` (a priori
bound), and the boundary suprema are `8e·A1·F(t₀)` on `Re = 1` and
`6e·(|t₀|+2)` on `Re = 2` via the polynomial–Gaussian bounds. -/
theorem exists_norm_riemannZeta₁_le_rpow_interp :
    ∃ K1 K2 : ℝ, 0 < K1 ∧ 0 < K2 ∧ ∀ z0 : ℂ, 1 ≤ z0.re → z0.re ≤ 2 →
      2 ≤ |z0.im| →
      ‖riemannZeta₁ z0‖
        ≤ (K1 * ((|z0.im| + 2) * (4 + Real.log (|z0.im| + 2)))) ^ (2 - z0.re)
          * (K2 * (|z0.im| + 2)) ^ (z0.re - 1) := by
  obtain ⟨A1, hA1ge1, hA1⟩ := exists_norm_riemannZeta₁_one_add_I_le
  obtain ⟨A, hAge3, hA⟩ := exists_norm_riemannZeta₁_le_strip
  have hA1pos : (0 : ℝ) < A1 := by linarith
  refine ⟨A1 * Real.exp 1 * 8, 3 * Real.exp 1 * 2,
    by positivity, by positivity, fun z0 hz01 hz02 _ht => ?_⟩
  set P0 : ℝ := |z0.im| + 2 with hP0def
  set L0 : ℝ := 4 + Real.log P0 with hL0def
  set F0 : ℝ := P0 * L0 with hF0def
  set g : ℂ → ℂ := fun z => riemannZeta₁ z * Complex.exp ((z - z0) ^ 2) with hgdef
  set aB : ℝ := (A1 * Real.exp 1 * 8) * F0 with haBdef
  set bB : ℝ := (3 * Real.exp 1 * 2) * P0 with hbBdef
  have hgnorm : ∀ z : ℂ, ‖g z‖
      = ‖riemannZeta₁ z‖
        * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2) := by
    intro z
    show ‖riemannZeta₁ z * Complex.exp ((z - z0) ^ 2)‖ = _
    rw [norm_mul, norm_exp_sq_sub]
  have hgD : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip 1 2) := by
    apply Differentiable.diffContOnCl
    exact differentiable_riemannZeta₁.mul (Complex.differentiable_exp.comp
      ((differentiable_id.sub_const z0).pow 2))
  have hzmem : z0 ∈ Complex.HadamardThreeLines.verticalClosedStrip 1 2 := ⟨hz01, hz02⟩
  -- BddAbove from the a priori bound times Gaussian decay.
  set Bnd : ℝ := A * Real.exp 1 * 48 * (P0 ^ 2 * L0) with hBnddef
  have hB : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 1 2) := by
    refine ⟨Bnd, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hz
    have hσdiff : (z.re - z0.re) ^ 2 ≤ 1 :=
      sq_sub_le_one_of_mem_Icc12 hz.1 hz.2 hz01 hz02
    have hGz : ‖riemannZeta₁ z‖ ≤ A * ((|z.im| + 2) ^ 2 * (4 + Real.log (|z.im| + 2))) :=
      hA z hz.1 hz.2
    have hpoly := pow_add_two_mul_four_add_log_mul_exp_neg_sq_le (t := z.im)
      (t₀ := z0.im) 2
    have hpoly' : (|z.im| + 2) ^ 2 * (4 + Real.log (|z.im| + 2))
        * Real.exp (-(z.im - z0.im) ^ 2) ≤ 48 * (P0 ^ 2 * L0) := by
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
        ≤ (A * ((|z.im| + 2) ^ 2 * (4 + Real.log (|z.im| + 2))))
          * Real.exp (1 - (z.im - z0.im) ^ 2) :=
          mul_le_mul hGz (Real.exp_le_exp.mpr (by linarith [hσdiff]))
            (Real.exp_pos _).le
            (mul_nonneg (by linarith) (mul_nonneg (by positivity) hLnnz))
      _ = (A * Real.exp 1)
          * ((|z.im| + 2) ^ 2 * (4 + Real.log (|z.im| + 2))
            * Real.exp (-(z.im - z0.im) ^ 2)) := by
          rw [show (1 : ℝ) - (z.im - z0.im) ^ 2
              = 1 + (-(z.im - z0.im) ^ 2) by ring, Real.exp_add]
          ring
      _ ≤ (A * Real.exp 1) * (48 * (P0 ^ 2 * L0)) :=
          mul_le_mul_of_nonneg_left hpoly'
            (mul_nonneg (by linarith) (Real.exp_pos _).le)
      _ = Bnd := by rw [hBnddef]; ring
  -- Boundary bound on Re = 1.
  have ha : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖g z‖ ≤ aB := by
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
      sq_sub_le_one_of_mem_Icc12 (by rw [hzre]) (by rw [hzre]; norm_num) hz01 hz02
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
      _ = aB := by rw [haBdef]; ring
  -- Boundary bound on Re = 2.
  have hb : ∀ z ∈ Complex.re ⁻¹' {(2 : ℝ)}, ‖g z‖ ≤ bB := by
    intro z hz
    have hzre : z.re = 2 := by simpa using hz
    have hz_eq : z = (2 : ℂ) + Complex.I * ((z.im : ℝ) : ℂ) := by
      have h := Complex.re_add_im z
      rw [hzre, mul_comm (((z.im : ℝ)) : ℂ) Complex.I] at h
      simpa using h.symm
    have hGz : ‖riemannZeta₁ z‖ ≤ 3 * (|z.im| + 2) := by
      have h := norm_riemannZeta₁_two_add_I_le z.im
      rwa [← hz_eq] at h
    have hσdiff : (z.re - z0.re) ^ 2 ≤ 1 :=
      sq_sub_le_one_of_mem_Icc12 (by rw [hzre]; norm_num) (by rw [hzre]) hz01 hz02
    have hpoly := pow_add_two_mul_exp_neg_sq_le (t := z.im) (t₀ := z0.im) 1
    have hpoly' : (|z.im| + 2) * Real.exp (-(z.im - z0.im) ^ 2) ≤ 2 * P0 := by
      have h := hpoly
      norm_num [Nat.factorial] at h
      simpa [pow_one, hP0def] using h
    rw [hgnorm]
    calc ‖riemannZeta₁ z‖
          * Real.exp ((z.re - z0.re) ^ 2 - (z.im - z0.im) ^ 2)
        ≤ (3 * (|z.im| + 2)) * Real.exp (1 - (z.im - z0.im) ^ 2) :=
          mul_le_mul hGz (Real.exp_le_exp.mpr (by linarith [hσdiff]))
            (Real.exp_pos _).le (by positivity)
      _ = (3 * Real.exp 1)
          * ((|z.im| + 2) * Real.exp (-(z.im - z0.im) ^ 2)) := by
          rw [show (1 : ℝ) - (z.im - z0.im) ^ 2
              = 1 + (-(z.im - z0.im) ^ 2) by ring, Real.exp_add]
          ring
      _ ≤ (3 * Real.exp 1) * (2 * P0) :=
          mul_le_mul_of_nonneg_left hpoly' (by positivity)
      _ = bB := by rw [hbBdef]; ring
  have hHad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := g) (z := z0) (a := aB) (b := bB) (l := 1) (u := 2)
    (by norm_num) hzmem hgD hB ha hb
  have hg0 : g z0 = riemannZeta₁ z0 := by simp [hgdef]
  rw [hg0] at hHad
  have e1 : (1 : ℝ) - (z0.re - 1) / (2 - 1) = 2 - z0.re := by ring
  have e2 : (z0.re - 1) / (2 - 1) = z0.re - 1 := by ring
  rw [e1, e2] at hHad
  exact hHad

/-- **Interpolated bound for `ζ` (distinct constants):** there is
`C ≥ 0` with `‖ζ(z)‖ ≤ C·(4+log(|Im z|+2))^{2-Re z}` for
`1 ≤ Re z ≤ 2`, `|Im z| ≥ 2`. Dividing the `G`-interpolation by
`‖z-1‖ ≥ |Im z|`: the `(|t|+2)` factors from both boundaries cancel
against `1/|t|` (leaving `(|t|+2)/|t| ≤ 2`), the coefficient
`K1^{2-σ}K2^{σ-1} ≤ max K1 K2`, and the log factor survives only from
the `Re = 1` boundary, to the power `2-σ` (`= 1-δ` at `σ = 1+δ`). -/
theorem exists_norm_riemannZeta_le_rpow_log_interp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C * (4 + Real.log (|z.im| + 2)) ^ (2 - z.re) := by
  obtain ⟨K1, K2, hK1, hK2, hinterp⟩ := exists_norm_riemannZeta₁_le_rpow_interp
  refine ⟨2 * max K1 K2, by positivity, fun z h1 h2 ht => ?_⟩
  have hG := hinterp z h1 h2 ht
  set σ : ℝ := z.re with hσdef
  set P : ℝ := |z.im| + 2 with hPdef
  set L : ℝ := 4 + Real.log P with hLdef
  set M : ℝ := max K1 K2 with hMdef
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hK1 (le_max_left _ _)
  have hPpos : (0 : ℝ) < P := by rw [hPdef]; linarith [ht]
  have hLnn : (0 : ℝ) ≤ L := by
    rw [hLdef]
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by linarith)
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
  have hcoeff : K1 ^ (2 - σ) * K2 ^ (σ - 1) ≤ M := by
    calc K1 ^ (2 - σ) * K2 ^ (σ - 1) ≤ M ^ (2 - σ) * M ^ (σ - 1) :=
          mul_le_mul
            (Real.rpow_le_rpow hK1.le (le_max_left _ _) (by linarith))
            (Real.rpow_le_rpow hK2.le (le_max_right _ _) (by linarith))
            (Real.rpow_nonneg hK2.le _) (Real.rpow_nonneg hMpos.le _)
      _ = M := by
          rw [← Real.rpow_add hMpos, show (2 - σ) + (σ - 1) = (1 : ℝ) by ring,
            Real.rpow_one]
  have hGle : ‖riemannZeta₁ z‖ ≤ M * (P * L ^ (2 - σ)) := by
    have hPnn : (0 : ℝ) ≤ P := hPpos.le
    have hPLnn : (0 : ℝ) ≤ P * L := mul_nonneg hPnn hLnn
    have hPpow : P ^ (2 - σ) * P ^ (σ - 1) = P := by
      rw [← Real.rpow_add hPpos, show (2 - σ) + (σ - 1) = (1 : ℝ) by ring,
        Real.rpow_one]
    calc ‖riemannZeta₁ z‖
        ≤ (K1 * (P * L)) ^ (2 - σ) * (K2 * P) ^ (σ - 1) := hG
      _ = (K1 ^ (2 - σ) * K2 ^ (σ - 1)) * (P * L ^ (2 - σ)) := by
          rw [Real.mul_rpow hK1.le hPLnn, Real.mul_rpow hK2.le hPnn,
            Real.mul_rpow hPnn hLnn]
          have hprod : K1 ^ (2 - σ) * (P ^ (2 - σ) * L ^ (2 - σ))
                * (K2 ^ (σ - 1) * P ^ (σ - 1))
              = (K1 ^ (2 - σ) * K2 ^ (σ - 1)) * (P ^ (2 - σ) * P ^ (σ - 1))
                * L ^ (2 - σ) := by ring
          rw [hprod, hPpow]
          ring
      _ ≤ M * (P * L ^ (2 - σ)) :=
          mul_le_mul_of_nonneg_right hcoeff
            (mul_nonneg hPnn (Real.rpow_nonneg hLnn _))
  have hPdiv : P / |z.im| ≤ 2 := by
    rw [hPdef, div_le_iff₀ htpos]
    linarith [ht]
  calc ‖riemannZeta z‖ = ‖riemannZeta₁ z‖ / ‖z - 1‖ := hζeq
    _ ≤ ‖riemannZeta₁ z‖ / |z.im| :=
        div_le_div_of_nonneg_left (norm_nonneg _) htpos himnorm
    _ ≤ (M * (P * L ^ (2 - σ))) / |z.im| :=
        (div_le_div_iff_of_pos_right htpos).mpr hGle
    _ = (M * L ^ (2 - σ)) * (P / |z.im|) := by ring
    _ ≤ (M * L ^ (2 - σ)) * 2 :=
        mul_le_mul_of_nonneg_left hPdiv
          (mul_nonneg hMpos.le (Real.rpow_nonneg hLnn _))
    _ = 2 * M * L ^ (2 - σ) := by ring

/-- **Interpolated bound for `ζ`, linear-log form:** there is `C ≥ 0`
with `‖ζ(z)‖ ≤ C·(4+log(|Im z|+2))` for `1 ≤ Re z ≤ 2`, `|Im z| ≥ 2`
(since `(4+log)^{2-σ} ≤ 4+log` when `4+log ≥ 1` and `2-σ ≤ 1`). This
is a Δ-free absolute bound on `[1,2]` only; it does not yield
Phase 151's `MVBoundHyp` (see the file header). -/
theorem exists_norm_riemannZeta_le_log_interp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C * (4 + Real.log (|z.im| + 2)) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_riemannZeta_le_rpow_log_interp
  refine ⟨C, hC, fun z h1 h2 ht => ?_⟩
  have hL1 : (1 : ℝ) ≤ 4 + Real.log (|z.im| + 2) := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ |z.im| + 2 by
      linarith [abs_nonneg z.im])
    linarith
  have hpow : (4 + Real.log (|z.im| + 2)) ^ (2 - z.re)
      ≤ 4 + Real.log (|z.im| + 2) := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1
      (show 2 - z.re ≤ 1 by linarith)
    rwa [Real.rpow_one] at h
  exact (hbound z h1 h2 ht).trans (mul_le_mul_of_nonneg_left hpow hC)

end ProofGen.Erdos479
