module

public import ProofGen.Erdos479.Phase160StripLower
public import ProofGen.Erdos479.Phase230RelativePIT

/-!
# Erdős Problem 479: Phase 342 — direct fourth-power lower bound for `L(χ₃)`

**Scope (read first).** This file proves a *direct* fourth-power lower bound for
the Dirichlet `L`-function of the quadratic character `χ₃` mod 3 in the region
`σ ≥ 1 + w` only, where `w = width159 Cd t` is Phase 159's zero-free width. It
does **not** extend into the critical strip (`σ < 1`), and it does **not** prove
`ChiNarrowStripLower251`. No infinitude statement is made. Erdős 479 remains
**OPEN**.

**Route.** Phase 230's log-form 3-4-1 product inequality
`norm_LFunction_product_chi3_230` at `x = σ - 1`, `y = t` reads
`1 ≤ ‖L₀(σ)‖³·‖L(χ₃)(σ+it)‖⁴·‖L₀(σ+2it)‖`, where `L₀ = LFunctionTrivChar 3`
is the principal-character `L`-function mod 3 and the third factor is `L₀`
because `χ₃² = 1` (`chi3Dir226_sq`). Factoring `L₀(s) = (1-3^{-s})ζ(s)`
(`LFunctionTrivChar_three_eq230`):

* first slot: `‖1-3^{-σ}‖ ≤ 1` (real factor in `[0,1)`) and
  `‖ζ(σ)‖ ≤ 1+1/(σ-1) ≤ 2/w` (`norm_riemannZeta_le_of_one_lt_re`, `w ≤ 1`);
* third slot: `‖1-3^{-(σ+2it)}‖ ≤ 1+3^{-σ} ≤ 2` and
  `‖ζ(σ+2it)‖ ≤ 6·log(|t|+2)` (`norm_riemannZeta_add_two_I_le`).

Hence `1 ≤ (2/w)³·‖L(χ₃)(σ+it)‖⁴·(12·log(|t|+2))`, i.e.
`w³/(96·log(|t|+2)) ≤ ‖L(χ₃)(σ+it)‖⁴`. The constant `96 = 8·12` is exactly what
this assembly yields; no optimisation is attempted here.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **Direct fourth-power lower bound for `L(χ₃)` on `σ ≥ 1 + w` (Phase 342):**
for `Cd ≥ 1`, `|t| ≥ 2`, `w = width159 Cd t` and `1 + w ≤ σ ≤ 2`,
`w³/(96·log(|t|+2)) ≤ ‖L(χ₃)(σ+it)‖⁴`.

This is the `L(χ₃)` analogue of Phase 160's `ζ` bound
`width159_pow_three_div_le_norm_pow_four`, obtained from the mod-3 3-4-1 product
inequality `norm_LFunction_product_chi3_230` rather than the zeta one. It lives
only in `σ ≥ 1 + w`; it gives nothing for `σ < 1`. Erdős 479 remains OPEN. -/
theorem width159_pow_three_div_le_norm_LFunction_chi3_pow_four
    {Cd σ t : ℝ} (hCd : 1 ≤ Cd) (ht : 2 ≤ |t|)
    (hσ1 : 1 + width159 Cd t ≤ σ) (hσ2 : σ ≤ 2) :
    (width159 Cd t) ^ 3 / (96 * Real.log (|t| + 2))
      ≤ ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 := by
  have hCdpos : 0 < Cd := lt_of_lt_of_le zero_lt_one hCd
  set w : ℝ := width159 Cd t with hwdef
  set ℓ : ℝ := Real.log (|t| + 2) with hℓdef
  have hwpos : 0 < w := width159_pos hCdpos
  have hwle : w ≤ 1 := (width159_le_quarter hCd ht).trans (by norm_num)
  have hℓpos : 0 < ℓ := by rw [hℓdef]; exact log_abs_add_two_pos t
  have hσgt : 1 < σ := by linarith
  have hσ1le : 1 ≤ σ := le_of_lt hσgt
  -- The real factor `3^{-σ}` lies in `(0,1]`.
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by norm_num) _
  have h3le1 : (3 : ℝ) ^ (-σ) ≤ 1 := by
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 3) (by linarith : -σ ≤ 0)
    simpa using h
  -- Argument alignment with the product inequality.
  have harg : (σ : ℂ) + (t : ℂ) * Complex.I = (σ : ℂ) + Complex.I * (t : ℂ) := by
    rw [mul_comm]
  -- ### The 3-4-1 product inequality at `x = σ - 1`, `y = t`
  have hx : 0 < σ - 1 := by linarith
  have hprod := norm_LFunction_product_chi3_230 (x := σ - 1) hx t
  have hpt : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
  rw [hpt, chi3Dir226_sq] at hprod
  -- ### Split the norm of the product into a product of norms
  have hnorm : ‖DirichletCharacter.LFunctionTrivChar 3 (σ : ℂ) ^ 3 *
        DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ)) ^ 4 *
        DirichletCharacter.LFunctionTrivChar 3 ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖
      = ‖DirichletCharacter.LFunctionTrivChar 3 (σ : ℂ)‖ ^ 3
        * ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * ‖DirichletCharacter.LFunctionTrivChar 3 ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hprod1 : 1 ≤ ‖DirichletCharacter.LFunctionTrivChar 3 (σ : ℂ)‖ ^ 3
        * ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * ‖DirichletCharacter.LFunctionTrivChar 3 ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
    rw [← hnorm]
    exact hprod
  -- ### First slot: `‖L₀(σ)‖ ≤ 2/w`
  have hA : ‖DirichletCharacter.LFunctionTrivChar 3 (σ : ℂ)‖ ≤ 2 / w := by
    have hσne : (σ : ℂ) ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    rw [LFunctionTrivChar_three_eq230 hσne]
    have hζ : ‖riemannZeta (σ : ℂ)‖ ≤ 1 + 1 / (σ - 1) :=
      norm_riemannZeta_le_of_one_lt_re (by simpa using hσgt)
    have hfac : ‖(1 : ℂ) - (3 : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 := by
      have h3eq : (3 : ℂ) ^ (-(σ : ℂ)) = (((3 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        have hcast : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
        rw [hcast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3) (-σ)]
      have hsub : (1 : ℂ) - (3 : ℂ) ^ (-(σ : ℂ))
          = (((1 : ℝ) - (3 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [h3eq, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - (3 : ℝ) ^ (-σ))]
      linarith [h3pos]
    calc ‖((1 : ℂ) - (3 : ℂ) ^ (-(σ : ℂ))) * riemannZeta (σ : ℂ)‖
        = ‖(1 : ℂ) - (3 : ℂ) ^ (-(σ : ℂ))‖ * ‖riemannZeta (σ : ℂ)‖ := norm_mul _ _
      _ ≤ 1 * (1 + 1 / (σ - 1)) :=
          mul_le_mul hfac hζ (norm_nonneg _) (by norm_num)
      _ ≤ 2 / w := by
          have h1w : (1 : ℝ) ≤ 1 / w := one_le_one_div hwpos hwle
          have hinv : 1 / (σ - 1) ≤ 1 / w :=
            one_div_le_one_div_of_le hwpos (by linarith)
          have h2w : (2 : ℝ) / w = 1 / w + 1 / w := by ring
          rw [one_mul, h2w]
          linarith
  -- ### Third slot: `‖L₀(σ+2it)‖ ≤ 12·ℓ`
  have hC : ‖DirichletCharacter.LFunctionTrivChar 3 ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖
      ≤ 12 * ℓ := by
    have hsne : ((σ : ℂ) + 2 * Complex.I * (t : ℂ)) ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      have ht0 : t = 0 := by linarith
      have h20 : (2 : ℝ) ≤ 0 := by simpa [ht0] using ht
      linarith
    rw [LFunctionTrivChar_three_eq230 hsne]
    have hζ : ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ ≤ 6 * ℓ := by
      rw [hℓdef]
      exact norm_riemannZeta_add_two_I_le hσ1le hσ2 ht
    have hfac : ‖(1 : ℂ) - (3 : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * (t : ℂ)))‖ ≤ 2 := by
      have hnorm3 : ‖(3 : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * (t : ℂ)))‖ ≤ 1 := by
        have hcast : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
        rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 3)]
        have hre : (-((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re = -σ := by simp
        rw [hre]
        exact h3le1
      calc ‖(1 : ℂ) - (3 : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * (t : ℂ)))‖
          ≤ ‖(1 : ℂ)‖
              + ‖(3 : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * (t : ℂ)))‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    calc ‖((1 : ℂ) - (3 : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * (t : ℂ))))
            * riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖
        = ‖(1 : ℂ) - (3 : ℂ) ^ (-((σ : ℂ) + 2 * Complex.I * (t : ℂ)))‖
            * ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ := norm_mul _ _
      _ ≤ 2 * (6 * ℓ) := mul_le_mul hfac hζ (norm_nonneg _) (by norm_num)
      _ = 12 * ℓ := by ring
  -- ### Assemble the upper bound and solve for `‖L(χ₃)(σ+it)‖⁴`
  have hupper : ‖DirichletCharacter.LFunctionTrivChar 3 (σ : ℂ)‖ ^ 3
        * ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * ‖DirichletCharacter.LFunctionTrivChar 3 ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖
      ≤ (2 / w) ^ 3
        * ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * (12 * ℓ) := by
    apply mul_le_mul _ hC (norm_nonneg _) (by positivity)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 3) le_rfl
      (by positivity) (by positivity)
  have hcomb : 1 ≤ (2 / w) ^ 3
        * ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * (12 * ℓ) := hprod1.trans hupper
  have heq : (2 / w) ^ 3
        * ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * (12 * ℓ)
      = 96 * ℓ
        * ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        / w ^ 3 := by
    field_simp
    ring
  have hle1 : 1 ≤ 96 * ℓ
        * ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        / w ^ 3 := hcomb.trans_eq heq
  have hle2 : w ^ 3 ≤ 96 * ℓ
        * ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 := by
    have h := (le_div_iff₀ (pow_pos hwpos 3)).mp hle1
    simpa using h
  rw [harg, div_le_iff₀ (by positivity : (0 : ℝ) < 96 * ℓ)]
  calc w ^ 3
      ≤ 96 * ℓ
        * ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 := hle2
    _ = ‖DirichletCharacter.LFunction chi3Dir226 ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * (96 * ℓ) := by ring

end ProofGen.Erdos479
