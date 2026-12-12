module

public import ProofGen.Erdos479.Phase177SharpWidth
public import ProofGen.Erdos479.Phase152GammaDecay
public import ProofGen.Erdos479.Phase155Interp12
public import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv

/-!
# Erdős Problem 479: Phase 182 — bounds for the logarithmic derivative of `ζ`

## Goal and outcome

Goal: bounds for `‖ζ'/ζ‖` needed by the circle-Cauchy zero-isolation argument of
Wall 1.

Outcome: **tier B** (right half + exact functional equation + circle assembly
under one named left-half input; `Γ'/Γ` bounded crudely and `Re ≤ 0` closed
unconditionally).

* **(i) Right half, proved.** `exists_norm_logDeriv_zeta_le_right`:
  `∃ C, 0 ≤ C ∧ ∀ w, 1 < Re w → ‖ζ'/ζ w‖ ≤ 1/(Re w - 1) + C`, together with the
  real-axis form `exists_neg_logDeriv_zeta_le_right`. Proof: for `Re w > 1` the
  von Mangoldt L-series identity `L ↗Λ w = -ζ'/ζ w` and the triangle
  inequality give `‖ζ'/ζ w‖ ≤ Σ Λ(n) n^{-Re w}`; the latter is
  `Re(-ζ'/ζ)` at the real point `Re w`, which is bounded by `1/(σ-1)+C₁`
  (`exists_neg_logDeriv_zeta_le`, Phase 177) for `σ ≤ 3/2` and by monotonicity
  plus the same bound at `σ = 3/2` above.
* **(ii) Functional equation, proved exactly.**
  `logDeriv_riemannZeta_eq_one_sub_form`:
  for `s` not an integer with `ζ s ≠ 0`,
  `ζ'/ζ s = -ζ'/ζ (1-s) + log(2π) - Γ'/Γ s - (logDeriv of cos(π·/2)) s`,
  obtained from Mathlib's `logDeriv_riemannZeta_one_sub` and
  `logDeriv_cos_pi_div_two` (`Γ'/Γ = digamma`, definitional).
* **(iii) `Γ'/Γ`, crude bound proved.** Mathlib has no asymptotic (or even
  upper) bound for `digamma` in a strip; the bound here is polynomial. The
  ingredients are the Phase 152 Γ-decay upper bound, Euler's reflection
  formula `Γ z · Γ (1 - z) = π/sin(πz)` for the lower bound, and Cauchy's
  derivative estimate: `exists_norm_digamma_le` proves
  `‖Γ'/Γ s‖ ≤ C·(|Im s|+2)^9` for `1/4 ≤ Re s ≤ 2`, `|Im s| ≥ 2`, and
  `exists_norm_digamma_le_of_mem` extends it to `-1 ≤ Re s ≤ 2` by the
  recurrence. The exponent `9` is far from sharp.
* **(iv) Left half and circle assembly.**
  `exists_norm_logDeriv_zeta_le_left_of_re_lt_zero` proves unconditionally on
  `-1 ≤ Re w < 0`, `|Im w| ≥ 2`:
  `‖ζ'/ζ w‖ ≤ A·(|Im w|+2)^9 + A/(-Re w)` (functional equation, right-half
  bound at `1-w`, `Γ'/Γ` bound at `w`, and `‖tan‖ ≤ 4`). The remaining range
  `0 ≤ Re ≤ 1` is the named input `LeftLogDerivHyp182 c K` (log growth,
  off the zeros). The assembly `norm_logDeriv_zeta_le_circle182` bounds
  `‖ζ'/ζ w‖` on a circle `‖w-s‖ = R` contained in `Re ≥ 1/2 - c`, `|Im| ≥ 2`
  by `max (K·log(|Im s|+R+2)) (1/(Re w - 1) + C)`; the specialized
  `norm_logDeriv_zeta_le_circle_left182`/`_right182` handle circles entirely
  left of `1` / entirely right of `1`, and
  `norm_logDeriv_zeta_le_sum_div_dist182` factors out the zeros on the circle,
  producing the principal-part term `∑ m/‖w - ρ‖` (`1/dist`).

## Mathlib inventory (exact names, checked in this checkout)

* `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div {s : ℂ}
  (hs : 1 < s.re) : L (fun n => ↑(Λ n)) s = -deriv riemannZeta s / riemannZeta s`
  (`Mathlib/NumberTheory/LSeries/Dirichlet.lean:439`);
  `ArithmeticFunction.LSeriesSummable_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
  LSeriesSummable ↗Λ s` (same file:384).
* `LSeries.norm_term_eq (f : ℕ → ℂ) (s : ℂ) (n : ℕ) :
  ‖term f s n‖ = if n = 0 then 0 else ‖f n‖ / n ^ s.re`
  (`Mathlib/NumberTheory/LSeries/Basic.lean:114`);
  `norm_tsum_le_tsum_norm {f : ι → E} (hf : Summable fun i => ‖f i‖) :
  ‖∑' i, f i‖ ≤ ∑' i, ‖f i‖`
  (`Mathlib/Analysis/Normed/Group/InfiniteSum.lean:155`);
  `Summable.norm` (`Mathlib/Analysis/Normed/Module/FiniteDimension.lean:628`,
  needs finite dimension over `ℝ`; `ℂ` qualifies);
  `Complex.re_tsum (h : Summable f) : (∑' a, f a).re = ∑' a, (f a).re`
  (`Mathlib/Analysis/Complex/Basic.lean:605`).
* `logDeriv_riemannZeta_one_sub {s : ℂ} (hs : ∀ n : ℤ, s ≠ n)
  (hz : riemannZeta s ≠ 0) : logDeriv riemannZeta s =
  -logDeriv riemannZeta (1 - s) + log (2 * π) - digamma s + π / 2 * tan (π * s / 2)`
  (`Mathlib/NumberTheory/LSeries/RiemannZetaLogDeriv.lean:35`).
* `Complex.digamma : ℂ → ℂ := logDeriv Gamma`, `Complex.digamma_def`
  (`Mathlib/Analysis/SpecialFunctions/Gamma/Digamma.lean:48,50`). No norm bound,
  no integral representation (its `## TODO` at line 38 asks for Gauss'
  integral representation); `Complex.Gamma_mul_Gamma_one_sub (z : ℂ) :
  Gamma z * Gamma (1 - z) = π / sin (π * z)` (`Gamma/Beta.lean:398`) is the only
  tool for lower bounds on `‖Γ‖`.
* `Complex.hasDerivAt_tan {x : ℂ} (h : cos x ≠ 0) : HasDerivAt tan (1 / cos x ^ 2) x`
  (`Mathlib/Analysis/SpecialFunctions/Trigonometric/ComplexDeriv.lean:34`);
  `Complex.logDeriv_cos : logDeriv Complex.cos = -Complex.tan`
  (`Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean:760`);
  `Complex.tan_eq_sin_div_cos` (`Analysis/Complex/Trigonometric.lean:413`).

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

/-! ## Part (i): the logarithmic derivative on `Re w > 1` -/

/-- The von Mangoldt L-series term at a real point `σ` is the real number
`Λ n · n^{-σ}` (junk `0` at `n = 0`). -/
theorem term_vonMangoldt_ofReal_eq (σ : ℝ) (n : ℕ) :
    LSeries.term (fun n => (Λ n : ℂ)) ((σ : ℝ) : ℂ) n
      = (((Λ n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero]
    simp
  · rw [LSeries.term_of_ne_zero hn]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show (n : ℂ) ^ ((σ : ℝ) : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow (le_of_lt hn0)]
      norm_num]
    rw [← Complex.ofReal_div]
    congr 1
    rw [Real.rpow_neg (le_of_lt hn0), div_eq_mul_inv]

/-- The norm of the von Mangoldt L-series term: `‖Λ n / n^w‖ = Λ n · n^{-Re w}`. -/
theorem norm_term_vonMangoldt_eq (w : ℂ) (n : ℕ) :
    ‖LSeries.term (fun n => (Λ n : ℂ)) w n‖ = (Λ n : ℝ) * (n : ℝ) ^ (-w.re) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · rw [hn, show (Λ 0 : ℝ) = 0 by simp]
    simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnorm : ‖(Λ n : ℂ)‖ = Λ n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hnorm, div_eq_mul_inv, ← Real.rpow_neg hn0.le]

/-- Summability of the real von Mangoldt series in the half-plane `σ > 1`. -/
theorem summable_vonMangoldt_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n => (Λ n : ℝ) * (n : ℝ) ^ (-σ)) := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((σ : ℝ) : ℂ))
    (by simpa using hσ)).norm
  refine h.congr (fun n => ?_)
  rw [norm_term_vonMangoldt_eq]
  simp

/-- At a real point `σ > 1`, the von Mangoldt series is the real part of `-ζ'/ζ`. -/
theorem tsum_vonMangoldt_rpow_eq_re_neg_logDeriv {σ : ℝ} (hσ : 1 < σ) :
    (∑' n, (Λ n : ℝ) * (n : ℝ) ^ (-σ))
      = (-logDeriv riemannZeta ((σ : ℝ) : ℂ)).re := by
  have hL : LSeries (fun n => (Λ n : ℂ)) ((σ : ℝ) : ℂ)
      = -logDeriv riemannZeta ((σ : ℝ) : ℂ) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hσ),
      logDeriv_apply, neg_div]
  have hsummC : Summable (fun n => LSeries.term (fun n => (Λ n : ℂ)) ((σ : ℝ) : ℂ) n) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ)
  rw [← hL, LSeries, Complex.re_tsum hsummC]
  exact tsum_congr fun n => by
    rw [term_vonMangoldt_ofReal_eq]
    simp

/-- Monotonicity in `σ` of the real von Mangoldt series (nonnegative terms). -/
theorem tsum_vonMangoldt_rpow_antitone {σ σ' : ℝ} (hσ : 1 < σ) (h : σ ≤ σ') :
    (∑' n, (Λ n : ℝ) * (n : ℝ) ^ (-σ')) ≤ ∑' n, (Λ n : ℝ) * (n : ℝ) ^ (-σ) := by
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_vonMangoldt_rpow (hσ.trans_le h))
    (summable_vonMangoldt_rpow hσ)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg h))
      ArithmeticFunction.vonMangoldt_nonneg

/-- **The `σ`-term bound, all `σ > 1`:** there is `C ≥ 0` with
`Re(-ζ'/ζ)(σ) ≤ 1/(σ-1) + C` for every real `σ > 1`. -/
theorem exists_neg_logDeriv_zeta_le_right :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ →
      (-logDeriv riemannZeta ((σ : ℝ) : ℂ)).re ≤ 1 / (σ - 1) + C := by
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_neg_logDeriv_zeta_le
  refine ⟨2 + C₁, by linarith, fun σ hσ => ?_⟩
  have hC₁'' : ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-logDeriv riemannZeta ((σ : ℝ) : ℂ)).re ≤ 1 / (σ - 1) + C₁ := by
    intro σ h1 h2
    have h := hC₁' σ h1 h2
    rwa [show (-logDeriv riemannZeta ((σ : ℝ) : ℂ)).re
      = (-(deriv riemannZeta ((σ : ℝ) : ℂ) / riemannZeta ((σ : ℝ) : ℂ))).re from rfl]
  have hS : (∑' n, (Λ n : ℝ) * (n : ℝ) ^ (-σ))
      = (-logDeriv riemannZeta ((σ : ℝ) : ℂ)).re := tsum_vonMangoldt_rpow_eq_re_neg_logDeriv hσ
  rw [hS.symm]
  rcases le_or_gt σ (3 / 2) with hle | hgt
  · have h := hC₁'' σ hσ hle
    linarith
  · have hmono : (∑' n, (Λ n : ℝ) * (n : ℝ) ^ (-σ))
        ≤ ∑' n, (Λ n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
      tsum_vonMangoldt_rpow_antitone (by norm_num) hgt.le
    have h32 : (∑' n, (Λ n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)))
        = (-logDeriv riemannZeta (((3 / 2 : ℝ)) : ℂ)).re :=
      tsum_vonMangoldt_rpow_eq_re_neg_logDeriv (by norm_num)
    have h32' : (-logDeriv riemannZeta (((3 / 2 : ℝ)) : ℂ)).re ≤ 1 / (3 / 2 - 1) + C₁ :=
      hC₁'' (3 / 2) (by norm_num) le_rfl
    have hpos : (0 : ℝ) ≤ 1 / (σ - 1) := by positivity
    linarith

/-- **Log-derivative bound in the right half-plane:** there is `C ≥ 0` with
`‖ζ'/ζ w‖ ≤ 1/(Re w - 1) + C` for all `w` with `1 < Re w`.

Proof: `‖ζ'/ζ w‖ = ‖L ↗Λ w‖ ≤ Σ ‖Λ(n)/n^w‖ = Σ Λ(n) n^{-Re w}
= Re(-ζ'/ζ)(Re w) ≤ 1/(Re w - 1) + C`. -/
theorem exists_norm_logDeriv_zeta_le_right :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 1 < w.re →
      ‖logDeriv riemannZeta w‖ ≤ 1 / (w.re - 1) + C := by
  obtain ⟨C, hC, hC'⟩ := exists_neg_logDeriv_zeta_le_right
  refine ⟨C, hC, fun w hw => ?_⟩
  have hLw : LSeries (fun n => (Λ n : ℂ)) w = -logDeriv riemannZeta w := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw, logDeriv_apply,
      neg_div]
  have hsumm : LSeriesSummable (fun n => (Λ n : ℂ)) w :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hw
  have hnorm : ‖logDeriv riemannZeta w‖ ≤ ∑' n, (Λ n : ℝ) * (n : ℝ) ^ (-w.re) := by
    have h1 : ‖logDeriv riemannZeta w‖ = ‖LSeries (fun n => (Λ n : ℂ)) w‖ := by
      rw [hLw, norm_neg]
    rw [h1, LSeries]
    refine (norm_tsum_le_tsum_norm hsumm.norm).trans_eq ?_
    exact tsum_congr fun n => norm_term_vonMangoldt_eq w n
  have hreal : (∑' n, (Λ n : ℝ) * (n : ℝ) ^ (-w.re))
      = (-logDeriv riemannZeta ((w.re : ℝ) : ℂ)).re :=
    tsum_vonMangoldt_rpow_eq_re_neg_logDeriv hw
  rw [hreal] at hnorm
  exact hnorm.trans (hC' w.re hw)

/-- **Real-axis form:** there is `C ≥ 0` with
`‖ζ'/ζ(σ)‖ ≤ 1/(σ-1) + C` for all real `σ > 1`. -/
theorem exists_norm_logDeriv_zeta_le_right_ofReal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ →
      ‖logDeriv riemannZeta ((σ : ℝ) : ℂ)‖ ≤ 1 / (σ - 1) + C := by
  obtain ⟨C, hC, hC'⟩ := exists_norm_logDeriv_zeta_le_right
  exact ⟨C, hC, fun σ hσ => hC' ((σ : ℝ) : ℂ) (by simpa using hσ)⟩

/-! ## Part (ii): the functional equation for the logarithmic derivative -/

/-- `logDeriv` of `cos(π z / 2)` is `-(π/2)·tan(π z / 2)`. -/
theorem logDeriv_cos_pi_div_two (s : ℂ) :
    logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s
      = -((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2) := by
  have hg : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) s := by
    simpa using ((hasDerivAt_id s).const_mul ((Real.pi : ℂ))).div_const 2
  have h := logDeriv_comp (f := Complex.cos) (g := fun z : ℂ => (Real.pi : ℂ) * z / 2)
    (x := s) Complex.differentiable_cos.differentiableAt hg.differentiableAt
  change logDeriv (Complex.cos ∘ fun z : ℂ => (Real.pi : ℂ) * z / 2) s
    = -((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2)
  rw [h, hg.deriv, Complex.logDeriv_cos]
  simp only [Pi.neg_apply]
  ring

/-- **Functional equation for `ζ'/ζ`, `Γ`-form.** For `s` not an integer with
`ζ s ≠ 0`,
`ζ'/ζ s = -ζ'/ζ (1-s) + log(2π) - Γ'/Γ s - (logDeriv of cos(π·/2)) s`,
where `Γ'/Γ = digamma` and the last term is `(π/2)·tan(π s/2)`.
This is Mathlib's `logDeriv_riemannZeta_one_sub` with `digamma` and `tan`
spelled as logarithmic derivatives. -/
theorem logDeriv_riemannZeta_eq_one_sub_form {s : ℂ} (hs : ∀ n : ℤ, s ≠ n)
    (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s
      = -logDeriv riemannZeta (1 - s) + Complex.log (2 * (Real.pi : ℂ))
        - Complex.digamma s
        - logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
  have h := logDeriv_riemannZeta_one_sub hs hz
  rw [logDeriv_cos_pi_div_two]
  simpa [Complex.digamma_def] using h

/-! ## Part (iii): a crude bound for `Γ'/Γ = digamma`

Mathlib has no asymptotics for `digamma`. The bound below is derived from the
Phase 152 Γ-decay upper bound, Euler's reflection formula
`Γ z · Γ (1 - z) = π / sin (π z)` for the lower bound, and Cauchy's
derivative estimate. The exponent `8` is far from sharp; only polynomial
growth is claimed. -/

/-- `‖sin z‖ ≤ exp |Im z|`. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hdef : Complex.sin z
      = (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 := rfl
  rw [hdef, norm_div, norm_mul, Complex.norm_I, mul_one]
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]
    simp
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]
    simp
  have htri : ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖
      ≤ Real.exp z.im + Real.exp (-z.im) := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [h1, h2]
  have hsum : Real.exp z.im + Real.exp (-z.im) ≤ 2 * Real.exp |z.im| := by
    have hle1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
    have hle2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
    linarith
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- `exp |Im z| / 4 ≤ ‖cos z‖` for `|Im z| ≥ 1`. -/
theorem exp_div_four_le_norm_cos {z : ℂ} (hz : 1 ≤ |z.im|) :
    Real.exp |z.im| / 4 ≤ ‖Complex.cos z‖ := by
  have hdef : Complex.cos z = (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := rfl
  have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  rw [hdef, norm_div]
  norm_num only [Complex.norm_two]
  rcases le_or_gt 0 z.im with hy | hy
  · have habs : |z.im| = z.im := abs_of_nonneg hy
    have htri : Real.exp z.im - Real.exp (-z.im)
        ≤ ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ := by
      have h := norm_sub_le (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I))
        (Complex.exp (z * Complex.I))
      have h' : ‖Complex.exp (-z * Complex.I)‖
          ≤ ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖
            + ‖Complex.exp (z * Complex.I)‖ := by
        calc ‖Complex.exp (-z * Complex.I)‖
            = ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I))
                - Complex.exp (z * Complex.I)‖ := by ring_nf
          _ ≤ _ := h
      rw [h1, h2] at h'
      linarith
    have hexp : Real.exp z.im / 2 ≤ Real.exp z.im - Real.exp (-z.im) := by
      have hexp2 : (2 : ℝ) ≤ Real.exp (2 * z.im) := by
        have hlog2 : Real.log 2 < 1 := by
          have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
          linarith
        have h := Real.exp_le_exp.mpr (show Real.log 2 ≤ 2 * z.im by nlinarith)
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
      have hEq : Real.exp z.im = Real.exp (-z.im) * Real.exp (2 * z.im) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hle : Real.exp (-z.im) ≤ Real.exp z.im / 2 := by
        rw [hEq, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.exp_pos (-z.im)]
      linarith
    rw [habs]
    calc Real.exp z.im / 4 = (Real.exp z.im / 2) / 2 := by ring
      _ ≤ (Real.exp z.im - Real.exp (-z.im)) / 2 := by linarith
      _ ≤ _ := by linarith
  · have habs : |z.im| = -z.im := abs_of_neg hy
    have htri : Real.exp (-z.im) - Real.exp z.im
        ≤ ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ := by
      have h := norm_sub_le (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I))
        (Complex.exp (-z * Complex.I))
      have h' : ‖Complex.exp (z * Complex.I)‖
          ≤ ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖
            + ‖Complex.exp (-z * Complex.I)‖ := by
        calc ‖Complex.exp (z * Complex.I)‖
            = ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I))
                - Complex.exp (-z * Complex.I)‖ := by ring_nf
          _ ≤ _ := h
      rw [h1, h2] at h'
      linarith
    have hexp : Real.exp (-z.im) / 2 ≤ Real.exp (-z.im) - Real.exp z.im := by
      have hexp2 : (2 : ℝ) ≤ Real.exp (-2 * z.im) := by
        have hlog2 : Real.log 2 < 1 := by
          have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
          linarith
        have h := Real.exp_le_exp.mpr (show Real.log 2 ≤ -2 * z.im by nlinarith)
        rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
      have hEq : Real.exp (-z.im) = Real.exp z.im * Real.exp (-2 * z.im) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hle : Real.exp z.im ≤ Real.exp (-z.im) / 2 := by
        rw [hEq, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.exp_pos z.im]
      linarith
    rw [habs]
    calc Real.exp (-z.im) / 4 = (Real.exp (-z.im) / 2) / 2 := by ring
      _ ≤ (Real.exp (-z.im) - Real.exp z.im) / 2 := by linarith
      _ ≤ _ := by linarith

/-- `‖tan z‖ ≤ 4` for `|Im z| ≥ 1`. -/
theorem norm_tan_le_four {z : ℂ} (hz : 1 ≤ |z.im|) : ‖Complex.tan z‖ ≤ 4 := by
  rw [Complex.tan_eq_sin_div_cos]
  have hcos : Real.exp |z.im| / 4 ≤ ‖Complex.cos z‖ := exp_div_four_le_norm_cos hz
  have hcospos : (0 : ℝ) < ‖Complex.cos z‖ := lt_of_lt_of_le (by positivity) hcos
  rw [norm_div]
  calc ‖Complex.sin z‖ / ‖Complex.cos z‖
      ≤ Real.exp |z.im| / (Real.exp |z.im| / 4) := by
        gcongr
        exact norm_sin_le_exp_abs_im z
    _ = 4 := by
        rw [div_div_eq_mul_div]
        field_simp

/-- **Upper bound for `‖Γ‖` on `-1 ≤ Re ≤ 2`, `|Im| ≥ 1`:** the Phase 152 sharp
decay, extended to `Re ∈ [-1, 1/4]` by the shift identities
`Γ(z) = Γ(z+1)/z` and `Γ(z) = Γ(z+2)/((z+1)z)`, where the denominator has norm
`≥ 1` because `|Im| ≥ 1`. -/
theorem exists_norm_Gamma_le_poly_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖Complex.Gamma s‖
        ≤ C * (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|) := by
  refine ⟨4 * Real.exp 3, by positivity, fun s h1 h2 ht => ?_⟩
  have hnorm1 : (1 : ℝ) ≤ ‖s‖ := le_trans ht (Complex.abs_im_le_norm s)
  rcases le_or_gt (1 / 4) s.re with hq | hq
  · exact norm_Gamma_le_sharp_decay hq h2
  · rcases le_or_gt 0 s.re with h0 | h0
    · have hs0 : s ≠ 0 := by
        intro h
        rw [h] at ht
        simp at ht
        linarith
      have hshift : Complex.Gamma s = Complex.Gamma (s + 1) / s := by
        rw [Complex.Gamma_add_one s hs0]
        field_simp
      have hbound : ‖Complex.Gamma (s + 1)‖
          ≤ (4 * Real.exp 3) * (|s.im| + 2) ^ 4
            * Real.exp (-(Real.pi / 2) * |s.im|) := by
        have h := norm_Gamma_le_sharp_decay (s := s + 1)
          (by rw [Complex.add_re]; norm_num; linarith)
          (by rw [Complex.add_re]; norm_num; linarith)
        simpa using h
      rw [hshift, norm_div]
      calc ‖Complex.Gamma (s + 1)‖ / ‖s‖ ≤ ‖Complex.Gamma (s + 1)‖ / 1 := by gcongr
        _ = ‖Complex.Gamma (s + 1)‖ := by rw [div_one]
        _ ≤ _ := hbound
    · have hs0 : s ≠ 0 := by
        intro h
        rw [h] at ht
        simp at ht
        linarith
      have hs1 : s + 1 ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        simp at him
        rw [him] at ht
        norm_num at ht
      have hshift : Complex.Gamma s = Complex.Gamma (s + 2) / ((s + 1) * s) := by
        have h2 := Complex.Gamma_add_one (s + 1) hs1
        have h1 := Complex.Gamma_add_one s hs0
        have h2' : Complex.Gamma (s + 2) = (s + 1) * Complex.Gamma (s + 1) := by
          rw [show s + 1 + 1 = s + 2 by ring] at h2
          exact h2
        rw [h1] at h2'
        rw [h2']
        field_simp
      have hbound : ‖Complex.Gamma (s + 2)‖
          ≤ (4 * Real.exp 3) * (|s.im| + 2) ^ 4
            * Real.exp (-(Real.pi / 2) * |s.im|) := by
        have h := norm_Gamma_le_sharp_decay (s := s + 2)
          (by rw [Complex.add_re]; norm_num; linarith)
          (by rw [Complex.add_re]; norm_num; linarith)
        simpa using h
      have hprod : (1 : ℝ) ≤ ‖s + 1‖ * ‖s‖ := by
        have h1' : (1 : ℝ) ≤ ‖s + 1‖ := by
          refine le_trans ?_ (Complex.abs_im_le_norm (s + 1))
          simp only [Complex.add_im, Complex.one_im, add_zero]
          exact ht
        nlinarith [norm_nonneg (s + 1), norm_nonneg s]
      rw [hshift, norm_div, norm_mul]
      calc ‖Complex.Gamma (s + 2)‖ / (‖s + 1‖ * ‖s‖)
          ≤ ‖Complex.Gamma (s + 2)‖ / 1 := by gcongr
        _ = ‖Complex.Gamma (s + 2)‖ := by rw [div_one]
        _ ≤ _ := hbound

/-- **Lower bound for `‖Γ‖` on `1/4 ≤ Re ≤ 2`, `|Im| ≥ 2`:** from Euler's
reflection formula `Γ z · Γ (1 - z) = π / sin (π z)`, the upper bound
`exists_norm_Gamma_le_poly_exp` at `1 - z`, and `‖sin (π z)‖ ≤ exp (π |Im z|)`.
The exponential rate matches the upper bound, so the quotient is polynomial. -/
theorem exists_norm_Gamma_ge_poly_exp :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      c / (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|) ≤ ‖Complex.Gamma s‖ := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_Gamma_le_poly_exp
  refine ⟨Real.pi / C, by positivity, fun s h1 h2 ht => ?_⟩
  have h1s1 : -1 ≤ (1 - s).re := by simp; linarith
  have h1s2 : (1 - s).re ≤ 2 := by simp; linarith
  have h1st : 1 ≤ |(1 - s).im| := by
    have h : (1 - s).im = -s.im := by simp
    rw [h, abs_neg]
    linarith
  have hΓ1 : ‖Complex.Gamma (1 - s)‖
      ≤ C * (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|) := by
    have h := hC (1 - s) h1s1 h1s2 h1st
    rwa [show (1 - s).im = -s.im by simp, abs_neg] at h
  have hsin : ‖Complex.sin (Real.pi * s)‖ ≤ Real.exp (Real.pi * |s.im|) := by
    have h := norm_sin_le_exp_abs_im (Real.pi * s)
    rwa [show (Real.pi * s).im = Real.pi * s.im by simp, abs_mul,
      abs_of_pos Real.pi_pos] at h
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  have hΓs0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hΓ1s0 : Complex.Gamma (1 - s) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have him := congrArg Complex.im hm
    simp at him
    rw [him] at ht
    norm_num at ht
  have hsin0 : Complex.sin (Real.pi * s) ≠ 0 := by
    intro h
    have hπ : (Real.pi : ℂ) / Complex.sin (Real.pi * s) = 0 := by rw [h]; simp
    rw [← hrefl] at hπ
    exact (mul_ne_zero hΓs0 hΓ1s0) hπ
  have hsinpos : 0 < ‖Complex.sin (Real.pi * s)‖ := norm_pos_iff.mpr hsin0
  have hΓ1pos : 0 < ‖Complex.Gamma (1 - s)‖ := norm_pos_iff.mpr hΓ1s0
  have hnorm : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖
      = Real.pi / ‖Complex.sin (Real.pi * s)‖ := by
    have h := congrArg norm hrefl
    rw [norm_mul, norm_div] at h
    rw [h]
    rw [show ‖(Real.pi : ℂ)‖ = Real.pi by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
  have hden : ‖Complex.sin (Real.pi * s)‖ * ‖Complex.Gamma (1 - s)‖
      ≤ Real.exp (Real.pi * |s.im|)
        * (C * (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|)) :=
    mul_le_mul hsin hΓ1 hΓ1pos.le (Real.exp_pos _).le
  have hstep : Real.pi / (Real.exp (Real.pi * |s.im|)
      * (C * (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|)))
      ≤ ‖Complex.Gamma s‖ := by
    have h1 : Real.pi / (Real.exp (Real.pi * |s.im|)
        * (C * (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|)))
        ≤ Real.pi / (‖Complex.sin (Real.pi * s)‖ * ‖Complex.Gamma (1 - s)‖) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hsinpos hΓ1pos) hden
    have h2 : Real.pi / (‖Complex.sin (Real.pi * s)‖ * ‖Complex.Gamma (1 - s)‖)
        = ‖Complex.Gamma s‖ := by
      rw [← div_div, ← hnorm]
      field_simp
    exact h1.trans_eq h2
  refine hstep.trans_eq' ?_
  have hden2 : Real.exp (Real.pi * |s.im|)
      * (C * (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|))
      = C * (|s.im| + 2) ^ 4 * Real.exp (Real.pi / 2 * |s.im|) := by
    have hexp : Real.exp (Real.pi * |s.im|) * Real.exp (-(Real.pi / 2) * |s.im|)
        = Real.exp (Real.pi / 2 * |s.im|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (Real.pi * |s.im|)
          * (C * (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|))
        = C * (|s.im| + 2) ^ 4
          * (Real.exp (Real.pi * |s.im|) * Real.exp (-(Real.pi / 2) * |s.im|)) := by ring
      _ = C * (|s.im| + 2) ^ 4 * Real.exp (Real.pi / 2 * |s.im|) := by rw [hexp]
  rw [hden2]
  rw [show Real.exp (-(Real.pi / 2) * |s.im|) = (Real.exp (Real.pi / 2 * |s.im|))⁻¹ by
    rw [← Real.exp_neg]
    congr 1
    ring]
  field_simp

/-- **Extended upper bound for `‖Γ‖` on `-1 ≤ Re ≤ 9/4`, `|Im| ≥ 1`:** the
`Re ≤ 2` bound weakened to exponent `5`, and for `2 < Re ≤ 9/4` the shift
`Γ(z) = (z-1)·Γ(z-1)` with `Re(z-1) ∈ (1, 5/4]`. -/
theorem exists_norm_Gamma_le_poly_exp' :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 9 / 4 → 1 ≤ |s.im| →
      ‖Complex.Gamma s‖
        ≤ C * (|s.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * |s.im|) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_Gamma_le_poly_exp
  refine ⟨C, hCpos, fun s h1 h2 ht => ?_⟩
  have hp1 : (1 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
  have hp4 : (|s.im| + 2) ^ 4 ≤ (|s.im| + 2) ^ 5 := by
    calc (|s.im| + 2) ^ 4 = (|s.im| + 2) ^ 4 * 1 := by ring
      _ ≤ (|s.im| + 2) ^ 4 * (|s.im| + 2) :=
          mul_le_mul_of_nonneg_left hp1 (by positivity)
      _ = (|s.im| + 2) ^ 5 := by ring
  by_cases h2' : s.re ≤ 2
  · have h := hC s h1 h2' ht
    calc ‖Complex.Gamma s‖
        ≤ C * (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|) := h
      _ ≤ C * (|s.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * |s.im|) := by
          have hE : (0 : ℝ) ≤ Real.exp (-(Real.pi / 2) * |s.im|) := (Real.exp_pos _).le
          nlinarith [mul_le_mul_of_nonneg_right hp4 hE, hCpos.le]
  · push Not at h2'
    have hshift : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
      have hne : s - 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have h := Complex.Gamma_add_one (s - 1) hne
      rwa [show s - 1 + 1 = s by ring] at h
    have h := hC (s - 1) (by rw [Complex.sub_re]; norm_num; linarith)
      (by rw [Complex.sub_re]; norm_num; linarith)
      (by rw [show (s - 1).im = s.im by simp]; linarith [abs_nonneg s.im])
    have hnorm : ‖s - 1‖ ≤ |s.im| + 2 := by
      have h2' : |s.re - 1| ≤ 5 / 4 := by
        rw [abs_le]
        constructor <;> linarith
      have heq : s - 1 = (((s.re - 1 : ℝ)) : ℂ) + ((s.im : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.re_add_im (s - 1)]
        simp
      rw [heq]
      have h3 := norm_add_le (((s.re - 1 : ℝ)) : ℂ) (((s.im : ℝ) : ℂ) * Complex.I)
      rw [Complex.norm_real, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at h3
      linarith [abs_nonneg s.im]
    calc ‖Complex.Gamma s‖ = ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖ := by rw [hshift, norm_mul]
      _ ≤ (|s.im| + 2) * (C * (|s.im| + 2) ^ 4
            * Real.exp (-(Real.pi / 2) * |s.im|)) := by
          have him : |(s - 1).im| = |s.im| := by simp
          rw [him] at h
          gcongr
      _ = C * (|s.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * |s.im|) := by ring

/-- **Derivative bound for `Γ` on `1/4 ≤ Re ≤ 2`, `|Im| ≥ 2`:** Cauchy's estimate
on the circle of radius `1/8` (the disc stays in `Re > 0`, hence pole-free),
with the extended upper bound `exists_norm_Gamma_le_poly_exp'` on the sphere. -/
theorem exists_norm_deriv_Gamma_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖deriv Complex.Gamma s‖
        ≤ C * (|s.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * |s.im|) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_Gamma_le_poly_exp'
  refine ⟨8 * (32 * C) * Real.exp (Real.pi / 16), by positivity, fun s h1 h2 ht => ?_⟩
  have hR : (0 : ℝ) < 1 / 8 := by norm_num
  have hd : DiffContOnCl ℂ Complex.Gamma (Metric.ball s (1 / 8)) := by
    refine DifferentiableOn.diffContOnCl ?_
    intro z hz
    have hz' : ‖z - s‖ ≤ 1 / 8 := by
      have h := Metric.closure_ball_subset_closedBall hz
      rwa [Metric.mem_closedBall, dist_eq_norm] at h
    have hzre : (0 : ℝ) < z.re := by
      have h := Complex.re_le_norm (s - z)
      rw [Complex.sub_re] at h
      have h' : ‖s - z‖ = ‖z - s‖ := norm_sub_rev s z
      linarith
    exact (Complex.differentiableAt_Gamma z (fun m hm => by
      have hre := congrArg Complex.re hm
      simp at hre
      linarith)).differentiableWithinAt
  have hCbound : ∀ z ∈ Metric.sphere s (1 / 8), ‖Complex.Gamma z‖
      ≤ 32 * C * (|s.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * (|s.im| - 1 / 8)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have h1z : |z.im - s.im| ≤ 1 / 8 := by
      have h := Complex.abs_im_le_norm (z - s)
      rwa [show (z - s).im = z.im - s.im by simp, hz] at h
    have him_le : |z.im| ≤ |s.im| + 1 / 8 := by
      calc |z.im| = |s.im + (z.im - s.im)| := by ring_nf
        _ ≤ |s.im| + |z.im - s.im| := abs_add_le _ _
        _ ≤ |s.im| + 1 / 8 := by linarith
    have him_ge : |s.im| - 1 / 8 ≤ |z.im| := by
      have h3 : |s.im| ≤ |z.im| + |z.im - s.im| := by
        calc |s.im| = |z.im + (s.im - z.im)| := by ring_nf
          _ ≤ |z.im| + |s.im - z.im| := abs_add_le _ _
          _ = |z.im| + |z.im - s.im| := by rw [abs_sub_comm]
      linarith
    have hzt : 1 ≤ |z.im| := by linarith
    have hzre_low : (0 : ℝ) ≤ z.re := by
      have h := Complex.re_le_norm (s - z)
      rw [Complex.sub_re] at h
      have h' : ‖s - z‖ = 1 / 8 := by rw [norm_sub_rev]; exact hz
      linarith
    have hzre_up : z.re ≤ 9 / 4 := by
      have h := Complex.re_le_norm (z - s)
      rw [Complex.sub_re] at h
      linarith
    have hzG := hC z (by linarith) hzre_up hzt
    refine hzG.trans ?_
    have hp : (|z.im| + 2) ^ 5 ≤ (2 * (|s.im| + 2)) ^ 5 := by
      apply pow_le_pow_left₀ (by positivity)
      have h2' : (2 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
      linarith
    have he : Real.exp (-(Real.pi / 2) * |z.im|)
        ≤ Real.exp (-(Real.pi / 2) * (|s.im| - 1 / 8)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [him_ge, Real.pi_pos]
    calc C * (|z.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * |z.im|)
        ≤ C * (2 * (|s.im| + 2)) ^ 5 * Real.exp (-(Real.pi / 2) * (|s.im| - 1 / 8)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hp hCpos.le
          · exact he
          · exact (Real.exp_pos _).le
          · positivity
      _ = 32 * C * (|s.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * (|s.im| - 1 / 8)) := by
          ring
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := Complex.Gamma)
    (c := s) (R := 1 / 8) (C := 32 * C * (|s.im| + 2) ^ 5
      * Real.exp (-(Real.pi / 2) * (|s.im| - 1 / 8))) hR hd hCbound
  calc ‖deriv Complex.Gamma s‖
      ≤ (32 * C * (|s.im| + 2) ^ 5
          * Real.exp (-(Real.pi / 2) * (|s.im| - 1 / 8))) / (1 / 8) := h
    _ = 8 * (32 * C) * (|s.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * |s.im|)
          * Real.exp (Real.pi / 16) := by
        have he : Real.exp (-(Real.pi / 2) * (|s.im| - 1 / 8))
            = Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (Real.pi / 16) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [he]
        field_simp
    _ = (8 * (32 * C) * Real.exp (Real.pi / 16)) * (|s.im| + 2) ^ 5
          * Real.exp (-(Real.pi / 2) * |s.im|) := by ring

/-- **Crude bound for `Γ'/Γ = digamma` on `1/4 ≤ Re ≤ 2`, `|Im| ≥ 2`:**
`‖Γ'/Γ s‖ ≤ C·(|Im s|+2)^9`, from the Cauchy derivative bound and the
reflection lower bound. No sharper bound is available in Mathlib (see the
file header). -/
theorem exists_norm_digamma_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖Complex.digamma s‖ ≤ C * (|s.im| + 2) ^ 9 := by
  obtain ⟨A, hApos, hA⟩ := exists_norm_deriv_Gamma_le
  obtain ⟨c, hcpos, hc⟩ := exists_norm_Gamma_ge_poly_exp
  refine ⟨A / c, by positivity, fun s h1 h2 ht => ?_⟩
  have hΓ0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hΓpos : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr hΓ0
  rw [Complex.digamma_def, logDeriv_apply, norm_div]
  have hdenpos : (0 : ℝ) < c / (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|) := by
    positivity
  have hnumpos : (0 : ℝ) ≤ A * (|s.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * |s.im|) := by
    positivity
  calc ‖deriv Complex.Gamma s‖ / ‖Complex.Gamma s‖
      ≤ (A * (|s.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * |s.im|))
          / ‖Complex.Gamma s‖ :=
        div_le_div_of_nonneg_right (hA s h1 h2 ht) hΓpos.le
    _ ≤ (A * (|s.im| + 2) ^ 5 * Real.exp (-(Real.pi / 2) * |s.im|))
          / (c / (|s.im| + 2) ^ 4 * Real.exp (-(Real.pi / 2) * |s.im|)) :=
        div_le_div_of_nonneg_left hnumpos hdenpos (hc s h1 h2 ht)
    _ = A / c * (|s.im| + 2) ^ 9 := by
        field_simp

/-- **`Γ'/Γ` bound on `-1 ≤ Re ≤ 2`, `|Im| ≥ 2`:** `exists_norm_digamma_le`
extended to `Re ∈ [-1, 1/4]` by the recurrence `ψ(s) = ψ(s+2) - 1/(s+1) - 1/s`
(`Complex.digamma_apply_add_nat` at `n = 2`). -/
theorem exists_norm_digamma_le_of_mem :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖Complex.digamma s‖ ≤ C * (|s.im| + 2) ^ 9 := by
  obtain ⟨A, hApos, hA⟩ := exists_norm_digamma_le
  refine ⟨A + 2, by positivity, fun s h1 h2 ht => ?_⟩
  have hp1 : (1 : ℝ) ≤ (|s.im| + 2) ^ 9 := by
    have h0 : (1 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
    calc (1 : ℝ) = 1 ^ 9 := by norm_num
      _ ≤ (|s.im| + 2) ^ 9 := pow_le_pow_left₀ (by norm_num) h0 9
  rcases le_or_gt (1 / 4) s.re with hq | hq
  · have h := hA s hq h2 ht
    calc ‖Complex.digamma s‖ ≤ A * (|s.im| + 2) ^ 9 := h
      _ ≤ (A + 2) * (|s.im| + 2) ^ 9 := by nlinarith
  · have hs : ∀ m : ℕ, s ≠ -(m : ℂ) := by
      intro m hm
      have him := congrArg Complex.im hm
      simp at him
      rw [him] at ht
      norm_num at ht
    rcases le_or_gt 0 s.re with h0 | h0
    · -- `0 ≤ Re s < 1/4`: `ψ s = ψ (s+1) - 1/s`, and `Re (s+1) ∈ [1, 5/4]`
      have hrec := Complex.digamma_apply_add_nat hs 1
      rw [Finset.sum_range_one] at hrec
      norm_num at hrec
      have hrec' : Complex.digamma s = Complex.digamma (s + 1) - s⁻¹ := by
        rw [hrec]
        ring
      have hA1 := hA (s + 1) (by rw [Complex.add_re]; norm_num; linarith)
        (by rw [Complex.add_re]; norm_num; linarith)
        (by rw [show (s + 1).im = s.im by simp]; linarith [abs_nonneg s.im])
      rw [show (s + 1).im = s.im by simp] at hA1
      have hinv0 : ‖(s⁻¹ : ℂ)‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (le_trans (by linarith : (1 : ℝ) ≤ |s.im|)
          (Complex.abs_im_le_norm s))
      calc ‖Complex.digamma s‖ = ‖Complex.digamma (s + 1) - s⁻¹‖ := by rw [hrec']
        _ ≤ ‖Complex.digamma (s + 1)‖ + ‖s⁻¹‖ := norm_sub_le _ _
        _ ≤ A * (|s.im| + 2) ^ 9 + 1 := by linarith
        _ ≤ (A + 2) * (|s.im| + 2) ^ 9 := by nlinarith
    · -- `-1 ≤ Re s < 0`: `ψ s = ψ (s+2) - 1/(s+1) - 1/s`, and `Re (s+2) ∈ [1, 2]`
      have hrec := Complex.digamma_apply_add_nat hs 2
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hrec
      norm_num at hrec
      have hrec' : Complex.digamma s
          = Complex.digamma (s + 2) - (s + 1)⁻¹ - s⁻¹ := by
        rw [hrec]
        ring
      have hA2 := hA (s + 2) (by rw [Complex.add_re]; norm_num; linarith)
        (by rw [Complex.add_re]; norm_num; linarith)
        (by rw [show (s + 2).im = s.im by simp]; linarith [abs_nonneg s.im])
      rw [show (s + 2).im = s.im by simp] at hA2
      have hinv1 : ‖((s + 1)⁻¹ : ℂ)‖ ≤ 1 := by
        rw [norm_inv]
        have h : (1 : ℝ) ≤ ‖s + 1‖ := by
          have h2' : (1 : ℝ) ≤ |(s + 1).im| := by
            rw [show (s + 1).im = s.im by simp]
            linarith
          exact le_trans h2' (Complex.abs_im_le_norm (s + 1))
        exact inv_le_one_of_one_le₀ h
      have hinv0 : ‖(s⁻¹ : ℂ)‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (le_trans (by linarith : (1 : ℝ) ≤ |s.im|)
          (Complex.abs_im_le_norm s))
      calc ‖Complex.digamma s‖ = ‖Complex.digamma (s + 2) - (s + 1)⁻¹ - s⁻¹‖ := by
            rw [hrec']
        _ ≤ ‖Complex.digamma (s + 2) - (s + 1)⁻¹‖ + ‖s⁻¹‖ := norm_sub_le _ _
        _ ≤ (‖Complex.digamma (s + 2)‖ + ‖(s + 1)⁻¹‖) + ‖s⁻¹‖ := by
            have := norm_sub_le (Complex.digamma (s + 2)) ((s + 1)⁻¹)
            linarith
        _ ≤ A * (|s.im| + 2) ^ 9 + 1 + 1 := by linarith
        _ ≤ (A + 2) * (|s.im| + 2) ^ 9 := by nlinarith

/-- **Log-derivative bound on `-1 ≤ Re w < 0`, `|Im w| ≥ 2`:** from the functional
equation `ζ'/ζ w = -ζ'/ζ (1-w) + log(2π) - ψ w - (logDeriv of cos(π·/2)) w`,
the right-half bound at `1 - w` (`Re(1-w) > 1`), the `Γ'/Γ` bound at `w`, and
`‖tan‖ ≤ 4`. The term `A/(-Re w)` is the explicit right-half principal part
`1/((1-w).re - 1)`. -/
theorem exists_norm_logDeriv_zeta_le_left_of_re_lt_zero :
    ∃ A : ℝ, 0 < A ∧ ∀ w : ℂ, -1 ≤ w.re → w.re < 0 → 2 ≤ |w.im| →
      riemannZeta w ≠ 0 →
      ‖logDeriv riemannZeta w‖ ≤ A * (|w.im| + 2) ^ 9 + A / (-w.re) := by
  obtain ⟨C, hC, hCright⟩ := exists_norm_logDeriv_zeta_le_right
  obtain ⟨C', hC'pos, hDg⟩ := exists_norm_digamma_le_of_mem
  set L : ℝ := ‖Complex.log (2 * (Real.pi : ℂ))‖ with hLdef
  refine ⟨max C' (1 + C + L + 2 * Real.pi), ?_, fun w h1 hw ht hz => ?_⟩
  · exact lt_of_lt_of_le hC'pos (le_max_left _ _)
  · have hs : ∀ n : ℤ, w ≠ n := by
      intro n h
      have him := congrArg Complex.im h
      simp at him
      rw [him] at ht
      norm_num at ht
    have hfe := logDeriv_riemannZeta_eq_one_sub_form hs hz
    have hright : 1 < (1 - w).re := by simp; linarith
    have hR := hCright (1 - w) hright
    have hD := hDg w h1 (by linarith) ht
    have hcos : ‖logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w‖
        ≤ 2 * Real.pi := by
      rw [logDeriv_cos_pi_div_two, norm_mul]
      have htan : ‖Complex.tan ((Real.pi : ℂ) * w / 2)‖ ≤ 4 := by
        apply norm_tan_le_four
        rw [show ((Real.pi : ℂ) * w / 2).im = Real.pi / 2 * w.im by
          simp
          ring]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
        have h2' : (1 : ℝ) ≤ Real.pi / 2 * |w.im| := by
          have h := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ Real.pi / 2)
          nlinarith [h, Real.pi_gt_three]
        exact h2'
      have hpi : ‖((Real.pi : ℂ) / 2)‖ = Real.pi / 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        norm_num
      rw [norm_neg, hpi]
      nlinarith [Real.pi_pos]
    have hre : (1 - w).re - 1 = -w.re := by simp
    rw [hre] at hR
    have hx : (0 : ℝ) < -w.re := by linarith
    have hx1 : -w.re ≤ 1 := by linarith
    have hone : (1 : ℝ) ≤ 1 / (-w.re) := by
      rw [one_div]
      exact (one_le_inv₀ hx).mpr hx1
    have htri : ‖-logDeriv riemannZeta (1 - w) + Complex.log (2 * (Real.pi : ℂ))
          - Complex.digamma w
          - logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w‖
        ≤ ‖logDeriv riemannZeta (1 - w)‖ + ‖Complex.log (2 * (Real.pi : ℂ))‖
          + ‖Complex.digamma w‖
          + ‖logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w‖ := by
      have h4 : ‖-logDeriv riemannZeta (1 - w)‖ = ‖logDeriv riemannZeta (1 - w)‖ :=
        norm_neg _
      have h1' := norm_sub_le (-logDeriv riemannZeta (1 - w)
        + Complex.log (2 * (Real.pi : ℂ)) - Complex.digamma w)
        (logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w)
      have h2' := norm_sub_le (-logDeriv riemannZeta (1 - w)
        + Complex.log (2 * (Real.pi : ℂ))) (Complex.digamma w)
      have h3' := norm_add_le (-logDeriv riemannZeta (1 - w))
        (Complex.log (2 * (Real.pi : ℂ)))
      rw [h4] at h3'
      linarith [norm_nonneg (Complex.digamma w),
        norm_nonneg (logDeriv (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w),
        norm_nonneg (Complex.log (2 * (Real.pi : ℂ)))]
    have hmain : ‖logDeriv riemannZeta w‖
        ≤ (1 / (-w.re) + C) + L + C' * (|w.im| + 2) ^ 9 + 2 * Real.pi := by
      rw [hfe]
      refine htri.trans ?_
      rw [hLdef]
      linarith
    set M : ℝ := max C' (1 + C + L + 2 * Real.pi) with hMdef
    have hM1 : C' ≤ M := le_max_left _ _
    have hM2 : 1 + C + L + 2 * Real.pi ≤ M := le_max_right _ _
    have hstep1 : C' * (|w.im| + 2) ^ 9 ≤ M * (|w.im| + 2) ^ 9 :=
      mul_le_mul_of_nonneg_right hM1 (by positivity)
    have hstep2 : (1 / (-w.re) + C) + L + 2 * Real.pi ≤ M / (-w.re) := by
      have h2' : C + L + 2 * Real.pi ≤ (C + L + 2 * Real.pi) / (-w.re) := by
        rw [le_div_iff₀ hx]
        have h0 : (0 : ℝ) ≤ C + L + 2 * Real.pi := by positivity
        nlinarith
      have h3' : (1 / (-w.re) + C) + L + 2 * Real.pi
          = 1 / (-w.re) + (C + L + 2 * Real.pi) := by ring
      have h4' : 1 / (-w.re) + (C + L + 2 * Real.pi)
          ≤ (1 + C + L + 2 * Real.pi) / (-w.re) := by
        have heq : (1 + C + L + 2 * Real.pi) = 1 + (C + L + 2 * Real.pi) := by ring
        rw [heq, add_div]
        linarith
      rw [h3']
      exact h4'.trans (div_le_div_of_nonneg_right hM2 hx.le)
    nlinarith [hmain, hstep1, hstep2]

/-! ## Part (iv): circle assembly

The circle-Cauchy isolation argument needs a uniform bound for `‖ζ'/ζ‖` on a
circle `‖w - s‖ = R`. The two halves of the file give:

* `Re > 1` (proved): `‖ζ'/ζ w‖ ≤ 1/(Re w - 1) + C`;
* `Re ≤ 0` (proved): polynomial in `|Im w|` and `1/(-Re w)`;
* `0 < Re ≤ 1` (the named input `LeftLogDerivHyp182`): `K·log(|Im w|+2)`.

The assembly `norm_logDeriv_zeta_le_circle182` combines the named left input
with the proved right-half bound; `norm_logDeriv_zeta_le_sum_div_dist182`
factors out the zeros inside the circle, producing the principal-part term
`∑ m/‖w - ρ‖` (`1/dist`). -/

/-- **Named input (Phase 182).** Log growth of `ζ'/ζ` on the left half-strip
`1/2 - c ≤ Re s ≤ 1`, `|Im s| ≥ 2`, away from the zeros of `ζ`:
`‖ζ'/ζ s‖ ≤ K·log(|Im s|+2)`.

This is the remaining Wall-1 input of the circle-Cauchy isolation argument.
The range `Re ≤ 0` is proved unconditionally
(`exists_norm_logDeriv_zeta_le_left_of_re_lt_zero`) and `Re > 1` is proved
(`exists_norm_logDeriv_zeta_le_right`); the missing range is `0 < Re ≤ 1`,
where the functional equation reflects back into the same strip and no
lower bound for `‖1/ζ‖` is available. -/
def LeftLogDerivHyp182 (c K : ℝ) : Prop :=
  ∀ s : ℂ, 2 ≤ |s.im| → 1 / 2 - c ≤ s.re → s.re ≤ 1 →
    riemannZeta s ≠ 0 → ‖logDeriv riemannZeta s‖ ≤ K * Real.log (|s.im| + 2)

/-- A point of the circle of radius `R` around `s` has height at most
`|Im s| + R`. -/
theorem abs_im_le_of_mem_circle182 {s w : ℂ} {R : ℝ} (hw : ‖w - s‖ = R) :
    |w.im| ≤ |s.im| + R := by
  have h := Complex.abs_im_le_norm (w - s)
  have him : (w - s).im = w.im - s.im := by simp
  rw [him, hw] at h
  calc |w.im| = |s.im + (w.im - s.im)| := by ring_nf
    _ ≤ |s.im| + |w.im - s.im| := abs_add_le _ _
    _ ≤ |s.im| + R := by linarith

/-- On a circle entirely in the left half-strip, the named input gives the
uniform bound `K·log(|Im s| + R + 2)`. -/
theorem norm_logDeriv_zeta_le_circle_left182 {c K : ℝ} (hleft : LeftLogDerivHyp182 c K)
    (hK : 0 ≤ K) {s : ℂ} {R : ℝ}
    (hlo : ∀ w : ℂ, ‖w - s‖ = R → 1 / 2 - c ≤ w.re)
    (hhi : ∀ w : ℂ, ‖w - s‖ = R → w.re ≤ 1)
    (hIm : ∀ w : ℂ, ‖w - s‖ = R → 2 ≤ |w.im|) :
    ∀ w : ℂ, ‖w - s‖ = R → riemannZeta w ≠ 0 →
      ‖logDeriv riemannZeta w‖ ≤ K * Real.log (|s.im| + R + 2) := by
  intro w hw hz
  refine (hleft w (hIm w hw) (hlo w hw) (hhi w hw) hz).trans ?_
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.log_le_log (by positivity)
  linarith [abs_im_le_of_mem_circle182 hw]

/-- On a circle entirely to the right of `Re = 1`, the proved right-half bound
gives the uniform bound `1/(Re s - R - 1) + C`. -/
theorem norm_logDeriv_zeta_le_circle_right182 {C : ℝ}
    (hright : ∀ w : ℂ, 1 < w.re → ‖logDeriv riemannZeta w‖ ≤ 1 / (w.re - 1) + C)
    {s : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hright' : ∀ w : ℂ, ‖w - s‖ = R → 1 < w.re) :
    ∀ w : ℂ, ‖w - s‖ = R → riemannZeta w ≠ 0 →
      ‖logDeriv riemannZeta w‖ ≤ 1 / (s.re - R - 1) + C := by
  intro w hw _
  have hmin : 1 < s.re - R := by
    have h := hright' (s - R) ?_
    · have hre : (s - R).re = s.re - R := by simp
      linarith
    · rw [show s - R - s = -(((R : ℝ)) : ℂ) by ring, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hR]
  have hre : s.re - R ≤ w.re := by
    have h := Complex.re_le_norm (s - w)
    rw [Complex.sub_re] at h
    have h' : ‖s - w‖ = R := by rw [norm_sub_rev]; exact hw
    linarith
  have hpos : (0 : ℝ) < s.re - R - 1 := by linarith
  refine (hright w (by linarith)).trans ?_
  have hle : 1 / (w.re - 1) ≤ 1 / (s.re - R - 1) := by
    apply one_div_le_one_div_of_le hpos
    linarith
  linarith

/-- **Circle assembly.** On a circle contained in `Re ≥ 1/2 - c` and
`|Im| ≥ 2`, away from the zeros, the logarithmic derivative is bounded by
`max (K·log(|Im s| + R + 2)) (1/(Re w - 1) + C)`: the named left input on
`Re ≤ 1` and the proved right-half bound on `Re > 1`. -/
theorem norm_logDeriv_zeta_le_circle182 {c K C : ℝ}
    (hleft : LeftLogDerivHyp182 c K)
    (hright : ∀ w : ℂ, 1 < w.re → ‖logDeriv riemannZeta w‖ ≤ 1 / (w.re - 1) + C)
    (hK : 0 ≤ K) {s : ℂ} {R : ℝ}
    (hlo : ∀ w : ℂ, ‖w - s‖ = R → 1 / 2 - c ≤ w.re)
    (hIm : ∀ w : ℂ, ‖w - s‖ = R → 2 ≤ |w.im|) :
    ∀ w : ℂ, ‖w - s‖ = R → riemannZeta w ≠ 0 →
      ‖logDeriv riemannZeta w‖
        ≤ max (K * Real.log (|s.im| + R + 2)) (1 / (w.re - 1) + C) := by
  intro w hw hz
  by_cases h1 : w.re ≤ 1
  · refine (hleft w (hIm w hw) (hlo w hw) h1 hz).trans ?_
    apply le_max_of_le_left
    apply mul_le_mul_of_nonneg_left _ hK
    apply Real.log_le_log (by positivity)
    linarith [abs_im_le_of_mem_circle182 hw]
  · push Not at h1
    exact (hright w h1).trans (le_max_right _ _)

/-- **Local zero factorization bound.** If `ζ` factors near `w` as
`∏_{ρ ∈ Z} (z - ρ)^{m ρ} · h z` with `h w ≠ 0`, then
`‖ζ'/ζ w‖ ≤ ∑_{ρ ∈ Z} m ρ/‖w - ρ‖ + ‖h'/h w‖`.
The sum is the principal-part term (`1/dist` at the zeros `ρ`). -/
theorem norm_logDeriv_zeta_le_sum_div_dist182 {Z : Finset ℂ} {m : ℂ → ℕ}
    {h : ℂ → ℂ} {w : ℂ}
    (hw : ∀ ρ ∈ Z, w ≠ ρ)
    (hfac : riemannZeta =ᶠ[𝓝 w] fun z => (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * h z)
    (hh : h w ≠ 0) (hhd : DifferentiableAt ℂ h w) :
    ‖logDeriv riemannZeta w‖
      ≤ (∑ ρ ∈ Z, (m ρ : ℝ) / ‖w - ρ‖) + ‖logDeriv h w‖ := by
  have hPw : (∏ ρ ∈ Z, (w - ρ) ^ m ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hw ρ hρ))
  have hfun : (fun z : ℂ => ∏ ρ ∈ Z, (z - ρ) ^ m ρ)
      = ∏ ρ ∈ Z, (fun z : ℂ => (z - ρ) ^ m ρ) := by
    funext z
    simp [Finset.prod_apply]
  have hdP : DifferentiableAt ℂ (fun z : ℂ => ∏ ρ ∈ Z, (z - ρ) ^ m ρ) w := by
    rw [hfun]
    exact DifferentiableAt.finsetProd (fun ρ _ => (differentiableAt_id.sub_const ρ).pow _)
  have hprod : logDeriv (fun z : ℂ => ∏ ρ ∈ Z, (z - ρ) ^ m ρ) w
      = ∑ ρ ∈ Z, (m ρ : ℂ) / (w - ρ) := by
    rw [hfun, logDeriv_prod]
    · apply Finset.sum_congr rfl
      intro ρ hρ
      have h1 : logDeriv (fun z : ℂ => z - ρ) w = 1 / (w - ρ) := by
        rw [logDeriv_apply]
        have hderiv : deriv (fun z : ℂ => z - ρ) w = 1 := by
          simp
        rw [hderiv]
      calc logDeriv (fun z : ℂ => (z - ρ) ^ m ρ) w
          = (m ρ : ℂ) * logDeriv (fun z : ℂ => z - ρ) w :=
            logDeriv_fun_pow (differentiableAt_id.sub_const ρ) (m ρ)
        _ = (m ρ : ℂ) / (w - ρ) := by rw [h1]; ring
    · intro ρ hρ
      exact pow_ne_zero _ (sub_ne_zero.mpr (hw ρ hρ))
    · intro ρ _
      exact (differentiableAt_id.sub_const ρ).pow _
  have hlog : logDeriv riemannZeta w
      = (∑ ρ ∈ Z, (m ρ : ℂ) / (w - ρ)) + logDeriv h w := by
    have h1 := (logDeriv_congr_nhds hfac).self_of_nhds
    have h2 : logDeriv (fun z : ℂ => (∏ ρ ∈ Z, (z - ρ) ^ m ρ) * h z) w
        = logDeriv (fun z : ℂ => ∏ ρ ∈ Z, (z - ρ) ^ m ρ) w + logDeriv h w :=
      logDeriv_mul w hPw hh hdP hhd
    rw [h1, h2, hprod]
  rw [hlog]
  calc ‖(∑ ρ ∈ Z, (m ρ : ℂ) / (w - ρ)) + logDeriv h w‖
      ≤ ‖∑ ρ ∈ Z, (m ρ : ℂ) / (w - ρ)‖ + ‖logDeriv h w‖ := norm_add_le _ _
    _ ≤ (∑ ρ ∈ Z, (m ρ : ℝ) / ‖w - ρ‖) + ‖logDeriv h w‖ := by
        refine add_le_add ?_ le_rfl
        calc ‖∑ ρ ∈ Z, (m ρ : ℂ) / (w - ρ)‖
            ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) / (w - ρ)‖ := norm_sum_le _ _
          _ = ∑ ρ ∈ Z, (m ρ : ℝ) / ‖w - ρ‖ := by
              apply Finset.sum_congr rfl
              intro ρ hρ
              rw [norm_div, Complex.norm_natCast]

end ProofGen.Erdos479

