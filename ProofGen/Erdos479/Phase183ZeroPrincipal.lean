module

public import ProofGen.Erdos479.Phase182Isolation
public import ProofGen.Erdos479.Phase178PsiRateSharp
public import ProofGen.Erdos479.Phase182LogDerivBounds

/-!
# Erdős Problem 479: Phase 183 (Wall-1 lead L5b) — `ZeroPrincipalPart`-only sharp width

## Goal and outcome

Goal (lead L5b): `SharpWidth173 c'` from `ZeroPrincipalPartHyp177 K` alone,
dropping `LogDerivBound177` from Phase 177's assembly.

Outcome: **tier C**. The drop is *not* possible with the 3-4-1 inequality: the
third slot `σ+2it` needs a logarithmic bound whose constant is independent of
the width parameter `δ`, and nothing weaker than the real-part half of
`LogDerivBound177` supplies one. Proved here:

* `zeroPrincipalPart182_of_177`: the Phase 177 `log` principal-part input
  implies the Phase 182 `log²` one (`K ≥ 0`); the converse is false, and the
  `log²` error only yields a `c/log²` width, not `SharpWidth173`.
* `re_logDeriv_two_it_le`: from the von Mangoldt series,
  `Re(-ζ'/ζ)(σ+2it) ≤ Re(-ζ'/ζ)(σ)` for `σ > 1` (the best bound available on
  `Re > 1` alone).
* `four_div_le_four_div_add`: the arithmetic obstruction: with that bound the
  3-4-1 assembly produces the *satisfiable* inequality
  `4L/(δ+δ₁) ≤ 4L/δ + C`, so no contradiction and no zero-free region.
* `ReLogDerivBound183 B`: the exact named third-slot input
  `Re(-ζ'/ζ)(σ+2it) ≤ B·log(|t|+2)` for `1 < σ ≤ 2`, `|t| ≥ 2`.
* `riemannZeta_ne_zero_of_zeroPrincipalPart183`: the full Phase 177 assembly
  with `LogDerivBound177` replaced by `ReLogDerivBound183` and
  `ZeroPrincipalPartHyp177` kept (width `delta177 C₁ K B / 6`).
* `exists_sharpWidth183`: `SharpWidth173 c'` (exactly the Phase 178
  quantifiers) from `ZeroPrincipalPartHyp177 K` and `∃ B ≥ 0,
  ReLogDerivBound183 B`.
* `reLogDerivBound183_of_logDerivBound177`: `LogDerivBound177 c A B`
  (`A ≤ 1`, `c ≥ 0`) gives `ReLogDerivBound183 (2B)`, so the conditional
  theorem is a strict generalization of Phase 177's.

## Why `ZeroPrincipalPartHyp177` alone cannot give the sharp width

Write `F = -ζ'/ζ` and take `σ = 1 + δ/L`, `L = log(|t|+2)`, `δ` a small
constant, and a zero `β+it` with `1-β ≤ δ/(6L)`. The additive 3-4-1 inequality
(`additive_three_four_one`) gives

`0 ≤ 3 Re F(σ) + 4 Re F(σ+it) + Re F(σ+2it)`.

The principal part (`ZeroPrincipalPartHyp177`) gives
`4 Re F(σ+it) ≤ -4/(σ-β) + 4KL`. The real-axis bound
(`exists_neg_logDeriv_zeta_le`) gives `3 Re F(σ) ≤ 3(L/δ + C₁)`. The third
slot is the problem: on `Re > 1` the Dirichlet series gives only
`Re F(σ+2it) ≤ Re F(σ) ≤ L/δ + C₁` (`re_logDeriv_two_it_le`). Summing:

`4/(σ-β) ≤ 4L/δ + 4C₁ + 4KL`, i.e. `4L/(δ+δ₁) ≤ 4L/δ + C` with `C ≥ 0`:
the coefficient `4` on the left (against `3+1` on the right) is exactly
critical, and `four_div_le_four_div_add` shows the inequality holds for
*every* `δ, δ₁ ≥ 0` and `C ≥ 0`. Hence no contradiction: a width statement
needs `Re F(σ+2it) ≤ B·L` with `B` independent of `δ` (Phase 177's
`LogDerivBound177`, real-part form `ReLogDerivBound183`). The mining note's
sketch (`research/wall1_leads/LEADS_OBSTRUCTIONS.md:217-241`, "hence
`β₀ ≤ 1 − c'/log`") drops exactly this: from `1/(σ-β₀) ≤ 1/δ + C₁ + Klog`
one gets `1-β₀ ≥ δ/(1+δ(C₁+Klog)) - δ`, which is *negative*, not a width.

## The remaining gap and a route to `ReLogDerivBound183`

`ReLogDerivBound183 B` is the only missing input. A route avoiding
Hadamard factorization: for `s = σ+2it` with `σ > 1`, the functional equation
(`logDeriv_riemannZeta_eq_one_sub_form`, Phase 182) reflects `ζ'/ζ s` to
`-ζ'/ζ (1-s) + log(2π) - Γ'/Γ s - (π/2)tan(πs/2)` with `Re(1-s) < 0`. There
`ζ'/ζ(1-s) = O(log|t|)` (trivial zeros + the pole, whose principal part is
`1/(1-s-1) = O(1/|t|)`, not `1/(σ-1)`), and the `tan` term is `O(1)`; the
only obstruction is a *logarithmic* bound for `Γ'/Γ = digamma`, which
Mathlib lacks (Phase 182 proves only the crude polynomial
`exists_norm_digamma_le`: `‖Γ'/Γ s‖ ≤ C·(|Im s|+2)^9`). No polynomial
third-slot bound suffices: it beats `(3/7)L/δ` for large `|t|` whatever the
constant.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

/-! ## Bridging the `log` principal-part input to the `log²` one -/

/-- `ZeroPrincipalPartHyp177 K` implies `ZeroPrincipalPartHyp182 K` for
`K ≥ 0`: for `|t| ≥ 2` one has `log(|t|+2) ≥ 1`, hence
`log(|t|+2) ≤ (log(|t|+2))²` and `K·log(|t|+2) ≤ K·(log(|t|+2))²`. The
converse fails: the `log²` error is larger, and it only gives a `c/log²`
zero-free width. -/
theorem zeroPrincipalPart182_of_177 {K : ℝ} (hK : 0 ≤ K)
    (h : ZeroPrincipalPartHyp177 K) : ZeroPrincipalPartHyp182 K := by
  intro β t σ ht hzero hβ1 hβσ hσ2
  have hsq : Real.log (|t| + 2) ≤ Real.log (|t| + 2) ^ 2 := by
    have hL1 : 1 ≤ Real.log (|t| + 2) := by
      have h4 : (4 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
      have hmono : Real.log 4 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) h4
      rw [Real.log_four_eq] at hmono
      nlinarith [Real.log_two_gt_d9]
    nlinarith
  have hKL : K * Real.log (|t| + 2) ≤ K * Real.log (|t| + 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hK
  have h' := h β t σ ht hzero hβ1 hβσ hσ2
  linarith

/-! ## The best bound at `σ+2it` available from `Re > 1` alone -/

/-- **Dirichlet-series comparison at `2it`:** for `σ > 1`,
`Re(-ζ'/ζ)(σ+2it) ≤ Re(-ζ'/ζ)(σ)`.

Indeed `-ζ'/ζ = Σ Λ(n)/n^s` for `Re s > 1`, so the real part is
`Σ Λ(n) n^{-σ} cos(2t log n) ≤ Σ Λ(n) n^{-σ} = Re(-ζ'/ζ)(σ)`. This is the
sharpest upper bound on the third 3-4-1 slot that does not already use
`LogDerivBound177`; it is exactly the critical `4`-`4` balance of the
assembly (`four_div_le_four_div_add`). -/
theorem re_logDeriv_two_it_le {σ t : ℝ} (hσ : 1 < σ) :
    (-logDeriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))).re
      ≤ (-logDeriv riemannZeta (σ : ℂ)).re := by
  set f : ℕ → ℂ := fun n => ↑(ArithmeticFunction.vonMangoldt n) with hfdef
  set s2 : ℂ := (σ : ℂ) + 2 * Complex.I * (t : ℂ) with hs2def
  have h2 : 1 < s2.re := by rw [hs2def]; simpa using hσ
  have hf0 : f 0 = 0 := by simp [hfdef]
  have hval2 : (∑' n, f n / (n : ℂ) ^ s2) = -logDeriv riemannZeta s2 := by
    rw [← LSeries_def₀ hf0 s2]
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h2, logDeriv_apply,
      neg_div]
  have hsum2 : Summable (fun n => f n / (n : ℂ) ^ s2) := by
    have hs : s2 ≠ 0 := by
      intro h; rw [h] at h2; simp only [Complex.zero_re] at h2; linarith
    refine (ArithmeticFunction.LSeriesSummable_vonMangoldt h2).congr (fun n => ?_)
    exact LSeries.term_of_ne_zero' hs f n
  have hcos : ∀ n : ℕ, (f n / (n : ℂ) ^ s2).re
      = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)
        * Real.cos ((2 * t) * Real.log n) := by
    intro n
    have heq : s2 = (σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ) := by
      rw [hs2def]; push_cast; ring
    rw [heq, hfdef]
    exact re_vonMangoldt_term n σ (2 * t)
  have hre : (-logDeriv riemannZeta s2).re
      = ∑' n, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)
          * Real.cos ((2 * t) * Real.log n) := by
    rw [← hval2, Complex.re_tsum hsum2]
    exact tsum_congr hcos
  have hcos_le : ∀ n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)
        * Real.cos ((2 * t) * Real.log n)
      ≤ (Λ n : ℝ) * (n : ℝ) ^ (-σ) := by
    intro n
    have hA : (0 : ℝ) ≤ (Λ n : ℝ) * (n : ℝ) ^ (-σ) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hc : Real.cos ((2 * t) * Real.log n) ≤ 1 := Real.cos_le_one _
    nlinarith
  have hsumL : Summable (fun n => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)
      * Real.cos ((2 * t) * Real.log n)) := by
    refine Summable.of_norm_bounded (summable_vonMangoldt_rpow hσ) (fun n => ?_)
    have hA : (0 : ℝ) ≤ (Λ n : ℝ) * (n : ℝ) ^ (-σ) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h1 : |(Λ n : ℝ) * (n : ℝ) ^ (-σ) * Real.cos ((2 * t) * Real.log n)|
        ≤ (Λ n : ℝ) * (n : ℝ) ^ (-σ) := by
      rw [abs_mul, abs_of_nonneg hA]
      have := Real.abs_cos_le_one ((2 * t) * Real.log n)
      nlinarith
    rwa [Real.norm_eq_abs]
  have hle := hsumL.tsum_le_tsum hcos_le (summable_vonMangoldt_rpow hσ)
  calc (-logDeriv riemannZeta s2).re
      = ∑' n, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)
          * Real.cos ((2 * t) * Real.log n) := hre
    _ ≤ ∑' n, (Λ n : ℝ) * (n : ℝ) ^ (-σ) := hle
    _ = (-logDeriv riemannZeta (σ : ℂ)).re := tsum_vonMangoldt_rpow_eq_re_neg_logDeriv hσ

/-! ## The arithmetic obstruction

With only `Re F(σ+2it) ≤ Re F(σ) ≤ L/δ + C₁`, the 3-4-1 assembly yields
`4L/(δ+δ₁) ≤ 4L/δ + C`; the next lemma shows this is never contradictory. -/

/-- The `4`-`4` balance is critical: for `δ > 0`, `δ₁ ≥ 0` and `L ≥ 0`,
`4L/(δ+δ₁) ≤ 4L/δ`, so the assembly inequality `4L/(δ+δ₁) ≤ 4L/δ + C`
holds for every `C ≥ 0`. Contrast Phase 177's `four_div_lt_three_div_add`,
where the `3` on the right makes the inequality contradictory. -/
theorem four_div_le_four_div_add {δ δ₁ L C : ℝ} (hδ : 0 < δ) (hδ₁ : 0 ≤ δ₁)
    (hL : 0 ≤ L) (hC : 0 ≤ C) : 4 * L / (δ + δ₁) ≤ 4 * L / δ + C := by
  have hden : (0 : ℝ) < δ + δ₁ := by linarith
  have h : 4 * L / (δ + δ₁) ≤ 4 * L / δ :=
    div_le_div_of_nonneg_left (by positivity) hδ (by linarith)
  linarith

/-! ## The named third-slot input -/

/-- **Named input (Phase 183, third 3-4-1 slot).** `Re(-ζ'/ζ)(σ+2it) ≤
B·log(|t|+2)` for `1 < σ ≤ 2`, `|t| ≥ 2`.

This is the real-part half of `LogDerivBound177` at the single point
`σ+2it` (`reLogDerivBound183_of_logDerivBound177`), and it is exactly what
the 3-4-1 assembly needs beyond `ZeroPrincipalPartHyp177`: the
Dirichlet-series bound `Re F(σ+2it) ≤ Re F(σ) ≤ L/δ + C₁` is critical and
gives nothing (`four_div_le_four_div_add`). -/
def ReLogDerivBound183 (B : ℝ) : Prop :=
  ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 → 2 ≤ |t| →
    (-(deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))
      / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)))).re
      ≤ B * Real.log (|t| + 2)

/-! ## The 3-4-1 assembly from `ZeroPrincipalPartHyp177` + `ReLogDerivBound183` -/

/-- **Sharp zero-free region (tier C, Phase 183).** Assume

* `ZeroPrincipalPartHyp177 K` (principal part at zeros),
* `ReLogDerivBound183 B` (third 3-4-1 slot, real part, `O(log)` with a
  constant independent of the width),
* the unconditional `σ`-term bound with constant `C₁`
  (`exists_neg_logDeriv_zeta_le`).

Then `ζ(s) ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - δ/(6·log(|Im s|+2))`, `δ = delta177 C₁ K B`: the classical
width `c/log` with `c = δ/6`. This is Phase 177's
`riemannZeta_ne_zero_of_logDeriv_zeroPrincipalPart177` with the norm bound
`LogDerivBound177` replaced by the real-part bound at `σ+2it`. -/
theorem riemannZeta_ne_zero_of_zeroPrincipalPart183
    {B K C₁ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁)
    (hZ : ZeroPrincipalPartHyp177 K) (hRT : ReLogDerivBound183 B)
    (hClog : ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁)
    {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - delta177 C₁ K B / 6 / Real.log (|s.im| + 2) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  rcases lt_or_ge s.re 1 with hlt | hge
  · intro hz
    set β : ℝ := s.re with hβdef
    set t : ℝ := s.im with htdef
    set L : ℝ := Real.log (|t| + 2) with hLdef
    have hβlt : β < 1 := by rw [hβdef]; exact hlt
    have ht' : 2 ≤ |t| := by rw [htdef]; exact ht
    have hL1 : 1 < L := by
      rw [hLdef]
      rw [Real.lt_log_iff_exp_lt (by linarith [ht'] : (0 : ℝ) < |t| + 2)]
      have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hLpos : (0 : ℝ) < L := by linarith
    set δ : ℝ := delta177 C₁ K B with hδdef
    have hδpos : 0 < δ := delta177_pos hC₁ hK hB
    have hδhalf : δ ≤ 1 / 2 := delta177_le_half C₁ K B
    have hδ27 : (3 * C₁ + 4 * K + 2 * B) * δ < 3 / 7 := delta177_mul_lt hC₁ hK hB
    set σ : ℝ := 1 + δ / L with hσdef
    have hσ1 : 1 < σ := by
      have : 0 < δ / L := div_pos hδpos hLpos
      rw [hσdef]; linarith
    have hσ32 : σ ≤ 3 / 2 := by
      have hdiv : δ / L ≤ 1 / 2 := by
        rw [div_le_iff₀ hLpos]
        nlinarith [hδhalf, hL1.le]
      rw [hσdef]; linarith
    have hσ2 : σ ≤ 2 := by linarith
    have hη : 0 ≤ 1 - β := by linarith
    have hreg' : 1 - δ / (6 * L) ≤ β := by
      have e : δ / 6 / Real.log (|s.im| + 2) = δ / (6 * L) := by
        rw [hLdef, htdef]
        field_simp
      rw [hδdef] at hreg
      rwa [e] at hreg
    have hηsmall : 1 - β ≤ δ / (6 * L) := by linarith
    have hδ₁ : 0 ≤ (1 - β) * L := mul_nonneg hη hLpos.le
    have h6 : 6 * ((1 - β) * L) ≤ δ := by
      have h := mul_le_mul_of_nonneg_right hηsmall hLpos.le
      have e : δ / (6 * L) * L = δ / 6 := by field_simp
      rw [e] at h
      nlinarith
    have hs_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by
      rw [hβdef, htdef, mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
      exact (Complex.re_add_im s).symm
    have hzβ : riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 := by
      rw [← hs_eq]; exact hz
    have hβσ : β < σ := by rw [hσdef]; linarith
    have hadd := additive_three_four_one hσ1 t
    have hA' : (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re
        ≤ 1 / (σ - 1) + C₁ := hClog σ hσ1 hσ32
    have hB' : (-(deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)))).re
        ≤ -(1 / (σ - β)) + K * L := by
      have hZ' := hZ β t σ ht' hzβ hβlt hβσ hσ2
      rw [← hLdef] at hZ'
      have h1 : -(deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
          ≤ -(1 / (σ - β) - K * L) := by linarith
      have h2 : -(1 / (σ - β) - K * L) = -(1 / (σ - β)) + K * L := by ring
      rw [Complex.neg_re]
      linarith
    have hC' : (-(deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)))).re ≤ B * L := by
      have h := hRT σ t hσ1 hσ2 ht'
      rwa [← hLdef] at h
    have hcomb : 4 * (1 / (σ - β)) ≤ 3 * (1 / (σ - 1) + C₁)
        + 4 * (K * L) + B * L := by
      nlinarith [hadd, hA', hB', hC']
    have hσm1 : σ - 1 = δ / L := by rw [hσdef]; ring
    have hσmβ : σ - β = (δ + (1 - β) * L) / L := by
      rw [hσdef]; field_simp; ring
    have hCL : (3 * C₁ + 4 * K * L + B * L) * δ < (3 / 7) * L := by
      have h1 : (3 * C₁ + 4 * K * L + B * L) * δ
          ≤ ((3 * C₁ + 4 * K + 2 * B) * δ) * L := by
        nlinarith [hL1.le, mul_nonneg hC₁ hδpos.le, mul_nonneg hK hδpos.le,
          mul_nonneg hB hδpos.le]
      have h2 : ((3 * C₁ + 4 * K + 2 * B) * δ) * L < (3 / 7) * L :=
        mul_lt_mul_of_pos_right hδ27 hLpos
      linarith
    have hfinal : 4 * L / (δ + (1 - β) * L)
        ≤ 3 * L / δ + (3 * C₁ + 4 * K * L + B * L) := by
      have h2 : 4 * (1 / (σ - β))
          ≤ 3 * (1 / (σ - 1)) + (3 * C₁ + 4 * K * L + B * L) := by
        linarith [hcomb]
      rw [hσm1, hσmβ] at h2
      have e1 : (1 : ℝ) / ((δ + (1 - β) * L) / L) = L / (δ + (1 - β) * L) := by
        field_simp
      have e2 : (1 : ℝ) / (δ / L) = L / δ := by field_simp
      rw [e1, e2] at h2
      calc 4 * L / (δ + (1 - β) * L) = 4 * (L / (δ + (1 - β) * L)) := by ring
        _ ≤ 3 * (L / δ) + (3 * C₁ + 4 * K * L + B * L) := h2
        _ = 3 * L / δ + (3 * C₁ + 4 * K * L + B * L) := by ring
    exact four_div_lt_three_div_add hδpos hδ₁ h6 hL1.le hCL hfinal
  · exact riemannZeta_ne_zero_of_one_le_re hge

/-- **`SharpWidth173` from `ZeroPrincipalPartHyp177` and the third-slot
bound** (tier C, Phase 183): with `c' = delta177 C₁ K B / 6` for the
compactness constant `C₁` of `exists_neg_logDeriv_zeta_le`, the exact Phase 178
quantifiers `0 < c' ∧ ∀ s, 2 ≤ |s.im| → 1 - c'/log(|s.im|+2) ≤ Re s →
ζ s ≠ 0` hold. -/
theorem exists_sharpWidth183 {K B : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hZ : ZeroPrincipalPartHyp177 K) (hRT : ReLogDerivBound183 B) :
    ∃ c' : ℝ, SharpWidth173 c' := by
  obtain ⟨C₁, hC₁, hClog⟩ := exists_neg_logDeriv_zeta_le
  refine ⟨delta177 C₁ K B / 6, div_pos (delta177_pos hC₁ hK hB) (by norm_num), ?_⟩
  intro s ht hreg
  exact riemannZeta_ne_zero_of_zeroPrincipalPart183 hB hK hC₁ hZ hRT hClog ht hreg

/-! ## `LogDerivBound177` implies the third-slot bound -/

/-- **The named input is the real-part half of Phase 177's norm bound:**
`LogDerivBound177 c A B` with `c ≥ 0`, `A ≤ 1`, `B ≥ 0` implies
`ReLogDerivBound183 (2B)`. At `s' = σ+2it`:
`‖ζ'/ζ s'‖ ≤ B·(log(2|t|+2))^A ≤ B·log(2|t|+2) ≤ 2B·log(|t|+2)`. -/
theorem reLogDerivBound183_of_logDerivBound177 {c A B : ℝ} (hc : 0 ≤ c) (hA : A ≤ 1)
    (hB : 0 ≤ B) (hLD : LogDerivBound177 c A B) : ReLogDerivBound183 (2 * B) := by
  intro σ t hσ1 hσ2 ht
  set s' : ℂ := (σ : ℂ) + 2 * Complex.I * (t : ℂ) with hs'def
  have hs'im : s'.im = 2 * t := by simp [hs'def]
  have hs're : s'.re = σ := by simp [hs'def]
  have htne : t ≠ 0 := by
    intro h0; rw [h0] at ht; norm_num at ht
  have h2t : 2 ≤ |s'.im| := by rw [hs'im, abs_mul]; norm_num; linarith
  have hs'ne1 : s' ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hs'im] at him
    simp only [Complex.one_im] at him
    rcases mul_eq_zero.mp him with h2 | h2
    · norm_num at h2
    · exact htne h2
  have hs'lo : 1 - c / Real.log (|s'.im| + 2) ≤ s'.re := by
    have hlogpos : 0 < Real.log (|s'.im| + 2) := by
      apply Real.log_pos
      rw [hs'im, abs_mul]; norm_num
      linarith
    have hc0 : 0 ≤ c / Real.log (|s'.im| + 2) := div_nonneg hc hlogpos.le
    rw [hs're]
    linarith [hσ1.le]
  have hs'hi : s'.re ≤ 2 := by rw [hs're]; linarith
  have hs'ζ : riemannZeta s' ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hs're]; linarith)
  have hLD' := hLD s' h2t hs'ne1 hs'lo hs'hi hs'ζ
  have him2 : |s'.im| + 2 = 2 * |t| + 2 := by rw [hs'im, abs_mul]; norm_num
  rw [him2] at hLD'
  have hbase1 : 1 ≤ Real.log (2 * |t| + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t])]
    have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h2 : (2 : ℝ) ≤ 2 * |t| + 2 := by linarith [abs_nonneg t]
    linarith
  have hbase2 : Real.log (2 * |t| + 2) ≤ 2 * Real.log (|t| + 2) := by
    have hle1 : 2 * |t| + 2 ≤ (|t| + 2) ^ 2 := by nlinarith [ht, abs_nonneg t]
    calc Real.log (2 * |t| + 2) ≤ Real.log ((|t| + 2) ^ 2) :=
          Real.log_le_log (by positivity) hle1
      _ = 2 * Real.log (|t| + 2) := by rw [Real.log_pow]; norm_num
  have hpow : (Real.log (2 * |t| + 2)) ^ A ≤ 2 * Real.log (|t| + 2) := by
    have h1 : (Real.log (2 * |t| + 2)) ^ A ≤ (Real.log (2 * |t| + 2)) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase1 hA
    rw [Real.rpow_one] at h1
    exact h1.trans hbase2
  have hnorm : ‖deriv riemannZeta s' / riemannZeta s'‖
      ≤ B * (2 * Real.log (|t| + 2)) :=
    hLD'.trans (mul_le_mul_of_nonneg_left hpow hB)
  have hneg : (-(deriv riemannZeta s' / riemannZeta s')).re
      ≤ ‖deriv riemannZeta s' / riemannZeta s'‖ := by
    rw [Complex.neg_re]
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  calc (-(deriv riemannZeta s' / riemannZeta s')).re
      ≤ ‖deriv riemannZeta s' / riemannZeta s'‖ := hneg
    _ ≤ B * (2 * Real.log (|t| + 2)) := hnorm
    _ = 2 * B * Real.log (|t| + 2) := by ring

end ProofGen.Erdos479
