module

public import ProofGen.Erdos479.Phase219LogPrincipal
public import ProofGen.Erdos479.Phase182Isolation
public import ProofGen.Erdos479.Phase160StripLower

/-!
# Phase 235: ingredients for `LogDerivBound177` (bounds at `1 + δ` and on the BC strip)

## Goal

`LogDerivBound177 c A B` (`Phase177SharpWidth.lean:392–396`) is the norm bound
`‖ζ'/ζ s‖ ≤ B·(log(|Im s|+2))^A` on the strip
`1 - c/log(|Im s|+2) ≤ Re s ≤ 2`, `|Im s| ≥ 2`, off the zeros of `ζ`.

## Statement-integrity analysis (read first)

`LogDerivBound177` has **no separation hypothesis from the zeros**.  That makes
the literal statement unprovable in the presence of zeros, and in fact false:

* at a zero `ρ` of `ζ` the logarithmic derivative has a pole (of residue the
  multiplicity, `≥ 1`), so `‖ζ'/ζ s‖ → ∞` as `s → ρ`; the domain of
  `LogDerivBound177` contains points arbitrarily close to `ρ` whenever
  `Re ρ > 1 - c/log(|Im ρ|+2)` (take `s` on the right of `ρ` at the same height),
  and `ζ s ≠ 0` for such `s`;
* the argument (not yet formalized): any zero
  `0 < Re ρ < 1`, `|Im ρ| ≥ 2` refutes `LogDerivBound177 c A B` for every
  `c > (1 - Re ρ)·log(|Im ρ|+2)`.

The refutation is only conditional because **no nontrivial zero of `ζ` is
available in the tree or in Mathlib** (the existence of a zero in the critical
strip is not formalized; see the same situation in
`Phase183PartialFractions.lean:399–401`).  Hence the distance-free statement
cannot be *disproved* unconditionally here, and it also cannot be *proved*
from the tree's inputs: the sharp width alone gives no control inside the
compact strip `|Im s| < 3` where zeros may sit arbitrarily close to the line
`|Im| = 2`.

## What is proved here

* `LogDerivBoundDist235 r c A B`: `LogDerivBound177`'s quantifiers plus the
  separation hypothesis `r/log(|Im s|+2) ≤ ‖s - ρ‖` for *every* zero `ρ` of
  `ζ`.
* `one_le_log_abs_add_two235`: `1 ≤ log(|t|+2)` for `|t| ≥ 2`.
* `exists_norm_riemannZeta_le_ball235`: the polynomial upper bound
  `‖ζ z‖ ≤ C·(‖z‖+2)^6` on `1/2 ≤ Re z ≤ 3/2`, `|Im z| ≥ 1` (from the η
  bounds, the functional-equation bound and the Dirichlet-series bound).
* `exists_riemannZeta_pow_four_lower_at_one_add235`: the 3-4-1 lower bound
  `C·δ³/(10 + log(|T|+2)) ≤ ‖ζ(1+δ+iT)‖⁴` for `0 < δ ≤ 1`, `|T| ≥ 2`.

## What is NOT done (tier A remains open)

The Borel–Carathéodory assembly itself is not formalized yet: neither
`exists_logDerivBoundDist235` (disc around `s` plus disc around
`1 + δ + i·Im s`, using the two bounds above and the separation), nor
`exists_logDerivBound177_largeIm` (discharging the separation from the sharp
width for `|Im s| ≥ 3`), nor the conditional refutation
`not_logDerivBound177_of_exists_zero` exists in this file.  The two ingredients
proved here are exactly the analytic inputs of that assembly.

## Why the `1/log²` form of the separation is not what is proved

With separation `r/log²` the final Borel–Carathéodory disc around `s`
(radius `r/(8 log²)`) is still zero-free, but the *lower bound at the centre*
`log‖ζ s‖ ≥ -M` is the missing input: Phase 160's strip lower bound
(`exists_riemannZeta_pow_four_ge_strip160`) lives only in the narrower strip
of width `width159 ≍ |Im|^{-5/8}/log`, not in the sharp strip of width
`1/log`, and Mathlib has no other lower bound for `‖ζ‖` there.  The clean
one-disc route below needs a zero-free disc of radius `≍ 1/log` around
`1 + δ + i·Im s`, which is exactly what separation `1/log` provides.  With
separation `1/log²` one would instead have to propagate the lower bound
through `O(1)` smaller discs (each step loses `O(log)`), which is a separate
formalization; the exponent would then worsen from `2` to `3`.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Metric

noncomputable section

/-! ## 1. The definitions -/

/-- **Phase 235 distance form of `LogDerivBound177`.**  Same quantifiers as
`LogDerivBound177` (`Phase177SharpWidth.lean:392`) with the additional
separation hypothesis `r/log(|Im s|+2) ≤ ‖s - ρ‖` for every zero `ρ` of `ζ`.

The separation is *necessary*: a zero `ρ` of `ζ` with `0 < Re ρ < 1` and
`|Im ρ| ≥ 2` refutes the distance-free statement for every `c > (1-Re ρ)·log(|Im ρ|+2)`
(the argument is in §"Statement-integrity analysis" above; it is not yet
formalized in this file). -/
def LogDerivBoundDist235 (r c A B : ℝ) : Prop :=
  ∀ s : ℂ, 2 ≤ |s.im| → s ≠ 1 →
    1 - c / Real.log (|s.im| + 2) ≤ s.re → s.re ≤ 2 →
    riemannZeta s ≠ 0 →
    (∀ z : ℂ, riemannZeta z = 0 → r / Real.log (|s.im| + 2) ≤ ‖s - z‖) →
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ B * (Real.log (|s.im| + 2)) ^ A

/-- `1 ≤ log(|t|+2)` for `|t| ≥ 2` (as `|t| + 2 ≥ 4 > e`). -/
theorem one_le_log_abs_add_two235 {t : ℝ} (ht : 2 ≤ |t|) :
    (1 : ℝ) ≤ Real.log (|t| + 2) := by
  rw [Real.le_log_iff_exp_le (by linarith [abs_nonneg t] : (0 : ℝ) < |t| + 2)]
  have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
  linarith

/-! ## 2. Upper bound for `ζ` on the Borel–Carathéodory disc -/

/-- **Polynomial upper bound for `ζ` on `1/2 ≤ Re ≤ 3/2`, `|Im| ≥ 1`:** from the
η bounds (`Phase153MiddleStrip.lean:1168,1189`), the functional-equation bound
(`:1495`) and the Dirichlet-series bound (`:1297`). -/
theorem exists_norm_riemannZeta_le_ball235 :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C * (‖z‖ + 2) ^ 6 := by
  refine ⟨(480 * Real.exp 3) + 70, by positivity, fun z h1 h2 ht => ?_⟩
  have hnorm1 : (1 : ℝ) ≤ ‖z‖ + 2 := by
    have := norm_nonneg z
    linarith
  have hnorm6 : (1 : ℝ) ≤ (‖z‖ + 2) ^ 6 := by
    calc (1 : ℝ) = 1 ^ 6 := by norm_num
      _ ≤ (‖z‖ + 2) ^ 6 := pow_le_pow_left₀ (by norm_num) hnorm1 6
  have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hpow : (‖z‖ + 2) ≤ (‖z‖ + 2) ^ 6 := by
    have := one_le_pow₀ hnorm1 (n := 5)
    calc ‖z‖ + 2 = (‖z‖ + 2) * 1 := by ring
      _ ≤ (‖z‖ + 2) * (‖z‖ + 2) ^ 5 := by gcongr
      _ = (‖z‖ + 2) ^ 6 := by ring
  rcases le_or_gt z.re (3 / 4) with h34 | h34
  · have h := norm_riemannZeta_le_of_eta_mem h1 h34
    have hp2 : (‖z‖ + 2) ^ 2 ≤ (‖z‖ + 2) ^ 6 := pow_le_pow_right₀ hnorm1 (by norm_num)
    have hp : ‖z‖ ^ 2 ≤ (‖z‖ + 2) ^ 6 := by
      have h0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
      nlinarith
    have h2' : 60 * (1 + ‖z‖ ^ 2) ≤ ((480 * Real.exp 3) + 70) * (‖z‖ + 2) ^ 6 := by
      have hexp : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
      nlinarith [hp, hnorm6]
    linarith [h, h2']
  · rcases le_or_gt z.re 1 with h1' | h1'
    · have h := norm_riemannZeta_le_of_mem_three_quarter h34.le h1' ht
      have hp : (|z.im| + 2) ^ 6 ≤ (‖z‖ + 2) ^ 6 :=
        pow_le_pow_left₀ (by linarith [abs_nonneg z.im]) (by linarith) 6
      have hmul : (480 * Real.exp 3) * (|z.im| + 2) ^ 6
          ≤ (480 * Real.exp 3) * (‖z‖ + 2) ^ 6 :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      nlinarith [hmul, hnorm6]
    · have h := norm_riemannZeta_le_of_mem_one_le h1'.le (by linarith) ht
      have hp : Real.log (|z.im| + 2) ≤ 4 * ((‖z‖ + 2) ^ 6) := by
        have hlog : Real.log (|z.im| + 2) ≤ |z.im| + 2 := by
          have hpos : (0 : ℝ) < |z.im| + 2 := by linarith [abs_nonneg z.im]
          linarith [Real.log_le_sub_one_of_pos hpos]
        have h1' : |z.im| + 2 ≤ ‖z‖ + 4 := by linarith [Complex.abs_im_le_norm z]
        have h2' : ‖z‖ + 4 ≤ 4 * (‖z‖ + 2) := by linarith [norm_nonneg z]
        nlinarith [hlog, h1', h2', hpow]
      have hexp : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
      nlinarith [h, hp, hnorm6]

/-! ## 3. Lower bound at `1 + δ` from the 3-4-1 inequality -/

/-- **3-4-1 lower bound at `1 + δ` (fourth-power form).**  There is `C > 0` such
that for `0 < δ ≤ 1` and `|T| ≥ 2`,
`C·δ³/(10 + log(|T|+2)) ≤ ‖ζ(1+δ+iT)‖⁴`.

From `1 ≤ ‖ζ(1+δ)‖³·‖ζ(1+δ+iT)‖⁴·‖ζ(1+δ+2iT)‖`
(`one_le_norm_riemannZeta_product`), with
`‖ζ(1+δ)‖ ≤ 2/δ` (`norm_riemannZeta_le_of_one_lt_re`) and
`‖ζ(1+δ+2iT)‖ ≤ 10 + log(|T|+2)` (`norm_riemannZeta_le_of_mem_one_le`). -/
theorem exists_riemannZeta_pow_four_lower_at_one_add235 :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ T : ℝ), 0 < δ → δ ≤ 1 → 2 ≤ |T| →
      C * δ ^ 3 / (10 + Real.log (|T| + 2))
        ≤ ‖riemannZeta (((1 + δ : ℝ) : ℂ) + Complex.I * (T : ℂ))‖ ^ 4 := by
  refine ⟨1 / 16, by norm_num, fun δ T hδ hδ1 hT => ?_⟩
  set L : ℝ := Real.log (|T| + 2) with hL
  have hL1 : (1 : ℝ) ≤ L := one_le_log_abs_add_two235 hT
  have hLpos : (0 : ℝ) < L := by linarith
  set X : ℝ := ‖riemannZeta (((1 + δ : ℝ) : ℂ) + Complex.I * (T : ℂ))‖ ^ 4 with hX
  have hXnn : (0 : ℝ) ≤ X := by rw [hX]; positivity
  have hprod := one_le_norm_riemannZeta_product (σ := 1 + δ) (by linarith) T
  have hA : ‖riemannZeta (((1 + δ : ℝ) : ℂ))‖ ≤ 2 / δ := by
    have h := norm_riemannZeta_le_of_one_lt_re (s := ((1 + δ : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; linarith)
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
    have h2 : (1 + 1 / ((1 + δ) - 1)) ≤ 2 / δ := by
      rw [show (1 + δ) - 1 = δ by ring]
      rw [show (2 : ℝ) / δ = 1 / δ + 1 / δ by ring]
      linarith
    rw [Complex.ofReal_re] at h
    linarith
  have hB : ‖riemannZeta (((1 + δ : ℝ) : ℂ) + 2 * Complex.I * (T : ℂ))‖ ≤ 10 + L := by
    have hre : (((1 + δ : ℝ) : ℂ) + 2 * Complex.I * (T : ℂ)).re = 1 + δ := by simp
    have him : (((1 + δ : ℝ) : ℂ) + 2 * Complex.I * (T : ℂ)).im = 2 * T := by simp
    have h := norm_riemannZeta_le_of_mem_one_le
      (s := ((1 + δ : ℝ) : ℂ) + 2 * Complex.I * (T : ℂ))
      (by rw [hre]; linarith) (by rw [hre]; linarith)
      (by rw [him]; rw [abs_mul]; norm_num; linarith [abs_nonneg T])
    have hlog : Real.log (2 * |T| + 2) ≤ 2 + L := by
      have h2 : 2 * |T| + 2 ≤ 2 * (|T| + 2) := by linarith [abs_nonneg T]
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_mul (by norm_num) (by linarith [abs_nonneg T])] at h3
      have h4 : Real.log 2 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    rw [him, abs_mul] at h
    norm_num at h
    have hgoal : (((1 + δ : ℝ) : ℂ) + 2 * Complex.I * (T : ℂ))
        = (1 : ℂ) + ↑δ + 2 * Complex.I * ↑T := by push_cast; ring
    rw [hgoal]
    linarith
  have h4 : 1 ≤ (2 / δ) ^ 3 * X * (10 + L) := by
    refine hprod.trans ?_
    rw [← hX]
    have hP : ‖riemannZeta (((1 + δ : ℝ) : ℂ))‖ ^ 3 ≤ (2 / δ) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hA 3
    have h1 : ‖riemannZeta (((1 + δ : ℝ) : ℂ))‖ ^ 3 * X ≤ (2 / δ) ^ 3 * X :=
      mul_le_mul_of_nonneg_right hP hXnn
    have h2 : ‖riemannZeta (((1 + δ : ℝ) : ℂ))‖ ^ 3 * X
          * ‖riemannZeta (((1 + δ : ℝ) : ℂ) + 2 * Complex.I * (T : ℂ))‖
        ≤ ((2 / δ) ^ 3 * X) * (10 + L) :=
      mul_le_mul h1 hB (norm_nonneg _) (by positivity)
    exact h2
  have h8 : (2 / δ) ^ 3 = 8 / δ ^ 3 := by
    rw [div_pow]
    norm_num
  rw [h8] at h4
  have hδ3 : (0 : ℝ) < δ ^ 3 := by positivity
  have hX8 : δ ^ 3 / (8 * (10 + L)) ≤ X := by
    rw [div_le_iff₀ (by positivity)]
    have h4' : 1 ≤ 8 * X * (10 + L) / δ ^ 3 := by
      have he : 8 / δ ^ 3 * X * (10 + L) = 8 * X * (10 + L) / δ ^ 3 := by ring
      linarith [h4]
    rw [le_div_iff₀ hδ3] at h4'
    linarith
  have hfin : (1 / 16) * δ ^ 3 / (10 + L) ≤ X := by
    have he : (1 / 16) * δ ^ 3 / (10 + L) = (δ ^ 3 / (8 * (10 + L))) * (1 / 2) := by
      field_simp
      ring
    rw [he]
    nlinarith [hX8, hXnn]
  rw [hX] at hfin
  exact hfin

end

end ProofGen.Erdos479
