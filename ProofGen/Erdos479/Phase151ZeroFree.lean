module

public import ProofGen.Erdos479.Phase150MertensRate
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Erdős Problem 479: Phase 151 — Zero-free region attempt for `ζ`

**Gate outcome (read first).** Tier (A) (full classical zero-free region
`ζ(σ+it) ≠ 0` for `σ > 1 - c/log(|t|+2)`, `|t| ≥ 2`) is **not** proved.
What is proved unconditionally here:

* `norm_Gamma_le_realGamma`: `‖Γ(s)‖ ≤ Γ(Re s)` for `Re s > 0`, from
  Mathlib's integral representation (`Complex.Gamma_eq_integral`).
  Mathlib has **no** decay bound `|Γ(σ+it)| ≪ |t|^{σ-1/2} e^{-π|t|/2}`
  (grep for `abs_Gamma`/`norm_Gamma_le` over Mathlib returns only the
  comparison `Complex.norm_Gamma_le_norm_Gamma_add_one`, Beta.lean:461,
  shifting `Γ` by integers); the integral bound above loses the
  exponential decay and is therefore useless against `cos(πs/2)`,
  which grows like `e^{π|t|/2}`. This is the first blocker for the
  functional-equation strip bound.
* `riemannZeta_norm_one_sub`: the exact norm form of Mathlib's
  `riemannZeta_one_sub` (RiemannZeta.lean:178).
  `norm_Gamma_mul_cos_I_le` / `norm_riemannZeta_I_mul_le`: on the
  imaginary axis the reflection formula
  (`Complex.Gamma_mul_Gamma_one_sub`, Beta.lean:398) *does* give the
  decay: `‖ζ(it)‖ ≤ √|t| · (4 + log(|t|+2))` for `|t| ≥ 2`, by transfer
  from the line `Re s = 1` (Phase 150).
* `norm_riemannZeta_le_three_of_three_half_le_re`: `‖ζ(s)‖ ≤ 3` for
  `Re s ≥ 3/2` (Phase 150 series bound).
  `norm_riemannZeta_le_log_of_mem`: the uniform bound
  `‖ζ(s)‖ ≤ 4 + log(|Im s|+2)` for `1 ≤ Re s ≤ 2`, `|Im s| ≥ 2`
  (Phase 150's line bound, extended to the closed strip `Re ∈ [1,2]`
  by the same cutoff argument).
* `one_le_norm_riemannZeta_product`: the 3-4-1 product inequality
  `1 ≤ ‖ζ(σ)‖³‖ζ(σ+it)‖⁴‖ζ(σ+2it)‖` for `σ > 1`, extracted from
  Mathlib's `DirichletCharacter.norm_LFunction_product_ge_one`.

**Conditional tier (B).** With the named hypothesis class `MVBoundHyp D`
(a mean-value/Lipschitz bound for `ζ` on horizontal segments in
`3/4 ≤ Re ≤ 5/4` at height `|t| ≥ 2`), the 3-4-1 assembly closes:
`riemannZeta_ne_zero_of_MVBoundHyp` gives, for `1 ≤ D t`, the zero-free
width `1/(1536·log(|t|+2)·(D t)⁴)`, and with `D t ≤ (log(|t|+2))²` the
width `1/(1536·(log(|t|+2))⁹)`
(`riemannZeta_ne_zero_of_MVBoundHyp_log_sq`), explicit constants tracked
in the proofs. The chain from a strip bound is complete:
`norm_deriv_riemannZeta_le_of_strip` derives
`‖ζ'(w)‖ ≤ 4C(|t|+3)^θ` from `StripBoundHyp C θ` on
`1/2 ≤ Re ≤ 3/2` by Cauchy's estimate
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, Liouville.lean:79);
`mvBoundHyp_of_stripBoundHyp` converts this to `MVBoundHyp` with
`D t = 4C(|t|+3)^θ` by the segment mean-value theorem; and
`riemannZeta_ne_zero_of_stripBoundHyp` assembles the resulting
conditional zero-free region of width
`1/(393216·C⁴·log(|t|+2)·(|s.im|+3)^{4θ})`. The sharp `1/log|t|` width
would require `D t ≪ log|t|`, which no polynomial strip bound supplies.

**Why (A) does not close (honest arithmetic).** The classical
`1/log|t|` width needs, via the computation in
`riemannZeta_ne_zero_of_MVBoundHyp`, a Lipschitz constant
`D t ≪ log(|t|+2)` (so that `η·log(|t|)·D(t)⁴ ≪ 1` at
`η = c/log|t|`), or an interpolation-with-zero bound of the same
strength. The derivative bound available from a polynomial strip bound
is `D t ≍ (|t|+2)^θ`, and the bound available from the line bound alone
(by Cauchy on a disc of radius `≍1/log|t|` around `1+it`) is
`D t ≍ (log|t|)²`, giving only width `(log|t|)^{-9}` as proved
conditionally above. Moreover Mathlib's Hadamard three-lines theorem
(`Complex.norm_le_interp_of_mem_verticalClosedStrip'`, Hadamard.lean:611)
requires `BddAbove ((norm ∘ f) '' verticalClosedStrip l u)` on the
*whole infinite strip*; `ζ` is unbounded on every vertical strip, so it
cannot be applied to `ζ` directly — a damping factor
`exp(-ε(s-s₀)²)` and `ε`-tracking, or a localized three-lines variant,
would be needed, and neither is in Mathlib. The missing inputs for (A)
are therefore exactly: (i) a `Γ(σ+it)` decay bound with
`e^{-π|t|/2}` cancelled against `cos(πs/2)` (only the imaginary-axis
case is proved here, via reflection); (ii) a damped/localized
three-lines interpolation; (iii) a derivative bound `≪ log|t|` near
`Re s = 1`. None is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-- **Γ bound from the integral representation:** for `Re s > 0`,
`‖Γ(s)‖ ≤ Γ(Re s)` (real Gamma), by
`Complex.Gamma_eq_integral` and `norm_integral_le_integral_norm`
(the integrand's modulus is `e^{-x}·x^{Re s - 1}`). Note this bound is
uniform in `Im s` but loses the true exponential decay of `Γ(σ+it)`
in `t`; see the file header. -/
theorem norm_Gamma_le_realGamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  have hreal : Real.Gamma s.re
      = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (s.re - 1) :=
    Real.Gamma_eq_integral hs
  rw [hreal, Complex.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  have hre : (s - 1).re = s.re - 1 := by simp
  simp only [norm_mul, Complex.norm_real]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- **Real Γ on `[1/2, 2]`:** `Γ(σ) ≤ 2` for `σ ∈ [1/2, 2]`, by
log-convexity (`Real.convexOn_Gamma`, BohrMollerup.lean:122):
`Γ(σ)` is at most the max of the endpoint values `Γ(1/2) = √π ≤ 2`
and `Γ(2) = 1`. -/
theorem realGamma_le_two_of_mem_Icc {σ : ℝ} (h1 : (1 : ℝ) / 2 ≤ σ) (h2 : σ ≤ 2) :
    Real.Gamma σ ≤ 2 := by
  have hπ : Real.sqrt Real.pi ≤ 2 := by
    calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt Real.pi_le_four
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmem1 : (1 : ℝ) / 2 ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hmem2 : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hmemσ : σ ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith
  set θ : ℝ := (σ - 1 / 2) / (3 / 2) with hθdef
  have hθ0 : (0 : ℝ) ≤ θ := by
    rw [hθdef]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
  have hσeq : σ = (1 - θ) * (1 / 2) + θ * 2 := by
    rw [hθdef]; field_simp; ring
  have hconv := Real.convexOn_Gamma.2 hmem1 hmem2 (sub_nonneg.mpr hθ1) hθ0
    (by ring : (1 - θ) + θ = 1)
  simp only [smul_eq_mul] at hconv
  have hG1 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    have h := Real.Gamma_nat_eq_factorial 1
    norm_num at h ⊢
  rw [hG1, hG2] at hconv
  rw [hσeq]
  refine hconv.trans ?_
  calc (1 - θ) * Real.sqrt Real.pi + θ * 1
      ≤ (1 - θ) * 2 + θ * 1 := by
        have hle := mul_le_mul_of_nonneg_left hπ (sub_nonneg.mpr hθ1)
        linarith [hle]
    _ ≤ 2 := by linarith [hθ0, hθ1]

/-- **Uniform bound right of `3/2`:** `‖ζ(s)‖ ≤ 3` for `Re s ≥ 3/2`,
from Phase 150's `norm_riemannZeta_le_of_one_lt_re`
(`‖ζ(s)‖ ≤ 1 + 1/(Re s - 1) ≤ 1 + 2 = 3`). -/
theorem norm_riemannZeta_le_three_of_three_half_le_re {s : ℂ} (hs : (3 : ℝ) / 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 3 := by
  have hs1 : 1 < s.re := by linarith
  refine (norm_riemannZeta_le_of_one_lt_re hs1).trans ?_
  have h1 : (1 : ℝ) / (s.re - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < s.re - 1)]
    linarith
  linarith

/-- **Functional equation, norm form:** for `s` not a nonpositive
integer and `s ≠ 1`, `‖ζ(1-s)‖ = 2·(2π)^{-(Re s)}·‖Γ(s)‖·‖cos(πs/2)‖·‖ζ(s)‖`,
from Mathlib's `riemannZeta_one_sub` (RiemannZeta.lean:178). -/
theorem riemannZeta_norm_one_sub {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) :
    ‖riemannZeta (1 - s)‖
      = 2 * (2 * Real.pi) ^ (-s.re) * ‖Complex.Gamma s‖
        * ‖Complex.cos (Real.pi * s / 2)‖ * ‖riemannZeta s‖ := by
  rw [riemannZeta_one_sub hs hs']
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by norm_cast
  have hnorm : ‖((2 * (Real.pi : ℂ)) ^ (-s))‖ = (2 * Real.pi) ^ (-s.re) := by
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpi]
    simp
  simp only [norm_mul, Complex.norm_two, hnorm]

/-- **Reflection-formula bound on the imaginary axis:** for real
`t ≠ 0`, writing `s = it`,
`π/(2|t|) ≤ ‖Γ(it)·cos(πit/2)‖²`. From
`Complex.Gamma_mul_Gamma_one_sub` (Beta.lean:398):
`|Γ(it)|²·|t| = π/|sinh(πt)|`, and
`|cos(πit/2)|² = cosh²(πt/2)`, with
`sinh(πt) = 2·sinh(πt/2)·cosh(πt/2)` and `cosh ≥ |sinh|`. -/
theorem le_norm_Gamma_mul_cos_I_sq {t : ℝ} (ht : t ≠ 0) :
    Real.pi / (2 * |t|) ≤ ‖Complex.Gamma ((t : ℂ) * Complex.I)
      * Complex.cos (Real.pi * ((t : ℂ) * Complex.I) / 2)‖ ^ 2 := by
  set s : ℂ := (t : ℂ) * Complex.I with hsdef
  have hsne : s ≠ 0 := by
    rw [hsdef, mul_ne_zero_iff]
    exact ⟨Complex.ofReal_ne_zero.mpr ht, Complex.I_ne_zero⟩
  have hneg : -s = (starRingEnd ℂ) s := by
    rw [hsdef]; simp [Complex.conj_ofReal]
  have hΓ1 : Complex.Gamma (1 - s) = (-s) * Complex.Gamma (-s) := by
    have h := Complex.Gamma_add_one (-s) (neg_ne_zero.mpr hsne)
    rwa [show (-s) + 1 = 1 - s by ring] at h
  have hΓconj : Complex.Gamma (-s) = (starRingEnd ℂ) (Complex.Gamma s) := by
    have h := Complex.Gamma_conj s
    rwa [← hneg] at h
  have hΓ1norm : ‖Complex.Gamma (1 - s)‖ = |t| * ‖Complex.Gamma s‖ := by
    rw [hΓ1, hΓconj, norm_mul, Complex.norm_conj, norm_neg, hsdef, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  have hsinnorm : ‖Complex.sin (Real.pi * s)‖ = |Real.sinh (Real.pi * t)| := by
    have h1 : Real.pi * s = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      rw [hsdef]; push_cast; ring
    rw [h1, Complex.sin_mul_I]
    have h2 : Complex.sinh (((Real.pi * t : ℝ)) : ℂ) = ((Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
      simp [Complex.sinh]
    rw [h2, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hcosnorm : ‖Complex.cos (Real.pi * s / 2)‖ = Real.cosh (Real.pi * t / 2) := by
    have h1 : Real.pi * s / 2 = ((Real.pi * t / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hsdef]; push_cast; ring
    rw [h1, Complex.cos_mul_I]
    have h2 : Complex.cosh (((Real.pi * t / 2 : ℝ)) : ℂ)
        = ((Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) := by
      simp [Complex.cosh]
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((Real.cosh_pos _).le)]
  have hΓnorm : ‖Complex.Gamma s‖ ^ 2
      = Real.pi / (|t| * |Real.sinh (Real.pi * t)|) := by
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hrefl
    simp only [norm_mul, hΓ1norm, Complex.norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hnorm
    rw [hsinnorm] at hnorm
    have hπ0 : (0 : ℝ) < Real.pi := Real.pi_pos
    have ht0 : (0 : ℝ) < |t| := abs_pos.mpr ht
    have hsin : (0 : ℝ) < |Real.sinh (Real.pi * t)| := by
      rw [abs_pos]
      exact Real.sinh_ne_zero.mpr (mul_ne_zero (ne_of_gt hπ0) ht)
    have hmul := congrArg (fun y : ℝ => y * |Real.sinh (Real.pi * t)|) hnorm
    rw [div_mul_cancel₀ _ (ne_of_gt hsin)] at hmul
    have hc : (0 : ℝ) < |t| * |Real.sinh (Real.pi * t)| := mul_pos ht0 hsin
    field_simp [ne_of_gt hc]
    calc ‖Complex.Gamma s‖ ^ 2 * |t| * |Real.sinh (Real.pi * t)|
        = (‖Complex.Gamma s‖ * (|t| * ‖Complex.Gamma s‖))
          * |Real.sinh (Real.pi * t)| := by ring
      _ = Real.pi := hmul
  have hsinh2 : |Real.sinh (Real.pi * t)|
      = 2 * |Real.sinh (Real.pi * t / 2)| * Real.cosh (Real.pi * t / 2) := by
    have h := Real.sinh_two_mul (Real.pi * t / 2)
    have h2 : Real.pi * t = 2 * (Real.pi * t / 2) := by ring
    rw [h2, h, abs_mul, abs_mul]
    simp [abs_of_nonneg ((Real.cosh_pos _).le)]
  have hge : |Real.sinh (Real.pi * t / 2)| ≤ Real.cosh (Real.pi * t / 2) := by
    have h := Real.cosh_sq_sub_sinh_sq (Real.pi * t / 2)
    have h1 : (Real.sinh (Real.pi * t / 2)) ^ 2 ≤ (Real.cosh (Real.pi * t / 2)) ^ 2 := by
      nlinarith [h]
    have h2 : |Real.sinh (Real.pi * t / 2)| ^ 2 ≤ (Real.cosh (Real.pi * t / 2)) ^ 2 := by
      rwa [sq_abs] 
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) ((Real.cosh_pos _).le)
      (by norm_num : (2 : ℕ) ≠ 0)).mp h2
  rw [norm_mul, mul_pow, hΓnorm, hcosnorm, hsinh2]
  have ht0 : (0 : ℝ) < |t| := abs_pos.mpr ht
  have hπ0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hc0 : (0 : ℝ) < Real.cosh (Real.pi * t / 2) := Real.cosh_pos _
  have hs0 : (0 : ℝ) < |Real.sinh (Real.pi * t / 2)| := by
    rw [abs_pos]
    exact Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero (ne_of_gt hπ0) ht) (by norm_num))
  have hfrac : Real.pi / (|t| * (2 * |Real.sinh (Real.pi * t / 2)|
        * Real.cosh (Real.pi * t / 2))) * Real.cosh (Real.pi * t / 2) ^ 2
      = Real.pi * Real.cosh (Real.pi * t / 2)
        / (2 * |t| * |Real.sinh (Real.pi * t / 2)|) := by
    field_simp
  rw [hfrac]
  have hge' : Real.pi / (2 * |t|) ≤ Real.pi * Real.cosh (Real.pi * t / 2)
      / (2 * |t| * |Real.sinh (Real.pi * t / 2)|) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ Real.pi * (2 * |t|))
    nlinarith [h1, ht0, hπ0, hc0, hs0]
  exact hge'

/-- **ζ on the imaginary axis:** for `|t| ≥ 2`,
`‖ζ(it)‖ ≤ √|t| · (4 + log(|t|+2))`, by the functional equation at
`s = it`, `le_norm_Gamma_mul_cos_I_sq`, and Phase 150's line bound
`norm_riemannZeta_one_add_I_le` at `-t`. This is the reflection-formula
strip fragment on `Re s = 0`; interpolation to `1/2 ≤ Re s ≤ 3/2`
would additionally need a damped three-lines argument (see header). -/
theorem norm_riemannZeta_I_mul_le {t : ℝ} (ht : 2 ≤ |t|) :
    ‖riemannZeta ((t : ℂ) * Complex.I)‖
      ≤ Real.sqrt |t| * (4 + Real.log (|t| + 2)) := by
  have ht0 : t ≠ 0 := by
    intro h; rw [h] at ht; norm_num at ht
  set s : ℂ := (t : ℂ) * Complex.I with hsdef
  have hsne1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [hsdef] at him
    rw [him] at ht; norm_num at ht
  have hsns : ∀ n : ℕ, s ≠ -n := by
    intro n h
    by_cases hn : n = 0
    · subst hn; simp at h; exact ht0 (by simpa [hsdef] using congrArg Complex.im h)
    · have him := congrArg Complex.im h
      simp [hsdef] at him
      rw [him] at ht; norm_num at ht
  have hFE := riemannZeta_norm_one_sub (s := s) hsns hsne1
  have hre : s.re = 0 := by simp [hsdef]
  rw [hre] at hFE
  simp only [neg_zero, Real.rpow_zero, mul_one] at hFE
  have h1s : (1 - s) = 1 + Complex.I * ((-t : ℝ) : ℂ) := by
    rw [hsdef]; push_cast; ring
  have hline : ‖riemannZeta (1 - s)‖ ≤ 4 + Real.log (|t| + 2) := by
    rw [h1s]
    have h := norm_riemannZeta_one_add_I_le (t := -t) (by simpa using ht)
    simpa using h
  have hΓcos := le_norm_Gamma_mul_cos_I_sq ht0
  have hsqrt : ‖riemannZeta s‖ ^ 2 ≤ |t| * (4 + Real.log (|t| + 2)) ^ 2 / 4 := by
    have hpos1 : (0 : ℝ) < ‖riemannZeta s‖ := by
      rw [norm_pos_iff]
      intro hz
      rw [hz] at hFE
      simp only [norm_zero, mul_zero] at hFE
      have : ‖riemannZeta (1 - s)‖ = 0 := by rw [hFE]
      rw [norm_eq_zero] at this
      have hne := riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simp [hsdef])
      exact hne this
    have hΓpos : (0 : ℝ) < ‖Complex.Gamma s
        * Complex.cos (Real.pi * s / 2)‖ ^ 2 := by
      refine lt_of_lt_of_le ?_ hΓcos
      positivity
    have hprod : ‖riemannZeta (1 - s)‖
        = 2 * ‖Complex.Gamma s * Complex.cos (Real.pi * s / 2)‖ * ‖riemannZeta s‖ := by
      rw [hFE, norm_mul]
      ring
    have hsq : ‖riemannZeta (1 - s)‖ ^ 2
        = 4 * ‖Complex.Gamma s * Complex.cos (Real.pi * s / 2)‖ ^ 2 * ‖riemannZeta s‖ ^ 2 := by
      rw [hprod]; ring
    have hπ2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hmain : Real.pi / (2 * |t|) * (4 * ‖riemannZeta s‖ ^ 2)
        ≤ ‖riemannZeta (1 - s)‖ ^ 2 := by
      rw [hsq]
      have h1 := mul_le_mul_of_nonneg_right hΓcos (by positivity : (0 : ℝ) ≤ 4 * ‖riemannZeta s‖ ^ 2)
      nlinarith [h1]
    have hmain2 : ‖riemannZeta s‖ ^ 2
        ≤ (2 * |t| / Real.pi) * ‖riemannZeta (1 - s)‖ ^ 2 / 4 := by
      have ht0' : (0 : ℝ) < |t| := abs_pos.mpr ht0
      field_simp at hmain ⊢
      nlinarith [hmain, Real.pi_pos]
    refine hmain2.trans ?_
    have hline2 : ‖riemannZeta (1 - s)‖ ^ 2 ≤ (4 + Real.log (|t| + 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hline 2
    have hlognn : (0 : ℝ) ≤ 4 + Real.log (|t| + 2) := by
      have : (0 : ℝ) ≤ Real.log (|t| + 2) := by
        apply Real.log_nonneg; linarith [ht]
      linarith
    have hfac : (2 * |t| / Real.pi) / 4 ≤ |t| / 4 := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4),
        div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
      nlinarith [abs_pos.mpr ht0, hπ2]
    calc (2 * |t| / Real.pi) * ‖riemannZeta (1 - s)‖ ^ 2 / 4
        = ((2 * |t| / Real.pi) / 4) * ‖riemannZeta (1 - s)‖ ^ 2 := by ring
      _ ≤ (|t| / 4) * (4 + Real.log (|t| + 2)) ^ 2 :=
          mul_le_mul hfac hline2 (pow_nonneg (norm_nonneg _) 2) (by positivity)
      _ = |t| * (4 + Real.log (|t| + 2)) ^ 2 / 4 := by ring
  have hnn : (0 : ℝ) ≤ Real.sqrt |t| * (4 + Real.log (|t| + 2)) := by
    have hlognn : (0 : ℝ) ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [ht])
    positivity
  have hsq2 : ‖riemannZeta s‖ ^ 2 ≤ (Real.sqrt |t| * (4 + Real.log (|t| + 2))) ^ 2 := by
    have hsqrt_sq : (Real.sqrt |t|) ^ 2 = |t| := Real.sq_sqrt (abs_nonneg t)
    rw [mul_pow, hsqrt_sq]
    refine hsqrt.trans ?_
    have hnn2 : (0 : ℝ) ≤ |t| * (4 + Real.log (|t| + 2)) ^ 2 := by positivity
    linarith [hnn2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn (by norm_num : (2 : ℕ) ≠ 0)).mp hsq2

/-- **Uniform line bound on the closed strip `1 ≤ Re s ≤ 2`:**
`‖ζ(s)‖ ≤ 4 + log(|Im s|+2)` for `|Im s| ≥ 2`, extending Phase 150's
`norm_riemannZeta_one_add_I_le` from `Re s = 1` to `1 ≤ Re s ≤ 2`
by the same cutoff bound (`norm_riemannZeta_le_log_of_one_lt_re_le_two`
with `N = ⌈|t|⌉+1`, using `‖s-1‖ ≥ |t| ≥ 2` and `‖s‖ ≤ 2+|t|`). -/
theorem norm_riemannZeta_le_log_of_mem {s : ℂ} (h1 : 1 ≤ s.re) (h2 : s.re ≤ 2)
    (ht : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 4 + Real.log (|s.im| + 2) := by
  rcases eq_or_lt_of_le h1 with hreq | hrgt
  · have hs : s = 1 + Complex.I * ((s.im : ℝ) : ℂ) := by
      rw [← Complex.re_add_im s, ← hreq, mul_comm (((s.im : ℝ)) : ℂ) Complex.I]
      simp
    have him : (1 + Complex.I * ((s.im : ℝ) : ℂ)).im = s.im := by simp
    rw [hs, him]
    exact norm_riemannZeta_one_add_I_le ht
  · set N : ℕ := ⌈|s.im|⌉₊ + 1 with hNdef
    have htpos : (0 : ℝ) < |s.im| := by linarith [ht]
    have hceil_ge : |s.im| ≤ ((⌈|s.im|⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hN2 : 2 ≤ N := by
      have h2' : (2 : ℝ) ≤ ((⌈|s.im|⌉₊ : ℕ) : ℝ) := le_trans ht hceil_ge
      have h3 : 2 ≤ ⌈|s.im|⌉₊ := by exact_mod_cast h2'
      omega
    have hNlog : Real.log (N : ℝ) ≤ Real.log (|s.im| + 2) := by
      refine Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) ?_
      have hlt : ((⌈|s.im|⌉₊ : ℕ) : ℝ) < |s.im| + 1 := Nat.ceil_lt_add_one (abs_nonneg s.im)
      have hNcast : (N : ℝ) = ((⌈|s.im|⌉₊ : ℕ) : ℝ) + 1 := by
        rw [hNdef]; push_cast; ring
      rw [hNcast]; linarith
    have hNm1 : N - 1 = ⌈|s.im|⌉₊ := by simp [hNdef]
    have hbound := norm_riemannZeta_le_log_of_one_lt_re_le_two hrgt h2 hN2
    have hsne : s - 1 ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp at him
      rw [him] at ht; norm_num at ht
    have hint_le : 2 / ‖s - 1‖ ≤ 1 := by
      have hnorm : |s.im| ≤ ‖s - 1‖ := by
        have h := Complex.abs_im_le_norm (s - 1)
        have him : (s - 1).im = s.im := by simp
        rwa [him] at h
      rw [div_le_iff₀ (norm_pos_iff.mpr hsne), one_mul]
      linarith [hnorm, ht]
    have hsle : ‖s‖ ≤ 2 + |s.im| := by
      calc ‖s‖ = ‖((s.re : ℂ)) + Complex.I * ((s.im : ℝ) : ℂ)‖ := by
            rw [mul_comm Complex.I (((s.im : ℝ)) : ℂ), Complex.re_add_im]
        _ ≤ ‖((s.re : ℝ) : ℂ)‖ + ‖Complex.I * ((s.im : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |s.re| + |s.im| := by
            rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
        _ ≤ 2 + |s.im| := by
            have : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, h2⟩
            linarith
    have hrem_le : ‖s‖ * (((N - 1 : ℕ)) : ℝ)⁻¹ ≤ 2 := by
      rw [hNm1, ← div_eq_mul_inv]
      have hceilpos : (0 : ℝ) < ((⌈|s.im|⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le htpos hceil_ge
      calc ‖s‖ / ((⌈|s.im|⌉₊ : ℕ) : ℝ)
          ≤ (2 + |s.im|) / |s.im| := by
            rw [div_le_div_iff₀ hceilpos htpos]
            exact mul_le_mul hsle hceil_ge (abs_nonneg s.im) (by linarith [ht])
        _ ≤ 2 := by
            rw [div_le_iff₀ htpos]; linarith [ht]
    linarith [hbound, hNlog, hint_le, hrem_le]

/-- **3-4-1 product inequality:** for `σ > 1` and real `t`,
`1 ≤ ‖ζ(σ)‖³·‖ζ(σ+it)‖⁴·‖ζ(σ+2it)‖`, from Mathlib's
`DirichletCharacter.norm_LFunction_product_ge_one` at modulus `1`
(Nonvanishing.lean:314) via `LFunction_modOne_eq`. -/
theorem one_le_norm_riemannZeta_product {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖riemannZeta (σ : ℂ)‖ ^ 3
      * ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
      * ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
  have hx : (0 : ℝ) < σ - 1 := by linarith
  have hprod := DirichletCharacter.norm_LFunction_product_ge_one (N := 1)
    (χ := (1 : DirichletCharacter ℂ 1)) hx t
  have hpt1 : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = (σ : ℂ) := by push_cast; ring
  simp only [DirichletCharacter.LFunction_modOne_eq] at hprod
  rw [hpt1, norm_mul, norm_mul, norm_pow, norm_pow] at hprod
  exact hprod

/-- **Named hypothesis class (mean-value bound):** `ζ` is Lipschitz
on horizontal segments `u + it`, `3/4 ≤ u ≤ 5/4`, `|t| ≥ 2`, with
constant `D t`, whenever the left endpoint is a zero. This is the
input the 3-4-1 assembly actually consumes; see the file header for
what would be needed to derive it (`D t ≪ log(|t|+2)` for the sharp
`1/log|t|` width). -/
def MVBoundHyp (D : ℝ → ℝ) : Prop :=
  ∀ (β t σ : ℝ), (2 : ℝ) ≤ |t| → (3 : ℝ) / 4 ≤ β → β ≤ σ → σ ≤ (5 : ℝ) / 4 →
    riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 →
    ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ (σ - β) * D t

/-- **Conditional zero-free region (tier B, general Lipschitz
constant):** assuming `MVBoundHyp D` with `1 ≤ D t` for `|t| ≥ 2`,
`ζ(s) ≠ 0` for `|s.im| ≥ 2` and
`Re s ≥ 1 - 1/(1536·log(|s.im|+2)·(D s.im)⁴)`.
Explicit constant: with `L = log(|t|+2) ≥ log 4 > 1`, `η = 1 - β`,
`σ = 1 + η`, the 3-4-1 product is at most
`(2/η)³·(2η·D t)⁴·(6L) = 768·η·L·(D t)⁴ ≤ 1/2` when
`η ≤ 1/(1536·L·(D t)⁴)`, contradicting
`one_le_norm_riemannZeta_product`. The sharp classical width
`(log|t|)^{-1}` would require `D t ≪ log(|t|+2)`; with
`D t ≤ (log(|t|+2))²` the width is `(log|t|)^{-9}` (corollary
`riemannZeta_ne_zero_of_MVBoundHyp_log_sq` below). -/
theorem riemannZeta_ne_zero_of_MVBoundHyp {D : ℝ → ℝ} (hD : MVBoundHyp D)
    (hD1 : ∀ t : ℝ, 2 ≤ |t| → 1 ≤ D t)
    {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - 1 / (1536 * Real.log (|s.im| + 2) * (D s.im) ^ 4) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  intro hz
  set t : ℝ := s.im with htdef
  set β : ℝ := s.re with hβdef
  set L : ℝ := Real.log (|t| + 2) with hLdef
  have hL1 : (1 : ℝ) < L := by
    rw [hLdef]
    rw [Real.lt_log_iff_exp_lt (by linarith [ht] : (0 : ℝ) < |t| + 2)]
    have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    linarith [ht]
  have hLpos : (0 : ℝ) < L := by linarith
  have hβge : β ≥ 1 := by
    by_contra hlt
    push Not at hlt
    set η : ℝ := 1 - β with hηdef
    have hηpos : (0 : ℝ) < η := by linarith
    have hDt1 : (1 : ℝ) ≤ D t := hD1 t ht
    have hDtpos : (0 : ℝ) < D t := lt_of_lt_of_le zero_lt_one hDt1
    have hηle : η ≤ 1 / (1536 * L * (D t) ^ 4) := by
      rw [hηdef]; linarith [hreg]
    have hηsmall : η ≤ 1 / 4 := by
      refine hηle.trans ?_
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1536 * L * (D t) ^ 4)]
      have hD4 : (1 : ℝ) ≤ (D t) ^ 4 := one_le_pow₀ hDt1
      nlinarith [hL1.le, hD4]
    have hβ34 : (3 : ℝ) / 4 ≤ β := by linarith
    set σ : ℝ := 1 + η with hσdef
    have hσ1 : 1 < σ := by rw [hσdef]; linarith
    have hσ2 : σ ≤ 2 := by rw [hσdef]; linarith
    have hσ54 : σ ≤ (5 : ℝ) / 4 := by linarith [hηsmall]
    have hβσ : β ≤ σ := by rw [hσdef, hηdef]; linarith
    have hs_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by
      rw [hβdef, htdef, mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
      exact (Complex.re_add_im s).symm
    have hzβ : riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 := by
      rw [← hs_eq]; exact hz
    have hprod := one_le_norm_riemannZeta_product hσ1 t
    have hA : ‖riemannZeta (σ : ℂ)‖ ≤ 2 / η := by
      have h := (norm_riemannZeta_bounds (show 1 < ((σ : ℂ)).re by simp [hσ1])
        (show ((σ : ℂ)).re ≤ 2 by simp [hσ2])).2
      have hre : ((σ : ℂ)).re = σ := by simp
      rw [hre] at h
      have he : σ - 1 = η := by rw [hσdef]; ring
      rwa [he] at h
    have hC : ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ ≤ 6 * L := by
      have hre : ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).re = σ := by simp
      have him : ((σ : ℂ) + 2 * Complex.I * (t : ℂ)).im = 2 * t := by simp
      have h2t : |(2 : ℝ) * t| = 2 * |t| := by rw [abs_mul]; norm_num
      have h := norm_riemannZeta_le_log_of_mem (s := (σ : ℂ) + 2 * Complex.I * (t : ℂ))
        (by rw [hre]; linarith) (by rw [hre]; exact hσ2) (by
          rw [him, h2t]; linarith [ht])
      rw [him, h2t] at h
      refine h.trans ?_
      have hlog : Real.log (2 * |t| + 2) ≤ 2 * L := by
        have hle1 : 2 * |t| + 2 ≤ (|t| + 2) ^ 2 := by
          nlinarith [ht, abs_nonneg t]
        calc Real.log (2 * |t| + 2) ≤ Real.log ((|t| + 2) ^ 2) :=
              Real.log_le_log (by positivity) hle1
          _ = 2 * L := by rw [hLdef, Real.log_pow]; norm_num
      linarith [hlog, hL1]
    have hB : ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ 2 * η * D t := by
      have hmv := hD β t σ ht hβ34 hβσ hσ54 hzβ
      have hσβ : σ - β = 2 * η := by rw [hσdef, hηdef]; ring
      rwa [hσβ] at hmv
    have hApos : (0 : ℝ) ≤ ‖riemannZeta (σ : ℂ)‖ := norm_nonneg _
    have hBpos : (0 : ℝ) ≤ ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ := norm_nonneg _
    have hCpos : (0 : ℝ) ≤ ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖ := norm_nonneg _
    have hupper : ‖riemannZeta (σ : ℂ)‖ ^ 3
        * ‖riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
        * ‖riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))‖
        ≤ (2 / η) ^ 3 * (2 * η * D t) ^ 4 * (6 * L) := by
      apply mul_le_mul _ hC hCpos (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ hBpos hB 4) (by positivity) (by positivity)
      exact pow_le_pow_left₀ hApos hA 3
    have heq : (2 / η) ^ 3 * (2 * η * D t) ^ 4 * (6 * L) = 768 * η * L * (D t) ^ 4 := by
      field_simp
      ring
    have hfin : 768 * η * L * (D t) ^ 4 ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < 1536 * L * (D t) ^ 4 := by positivity
      have h1 : η * (1536 * L * (D t) ^ 4) ≤ 1 := (le_div_iff₀ hpos).mp hηle
      have he2 : (768 : ℝ) * η * L * (D t) ^ 4 = (η * (1536 * L * (D t) ^ 4)) / 2 := by ring
      rw [he2]; linarith [h1]
    linarith [hprod, hupper, heq, hfin]
  have hge1 : 1 ≤ s.re := by
    by_contra hlt
    push Not at hlt
    rw [hβdef] at hβge
    linarith [hβge, hlt]
  exact riemannZeta_ne_zero_of_one_le_re hge1 hz

/-- **Conditional zero-free region, `(log)²` Lipschitz constant:**
assuming `MVBoundHyp D` with `D t ≤ (log(|t|+2))²` for `|t| ≥ 2`,
`ζ(s) ≠ 0` for `|s.im| ≥ 2` and
`Re s ≥ 1 - 1/(1536·(log(|s.im|+2))⁹)`, by
`riemannZeta_ne_zero_of_MVBoundHyp` applied to `max (D ·) 1`. -/
theorem riemannZeta_ne_zero_of_MVBoundHyp_log_sq {D : ℝ → ℝ} (hD : MVBoundHyp D)
    (hDle : ∀ t : ℝ, 2 ≤ |t| → D t ≤ (Real.log (|t| + 2)) ^ 2)
    {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - 1 / (1536 * (Real.log (|s.im| + 2)) ^ 9) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  have hD' : MVBoundHyp (fun t => max (D t) 1) := by
    intro β t σ ht' hβ34 hβσ hσ54 hz
    refine (hD β t σ ht' hβ34 hβσ hσ54 hz).trans ?_
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hβσ)
  have h1' : ∀ t : ℝ, 2 ≤ |t| → 1 ≤ max (D t) 1 := fun t _ => le_max_right _ _
  apply riemannZeta_ne_zero_of_MVBoundHyp hD' h1' ht
  have hL1 : (1 : ℝ) < Real.log (|s.im| + 2) := by
    rw [Real.lt_log_iff_exp_lt (by linarith [ht] : (0 : ℝ) < |s.im| + 2)]
    have h1 : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    linarith [ht]
  have hLpos : (0 : ℝ) < Real.log (|s.im| + 2) := by linarith [hL1]
  have hmax : max (D s.im) 1 ≤ (Real.log (|s.im| + 2)) ^ 2 :=
    max_le (hDle s.im ht) (one_le_pow₀ hL1.le)
  have h4 : (max (D s.im) 1) ^ 4 ≤ (Real.log (|s.im| + 2)) ^ 8 := by
    have h := pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _)) hmax 4
    have he : ((Real.log (|s.im| + 2)) ^ 2) ^ 4 = (Real.log (|s.im| + 2)) ^ 8 := by ring
    rwa [he] at h
  have hden : 1536 * Real.log (|s.im| + 2) * (max (D s.im) 1) ^ 4
      ≤ 1536 * (Real.log (|s.im| + 2)) ^ 9 := by
    have h := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 1536 * Real.log (|s.im| + 2))
    have he : Real.log (|s.im| + 2) * (Real.log (|s.im| + 2)) ^ 8
        = (Real.log (|s.im| + 2)) ^ 9 := by ring
    nlinarith [h, he]
  have hfrac : 1 / (1536 * (Real.log (|s.im| + 2)) ^ 9)
      ≤ 1 / (1536 * Real.log (|s.im| + 2) * (max (D s.im) 1) ^ 4) :=
    one_div_le_one_div_of_le (by positivity) hden
  linarith [hreg, hfrac]

/-- **Named hypothesis class (strip bound):** a polynomial bound
`‖ζ(s)‖ ≤ C·(|Im s|+2)^θ` on the strip `1/2 ≤ Re s ≤ 3/2`. This is
the convexity-type bound whose `Γ`-decay input is missing from
Mathlib (see the file header); only the boundary lines `Re s = 0`
(`norm_riemannZeta_I_mul_le`, with `√|t|` growth), `Re s ≥ 1`
(`norm_riemannZeta_le_log_of_mem`), and `Re s ≥ 3/2`
(`norm_riemannZeta_le_three_of_three_half_le_re`) are proved here. -/
def StripBoundHyp (C θ : ℝ) : Prop :=
  ∀ s : ℂ, (1 : ℝ) / 2 ≤ s.re → s.re ≤ (3 : ℝ) / 2 →
    ‖riemannZeta s‖ ≤ C * (|s.im| + 2) ^ θ

/-- **Derivative bound from a strip bound (Cauchy estimate):** under
`StripBoundHyp C θ` with `0 ≤ C`, `0 ≤ θ`, for `w` with
`3/4 ≤ Re w ≤ 5/4` and `|Im w| ≥ 2`,
`‖ζ'(w)‖ ≤ 4·C·(|Im w|+3)^θ`, by
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on the sphere of
radius `1/4` around `w` (which lies in `1/2 ≤ Re ≤ 3/2` and avoids the
pole at `1` since `|Im w| ≥ 2`). Consequently the segment mean-value
bound in `MVBoundHyp` holds with `D t = 4·C·(|t|+3)^θ` (mean value
theorem on `u ↦ ζ(u+it)`); feeding this `D` into
`riemannZeta_ne_zero_of_MVBoundHyp`-style assembly gives a
conditional zero-free region of width
`≍ 1/(C⁴·log(|t|+2)·(|t|+3)^{4θ})`. The sharp `1/log|t|` width would
require `D t ≪ log|t|`, i.e. `θ = 0` with `C(|t|+3)^θ ≪ log|t|`,
which no known strip bound near `Re s = 1` supplies. -/
theorem norm_deriv_riemannZeta_le_of_strip {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hstrip : StripBoundHyp C θ) {w : ℂ} (h1 : (3 : ℝ) / 4 ≤ w.re) (h2 : w.re ≤ (5 : ℝ) / 4)
    (h3 : 2 ≤ |w.im|) :
    ‖deriv riemannZeta w‖ ≤ 4 * C * (|w.im| + 3) ^ θ := by
  have hCbound : ∀ z ∈ Metric.sphere w ((1 : ℝ) / 4), ‖riemannZeta z‖
      ≤ C * (|w.im| + 3) ^ θ := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    have hdist : ‖z - w‖ = 1 / 4 := by rw [dist_eq_norm] at hz; exact hz
    have hre : (1 : ℝ) / 2 ≤ z.re ∧ z.re ≤ (3 : ℝ) / 2 := by
      have h := Complex.abs_re_le_norm (z - w)
      have hre2 : |(z - w).re| ≤ 1 / 4 := by rw [hdist] at h; exact h
      have hzi : (z - w).re = z.re - w.re := by simp
      rw [hzi] at hre2
      constructor <;> linarith [abs_le.mp hre2, h1, h2]
    have him : |z.im| + 2 ≤ |w.im| + 3 := by
      have h := Complex.abs_im_le_norm (z - w)
      rw [hdist] at h
      have hzi : (z - w).im = z.im - w.im := by simp
      rw [hzi] at h
      have h1' := (abs_le.mp h).2
      have h2' := (abs_le.mp h).1
      have hle : z.im ≤ |w.im| + 1 / 4 := by linarith [le_abs_self w.im]
      have hge : -z.im ≤ |w.im| + 1 / 4 := by linarith [neg_le_abs w.im]
      linarith [abs_le.mpr ⟨by linarith, hle⟩]
    refine (hstrip z hre.1 hre.2).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith [abs_nonneg z.im]) him hθ) hC
  have hne1 : ∀ z ∈ Metric.closedBall w ((1 : ℝ) / 4), z ≠ 1 := by
    intro z hz hzi
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him := Complex.abs_im_le_norm (z - w)
    have hzi2 : (z - w).im = -w.im := by rw [hzi]; simp
    rw [hzi2, abs_neg] at him
    have hle : |w.im| ≤ 1 / 4 := him.trans hz
    linarith [h3, hle]
  have hdiff : DiffContOnCl ℂ riemannZeta (Metric.ball w ((1 : ℝ) / 4)) := by
    have h1' : DifferentiableOn ℂ riemannZeta (Metric.ball w ((1 : ℝ) / 4)) := by
      intro z hz
      exact (differentiableAt_riemannZeta (hne1 z (Metric.ball_subset_closedBall hz))).differentiableWithinAt
    have h2' : ContinuousOn riemannZeta (closure (Metric.ball w ((1 : ℝ) / 4))) := by
      have hcont : ContinuousOn riemannZeta (Metric.closedBall w ((1 : ℝ) / 4)) :=
        fun z hz => (differentiableAt_riemannZeta (hne1 z hz)).continuousAt.continuousWithinAt
      exact hcont.mono Metric.closure_ball_subset_closedBall
    exact ⟨h1', h2'⟩
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := riemannZeta)
    (c := w) (R := 1 / 4) (C := C * (|w.im| + 3) ^ θ) (by norm_num) hdiff hCbound
  refine h.trans_eq ?_
  field_simp

/-- **Mean-value bound from a strip bound:** under `StripBoundHyp C θ`
with `0 ≤ C`, `0 ≤ θ`, `MVBoundHyp (fun t => 4·C·(|t|+3)^θ)` holds:
on the segment `u + it`, `3/4 ≤ β ≤ u ≤ σ ≤ 5/4`, the derivative
bound `norm_deriv_riemannZeta_le_of_strip` applies at every point
(`Re ∈ [3/4,5/4]`, `|Im| = |t| ≥ 2`, point `≠ 1`), and
`norm_image_sub_le_of_norm_deriv_le_segment'` gives the Lipschitz
bound with constant `4·C·(|t|+3)^θ`. -/
theorem mvBoundHyp_of_stripBoundHyp {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hstrip : StripBoundHyp C θ) :
    MVBoundHyp (fun t => 4 * C * (|t| + 3) ^ θ) := by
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
        ≤ 4 * C * (|t| + 3) ^ θ := by
    intro u hu
    rw [Set.mem_Ico] at hu
    have h := norm_deriv_riemannZeta_le_of_strip hC hθ hstrip
      (w := ((u : ℂ) + Complex.I * (t : ℂ))) (by simp; linarith [hu.1, hβ34])
      (by simp; linarith [hu.2.le, hβσ, hσ54]) (by simp; linarith [ht])
    simpa using h
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound σ
    (Set.right_mem_Icc.mpr hβσ)
  simp only [hz, sub_zero] at h
  exact h.trans_eq (mul_comm _ _)

/-- **Conditional zero-free region from a strip bound (tier B):**
assuming `StripBoundHyp C θ` with `1 ≤ C`, `0 ≤ θ`,
`ζ(s) ≠ 0` for `|s.im| ≥ 2` and
`Re s ≥ 1 - 1/(1536·log(|s.im|+2)·(4·C·(|s.im|+3)^θ)⁴)`
(i.e. width `1/(393216·C⁴·log(|s.im|+2)·(|s.im|+3)^{4θ})`),
by `mvBoundHyp_of_stripBoundHyp` and
`riemannZeta_ne_zero_of_MVBoundHyp`. With a convexity exponent
`θ = 1/2` this is a width `≍ 1/(|t|² log|t|)` region; the sharp
classical `1/log|t|` width is *not* obtained (see the file header). -/
theorem riemannZeta_ne_zero_of_stripBoundHyp {C θ : ℝ} (hC : 1 ≤ C) (hθ : 0 ≤ θ)
    (hstrip : StripBoundHyp C θ)
    {s : ℂ} (ht : 2 ≤ |s.im|)
    (hreg : 1 - 1 / (1536 * Real.log (|s.im| + 2)
      * (4 * C * (|s.im| + 3) ^ θ) ^ 4) ≤ s.re) :
    riemannZeta s ≠ 0 := by
  refine riemannZeta_ne_zero_of_MVBoundHyp
    (mvBoundHyp_of_stripBoundHyp (le_trans zero_le_one hC) hθ hstrip) ?_ ht hreg
  intro t ht'
  have hbase : (1 : ℝ) ≤ (|t| + 3) ^ θ :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) hθ
  have hC1 : (0 : ℝ) ≤ (|t| + 3) ^ θ := by positivity
  nlinarith [hC, hbase, hC1, Real.rpow_nonneg (by linarith [abs_nonneg t] : (0 : ℝ) ≤ |t| + 3) θ]

end ProofGen.Erdos479
