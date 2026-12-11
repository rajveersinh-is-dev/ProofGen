module

public import ProofGen.Erdos479.Phase176PiPsiConv
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Erdős Problem 479: Phase 177 — sharp zero-free width `δ(T) = c/log(T+2)`:
# 3-4-1 log-derivative assembly and the Borel–Carathéodory obstruction

## Goal and outcome

Goal: the classical zero-free region `ζ(σ+it) ≠ 0` for
`σ > 1 - c/log(|t|+2)`, `|t| ≥ 2`, with an explicit constant, via the
additive 3-4-1 inequality and a Borel–Carathéodory log-derivative bound.
Outcome: **tier B**. The 3-4-1 log-derivative inequality is proved
unconditionally from Mathlib's Dirichlet series of `Λ`
(`additive_three_four_one`); the `σ`-term bound `-ζ'/ζ(σ) ≤ 1/(σ-1)+C₁`
is proved unconditionally (`exists_neg_logDeriv_zeta_le`, constant `C₁`
from compactness of `ζ₁'/ζ₁` on `[1,3/2]`); the near-zero
principal-part input is isolated as the named hypothesis
`ZeroPrincipalPartHyp177 K`; and the sharp-width assembly is proved
(`riemannZeta_ne_zero_of_logDeriv_zeroPrincipalPart177`, and the
existential form `exists_riemannZeta_ne_zero_sharp177`): for
`|Im s| ≥ 2` and
`Re s ≥ 1 - c/log(|Im s|+2)` with `c = delta177 C₁ K B / 6`,
`delta177 C₁ K B = min(1/2, (3/7)/(2(3C₁+4K+2B)+1))`, one has `ζ(s) ≠ 0`
(the assembly also uses the named norm bound `LogDerivBound177 c A B`
with `A ≤ 1` for the `σ+2it` term). The Borel–Carathéodory route is
analysed and a BC derivative-bound fragment is proved
(`norm_deriv_le_of_borelCaratheodory`); the quantified obstruction is
computed in the last section below.

## Mathlib inventory (exact names, checked in this checkout)

* Borel–Carathéodory: `Complex.borelCaratheodory_zero (hM : 0 < M)
  (hf : DifferentiableOn ℂ f (ball 0 R)) (hf₁ : Set.MapsTo f (ball 0 R)
  {z | z.re ≤ M}) (hR : 0 < R) (hz : z ∈ ball 0 R) (hf₂ : f 0 = 0) :
  ‖f z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖)` and the general version
  `Complex.borelCaratheodory … : ‖f z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖)
  + ‖f 0‖ * (R + ‖z‖) / (R - ‖z‖)`
  (`Mathlib/Analysis/Complex/BorelCaratheodory.lean:86,109`).
* Log of a holomorphic function: `Complex.hasDerivAt_log {z : ℂ}
  (hz : z ∈ Complex.slitPlane) : HasDerivAt Complex.log z⁻¹ z` and
  `Complex.differentiableAt_log {z : ℂ} (hz : z ∈ slitPlane) :
  DifferentiableAt ℂ Complex.log z`
  (`Mathlib/Analysis/SpecialFunctions/Complex/LogDeriv.lean:36,40`);
  the real `DifferentiableAt.log`/`DifferentiableOn.log`
  (`Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean:163,187`).
* Maximum modulus: `Complex.norm_le_of_forall_mem_frontier_norm_le
  {f : E → F} {U : Set E} (hU : IsBounded U) (hd : DiffContOnCl ℂ f U)
  {C : ℝ} (hC : ∀ z ∈ frontier U, ‖f z‖ ≤ C) {z : E}
  (hz : z ∈ closure U) : ‖f z‖ ≤ C`
  (`Mathlib/Analysis/Complex/AbsMax.lean:404`).
* Harmonic mean value:
  `InnerProductSpace.HarmonicOnNhd.circleAverage_eq
  (hf : HarmonicOnNhd f (closedBall c |R|)) : circleAverage f c R = f c`
  (`Mathlib/Analysis/Complex/Harmonic/MeanValue.lean:67`; also
  `HarmonicContOnCl.circleAverage_eq`).
* `ζ` near `1`: `riemannZeta_eq_inv_sub_mul {s : ℂ} (hs : s ≠ 1) :
  riemannZeta s = (s - 1)⁻¹ * riemannZeta₁ s`
  (`Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean:577`), with
  `differentiable_riemannZeta₁`, `riemannZeta_eq_inv_sub_add`,
  `deriv_riemannZeta_eq_neg_inv_sub_sq_add` in the same file.
* `Λ` Dirichlet series: `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
  {s : ℂ} (hs : 1 < s.re) :
  L (fun n => ↑(Λ n)) s = -deriv riemannZeta s / riemannZeta s`
  (`Mathlib/NumberTheory/LSeries/Dirichlet.lean:439`) and
  `ArithmeticFunction.LSeriesSummable_vonMangoldt`.
* Real part of a sum: `Complex.re_tsum (h : Summable f) :
  (∑' a, f a).re = ∑' a, (f a).re` (`Mathlib/Analysis/Complex/Basic.lean:605`).

## The two 3-4-1 forms and why the multiplicative one cannot give `1/log`

For `σ > 1`, `3 + 4 cos θ + cos 2θ = 2(1+cos θ)² ≥ 0` applied to
`θ = t log n` and `Λ(n)n^{-σ}` gives the *additive* form
`0 ≤ 3·(-ζ'/ζ)(σ) + 4·Re(-ζ'/ζ)(σ+it) + Re(-ζ'/ζ)(σ+2it)`
(`additive_three_four_one`); exponentiating gives Phase 151's
`1 ≤ ‖ζ(σ)‖³‖ζ(σ+it)‖⁴‖ζ(σ+2it)‖`.

Suppose `ζ(β+it) = 0`, `|t| ≥ 2`, `1-β = δ₁/L`, and take
`σ = 1 + δ/L` (`L = log(|t|+2)`). Near the zero,
`Re(-ζ'/ζ)(σ+it) ≤ -1/(σ-β) + O(L)` (principal part; the named input
`ZeroPrincipalPartHyp177`), at `σ` we have
`(-ζ'/ζ)(σ) ≤ 1/(σ-1) + O(1)` (`exists_neg_logDeriv_zeta_le`), and at
`σ+2it` `Re(-ζ'/ζ)(σ+2it) ≤ O(L)` by the named norm bound
`LogDerivBound177` with exponent `A ≤ 1` (a polynomial strip bound alone
gives only a polynomial power here: it bounds `ζ`, not `ζ'/ζ`). Hence
`4/(σ-β) ≤ 3/(σ-1) + O(L)`, i.e. `4/(δ+δ₁) ≤ 3/δ + O(1)` after
multiplying by `L`: a contradiction for `δ₁ ≤ δ/6` and `δ` small
(`four_div_lt_three_div_add`). This is the sharp `1/log` mechanism.

The *multiplicative* form only gives `log|ζ(σ+it)| ≤ log(σ-β) + O(L)`,
and `log|ζ(σ)| ≤ log(L/δ)`, `log|ζ(σ+2it)| ≤ log L`: the resulting
inequality is `0 ≤ log δ + O(L)` (the `4 log(σ-β)` and `-3 log δ`
terms cancel), giving only `δ ≳ e^{-CL}`, i.e. width `|t|^{-C}`. So the
additive form is strictly necessary; this is why
`additive_three_four_one` is the main unconditional content here.

## The BC obstruction (quantified)

Take the disc `D(c, R)` with `c = 1 + η + it`, `R = 2η`, `η = δ/L`.
On it `Re ζ ≤ M` with `M ≪ L` *if* the interpolation bound of Phases
155/156 is available down to `Re = 1-η` (it is not: the proved
interpolation is on `[1,2]` and `[0,1]` with polynomial loss). BC then
bounds `sup_{|z-c| ≤ R/2} ‖ζ z‖ ≤ 2M + 3‖ζ c‖`, and Cauchy on the
radius `R/4` sphere gives `‖ζ' c‖ ≤ 8M/R`. With the Phase 160 lower
bound `‖1/ζ c‖ ≤ 6000 Cd2³ Q160 t ≈ |t|^{15/32}(log t)^4`:

`‖ζ'(c)/ζ(c)‖ ≤ 8·M·6000·Cd2³·Q160(t)/R ≈ |t|^{15/32} (log t)^{O(1)} / δ`.

This is the quantified obstruction: a *polynomial* power of `|t|` at
the critical point, versus `≪ log` needed for the sharp width. Making
the disc radius `R → 0` does not help: `M` does shrink to `O(L)` (the
strip bound), but `1/ζ` on the shrinking disc is still only bounded
polynomially, so the quotient never becomes logarithmic. The missing
ingredient is a lower bound `‖1/ζ‖ ≪ (log t)^{O(1)}` near `Re = 1`
(essentially equivalent to the zero-free region being proved), or the
principal-part bound at zeros taken directly from Hadamard
factorization (the classical route).

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

/-! ## 3-4-1: the trigonometric kernel -/

/-- `3 + 4 cos θ + cos 2θ = 2 (1 + cos θ)^2 ≥ 0`: the kernel behind
the 3-4-1 inequality. -/
theorem three_four_one_trig_nonneg (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  have h : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have h2 : 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
    rw [h]; ring
  rw [h2]
  positivity

/-! ## 3-4-1: the additive log-derivative inequality -/

/-- Real part of a von Mangoldt L-series term:
`Re(Λ(n)/n^{σ+it}) = Λ(n)·n^{-σ}·cos(t log n)`. -/
theorem re_vonMangoldt_term (n : ℕ) (σ t : ℝ) :
    (((↑(ArithmeticFunction.vonMangoldt n) : ℂ)
        / (n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ))).re)
      = ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; ring
    set w : ℂ := (n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ)) with hwdef
    have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := (Complex.ofReal_log hnR.le).symm
    have hwre : w.re = (n : ℝ) ^ σ * Real.cos (t * Real.log n) := by
      have hcpow : w = Complex.exp (((Real.log n : ℝ) : ℂ)
          * ((σ : ℂ) + Complex.I * (t : ℂ))) := by
        rw [hwdef, Complex.cpow_def_of_ne_zero hnC, hlog]
      have harg : ((Real.log n : ℝ) : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))
          = ((σ * Real.log n : ℝ) : ℂ) + ((t * Real.log n : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcpow, harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
      rw [Real.rpow_def_of_pos hnR, mul_comm (Real.log n) σ]
    have hwnorm : ‖w‖ ^ 2 = (n : ℝ) ^ (2 * σ) := by
      have h1 : ‖w‖ = (n : ℝ) ^ σ := by
        rw [hwdef, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hnR]
        simp
      rw [h1, ← Real.rpow_natCast ((n : ℝ) ^ σ) 2, ← Real.rpow_mul hnR.le]
      ring_nf
    have hdiv : ((↑(ArithmeticFunction.vonMangoldt n) : ℂ) / w).re
        = ArithmeticFunction.vonMangoldt n * (w.re / ‖w‖ ^ 2) := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul]
      ring
    rw [hdiv, hwre, hwnorm]
    have hA : (n : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hnR σ).ne'
    have h1 : (n : ℝ) ^ σ * Real.cos (t * Real.log n) / (n : ℝ) ^ (2 * σ)
        = (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
      calc (n : ℝ) ^ σ * Real.cos (t * Real.log n) / (n : ℝ) ^ (2 * σ)
          = (n : ℝ) ^ σ * Real.cos (t * Real.log n)
            / ((n : ℝ) ^ σ * (n : ℝ) ^ σ) := by
            rw [show (2 : ℝ) * σ = σ + σ by ring, Real.rpow_add hnR]
        _ = Real.cos (t * Real.log n) / (n : ℝ) ^ σ :=
            mul_div_mul_left _ _ hA
        _ = (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
            rw [Real.rpow_neg hnR.le, div_eq_inv_mul, mul_comm]
    rw [h1, mul_assoc]

/-! ## 3-4-1: the additive log-derivative inequality -/

/-- **Additive 3-4-1 inequality:** for `σ > 1` and real `t`,
`0 ≤ 3·Re(-ζ'/ζ)(σ) + 4·Re(-ζ'/ζ)(σ+it) + Re(-ζ'/ζ)(σ+2it)`.

This is the differentiated (and strictly stronger near `Re = 1`) form of
Phase 151's `1 ≤ ‖ζ(σ)‖³‖ζ(σ+it)‖⁴‖ζ(σ+2it)‖`. It follows from
`L ↗Λ s = -ζ'(s)/ζ(s)` for `Re s > 1`
(`ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`), the
termwise kernel `3 + 4 cos θ + cos 2θ = 2(1+cos θ)² ≥ 0`
(`three_four_one_trig_nonneg`) applied with `θ = t log n`, and
`re_vonMangoldt_term`. -/
theorem additive_three_four_one {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re
      + 4 * (-(deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)))).re
      + (-(deriv riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ))
          / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)))).re := by
  set f : ℕ → ℂ := fun n => ↑(ArithmeticFunction.vonMangoldt n) with hfdef
  set s0 : ℂ := (σ : ℂ) with hs0def
  set s1 : ℂ := (σ : ℂ) + Complex.I * (t : ℂ) with hs1def
  set s2 : ℂ := (σ : ℂ) + 2 * Complex.I * (t : ℂ) with hs2def
  have h0 : 1 < s0.re := by rw [hs0def]; simpa using hσ
  have h1 : 1 < s1.re := by rw [hs1def]; simpa using hσ
  have h2 : 1 < s2.re := by rw [hs2def]; simpa using hσ
  have hf0 : f 0 = 0 := by simp [hfdef]
  -- the three Dirichlet series as `tsum`s
  have hval0 : (∑' n, f n / (n : ℂ) ^ s0) = -deriv riemannZeta s0 / riemannZeta s0 := by
    rw [← LSeries_def₀ hf0 s0]
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h0
  have hval1 : (∑' n, f n / (n : ℂ) ^ s1) = -deriv riemannZeta s1 / riemannZeta s1 := by
    rw [← LSeries_def₀ hf0 s1]
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1
  have hval2 : (∑' n, f n / (n : ℂ) ^ s2) = -deriv riemannZeta s2 / riemannZeta s2 := by
    rw [← LSeries_def₀ hf0 s2]
    exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h2
  have hsum0 : Summable (fun n => f n / (n : ℂ) ^ s0) := by
    have hs : s0 ≠ 0 := by
      intro h; rw [h] at h0; simp only [Complex.zero_re] at h0; linarith
    refine (ArithmeticFunction.LSeriesSummable_vonMangoldt h0).congr (fun n => ?_)
    exact LSeries.term_of_ne_zero' hs f n
  have hsum1 : Summable (fun n => f n / (n : ℂ) ^ s1) := by
    have hs : s1 ≠ 0 := by
      intro h; rw [h] at h1; simp only [Complex.zero_re] at h1; linarith
    refine (ArithmeticFunction.LSeriesSummable_vonMangoldt h1).congr (fun n => ?_)
    exact LSeries.term_of_ne_zero' hs f n
  have hsum2 : Summable (fun n => f n / (n : ℂ) ^ s2) := by
    have hs : s2 ≠ 0 := by
      intro h; rw [h] at h2; simp only [Complex.zero_re] at h2; linarith
    refine (ArithmeticFunction.LSeriesSummable_vonMangoldt h2).congr (fun n => ?_)
    exact LSeries.term_of_ne_zero' hs f n
  have hsum3 : Summable (fun n => (3 : ℂ) * (f n / (n : ℂ) ^ s0)) := hsum0.mul_left 3
  have hsum4 : Summable (fun n => (4 : ℂ) * (f n / (n : ℂ) ^ s1)) := hsum1.mul_left 4
  have hsum34 : Summable (fun n => (3 : ℂ) * (f n / (n : ℂ) ^ s0)
      + (4 : ℂ) * (f n / (n : ℂ) ^ s1)) := hsum3.add hsum4
  have hsumAll : Summable (fun n => ((3 : ℂ) * (f n / (n : ℂ) ^ s0)
      + (4 : ℂ) * (f n / (n : ℂ) ^ s1)) + f n / (n : ℂ) ^ s2) := hsum34.add hsum2
  -- linearity of `tsum`
  have hlin : 3 * (-deriv riemannZeta s0 / riemannZeta s0)
      + 4 * (-deriv riemannZeta s1 / riemannZeta s1)
      + (-deriv riemannZeta s2 / riemannZeta s2)
      = ∑' n, ((3 : ℂ) * (f n / (n : ℂ) ^ s0)
          + (4 : ℂ) * (f n / (n : ℂ) ^ s1) + f n / (n : ℂ) ^ s2) := by
    rw [← hval0, ← hval1, ← hval2]
    rw [← tsum_mul_left (f := fun n => f n / (n : ℂ) ^ s0) (a := 3)]
    rw [← tsum_mul_left (f := fun n => f n / (n : ℂ) ^ s1) (a := 4)]
    rw [← hsum3.tsum_add hsum4]
    exact (hsum34.tsum_add hsum2).symm
  -- real-part form of the combination
  have hassoc : 3 * (-(deriv riemannZeta s0 / riemannZeta s0)).re
      + 4 * (-(deriv riemannZeta s1 / riemannZeta s1)).re
      + (-(deriv riemannZeta s2 / riemannZeta s2)).re
      = (3 * (-deriv riemannZeta s0 / riemannZeta s0)
          + 4 * (-deriv riemannZeta s1 / riemannZeta s1)
          + (-deriv riemannZeta s2 / riemannZeta s2)).re := by
    simp only [div_eq_mul_inv, Complex.add_re, Complex.mul_re, Complex.neg_re]
    norm_num
    ring
  rw [hassoc, hlin, Complex.re_tsum hsumAll]
  refine tsum_nonneg (fun n => ?_)
  have hterm : ((3 : ℂ) * (f n / (n : ℂ) ^ s0) + (4 : ℂ) * (f n / (n : ℂ) ^ s1)
      + f n / (n : ℂ) ^ s2).re
      = 3 * ((f n / (n : ℂ) ^ s0).re) + 4 * ((f n / (n : ℂ) ^ s1).re)
        + (f n / (n : ℂ) ^ s2).re := by
    simp only [Complex.add_re, Complex.mul_re]
    norm_num
  rw [hterm]
  have e0 : f n / (n : ℂ) ^ s0
      = f n / (n : ℂ) ^ ((σ : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [hs0def]; simp
  have e2 : f n / (n : ℂ) ^ s2
      = f n / (n : ℂ) ^ ((σ : ℂ) + Complex.I * ((2 * t : ℝ) : ℂ)) := by
    rw [hs2def]; push_cast; ring_nf
  rw [e0, e2, hs1def, hfdef, re_vonMangoldt_term n σ 0, re_vonMangoldt_term n σ t,
    re_vonMangoldt_term n σ (2 * t)]
  have hcos2 : Real.cos ((2 * t) * Real.log n) = Real.cos (2 * (t * Real.log n)) := by
    rw [show (2 * t) * Real.log n = 2 * (t * Real.log n) by ring]
  rw [hcos2, zero_mul, Real.cos_zero, mul_one]
  have hA : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have htrig := three_four_one_trig_nonneg (t * Real.log n)
  nlinarith [mul_nonneg hA htrig]

/-! ## The `σ`-term bound `-ζ'/ζ(σ) ≤ 1/(σ-1) + O(1)`

Via `ζ = (s-1)⁻¹·ζ₁` (`riemannZeta_eq_inv_sub_mul`), `ζ'/ζ = -(s-1)⁻¹ + ζ₁'/ζ₁` and
`ζ₁'/ζ₁` is continuous on the compact interval `[1, 3/2]` (`ζ₁` is entire and
nonvanishing there), so it is bounded by compactness. -/

/-- `ζ₁(σ) ≠ 0` for `1 ≤ σ`: `ζ₁(1) = 1` and for `σ > 1`,
`ζ₁(σ) = (σ-1)ζ(σ)` with `ζ(σ) ≠ 0`. -/
theorem riemannZeta₁_ne_zero_of_mem_Icc {σ : ℝ} (h1 : 1 ≤ σ) :
    riemannZeta₁ ((σ : ℂ)) ≠ 0 := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h]; simp
  · have hσne : (σ : ℂ) ≠ 1 := by exact_mod_cast h.ne'
    have hζ : riemannZeta ((σ : ℂ)) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simpa using h1)
    have hmul : ((σ : ℂ) - 1) * riemannZeta ((σ : ℂ)) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hσne) hζ
    have hEq : riemannZeta₁ ((σ : ℂ)) = ((σ : ℂ) - 1) * riemannZeta ((σ : ℂ)) := by
      have h := riemannZeta_eq_inv_sub_mul hσne
      rw [h]
      field_simp
    rwa [hEq]

/-- **`σ`-term bound:** there is `C₁ ≥ 0` with
`Re(-ζ'/ζ)(σ) ≤ 1/(σ-1) + C₁` for `1 < σ ≤ 3/2`. -/
theorem exists_neg_logDeriv_zeta_le :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 3 / 2 →
      (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re ≤ 1 / (σ - 1) + C₁ := by
  have hcd : Continuous (deriv riemannZeta₁) :=
    (differentiable_riemannZeta₁.contDiff (n := 1)).continuous_deriv le_rfl
  have hcont : ContinuousOn
      (fun σ : ℝ => deriv riemannZeta₁ ((σ : ℂ)) / riemannZeta₁ ((σ : ℂ)))
      (Set.Icc 1 (3 / 2)) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact hcd.comp Complex.continuous_ofReal |>.continuousOn
    · exact differentiable_riemannZeta₁.continuous.comp Complex.continuous_ofReal
        |>.continuousOn
    · intro σ hσ
      exact riemannZeta₁_ne_zero_of_mem_Icc hσ.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun σ hσ hσ2 => ?_⟩
  have hmem : σ ∈ Set.Icc (1 : ℝ) (3 / 2) := ⟨hσ.le, hσ2⟩
  have hbound : ‖deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ)‖ ≤ C := hC σ hmem
  have hσne : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
  have hζ₁ : riemannZeta₁ ((σ : ℂ)) ≠ 0 := riemannZeta₁_ne_zero_of_mem_Icc hσ.le
  -- `ζ'/ζ = -(σ-1)⁻¹ + ζ₁'/ζ₁`
  have hsplit : deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)
      = -((σ : ℂ) - 1)⁻¹ + deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ) := by
    have hfun : riemannZeta =ᶠ[𝓝 ((σ : ℂ))] fun z => (z - 1)⁻¹ * riemannZeta₁ z := by
      filter_upwards [compl_singleton_mem_nhds hσne] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    have hd : deriv riemannZeta (σ : ℂ)
        = deriv (fun z => (z - 1)⁻¹ * riemannZeta₁ z) (σ : ℂ) := hfun.deriv_eq
    have hderiv : deriv (fun z : ℂ => (z - 1)⁻¹ * riemannZeta₁ z) (σ : ℂ)
        = -1 / ((σ : ℂ) - 1) ^ 2 * riemannZeta₁ (σ : ℂ)
          + ((σ : ℂ) - 1)⁻¹ * deriv riemannZeta₁ (σ : ℂ) := by
      have hc : DifferentiableAt ℂ (fun z : ℂ => (z - 1)⁻¹) (σ : ℂ) :=
        (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).inv (sub_ne_zero.mpr hσne)
      rw [deriv_fun_mul hc (differentiable_riemannZeta₁.differentiableAt)]
      rw [deriv_fun_inv''
        (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z - 1) (σ : ℂ))
        (sub_ne_zero.mpr hσne)]
      simp
    have hval : riemannZeta (σ : ℂ) = ((σ : ℂ) - 1)⁻¹ * riemannZeta₁ (σ : ℂ) :=
      riemannZeta_eq_inv_sub_mul hσne
    rw [hd, hderiv, hval]
    field_simp
  have hre : (-((σ : ℂ) - 1)⁻¹).re = -(1 / (σ - 1)) := by
    have hcast : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (((σ - 1 : ℝ) : ℂ))⁻¹ = (((σ - 1)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
    rw [hcast, h2, Complex.neg_re, Complex.ofReal_re, one_div]
  have hre2 : (deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ)).re ≤ C :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hbound)
  have hre3 : -C ≤ (deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ)).re :=
    (neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hbound))
  have h1 : (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re
      = 1 / (σ - 1) - (deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ)).re := by
    rw [Complex.neg_re, hsplit, Complex.add_re, hre]
    ring
  rw [h1]
  have h2 : (deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ)).re ≤ max C 0 :=
    hre2.trans (le_max_left _ _)
  have h3 : -(max C 0) ≤ (deriv riemannZeta₁ (σ : ℂ) / riemannZeta₁ (σ : ℂ)).re :=
    le_trans (neg_le_neg (le_max_left C 0)) hre3
  linarith

/-! ## Named inputs for the sharp width -/

/-- **Named input (Phase 177, norm form).** The logarithmic derivative of
`ζ` is bounded by `B·(log(|Im s|+2))^A` on the strip
`1 - c/log(|Im s|+2) ≤ Re s ≤ 2`, `|Im s| ≥ 2`, away from zeros.

This is the Borel–Carathéodory target. As documented in the file header,
BC with the best known lower bound for `1/ζ` (Phase 160) can only give a
polynomial power of `|t|` here, not a power of `log`. -/
def LogDerivBound177 (c A B : ℝ) : Prop :=
  ∀ s : ℂ, 2 ≤ |s.im| → s ≠ 1 →
    1 - c / Real.log (|s.im| + 2) ≤ s.re → s.re ≤ 2 →
    riemannZeta s ≠ 0 →
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ B * (Real.log (|s.im| + 2)) ^ A

/-- **Named input (Phase 177, principal part at zeros).** Near a zero
`β+it` of `ζ` with `|t| ≥ 2`, the real part of the logarithmic derivative
is bounded below by its principal part minus `K·log(|t|+2)`:
`Re(ζ'/ζ)(σ+it) ≥ 1/(σ-β) - K·log(|t|+2)` for `β < σ ≤ 2`.

This is the classical de la Vallée Poussin input. It is *not* a consequence
of `LogDerivBound177` alone: on the circle `|z-ρ| = r` around a zero `ρ`,
the norm bound gives `|g'/g| ≤ B log^A + m/r` for `g = ζ/(z-ρ)^m`, and the
`m/r` cancels the principal part `m/r` exactly, leaving only
`Re(ζ'/ζ) ≥ -B log^A`. Deriving the principal part needs in addition that
the circle is zero-free (isolation of `ρ`) and a maximum-modulus argument;
the isolation radius is not uniform in `ρ` without a zero-free region, which
is circular. Classically it comes from Hadamard factorization instead. -/
def ZeroPrincipalPartHyp177 (K : ℝ) : Prop :=
  ∀ (β t σ : ℝ), 2 ≤ |t| →
    riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 → β < 1 → β < σ → σ ≤ 2 →
    (deriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))
      / riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ))).re
      ≥ 1 / (σ - β) - K * Real.log (|t| + 2)

/-! ## The width constant and the arithmetic core -/

/-- Width parameter of Phase 177: `δ = min(1/2, (3/7)/(2D+1))` with
`D = 3C₁ + 4K + 2B`. It satisfies `D·δ < 3/7`, which is exactly the
condition making the additive 3-4-1 inequality contradictory at a zero
with `1-β ≤ δ/(6 log)`. -/
noncomputable def delta177 (C₁ K B : ℝ) : ℝ :=
  min (1 / 2) ((3 / 7) / (2 * (3 * C₁ + 4 * K + 2 * B) + 1))

theorem delta177_pos {C₁ K B : ℝ} (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    0 < delta177 C₁ K B := by
  refine lt_min (by norm_num) ?_
  have hD : (0 : ℝ) ≤ 3 * C₁ + 4 * K + 2 * B := by linarith
  positivity

theorem delta177_le_half (C₁ K B : ℝ) : delta177 C₁ K B ≤ 1 / 2 := min_le_left _ _

/-- The key inequality `D·δ < 3/7` for `D = 3C₁+4K+2B ≥ 0`. -/
theorem delta177_mul_lt {C₁ K B : ℝ} (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hB : 0 ≤ B) :
    (3 * C₁ + 4 * K + 2 * B) * delta177 C₁ K B < 3 / 7 := by
  have hD : (0 : ℝ) ≤ 3 * C₁ + 4 * K + 2 * B := by linarith
  have hle : delta177 C₁ K B ≤ (3 / 7) / (2 * (3 * C₁ + 4 * K + 2 * B) + 1) :=
    min_le_right _ _
  have hpos : (0 : ℝ) < 2 * (3 * C₁ + 4 * K + 2 * B) + 1 := by linarith
  calc (3 * C₁ + 4 * K + 2 * B) * delta177 C₁ K B
      ≤ (3 * C₁ + 4 * K + 2 * B) * ((3 / 7) / (2 * (3 * C₁ + 4 * K + 2 * B) + 1)) :=
        mul_le_mul_of_nonneg_left hle hD
    _ = (3 / 7) * ((3 * C₁ + 4 * K + 2 * B) / (2 * (3 * C₁ + 4 * K + 2 * B) + 1)) := by
        ring
    _ < (3 / 7) * 1 := by
        apply mul_lt_mul_of_pos_left _ (by norm_num)
        rw [div_lt_one hpos]
        linarith
    _ = 3 / 7 := by norm_num

/-- **Arithmetic core of the sharp width.** If `4L/(δ+δ₁) ≤ 3L/δ + C` with
`0 < δ`, `0 ≤ δ₁`, `6δ₁ ≤ δ`, `1 ≤ L` and `C·δ < (3/7)L`, we get a
contradiction: the left side is at least `24L/(7δ)` while the right side is
at most `3L/δ + C`, forcing `3L ≤ 7Cδ`. -/
theorem four_div_lt_three_div_add {δ δ₁ L C : ℝ} (hδ : 0 < δ) (hδ₁ : 0 ≤ δ₁)
    (h6 : 6 * δ₁ ≤ δ) (hL : 1 ≤ L) (hCL : C * δ < (3 / 7) * L) :
    ¬ (4 * L / (δ + δ₁) ≤ 3 * L / δ + C) := by
  intro h
  have hLpos : (0 : ℝ) < L := by linarith
  have h7 : δ + δ₁ ≤ 7 * δ / 6 := by linarith
  have hden : (0 : ℝ) < δ + δ₁ := by linarith
  have hle1 : 4 * L / (7 * δ / 6) ≤ 4 * L / (δ + δ₁) := by
    apply div_le_div_of_nonneg_left (by positivity) hden
    linarith
  have h1 : 24 * L / (7 * δ) ≤ 3 * L / δ + C := by
    calc 24 * L / (7 * δ) = 4 * L / (7 * δ / 6) := by
          field_simp
          ring
      _ ≤ 4 * L / (δ + δ₁) := hle1
      _ ≤ 3 * L / δ + C := h
  have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 7 * δ)
  have h2 : 24 * L ≤ 21 * L + 7 * C * δ := by
    have e1 : (24 * L / (7 * δ)) * (7 * δ) = 24 * L := by
      field_simp
    have e2 : (3 * L / δ + C) * (7 * δ) = 21 * L + 7 * C * δ := by
      field_simp
      ring
    rwa [e1, e2] at hmul
  have h3 : 7 * (C * δ) < 3 * L := by
    nlinarith [hCL]
  nlinarith

/-! ## Sharp width from the named inputs -/

/-- **Sharp zero-free region (tier B, Phase 177).** Assume

* `LogDerivBound177 c A B` with `A ≤ 1` (norm bound on `ζ'/ζ`),
* `ZeroPrincipalPartHyp177 K` (principal part at zeros),
* the unconditional `σ`-term bound with constant `C₁`
  (`exists_neg_logDeriv_zeta_le`).

Then `ζ(s) ≠ 0` for `|Im s| ≥ 2` and
`Re s ≥ 1 - δ/(6·log(|Im s|+2))`, `δ = delta177 C₁ K B`: the classical
width `c/log` with `c = δ/6`. -/
theorem riemannZeta_ne_zero_of_logDeriv_zeroPrincipalPart177
    {c A B K C₁ : ℝ} (hc : 0 ≤ c) (hA : A ≤ 1) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hC₁ : 0 ≤ C₁) (hLD : LogDerivBound177 c A B) (hZ : ZeroPrincipalPartHyp177 K)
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
    -- the zero is within `δ/(6L)` of the line `Re = 1`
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
    -- the zero is at `β + it`
    have hs_eq : s = (β : ℂ) + Complex.I * (t : ℂ) := by
      rw [hβdef, htdef, mul_comm Complex.I (((s.im : ℝ)) : ℂ)]
      exact (Complex.re_add_im s).symm
    have hzβ : riemannZeta ((β : ℂ) + Complex.I * (t : ℂ)) = 0 := by
      rw [← hs_eq]; exact hz
    have hβσ : β < σ := by rw [hσdef]; linarith
    -- the three terms of the additive 3-4-1 inequality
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
          / riemannZeta ((σ : ℂ) + 2 * Complex.I * (t : ℂ)))).re ≤ 2 * B * L := by
      set s' : ℂ := (σ : ℂ) + 2 * Complex.I * (t : ℂ) with hs'def
      have hs'im : s'.im = 2 * t := by simp [hs'def]
      have hs're : s'.re = σ := by simp [hs'def]
      have htne : t ≠ 0 := by
        intro h0; rw [h0] at ht'; norm_num at ht'
      have h2t : 2 ≤ |s'.im| := by
        rw [hs'im, abs_mul]; norm_num; linarith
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
      have hbase2 : Real.log (2 * |t| + 2) ≤ 2 * L := by
        have hle1 : 2 * |t| + 2 ≤ (|t| + 2) ^ 2 := by nlinarith [ht', abs_nonneg t]
        calc Real.log (2 * |t| + 2) ≤ Real.log ((|t| + 2) ^ 2) :=
              Real.log_le_log (by positivity) hle1
          _ = 2 * L := by rw [hLdef, Real.log_pow]; norm_num
      have hpow : (Real.log (2 * |t| + 2)) ^ A ≤ 2 * L := by
        have h1 : (Real.log (2 * |t| + 2)) ^ A ≤ (Real.log (2 * |t| + 2)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 hA
        rw [Real.rpow_one] at h1
        exact h1.trans hbase2
      have hnorm : ‖deriv riemannZeta s' / riemannZeta s'‖ ≤ B * (2 * L) :=
        hLD'.trans (mul_le_mul_of_nonneg_left hpow hB)
      have hneg : (-(deriv riemannZeta s' / riemannZeta s')).re
          ≤ ‖deriv riemannZeta s' / riemannZeta s'‖ := by
        rw [Complex.neg_re]
        exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      calc (-(deriv riemannZeta s' / riemannZeta s')).re
          ≤ ‖deriv riemannZeta s' / riemannZeta s'‖ := hneg
        _ ≤ B * (2 * L) := hnorm
        _ = 2 * B * L := by ring
    have hcomb : 4 * (1 / (σ - β)) ≤ 3 * (1 / (σ - 1) + C₁)
        + 4 * (K * L) + 2 * B * L := by
      nlinarith [hadd, hA', hB', hC']
    have hσm1 : σ - 1 = δ / L := by rw [hσdef]; ring
    have hσmβ : σ - β = (δ + (1 - β) * L) / L := by
      rw [hσdef]; field_simp; ring
    have hCL : (3 * C₁ + 4 * K * L + 2 * B * L) * δ < (3 / 7) * L := by
      have h1 : (3 * C₁ + 4 * K * L + 2 * B * L) * δ
          ≤ ((3 * C₁ + 4 * K + 2 * B) * δ) * L := by
        nlinarith [hL1.le, mul_nonneg hC₁ hδpos.le, mul_nonneg hK hδpos.le,
          mul_nonneg hB hδpos.le]
      have h2 : ((3 * C₁ + 4 * K + 2 * B) * δ) * L < (3 / 7) * L :=
        mul_lt_mul_of_pos_right hδ27 hLpos
      linarith
    have hfinal : 4 * L / (δ + (1 - β) * L)
        ≤ 3 * L / δ + (3 * C₁ + 4 * K * L + 2 * B * L) := by
      have h2 : 4 * (1 / (σ - β))
          ≤ 3 * (1 / (σ - 1)) + (3 * C₁ + 4 * K * L + 2 * B * L) := by
        linarith [hcomb]
      rw [hσm1, hσmβ] at h2
      have e1 : (1 : ℝ) / ((δ + (1 - β) * L) / L) = L / (δ + (1 - β) * L) := by
        field_simp
      have e2 : (1 : ℝ) / (δ / L) = L / δ := by field_simp
      rw [e1, e2] at h2
      calc 4 * L / (δ + (1 - β) * L) = 4 * (L / (δ + (1 - β) * L)) := by ring
        _ ≤ 3 * (L / δ) + (3 * C₁ + 4 * K * L + 2 * B * L) := h2
        _ = 3 * L / δ + (3 * C₁ + 4 * K * L + 2 * B * L) := by ring
    exact four_div_lt_three_div_add hδpos hδ₁ h6 hL1.le hCL hfinal
  · exact riemannZeta_ne_zero_of_one_le_re hge

/-- **Sharp zero-free region, existential form (tier B, Phase 177).** Under
`LogDerivBound177 c A B` (`A ≤ 1`) and `ZeroPrincipalPartHyp177 K`, there is
an explicit-width zero-free region `Re s ≥ 1 - c'/log(|Im s|+2)`
(`c' = delta177 C₁ K B / 6` for a compactness constant `C₁ ≥ 0` from
`exists_neg_logDeriv_zeta_le`). -/
theorem exists_riemannZeta_ne_zero_sharp177 {c A B K : ℝ} (hc : 0 ≤ c) (hA : A ≤ 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hLD : LogDerivBound177 c A B)
    (hZ : ZeroPrincipalPartHyp177 K) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {s : ℂ}, 2 ≤ |s.im| →
      1 - c' / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨C₁, hC₁, hClog⟩ := exists_neg_logDeriv_zeta_le
  refine ⟨delta177 C₁ K B / 6, div_pos (delta177_pos hC₁ hK hB) (by norm_num), ?_⟩
  intro s ht hreg
  refine riemannZeta_ne_zero_of_logDeriv_zeroPrincipalPart177 hc hA hB hK hC₁ hLD hZ
    hClog ht hreg

/-! ## Borel–Carathéodory: derivative bound and the quantified obstruction -/

/-- **BC ⟹ derivative bound.** If `f` is holomorphic on `‖z‖ < R`, `Re f ≤ M`
there, and `f 0 = 0`, then `‖f' z‖ ≤ 8M/R` for `‖z‖ < R/4`.

Proof: BC (`Complex.borelCaratheodory_zero`) gives `‖f w‖ ≤ 2M` on
`‖w‖ < R/2`; Cauchy's estimate
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) on the sphere of radius
`R/4` around `z` (contained in the radius `R/2` ball) gives
`‖f' z‖ ≤ 2M/(R/4) = 8M/R`. -/
theorem norm_deriv_le_of_borelCaratheodory {f : ℂ → ℂ} {M R : ℝ}
    (hM : 0 < M) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hf₁ : Set.MapsTo f (Metric.ball 0 R) {z | z.re ≤ M}) (hR : 0 < R)
    (hf₂ : f 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball 0 (R / 4)) :
    ‖deriv f z‖ ≤ 8 * M / R := by
  have hR4 : (0 : ℝ) < R / 4 := by linarith
  have hz' : ‖z‖ < R / 4 := by
    have := hz
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hball : ∀ w : ℂ, w ∈ Metric.ball 0 (R / 2) → ‖f w‖ ≤ 2 * M := by
    intro w hw
    have hwR : ‖w‖ < R / 2 := by simpa using hw
    have hBC := Complex.borelCaratheodory_zero hM hf hf₁ hR
      (Metric.ball_subset_ball (by linarith) hw) hf₂
    have hden : (0 : ℝ) < R - ‖w‖ := by linarith
    have hle : 2 * M * ‖w‖ / (R - ‖w‖) ≤ 2 * M := by
      rw [div_le_iff₀ hden]
      nlinarith [norm_nonneg w, hM.le]
    exact hBC.trans hle
  have hsub : Metric.ball z (R / 4) ⊆ Metric.ball 0 (R / 2) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
      _ < R / 4 + R / 4 := by linarith
      _ = R / 2 := by ring
  have hdiff : DiffContOnCl ℂ f (Metric.ball 0 (R / 2)) := by
    refine ⟨hf.mono (Metric.ball_subset_ball (by linarith)), ?_⟩
    intro w hw
    have hwR : w ∈ Metric.ball 0 R := by
      have h1 : w ∈ Metric.closedBall 0 (R / 2) := Metric.closure_ball_subset_closedBall hw
      rw [Metric.mem_closedBall, dist_eq_norm] at h1
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    exact (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hwR)).continuousAt
      |>.continuousWithinAt
  have hCbound : ∀ w ∈ Metric.sphere z (R / 4), ‖f w‖ ≤ 2 * M := by
    intro w hw
    apply hball
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
      _ < R / 4 + R / 4 := by rw [hw]; linarith
      _ = R / 2 := by ring
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := f) (c := z)
    (R := R / 4) (C := 2 * M) hR4 (hdiff.mono hsub) hCbound
  have he : 2 * M / (R / 4) = 8 * M / R := by
    field_simp
    norm_num
  linarith

end ProofGen.Erdos479
