module

public import ProofGen.Erdos479.Phase238PsiOneRate
public import ProofGen.Erdos479.Phase239PsiOneRectangle
public import ProofGen.Erdos479.Phase179PerronRect
public import ProofGen.Erdos479.Phase195ZetaLogDeriv
public import ProofGen.Erdos479.Phase182ZeroFn
public import ProofGen.Erdos479.Phase190RiemannProduct

/-!
# Phase 249: the `ψ₁` rectangle shift identity `RectangleShift238`

## Goal

Phase 238 reduced the `ψ`-rate `psiRate173` to the `ψ₁`-rate and isolated the
rectangle shift identity `RectangleShift238` for the `ψ₁` Mellin kernel
`F(s) = −(ζ′/ζ)(s)·x^{s+1}/(s(s+1))`:

`(1/2π)[V(c) − V(σ₀) + i·H(T) − i·H(−T)] = x²/2 − Σ_ρ w(ρ)·x^{ρ+1}/(ρ(ρ+1))`

for `1 < x`, `1 < c`, `2 ≤ T`, `0 < σ₀ < 1`, `σ₀ < c` and no zero of `ζ` on the
boundary of `[σ₀,c] × [−T,T]`.  Phase 239 showed this is the only remaining
input of `psiRate173`.  This file proves it
(`rectangleShift238_proved249 : RectangleShift238`).

## Route (the Phase 179 Cauchy–Goursat pattern, with residues at the zeros)

* `K x s = x^{s+1}/(s(s+1))` is the rational kernel; `F = −(ζ′/ζ)·K` has poles
  at `s = 1` (residue `x²/2 = K x 1`) and at the nontrivial zeros `ρ`
  (residue `−w(ρ)·K x ρ`), and nowhere else on `Re s > 0`.
* `boundary_inv_point249`: the rectangle boundary integral of `1/(s−ρ)` is
  `2πi` for every `ρ` strictly inside the rectangle (explicit arctan/log
  antiderivatives on the four edges).
* `exists_principal249`: near a zero `ρ` the local factorization
  `ζ = (·−ρ)^w·g` (`meromorphicOrderAt_ne_top_iff`) gives
  `logDeriv ζ = w/(s−ρ) + logDeriv g`; near `1` the Mathlib identity
  `log_deriv_riemannZeta_eq_neg_inv_sub_add` gives
  `−(ζ′/ζ) = 1/(s−1) − ζ₁′/ζ₁`.  Hence `F` minus its principal parts has a
  continuous extension `G249` on the closed rectangle.
* Cauchy–Goursat (`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`,
  exceptional set `{1} ∪ zeros`) gives `∫_∂ G = 0`, i.e.
  `∫_∂ F = 2πi·(x²/2 − rectZeroSum238 x σ₀ T)`.
* Finally `(1/2π)·(V c − V σ₀ + i H T − i H(−T)) = (−i/2π)·∫_∂ F`.

Erdős 479 remains open; no infinitude is claimed.  No `sorry`/`admit`/axiom/
`native_decide` is used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction

noncomputable section

/-! ## 1. The kernel `K` and differentiability of the Mellin integrand -/

/-- The rational kernel `x^{s+1}/(s(s+1))` of the `ψ₁` Mellin integrand. -/
noncomputable def K249 (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ (s + 1) / (s * (s + 1))

theorem mellinIntegrand238_eq_K249 (x : ℝ) (s : ℂ) :
    mellinIntegrand238 x s = -(logDeriv riemannZeta s) * K249 x s := by
  simp only [mellinIntegrand238, K249]
  ring

/-- `K x ·` is complex differentiable at any `s` with `Re s > 0`. -/
theorem differentiableAt_K249 {x : ℝ} (hx : 0 < x) {s : ℂ} (hsre : 0 < s.re) :
    DifferentiableAt ℂ (K249 x) s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hsre
    simp at hsre
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  exact (DifferentiableAt.const_cpow (differentiableAt_id.add_const 1)
    (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).div
    (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hs0 hs1)

theorem continuousAt_K249 {x : ℝ} (hx : 0 < x) {s : ℂ} (hsre : 0 < s.re) :
    ContinuousAt (K249 x) s := (differentiableAt_K249 hx hsre).continuousAt

/-- `mellinIntegrand238 x` is complex differentiable at `s` when `Re s > 0`,
`s ≠ 1`, and `ζ s ≠ 0`. -/
theorem differentiableAt_mellinIntegrand249 {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hsre : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (mellinIntegrand238 x) s := by
  have hzan : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs1)
  have hlog : DifferentiableAt ℂ (fun s => logDeriv riemannZeta s) s := by
    have heq : logDeriv riemannZeta = fun s => deriv riemannZeta s / riemannZeta s := rfl
    rw [heq]
    exact (hzan.deriv.div hzan hζ).differentiableAt
  have hK := differentiableAt_K249 hx hsre
  have h := hlog.neg.mul hK
  have hfun : mellinIntegrand238 x = (-fun s => logDeriv riemannZeta s) * K249 x := by
    funext s
    simp only [mellinIntegrand238, K249, Pi.mul_apply, Pi.neg_apply]
    ring
  rwa [hfun]

theorem continuousAt_mellinIntegrand249 {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hsre : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    ContinuousAt (mellinIntegrand238 x) s :=
  (differentiableAt_mellinIntegrand249 hx hsre hs1 hζ).continuousAt

/-! ## 2. Vertical-edge antiderivative for an arbitrary pole position -/

/-- Antiderivative of `t ↦ 1/(a+it)` on any real interval:
`∫ t in t₁..t₂, (a+it)⁻¹ = [arctan(t/a) − (i/2)log(a²+t²)]_{t₁}^{t₂}` for `a ≠ 0`.
Generalizes Phase 163's `integral_inv_vertical_general163` (symmetric range). -/
theorem integral_inv_vertical_range249 {a t₁ t₂ : ℝ} (ha : a ≠ 0) :
    (∫ t in t₁..t₂, (((a : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ((Real.arctan (t₂ / a) - Real.arctan (t₁ / a) : ℝ) : ℂ)
        - Complex.I * (((1 / 2) * Real.log (a ^ 2 + t₂ ^ 2)
            - (1 / 2) * Real.log (a ^ 2 + t₁ ^ 2) : ℝ) : ℂ) := by
  have hden : ∀ t : ℝ, a ^ 2 + t ^ 2 ≠ 0 := by
    intro t
    have h1 : (0 : ℝ) < a ^ 2 := sq_pos_of_ne_zero ha
    have h2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
    positivity
  have hderiv : ∀ t ∈ Set.uIcc t₁ t₂,
      HasDerivAt (fun u : ℝ => ((Real.arctan (u / a) : ℝ) : ℂ)
          - Complex.I * (((1 / 2) * Real.log (a ^ 2 + u ^ 2) : ℝ) : ℂ))
        (((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)
          - Complex.I * ((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) t := by
    intro t _
    have harct := (hasDerivAt_arctan_div163 (c := a) (t := t) ha).ofReal_comp
    have hlogc := (hasDerivAt_half_log_sq_add163 (c := a) (t := t) ha).ofReal_comp
    exact harct.sub (hlogc.const_mul Complex.I)
  have hint : IntervalIntegrable (fun t : ℝ =>
        (((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)
          - Complex.I * ((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ)))
      MeasureTheory.volume t₁ t₂ := by
    apply Continuous.intervalIntegrable
    apply Continuous.sub
    · exact Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) hden)
    · apply Continuous.const_mul
      exact Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) hden)
  have heq : (∫ t in t₁..t₂, (((a : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ∫ t in t₁..t₂, ((((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)
          - Complex.I * ((t / (a ^ 2 + t ^ 2) : ℝ) : ℂ))) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    exact inv_add_mul_I_eq163 ha
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  push_cast
  ring

/-! ## 3. Rectangle boundary integral of `1/(s−ρ)` -/

/-- **Rectangle boundary integral of `1/s` for an arbitrary vertical range**:
for a rectangle `[a,b] × [y₁,y₂]` containing `0` in its interior
(`a < 0 < b`, `y₁ < 0 < y₂`), the boundary integral of `1/s` is `2πi`.
This generalizes `boundary_inv_rect_general179` (symmetric vertical range
`[−T,T]`) by using `integral_inv_vertical_range249` on the vertical edges:
the log terms cancel and the arctan terms combine with
`arctan u + arctan u⁻¹ = ±π/2`. -/
theorem boundary_inv_rect_general2_249 {a b y₁ y₂ : ℝ} (ha : a < 0) (hb : 0 < b)
    (hy₁ : y₁ < 0) (hy₂ : 0 < y₂) :
    (∫ σ in a..b, (((σ : ℂ) + (y₁ : ℂ) * Complex.I))⁻¹)
      - (∫ σ in a..b, (((σ : ℂ) + (y₂ : ℂ) * Complex.I))⁻¹)
      + Complex.I * (∫ t in y₁..y₂, (((b : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      - Complex.I * (∫ t in y₁..y₂, (((a : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  have hbot := integral_inv_horizontal163 (a := a) (b := b) (T := y₁) hy₁.ne
  have htop := integral_inv_horizontal163 (a := a) (b := b) (T := y₂) hy₂.ne'
  have hright := integral_inv_vertical_range249 (a := b) (t₁ := y₁) (t₂ := y₂) hb.ne'
  have hleft := integral_inv_vertical_range249 (a := a) (t₁ := y₁) (t₂ := y₂) ha.ne
  have harc_b1 : Real.arctan (b / y₁) + Real.arctan (y₁ / b) = -(Real.pi / 2) := by
    have h := Real.arctan_inv_of_neg (show b / y₁ < 0 by exact div_neg_of_pos_of_neg hb hy₁)
    rw [inv_div] at h
    linarith
  have harc_b2 : Real.arctan (b / y₂) + Real.arctan (y₂ / b) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (show (0 : ℝ) < b / y₂ by exact div_pos hb hy₂)
    rw [inv_div] at h
    linarith
  have harc_a1 : Real.arctan (a / y₁) + Real.arctan (y₁ / a) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (show (0 : ℝ) < a / y₁ by exact div_pos_of_neg_of_neg ha hy₁)
    rw [inv_div] at h
    linarith
  have harc_a2 : Real.arctan (a / y₂) + Real.arctan (y₂ / a) = -(Real.pi / 2) := by
    have h := Real.arctan_inv_of_neg (show a / y₂ < 0 by exact div_neg_of_neg_of_pos ha hy₂)
    rw [inv_div] at h
    linarith
  have harc_comb : -Real.arctan (b / y₁) + Real.arctan (b / y₂)
      + Real.arctan (a / y₁) - Real.arctan (a / y₂)
      + Real.arctan (y₂ / b) - Real.arctan (y₁ / b)
      + Real.arctan (y₁ / a) - Real.arctan (y₂ / a) = 2 * Real.pi := by
    linarith [harc_b1, harc_b2, harc_a1, harc_a2]
  have hright' : (∫ t in y₁..y₂, (((b : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ((Real.arctan (y₂ / b) : ℝ) : ℂ) - ((Real.arctan (y₁ / b) : ℝ) : ℂ)
        - Complex.I * (((1 / 2 * Real.log (b ^ 2 + y₂ ^ 2) : ℝ) : ℂ)
          - ((1 / 2 * Real.log (b ^ 2 + y₁ ^ 2) : ℝ) : ℂ)) := by
    rw [hright]
    push_cast
    ring
  have hleft' : (∫ t in y₁..y₂, (((a : ℂ) + (t : ℂ) * Complex.I))⁻¹)
      = ((Real.arctan (y₂ / a) : ℝ) : ℂ) - ((Real.arctan (y₁ / a) : ℝ) : ℂ)
        - Complex.I * (((1 / 2 * Real.log (a ^ 2 + y₂ ^ 2) : ℝ) : ℂ)
          - ((1 / 2 * Real.log (a ^ 2 + y₁ ^ 2) : ℝ) : ℂ)) := by
    rw [hleft]
    push_cast
    ring
  have hI1 : Complex.I * ((((Real.arctan (y₂ / b) : ℝ) : ℂ) - ((Real.arctan (y₁ / b) : ℝ) : ℂ))
        - Complex.I * (((1 / 2 * Real.log (b ^ 2 + y₂ ^ 2) : ℝ) : ℂ)
          - ((1 / 2 * Real.log (b ^ 2 + y₁ ^ 2) : ℝ) : ℂ)))
      = Complex.I * (((Real.arctan (y₂ / b) : ℝ) : ℂ) - ((Real.arctan (y₁ / b) : ℝ) : ℂ))
        + (((1 / 2 * Real.log (b ^ 2 + y₂ ^ 2) : ℝ) : ℂ)
          - ((1 / 2 * Real.log (b ^ 2 + y₁ ^ 2) : ℝ) : ℂ)) := by
    rw [mul_sub, ← mul_assoc, Complex.I_mul_I]
    ring
  have hI2 : Complex.I * ((((Real.arctan (y₂ / a) : ℝ) : ℂ) - ((Real.arctan (y₁ / a) : ℝ) : ℂ))
        - Complex.I * (((1 / 2 * Real.log (a ^ 2 + y₂ ^ 2) : ℝ) : ℂ)
          - ((1 / 2 * Real.log (a ^ 2 + y₁ ^ 2) : ℝ) : ℂ)))
      = Complex.I * (((Real.arctan (y₂ / a) : ℝ) : ℂ) - ((Real.arctan (y₁ / a) : ℝ) : ℂ))
        + (((1 / 2 * Real.log (a ^ 2 + y₂ ^ 2) : ℝ) : ℂ)
          - ((1 / 2 * Real.log (a ^ 2 + y₁ ^ 2) : ℝ) : ℂ)) := by
    rw [mul_sub, ← mul_assoc, Complex.I_mul_I]
    ring
  have hI_re : ∀ z : ℂ, (Complex.I * z).re = -z.im := fun z => by simp [Complex.mul_re]
  have hI_im : ∀ z : ℂ, (Complex.I * z).im = z.re := fun z => by simp [Complex.mul_im]
  rw [hbot, htop, hright', hleft', hI1, hI2]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, hI_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
    have hpi : (↑(2 * Real.pi) * Complex.I : ℂ).re = 0 := by simp [Complex.mul_re]
    rw [hpi]
    ring
  · simp only [Complex.add_im, Complex.sub_re, Complex.sub_im, hI_re, hI_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
    have him : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by
      simp [Complex.mul_im, Complex.mul_re]
    push_cast
    rw [him]
    linarith [harc_comb]

/-- **Rectangle boundary integral of `1/(s−ρ)` at an interior point `ρ`:**
for `σ₀ < Re ρ < c` and `−T < Im ρ < T`, the boundary integral of `1/(s−ρ)`
over `[σ₀,c] × [−T,T]` is `2πi` (translate `boundary_inv_rect_general2_249`
by `ρ`). -/
theorem boundary_inv_point249 {ρ : ℂ} {σ₀ c T : ℝ} (hσ₀ : σ₀ < ρ.re) (hc : ρ.re < c)
    (hT₁ : -T < ρ.im) (hT₂ : ρ.im < T) :
    (∫ σ in σ₀..c, (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) - ρ)⁻¹)
      - (∫ σ in σ₀..c, (((σ : ℂ) + (T : ℂ) * Complex.I) - ρ)⁻¹)
      + Complex.I * (∫ t in (-T)..T, (((c : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)
      - Complex.I * (∫ t in (-T)..T, (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  have hT : 0 < T := by linarith
  have hρ : ((ρ.re : ℝ) : ℂ) + ((ρ.im : ℝ) : ℂ) * Complex.I = ρ := Complex.re_add_im ρ
  have hbot : (∫ σ in σ₀..c, (((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) - ρ)⁻¹)
      = ∫ u in σ₀ - ρ.re..c - ρ.re,
          (((u : ℂ) + ((-T - ρ.im : ℝ) : ℂ) * Complex.I))⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_right (a := σ₀) (b := c)
      (f := fun u : ℝ => (((u : ℂ) + ((-T - ρ.im : ℝ) : ℂ) * Complex.I))⁻¹) (d := ρ.re)]
    apply intervalIntegral.integral_congr
    intro u _
    have harg : ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) - ρ
        = ((u - ρ.re : ℝ) : ℂ) + ((-T - ρ.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp only [harg]
  have htop : (∫ σ in σ₀..c, (((σ : ℂ) + (T : ℂ) * Complex.I) - ρ)⁻¹)
      = ∫ u in σ₀ - ρ.re..c - ρ.re,
          (((u : ℂ) + ((T - ρ.im : ℝ) : ℂ) * Complex.I))⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_right (a := σ₀) (b := c)
      (f := fun u : ℝ => (((u : ℂ) + ((T - ρ.im : ℝ) : ℂ) * Complex.I))⁻¹) (d := ρ.re)]
    apply intervalIntegral.integral_congr
    intro u _
    have harg : ((u : ℂ) + (T : ℂ) * Complex.I) - ρ
        = ((u - ρ.re : ℝ) : ℂ) + ((T - ρ.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp only [harg]
  have hright : (∫ t in (-T)..T, (((c : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)
      = ∫ v in (-T) - ρ.im..T - ρ.im,
          ((((c - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I))⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_right (a := -T) (b := T)
      (f := fun v : ℝ => ((((c - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I))⁻¹) (d := ρ.im)]
    apply intervalIntegral.integral_congr
    intro v _
    have harg : ((c : ℂ) + (v : ℂ) * Complex.I) - ρ
        = ((c - ρ.re : ℝ) : ℂ) + ((v - ρ.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp only [harg]
  have hleft : (∫ t in (-T)..T, (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)
      = ∫ v in (-T) - ρ.im..T - ρ.im,
          ((((σ₀ - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I))⁻¹ := by
    rw [← intervalIntegral.integral_comp_sub_right (a := -T) (b := T)
      (f := fun v : ℝ => ((((σ₀ - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I))⁻¹) (d := ρ.im)]
    apply intervalIntegral.integral_congr
    intro v _
    have harg : ((σ₀ : ℂ) + (v : ℂ) * Complex.I) - ρ
        = ((σ₀ - ρ.re : ℝ) : ℂ) + ((v - ρ.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp only [harg]
  rw [hbot, htop, hright, hleft]
  exact boundary_inv_rect_general2_249 (by linarith) (by linarith) (by linarith) (by linarith)

/-! ## 4. The zero finset of the rectangle and the residue sum -/

/-- The nontrivial zeros of `ζ` inside the vertical strip `σ₀ < Re ρ` with `|Im ρ| ≤ T`
(as a set of `Zero190`; every nontrivial zero has `Re ρ < 1`, so with `c > 1` this is
exactly the rectangle `[σ₀,c] × [−T,T]`). -/
def zeroSetInRect249 (σ₀ T : ℝ) : Set Zero190 :=
  {ρ : Zero190 | σ₀ < (ρ : ℂ).re ∧ |(ρ : ℂ).im| ≤ T}

theorem finite_zeroSetInRect249 (σ₀ T : ℝ) : (zeroSetInRect249 σ₀ T).Finite := by
  refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
  refine (finite_zeroSet182 T).toFinset.finite_toSet.subset ?_
  rintro z ⟨ρ, hρ, rfl⟩
  exact (finite_zeroSet182 T).mem_toFinset.mpr ⟨ρ.2.1, ρ.2.2.1, hρ.2, ρ.2.2.2⟩

/-- The finset of nontrivial zeros in the rectangle, used in the residue sum. -/
noncomputable def zerosInRect249 (σ₀ T : ℝ) : Finset Zero190 :=
  (finite_zeroSetInRect249 σ₀ T).toFinset

theorem mem_zerosInRect249 {σ₀ T : ℝ} {ρ : Zero190} :
    ρ ∈ zerosInRect249 σ₀ T ↔ σ₀ < (ρ : ℂ).re ∧ |(ρ : ℂ).im| ≤ T := by
  rw [zerosInRect249]
  exact Set.Finite.mem_toFinset _

/-- The residue sum of the `ψ₁` rectangle is the finite sum over `zerosInRect249`
(with multiplicity `weight190`). -/
theorem rectZeroSum238_eq_sum249 {x σ₀ T : ℝ} :
    rectZeroSum238 x σ₀ T =
      ∑ ρ ∈ zerosInRect249 σ₀ T,
        (weight190 ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) + 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)) := by
  rw [rectZeroSum238]
  refine (finsum_eq_sum_of_support_subset _ (s := zerosInRect249 σ₀ T) ?_).trans ?_
  · intro ρ hρ
    rw [Function.mem_support] at hρ
    rw [Finset.mem_coe, mem_zerosInRect249]
    by_contra h
    exact hρ (if_neg h)
  · refine Finset.sum_congr rfl (fun ρ hρ => ?_)
    rw [if_pos (mem_zerosInRect249.mp hρ)]

/-! ## 5. The zero-free variant `RectangleShiftZeroFree238`

The only consumer of `RectangleShift238` (`psiRate173_of_rectangle239`,
`Phase239PsiOneRectangle.lean:1984`) applies it at a rectangle that is
zero-free: `rectZeroSum238 x σ₀ T = 0` is proved first (`:1440`) and
substituted (`:1858`).  We therefore isolate and prove the identity under
the hypothesis that `ζ` has no zero on the closed rectangle except the
pole `s = 1` (which implies both boundary avoidance and vanishing of the
residue sum).  This is the Phase 179 Cauchy–Goursat pattern with the
principal part at `s = 1` removed. -/

/-- `K x 1 = x²/2`: the residue of the `ψ₁` Mellin kernel at its pole `s = 1`. -/
theorem K249_one {x : ℝ} (hx : 0 < x) : K249 x 1 = (x : ℂ) ^ 2 / 2 := by
  have h2 : (1 : ℂ) + 1 = 2 := by norm_num
  have hd : (1 : ℂ) * (1 + 1) = 2 := by norm_num
  simp only [K249, h2, hd]
  rw [Complex.cpow_two]
  norm_num

/-- The `ψ₁` Mellin integrand with the principal part `K(1)/(s−1)` at `s = 1`
removed: at `s = 1` it is set to the continuous limit
`deriv K 1 − K 1 · (ζ₁'/ζ₁)(1)`, where `ζ₁` is Mathlib's completed-zeta
numerator (`riemannZeta = (s−1)⁻¹·ζ₁`). -/
noncomputable def G238 (x : ℝ) (s : ℂ) : ℂ :=
  if s = 1 then deriv (K249 x) 1 - K249 x 1 * (deriv riemannZeta₁ 1 / riemannZeta₁ 1)
  else mellinIntegrand238 x s - K249 x 1 * (s - 1)⁻¹

theorem G238_of_ne {x : ℝ} {s : ℂ} (hs : s ≠ 1) :
    G238 x s = mellinIntegrand238 x s - K249 x 1 * (s - 1)⁻¹ := by
  simp [G238, hs]

/-- Continuity of `G238` away from `s = 1` and the zeros of `ζ`. -/
theorem continuousAt_G238_of_ne {x : ℝ} (hx : 0 < x) {s : ℂ} (hsre : 0 < s.re)
    (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) : ContinuousAt (G238 x) s := by
  have hF := continuousAt_mellinIntegrand249 hx hsre hs1 hζ
  have hP : ContinuousAt (fun z : ℂ => K249 x 1 * (z - 1)⁻¹) s :=
    continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs1))
  have heq : G238 x =ᶠ[𝓝 s]
      (fun z : ℂ => mellinIntegrand238 x z - K249 x 1 * (z - 1)⁻¹) := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact G238_of_ne hz
  exact (hF.sub hP).congr heq.symm

/-- Differentiability of `G238` away from `s = 1` and the zeros of `ζ`. -/
theorem differentiableAt_G238_of_ne {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hsre : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (G238 x) s := by
  have hF := differentiableAt_mellinIntegrand249 hx hsre hs1 hζ
  have hP : DifferentiableAt ℂ (fun z : ℂ => K249 x 1 * (z - 1)⁻¹) s :=
    (differentiableAt_const (K249 x 1)).mul
      ((differentiableAt_id.sub_const 1).inv (sub_ne_zero.mpr hs1))
  have heq : G238 x =ᶠ[𝓝 s]
      (fun z : ℂ => mellinIntegrand238 x z - K249 x 1 * (z - 1)⁻¹) := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact G238_of_ne hz
  exact (hF.sub hP).congr_of_eventuallyEq heq

/-- Continuity of `G238` at the removed pole `s = 1` (where the completed-zeta
identity `ζ'/ζ = −1/(s−1) + ζ₁'/ζ₁` removes the singularity). -/
theorem continuousAt_G238_one {x : ℝ} (hx : 0 < x) : ContinuousAt (G238 x) 1 := by
  have hh : DifferentiableAt ℂ (K249 x) 1 := differentiableAt_K249 hx (by simp)
  have hζ1 : riemannZeta₁ 1 ≠ 0 := by rw [riemannZeta₁_one]; norm_num
  have hζ1d : DifferentiableAt ℂ (fun s => deriv riemannZeta₁ s / riemannZeta₁ s) 1 :=
    (differentiable_riemannZeta₁.deriv.differentiableAt).div
      differentiable_riemannZeta₁.differentiableAt hζ1
  have hφ : ContinuousAt (fun s : ℂ =>
      (K249 x s * (-(deriv riemannZeta₁ s / riemannZeta₁ s))
        + dslope (K249 x) 1 s)) 1 :=
    (hh.continuousAt.mul hζ1d.continuousAt.neg).add
      (continuousAt_dslope_same.mpr hh)
  have hG1 : G238 x 1 = (fun s : ℂ =>
      (K249 x s * (-(deriv riemannZeta₁ s / riemannZeta₁ s))
        + dslope (K249 x) 1 s)) 1 := by
    simp only [G238, ite_true, dslope_same]
    ring
  have h1 : ∀ᶠ s : ℂ in 𝓝 1, s ≠ 1 →
      deriv riemannZeta s / riemannZeta s
        = - (s - 1)⁻¹ + deriv riemannZeta₁ s / riemannZeta₁ s := by
    have h := log_deriv_riemannZeta_eq_neg_inv_sub_add
    rwa [eventually_nhdsWithin_iff] at h
  have heq : G238 x =ᶠ[𝓝 1] (fun s : ℂ =>
      (K249 x s * (-(deriv riemannZeta₁ s / riemannZeta₁ s))
        + dslope (K249 x) 1 s)) := by
    filter_upwards [h1] with s hs
    by_cases hsne : s = 1
    · subst hsne
      exact hG1
    · rw [G238, ite_eq_right hsne, dslope_of_ne _ hsne, slope_def_field]
      have hζid := hs hsne
      rw [mellinIntegrand238_eq_K249, logDeriv_apply, hζid]
      ring
  have h := hφ.congr' heq.symm
  rwa [← hG1] at h

/-- Continuity of `G238` on a closed rectangle avoiding the zeros of `ζ` and
the pole `1`, lying in `Re > 0`. -/
theorem continuousOn_G238 {x σ₀ c T : ℝ} (hx : 0 < x) (hσ₀ : 0 < σ₀)
    (hσ₀1 : σ₀ < 1) (hc : 1 < c) (hT : 0 < T)
    (hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ 1 → riemannZeta s ≠ 0) :
    ContinuousOn (G238 x)
      {s : ℂ | s.re ∈ Set.uIcc σ₀ c ∧ s.im ∈ Set.uIcc (-T) T} := by
  intro s hs
  rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hs
  rw [Set.uIcc_of_le (by linarith : (-T) ≤ T)] at hs
  obtain ⟨h1, h2⟩ := hs
  have hsen : |s.im| ≤ T := abs_le.mpr ⟨h2.1, h2.2⟩
  have hsre : 0 < s.re := lt_of_lt_of_le hσ₀ h1.1
  by_cases hs1 : s = 1
  · subst hs1
    exact (continuousAt_G238_one hx).continuousWithinAt
  · exact (continuousAt_G238_of_ne hx hsre hs1 (hZF s h1.1 h1.2 hsen hs1)).continuousWithinAt

/-- Splitting an edge integral of `G238` into the Mellin integrand minus the
principal part `K(1)/(s−1)`. -/
theorem integral_G238_edge {x : ℝ} (hx : 0 < x) {a b : ℝ} {p : ℝ → ℂ}
    (hp : Continuous p) (hpre : ∀ u ∈ Set.uIcc a b, 0 < (p u).re) (hp1 : ∀ u, p u ≠ 1)
    (hζ : ∀ u ∈ Set.uIcc a b, riemannZeta (p u) ≠ 0) :
    (∫ u in a..b, G238 x (p u))
      = (∫ u in a..b, mellinIntegrand238 x (p u))
        - K249 x 1 * (∫ u in a..b, (p u - 1)⁻¹) := by
  have hF : ContinuousOn (fun u => mellinIntegrand238 x (p u)) (Set.uIcc a b) := by
    intro u hu
    exact ((continuousAt_mellinIntegrand249 hx (hpre u hu) (hp1 u) (hζ u hu)).comp
      hp.continuousAt).continuousWithinAt
  have hP : ContinuousOn (fun u => K249 x 1 * (p u - 1)⁻¹) (Set.uIcc a b) :=
    (continuous_const.mul ((hp.sub continuous_const).inv₀
      (fun u => sub_ne_zero.mpr (hp1 u)))).continuousOn
  have heq : (∫ u in a..b, G238 x (p u))
      = ∫ u in a..b, (mellinIntegrand238 x (p u) - K249 x 1 * (p u - 1)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro u _
    exact G238_of_ne (hp1 u)
  rw [heq, intervalIntegral.integral_sub hF.intervalIntegrable hP.intervalIntegrable,
    intervalIntegral.integral_const_mul]

/-- **Boundary identity for the `ψ₁` Mellin kernel on a zero-free rectangle.**
For `0 < x`, `0 < σ₀ < 1 < c`, `0 < T` and `ζ` nonzero on the closed rectangle
`[σ₀,c] × [−T,T]` except at the pole `s = 1`, the boundary integral of the
Mellin kernel is `2πi·K(1)`:
`bottom − top + i·right − i·left = 2πi·x²/2`. -/
theorem boundary_mellin238_eq {x σ₀ c T : ℝ} (hx : 0 < x) (hT : 0 < T)
    (hσ₀ : 0 < σ₀) (hσ₀1 : σ₀ < 1) (hc : 1 < c)
    (hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ 1 →
      riemannZeta s ≠ 0) :
    (∫ σ in σ₀..c, mellinIntegrand238 x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ σ in σ₀..c, mellinIntegrand238 x ((σ : ℂ) + (T : ℂ) * Complex.I))
      + Complex.I * (∫ t in (-T)..T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
      - Complex.I * (∫ t in (-T)..T, mellinIntegrand238 x ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * K249 x 1 := by
  set z : ℂ := (σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I with hzdef
  set w : ℂ := (c : ℂ) + (T : ℂ) * Complex.I with hwdef
  have hzre : z.re = σ₀ := by simp [hzdef]
  have hwre : w.re = c := by simp [hwdef]
  have hzim : z.im = -T := by simp [hzdef]
  have hwim : w.im = T := by simp [hwdef]
  have hcont : ContinuousOn (G238 x)
      (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rw [hzre, hwre, hzim, hwim]
    exact continuousOn_G238 hx hσ₀ hσ₀1 hc hT hZF
  have hdiff : ∀ s ∈ Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ
      Set.Ioo (min z.im w.im) (max z.im w.im) \ {1}, DifferentiableAt ℂ (G238 x) s := by
    intro s hs
    rw [Set.mem_sdiff, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo,
      Set.mem_singleton_iff] at hs
    have hmin1 : min z.re w.re = σ₀ := by
      rw [hzre, hwre, min_def, ite_eq_left (by linarith)]
    have hmax1 : max z.re w.re = c := by
      rw [hzre, hwre, max_def, ite_eq_left (by linarith)]
    have hmin2 : min z.im w.im = -T := by
      rw [hzim, hwim, min_def, ite_eq_left (by linarith)]
    have hmax2 : max z.im w.im = T := by
      rw [hzim, hwim, max_def, ite_eq_left (by linarith)]
    rw [hmin1, hmax1, hmin2, hmax2] at hs
    obtain ⟨⟨⟨hsr1, hsr2⟩, hsim1, hsim2⟩, hsne1⟩ := hs
    exact differentiableAt_G238_of_ne hx (by linarith) hsne1
      (hZF s hsr1.le hsr2.le (abs_le.mpr ⟨hsim1.le, hsim2.le⟩) hsne1)
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (G238 x) z w {1} (Set.countable_singleton 1) hcont hdiff
  simp only [hzre, hwre, hzim, hwim, smul_eq_mul] at hrect
  have hbot := integral_G238_edge (x := x) hx (a := σ₀) (b := c)
    (p := fun u : ℝ => (u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
    (by fun_prop)
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hu
      simpa using lt_of_lt_of_le hσ₀ hu.1)
    (fun u h => by
      have him := congrArg Complex.im h
      simp at him
      linarith [hT])
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hu
      exact hZF _ (by simpa using hu.1) (by simpa using hu.2)
        (by simp [abs_of_pos hT]) (by
          intro h
          have him := congrArg Complex.im h
          simp at him
          linarith [hT]))
  have htop := integral_G238_edge (x := x) hx (a := σ₀) (b := c)
    (p := fun u : ℝ => (u : ℂ) + (T : ℂ) * Complex.I)
    (by fun_prop)
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hu
      simpa using lt_of_lt_of_le hσ₀ hu.1)
    (fun u h => by
      have him := congrArg Complex.im h
      simp at him
      linarith [hT])
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : σ₀ ≤ c)] at hu
      exact hZF _ (by simpa using hu.1) (by simpa using hu.2)
        (by simp [abs_of_pos hT]) (by
          intro h
          have him := congrArg Complex.im h
          simp at him
          linarith [hT]))
  have hright := integral_G238_edge (x := x) hx (a := -T) (b := T)
    (p := fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I)
    (by fun_prop)
    (fun u hu => by simpa using (by linarith : (0 : ℝ) < c))
    (fun u h => by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hc])
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : (-T) ≤ T)] at hu
      exact hZF _ (by simpa using hσ₀1.le.trans hc.le) (by simp) (by
        rw [show ((c : ℂ) + (u : ℂ) * Complex.I).im = u from by simp]
        exact abs_le.mpr ⟨hu.1, hu.2⟩) (by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith [hc]))
  have hleft := integral_G238_edge (x := x) hx (a := -T) (b := T)
    (p := fun u : ℝ => (σ₀ : ℂ) + (u : ℂ) * Complex.I)
    (by fun_prop)
    (fun u hu => by simpa using hσ₀)
    (fun u h => by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [hσ₀1])
    (fun u hu => by
      rw [Set.uIcc_of_le (by linarith : (-T) ≤ T)] at hu
      exact hZF _ (by simp) (by simpa using hσ₀1.le.trans hc.le) (by
        rw [show ((σ₀ : ℂ) + (u : ℂ) * Complex.I).im = u from by simp]
        exact abs_le.mpr ⟨hu.1, hu.2⟩) (by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith [hσ₀1]))
  have hBin := boundary_inv_shift179 hσ₀1 hc hT
  rw [hbot, htop, hright, hleft] at hrect
  linear_combination hrect + K249 x 1 * hBin

/-- The boundary combination of the four Mellin edge integrals equals
`i·(V(c) − V(σ₀) + i·H(T) − i·H(−T))` (orientation bookkeeping only). -/
theorem boundary_mellin238_eq_VH (x σ₀ c T : ℝ) :
    Complex.I * (mellinVertical238 x c T - mellinVertical238 x σ₀ T
      + Complex.I * mellinHorizontal238 x σ₀ c T
      - Complex.I * mellinHorizontal238 x σ₀ c (-T))
    = (∫ σ in σ₀..c, mellinIntegrand238 x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      - (∫ σ in σ₀..c, mellinIntegrand238 x ((σ : ℂ) + (T : ℂ) * Complex.I))
      + Complex.I * (∫ t in (-T)..T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
      - Complex.I * (∫ t in (-T)..T, mellinIntegrand238 x ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) := by
  simp only [mellinVertical238, mellinHorizontal238]
  set B : ℂ := ∫ σ in σ₀..c, mellinIntegrand238 x ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) with hB
  set Tp : ℂ := ∫ σ in σ₀..c, mellinIntegrand238 x ((σ : ℂ) + (T : ℂ) * Complex.I) with hTp
  set R : ℂ := ∫ t in (-T)..T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I) with hR
  set L : ℂ := ∫ t in (-T)..T, mellinIntegrand238 x ((σ₀ : ℂ) + (t : ℂ) * Complex.I) with hL
  have h1 : Complex.I * (Complex.I * Tp) = -Tp := by
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  have h2 : Complex.I * (Complex.I * B) = -B := by
    rw [← mul_assoc, Complex.I_mul_I]
    ring
  calc Complex.I * (R - L + Complex.I * Tp - Complex.I * B)
      = Complex.I * (R - L) + Complex.I * (Complex.I * Tp)
        - Complex.I * (Complex.I * B) := by ring
    _ = Complex.I * (R - L) - Tp + B := by rw [h1, h2]; ring
    _ = B - Tp + Complex.I * R - Complex.I * L := by ring

/-- The zero-free variant of `RectangleShift238`: if `ζ` has no zero in the
closed rectangle `[σ₀,c] × [−T,T]` except the pole `s = 1`, the normalized
boundary integral of the `ψ₁` Mellin kernel is the residue `x²/2` at `s = 1`
alone (no zero-residue sum). -/
def RectangleShiftZeroFree238 : Prop :=
  ∀ (x c T σ₀ : ℝ), 1 < x → 1 < c → 2 ≤ T → 0 < σ₀ → σ₀ < 1 → σ₀ < c →
    (∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ 1 → riemannZeta s ≠ 0) →
    (1 / (2 * Real.pi)) *
        (mellinVertical238 x c T - mellinVertical238 x σ₀ T +
          Complex.I * mellinHorizontal238 x σ₀ c T -
          Complex.I * mellinHorizontal238 x σ₀ c (-T)) = (x : ℂ) ^ 2 / 2

/-- **The zero-free rectangle shift identity** `RectangleShiftZeroFree238`
(consumer-sufficient form of `RectangleShift238`, proved via Cauchy–Goursat
on `G238`). -/
theorem rectangleShift_zeroFree249 : RectangleShiftZeroFree238 := by
  intro x c T σ₀ hx1 hc1 hT2 hσ0pos hσlt1 hσ0c hZF
  have hx : 0 < x := by linarith
  have hT : 0 < T := by linarith
  have h1 := boundary_mellin238_eq hx hT hσ0pos hσlt1 hc1 hZF
  have h2 := boundary_mellin238_eq_VH x σ₀ c T
  rw [← h2] at h1
  have h3 : Complex.I * (mellinVertical238 x c T - mellinVertical238 x σ₀ T +
        Complex.I * mellinHorizontal238 x σ₀ c T -
        Complex.I * mellinHorizontal238 x σ₀ c (-T))
      = ((2 * Real.pi : ℝ) : ℂ) * Complex.I * K249 x 1 := h1
  have h4 : mellinVertical238 x c T - mellinVertical238 x σ₀ T +
      Complex.I * mellinHorizontal238 x σ₀ c T -
      Complex.I * mellinHorizontal238 x σ₀ c (-T)
      = ((2 * Real.pi : ℝ) : ℂ) * K249 x 1 := by
    have hI : (-Complex.I) * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I]
      ring
    calc mellinVertical238 x c T - mellinVertical238 x σ₀ T +
          Complex.I * mellinHorizontal238 x σ₀ c T -
          Complex.I * mellinHorizontal238 x σ₀ c (-T)
        = (-Complex.I) * (Complex.I * (mellinVertical238 x c T - mellinVertical238 x σ₀ T +
            Complex.I * mellinHorizontal238 x σ₀ c T -
            Complex.I * mellinHorizontal238 x σ₀ c (-T))) := by
          rw [← mul_assoc, hI, one_mul]
      _ = (-Complex.I) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * K249 x 1) := by rw [h3]
      _ = ((2 * Real.pi : ℝ) : ℂ) * K249 x 1 := by
          rw [show (-Complex.I) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * K249 x 1)
              = -(((2 * Real.pi : ℝ) : ℂ) * (Complex.I * Complex.I) * K249 x 1) by ring,
            Complex.I_mul_I]
          ring
  rw [h4, K249_one hx]
  rw [show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; ring]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hpi, one_mul]

end
set_option maxHeartbeats 3000000 in
/-- **The `ψ₁`-rate from the rectangle shift identity** (`RectangleShift238`), at the
band abscissa `σ₀ = 1 − c/(3 log²(T+2))` of the vertical `L¹` bound, the right edge
`c = 1 + 1/log x` and the good height `T = (log x)^M + θ`. -/
theorem psiOneRate238_of_rectangleZeroFree249 (hR : RectangleShiftZeroFree238) (A : ℕ) :
    PsiOneRate238 A := by
  obtain ⟨Cv, hCv0, cZ, hcZ, hZFR, hVint⟩ := exists_verticalLogDerivBoundCorrected236
  obtain ⟨cLD, ALD, BLD, hcLD, hBLD, hLD⟩ := exists_logDerivBound177_smallC238
  obtain ⟨c2, hc2pos, hZFR2⟩ := exists_riemannZeta_ne_zero_log_sq_small_height200
  obtain ⟨Tsep, hTsep3, hTsep⟩ := exists_T0_stripSeparation239 hcZ
  obtain ⟨Tz, hTz3, hTz⟩ := exists_T0_small_zeros239 hcZ
  -- exponent bookkeeping: `K = ⌊A'⌋ + 1 ≥ A'` and `M = 2A + 10 + 4K`
  set K : ℕ := ⌊ALD⌋₊ + 1 with hK
  have hALDle : ALD ≤ (K : ℝ) := by
    have h := Nat.lt_floor_add_one ALD
    rw [hK]
    push_cast
    linarith
  set M : ℕ := 2 * A + 10 + 4 * K with hM
  have hM1 : 1 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  have hM2A : A + K + 2 ≤ 2 * M := by omega
  -- `LogDerivBound177` at the integer exponent `K ≥ A'`
  have hLDK : LogDerivBound177 cLD (K : ℝ) BLD := by
    intro s hT hs1 hlo hhi hζ
    have h := hLD s hT hs1 hlo hhi hζ
    have hlog1 : (1 : ℝ) ≤ Real.log (|s.im| + 2) := one_le_log_abs_add_two235 hT
    have hpow : (Real.log (|s.im| + 2)) ^ ALD ≤ (Real.log (|s.im| + 2)) ^ (K : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 hALDle
    exact h.trans (mul_le_mul_of_nonneg_left hpow hBLD.le)
  -- tail constant of the kernel majorant at exponent `K`
  obtain ⟨CtailK, TtailK, hCtailK, hTtailK2, htailK⟩ :=
    exists_integral_Ioi_log_rpow_div_one_add_sq_le239 (a := (K : ℝ)) (Nat.cast_nonneg K)
  -- decay constant of the vertical edge
  set b : ℝ := cZ / (12 * (M : ℝ) ^ 2) with hb
  have hb0 : 0 < b := by rw [hb]; positivity
  -- eventual facts in `x`
  have hlogtop : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have evx1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_ge_atTop 1
  have evL3 : ∀ᶠ x : ℝ in atTop, 3 ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop 3)
  have evTsep : ∀ᶠ x : ℝ in atTop, Tsep ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop Tsep)
  have evTz : ∀ᶠ x : ℝ in atTop, Tz ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop Tz)
  have evC1 : ∀ᶠ x : ℝ in atTop, Real.exp (2 * cZ) ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (Real.exp (2 * cZ)))
  have evC2 : ∀ᶠ x : ℝ in atTop,
      Real.exp (cZ * (Real.log 4) ^ 2 / (3 * c2)) ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (Real.exp (cZ * (Real.log 4) ^ 2 / (3 * c2))))
  have evC3 : ∀ᶠ x : ℝ in atTop, Real.exp (cZ / (3 * cLD)) ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (Real.exp (cZ / (3 * cLD))))
  have evCons : ∀ᶠ x : ℝ in atTop,
      (8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K + 1) ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K + 1))
  have evTtail : ∀ᶠ x : ℝ in atTop, TtailK ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop TtailK)
  have evTailK : ∀ᶠ x : ℝ in atTop, Real.exp 1 * BLD * 4 * CtailK ≤ Real.log x :=
    hlogtop.eventually (eventually_ge_atTop (Real.exp 1 * BLD * 4 * CtailK))
  have evV : ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ (M + A) * (Real.log (Real.log x)) ^ 2
          * Real.exp (-(b * Real.log x / (Real.log (Real.log x)) ^ 2))
        ≤ 1 / (64 * (Cv + 1) * (M : ℝ) ^ 2 + 1) :=
    ((tendsto_pow_mul_log_pow_mul_exp_neg_div_log_sq239 (M + A) 2 hb0).comp hlogtop).eventually
      (eventually_le_nhds (by positivity))
  -- the main eventual estimate
  have hmain : ∀ᶠ x : ℝ in atTop, |psiOne238 x - x ^ 2 / 2| ≤ 5 * x ^ 2 / (Real.log x) ^ A := by
    filter_upwards [evx1, evL3, evTsep, evTz, evC1, evC2, evC3, evCons, evTtail, evTailK, evV] with
      x hx1 hL3 hTsepL hTzL hC1 hC2 hC3 hCons hTtailL hTailKL hVdec
    set L : ℝ := Real.log x with hL
    have hL0 : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hx0 : 0 < x := by linarith
    have hx1' : 1 < x := by
      have hexp : x = Real.exp L := by rw [hL]; exact (Real.exp_log hx0).symm
      rw [hexp, Real.one_lt_exp_iff]
      linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hLM3 : 3 ≤ L ^ M := by
      calc (3 : ℝ) ≤ L := hL3
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ M := pow_le_pow_right₀ (by linarith) hM1
    have hLM1 : 1 ≤ L ^ M := le_trans (by norm_num) hLM3
    have hlogL0 : 0 < Real.log L := Real.log_pos (by linarith)
    have hMlogL1 : 1 ≤ M * Real.log L := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have h2 : (1 : ℝ) ≤ Real.log L := by
        have h : Real.log 3 ≤ Real.log L := Real.log_le_log (by norm_num) hL3
        have h3 : (1 : ℝ) ≤ Real.log 3 := by
          rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
          exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        linarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (M : ℝ) * Real.log L := by
            apply mul_le_mul h1 h2 zero_le_one (by linarith)
    have hMlogL0 : 0 < M * Real.log L := lt_of_lt_of_le zero_lt_one hMlogL1
    -- good height and the height `T`
    obtain ⟨θ, hθI, hθgood⟩ := exists_goodHeight239 L (M - 3)
    have hMeq : M - 3 + 3 = M := Nat.sub_add_cancel hM3
    rw [hMeq] at hθgood
    have hθ0 : 0 ≤ θ := hθI.1
    have hθ1 : θ < 1 := hθI.2
    set T : ℝ := L ^ M + θ with hT
    have hTM : L ^ M ≤ T := by rw [hT]; linarith
    have hTM1 : T ≤ L ^ M + 1 := by rw [hT]; linarith
    have hT3 : 3 ≤ T := le_trans hLM3 hTM
    have hT2 : 2 ≤ T := by linarith
    have hT1 : 1 ≤ T := by linarith
    have hT0 : 0 ≤ T := by linarith
    -- logarithm bounds
    have hlogTpos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
    have hlogTge : (M : ℝ) * Real.log L ≤ Real.log (T + 2) := by
      calc (M : ℝ) * Real.log L = Real.log (L ^ M) := by
            rw [Real.log_pow]
        _ ≤ Real.log (T + 2) := Real.log_le_log (by positivity) (by linarith)
    have hlogTle : Real.log (T + 2) ≤ 2 * M * Real.log L := by
      have h1 : T + 2 ≤ 2 * L ^ M := by linarith
      have h2 : Real.log (T + 2) ≤ Real.log (2 * L ^ M) :=
        Real.log_le_log (by positivity) h1
      have h3 : Real.log (2 * L ^ M) = Real.log 2 + M * Real.log L := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h4 : Real.log 2 ≤ M * Real.log L := by
        have h5 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
        calc Real.log 2 ≤ Real.log L := h5
          _ = 1 * Real.log L := (one_mul _).symm
          _ ≤ M * Real.log L := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact_mod_cast hM1
      rw [h3] at h2
      linarith
    have hlogTsq : (Real.log (T + 2)) ^ 2 ≤ 4 * (M : ℝ) ^ 2 * (Real.log L) ^ 2 := by
      have h0 : 0 ≤ Real.log (T + 2) := hlogTpos.le
      nlinarith [hlogTle]
    have hlogT1 : (1 : ℝ) ≤ Real.log (T + 2) := le_trans hMlogL1 hlogTge
    have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    -- the right edge and the band abscissa
    set c : ℝ := 1 + 1 / L with hc
    have hc1 : 1 < c := by
      rw [hc]
      have : 0 < 1 / L := by positivity
      linarith
    have hc2 : c ≤ 2 := by
      rw [hc]
      have : 1 / L ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    set σ₀ : ℝ := 1 - cZ / (3 * (Real.log (T + 2)) ^ 2) with hσ
    have hσlt1 : σ₀ < 1 := by
      rw [hσ]
      have : 0 < cZ / (3 * (Real.log (T + 2)) ^ 2) := by positivity
      linarith
    have hσhalf : 1 / 2 ≤ σ₀ := by
      rw [hσ]
      have h2c : 2 * cZ ≤ M * Real.log L := by
        have h1 : 2 * cZ ≤ Real.log L := by
          have h := Real.log_le_log (Real.exp_pos (2 * cZ)) hC1
          rwa [Real.log_exp] at h
        calc 2 * cZ ≤ Real.log L := h1
          _ = 1 * Real.log L := (one_mul _).symm
          _ ≤ M * Real.log L := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact_mod_cast hM1
      have hlog2 : 2 * cZ ≤ Real.log (T + 2) := le_trans h2c hlogTge
      have hsq : 2 * cZ ≤ 3 * (Real.log (T + 2)) ^ 2 := by
        nlinarith [hlog2, hlogT1]
      have h4 : cZ / (3 * (Real.log (T + 2)) ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hsq]
      linarith only [h4]
    have hσ0pos : 0 < σ₀ := by linarith
    have hσ0c : σ₀ < c := lt_trans hσlt1 hc1
    -- every zero with `|Im ρ| ≤ T` is left of `σ₀`
    have hre_lt : ∀ ρ : Zero190, |(ρ : ℂ).im| ≤ T → (ρ : ℂ).re < σ₀ := by
      intro ρ him
      by_cases h2 : 2 ≤ |(ρ : ℂ).im|
      · have hz : riemannZeta (ρ : ℂ) = 0 := ρ.2.2.2
        have hlog2 : 0 < Real.log (|(ρ : ℂ).im| + 2) := Real.log_pos (by linarith)
        have hle : Real.log (|(ρ : ℂ).im| + 2) ≤ Real.log (T + 2) :=
          Real.log_le_log (by linarith) (by linarith)
        have hlt : (ρ : ℂ).re < 1 - cZ / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 := by
          by_contra hcon
          push Not at hcon
          exact hZFR (ρ : ℂ) h2 hcon hz
        have hkey : cZ / (3 * (Real.log (T + 2)) ^ 2)
            ≤ cZ / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 := by
          have hsq : (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 ≤ (Real.log (T + 2)) ^ 2 :=
            pow_le_pow_left₀ hlog2.le hle 2
          calc cZ / (3 * (Real.log (T + 2)) ^ 2) ≤ cZ / (Real.log (T + 2)) ^ 2 := by
                apply div_le_div_of_nonneg_left hcZ.le (by positivity)
                nlinarith [sq_nonneg (Real.log (T + 2))]
            _ ≤ cZ / (Real.log (|(ρ : ℂ).im| + 2)) ^ 2 :=
                div_le_div_of_nonneg_left hcZ.le (by positivity) hsq
        show (ρ : ℂ).re < 1 - cZ / (3 * (Real.log (T + 2)) ^ 2)
        linarith
      · push Not at h2
        have hLT : L ≤ L ^ M := by
          have h := pow_le_pow_right₀ hL1 hM1
          simpa using h
        exact hTz T (le_trans hTzL (le_trans hLT hTM)) ρ h2
    -- nonvanishing on the vertical line `Re = σ₀`, `|t| ≤ T`
    have hnonvan : ∀ t : ℝ, |t| ≤ T →
        riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro t ht
      set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * Complex.I with hs
      have hre : s.re = σ₀ := by simp [hs]
      have him : s.im = t := by simp [hs]
      have hs1 : s ≠ 1 := by
        intro h
        have h' := congrArg Complex.re h
        simp only [hs, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, Complex.one_re] at h'
        linarith
      rcases le_or_gt |t| (3 / 4) with hsmall | hbig
      · exact riemannZeta_ne_zero_box238 (s := (σ₀ : ℂ) + (t : ℂ) * Complex.I)
          (by simpa using hσhalf) (by simpa using hσlt1.le) (by rwa [him]) hs1
      · rcases le_or_gt |t| 2 with h2 | h2
        · apply hZFR2 s
          · rw [him]; exact le_trans (by norm_num) (le_of_lt hbig)
          · rw [him, hre, hσ]
            have hlog4 : cZ * (Real.log 4) ^ 2 / (3 * c2) ≤ Real.log (T + 2) := by
              have h0 : cZ * (Real.log 4) ^ 2 / (3 * c2) ≤ Real.log L := by
                have h := Real.log_le_log (Real.exp_pos _) hC2
                rwa [Real.log_exp] at h
              have h1 : Real.log L ≤ M * Real.log L := by nlinarith [hL0, hM1']
              linarith
            have h2' : cZ / (3 * (Real.log (T + 2)) ^ 2) ≤ c2 / (Real.log 4) ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h4 : cZ * (Real.log 4) ^ 2 ≤ 3 * c2 * Real.log (T + 2) := by
                have heq : cZ * (Real.log 4) ^ 2
                    = (cZ * (Real.log 4) ^ 2 / (3 * c2)) * (3 * c2) := by field_simp
                rw [heq]
                calc (cZ * (Real.log 4) ^ 2 / (3 * c2)) * (3 * c2)
                    ≤ Real.log (T + 2) * (3 * c2) :=
                      mul_le_mul_of_nonneg_right hlog4 (by positivity)
                  _ = 3 * c2 * Real.log (T + 2) := by ring
              have h5 : 3 * c2 * Real.log (T + 2) ≤ 3 * c2 * Real.log (T + 2) ^ 2 := by
                have h6 : Real.log (T + 2) ≤ Real.log (T + 2) ^ 2 := by
                  have hp := mul_nonneg hlogTpos.le (sub_nonneg.mpr hlogT1)
                  nlinarith [hp]
                exact mul_le_mul_of_nonneg_left h6 (by positivity)
              linarith [h4, h5]
            have hlogt2 : 0 < Real.log (|t| + 2) :=
              Real.log_pos (by have := abs_nonneg t; linarith)
            have h3 : c2 / (Real.log 4) ^ 2 ≤ c2 / (Real.log (|t| + 2)) ^ 2 := by
              apply div_le_div_of_nonneg_left hc2pos.le (pow_pos hlogt2 2)
              apply pow_le_pow_left₀ (by positivity)
              exact Real.log_le_log (by positivity) (by linarith)
            linarith
        · apply hZFR s
          · rw [him]; exact le_of_lt h2
          · rw [him, hre, hσ]
            have hlogt2 : 0 < Real.log (|t| + 2) :=
              Real.log_pos (by have := abs_nonneg t; linarith)
            have hsq : (Real.log (|t| + 2)) ^ 2 ≤ (Real.log (T + 2)) ^ 2 :=
              pow_le_pow_left₀ hlogt2.le
                (Real.log_le_log (by positivity) (by linarith)) 2
            have hkey : cZ / (3 * (Real.log (T + 2)) ^ 2)
                ≤ cZ / (Real.log (|t| + 2)) ^ 2 := by
              calc cZ / (3 * (Real.log (T + 2)) ^ 2) ≤ cZ / (Real.log (T + 2)) ^ 2 := by
                    apply div_le_div_of_nonneg_left hcZ.le (by positivity)
                    nlinarith [sq_nonneg (Real.log (T + 2))]
                _ ≤ cZ / (Real.log (|t| + 2)) ^ 2 :=
                    div_le_div_of_nonneg_left hcZ.le (pow_pos hlogt2 2) hsq
            exact sub_le_sub_left hkey 1
    -- separation and the vertical `L¹` bound
    have hLT : L ≤ L ^ M := by
      have h := pow_le_pow_right₀ hL1 hM1
      simpa using h
    have hsep : StripSeparation236 cZ σ₀ T :=
      hTsep T (le_trans hTsepL (le_trans hLT hTM))
    have hVint' : (∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ Cv * T * (Real.log (T + 2)) ^ 2 :=
      hVint σ₀ T hσhalf
        (by
          rw [hσ]
          have h : cZ / (3 * (Real.log (T + 2)) ^ 2) ≤ cZ / (2 * (Real.log (T + 2)) ^ 2) := by
            apply div_le_div_of_nonneg_left hcZ.le (by positivity)
            nlinarith [sq_nonneg (Real.log (T + 2))]
          linarith)
        (by
          rw [hσ]
          have h : cZ / (4 * (Real.log (T + 2)) ^ 2) ≤ cZ / (3 * (Real.log (T + 2)) ^ 2) := by
            apply div_le_div_of_nonneg_left hcZ.le (by positivity)
            nlinarith [sq_nonneg (Real.log (T + 2))]
          linarith)
        hσlt1 hT3 hnonvan hsep
    have hVbound : ‖mellinVertical238 x σ₀ T‖
        ≤ 4 * x ^ (σ₀ + 1) * (Cv * T * (Real.log (T + 2)) ^ 2) := by
      calc ‖mellinVertical238 x σ₀ T‖
          ≤ 4 * x ^ (σ₀ + 1)
              * ∫ t in (-T)..T, ‖logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ :=
            norm_mellinVertical238_le239 hx0 hT0 hσhalf (by linarith) (by linarith)
              (fun t ht => by
                rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
                exact hnonvan t (abs_le.mpr ⟨ht.1, ht.2⟩))
        _ ≤ 4 * x ^ (σ₀ + 1) * (Cv * T * (Real.log (T + 2)) ^ 2) := by
            apply mul_le_mul_of_nonneg_left hVint'
            positivity
    have hVb : ‖mellinVertical238 x σ₀ T‖ ≤ x ^ 2 / L ^ A := by
      have hxpow : x ^ (σ₀ + 1)
          = x ^ 2 * Real.exp (-(cZ / (3 * (Real.log (T + 2)) ^ 2)) * L) := by
        have hx2 : x ^ (2 : ℝ) = x ^ 2 := by rw [Real.rpow_two, pow_two]
        rw [show σ₀ + 1 = (σ₀ - 1) + 2 by ring, Real.rpow_add hx0, hx2]
        rw [mul_comm (x ^ (σ₀ - 1)) (x ^ 2)]
        have hinner : x ^ (σ₀ - 1)
            = Real.exp (-(cZ / (3 * (Real.log (T + 2)) ^ 2)) * L) := by
          have h1 : σ₀ - 1 = -(cZ / (3 * (Real.log (T + 2)) ^ 2)) := by
            rw [hσ]; ring
          calc x ^ (σ₀ - 1) = Real.exp (Real.log x * (σ₀ - 1)) := by
                rw [Real.rpow_def_of_pos hx0]
            _ = Real.exp (-(cZ / (3 * (Real.log (T + 2)) ^ 2)) * L) := by
                rw [h1, ← hL]
                exact congrArg Real.exp (mul_comm L _)
        rw [hinner]
      have hexp_le : Real.exp (-(cZ / (3 * (Real.log (T + 2)) ^ 2)) * L)
          ≤ Real.exp (-(b * L / (Real.log L) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have hkey : cZ / (12 * (M : ℝ) ^ 2 * (Real.log L) ^ 2)
            ≤ cZ / (3 * (Real.log (T + 2)) ^ 2) := by
          apply div_le_div_of_nonneg_left hcZ.le (by positivity)
          nlinarith [hlogTsq]
        rw [hb]
        have h1 : cZ / (12 * (M : ℝ) ^ 2) * L / (Real.log L) ^ 2
            = cZ / (12 * (M : ℝ) ^ 2 * (Real.log L) ^ 2) * L := by
          field_simp
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_right hkey hL0.le
        linarith
      have hTlog : T * (Real.log (T + 2)) ^ 2
          ≤ (L ^ M + 1) * (4 * (M : ℝ) ^ 2 * (Real.log L) ^ 2) :=
        mul_le_mul hTM1 hlogTsq (by positivity) (by positivity)
      have hfin : 16 * Cv * (M : ℝ) ^ 2 * (L ^ M + 1) * (Real.log L) ^ 2
          * Real.exp (-(b * L / (Real.log L) ^ 2)) * L ^ A ≤ 1 := by
        have h1 : L ^ M + 1 ≤ 2 * L ^ M := by linarith [hLM1]
        have h2 : L ^ M * L ^ A = L ^ (M + A) := by rw [← pow_add]
        calc 16 * Cv * (M : ℝ) ^ 2 * (L ^ M + 1) * (Real.log L) ^ 2
              * Real.exp (-(b * L / (Real.log L) ^ 2)) * L ^ A
            ≤ 16 * Cv * (M : ℝ) ^ 2 * (2 * L ^ M) * (Real.log L) ^ 2
              * Real.exp (-(b * L / (Real.log L) ^ 2)) * L ^ A := by
              gcongr
          _ = 32 * Cv * (M : ℝ) ^ 2
              * (L ^ (M + A) * (Real.log L) ^ 2
                * Real.exp (-(b * L / (Real.log L) ^ 2))) := by
              rw [← h2]
              ring
          _ ≤ 32 * Cv * (M : ℝ) ^ 2 * (1 / (64 * (Cv + 1) * (M : ℝ) ^ 2 + 1)) := by
              gcongr
          _ ≤ 1 := by
              have hden : (0 : ℝ) < 64 * (Cv + 1) * (M : ℝ) ^ 2 + 1 := by positivity
              rw [mul_one_div, div_le_one hden]
              nlinarith [hCv0, sq_nonneg (M : ℝ)]
      refine hVbound.trans ?_
      calc 4 * x ^ (σ₀ + 1) * (Cv * T * (Real.log (T + 2)) ^ 2)
          = 4 * (x ^ 2 * Real.exp (-(cZ / (3 * (Real.log (T + 2)) ^ 2)) * L))
              * (Cv * T * (Real.log (T + 2)) ^ 2) := by rw [hxpow]
        _ ≤ 4 * (x ^ 2 * Real.exp (-(b * L / (Real.log L) ^ 2)))
              * (Cv * T * (Real.log (T + 2)) ^ 2) := by
              gcongr
        _ = x ^ 2 * (4 * Cv * Real.exp (-(b * L / (Real.log L) ^ 2)) * T
              * (Real.log (T + 2)) ^ 2) := by ring
        _ ≤ x ^ 2 * (4 * Cv * Real.exp (-(b * L / (Real.log L) ^ 2))
              * ((L ^ M + 1) * (4 * (M : ℝ) ^ 2 * (Real.log L) ^ 2))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hfac : 4 * Cv * Real.exp (-(b * L / (Real.log L) ^ 2)) * T
                    * (Real.log (T + 2)) ^ 2
                  = (4 * Cv * Real.exp (-(b * L / (Real.log L) ^ 2)))
                    * (T * (Real.log (T + 2)) ^ 2) := by ring
              rw [hfac]
              exact mul_le_mul_of_nonneg_left hTlog (by positivity)
        _ = x ^ 2 * (16 * Cv * (M : ℝ) ^ 2 * (L ^ M + 1) * (Real.log L) ^ 2
              * Real.exp (-(b * L / (Real.log L) ^ 2))) := by ring
        _ ≤ x ^ 2 * (1 / L ^ A) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [le_div_iff₀ (pow_pos hL0 A)]
              exact hfin
        _ = x ^ 2 / L ^ A := by rw [mul_one_div]
    -- `x^{c+1} = x²·e` since `c − 1 = 1/log x`
    have hxpowc : x ^ (c + 1) = x ^ 2 * Real.exp 1 := by
      have hx2 : x ^ (2 : ℝ) = x ^ 2 := by rw [Real.rpow_two, pow_two]
      have hc1' : c - 1 = 1 / L := by rw [hc]; ring
      rw [show c + 1 = (c - 1) + 2 by ring, Real.rpow_add hx0, hx2, hc1']
      rw [mul_comm (x ^ (1 / L)) (x ^ 2)]
      congr 1
      rw [Real.rpow_def_of_pos hx0, hL]
      have h1 : L * (1 / L) = 1 := by field_simp
      rw [h1]
    -- the horizontal edges at `±T`
    have hHor : ∀ T' : ℝ, |T'| = T → ‖mellinHorizontal238 x σ₀ c T'‖ ≤ x ^ 2 / L ^ A := by
      intro T' hT'abs
      have hT'2 : 2 ≤ |T'| := by rw [hT'abs]; linarith
      have hlogT' : Real.log (|T'| + 2) = Real.log (T + 2) := by rw [hT'abs]
      have hX : ∀ u ∈ Set.uIcc σ₀ c, riemannZeta ((u : ℂ) + (T' : ℂ) * Complex.I) ≠ 0 := by
        intro u hu
        rw [Set.uIcc_of_le hσ0c.le] at hu
        refine hZFR _ ?_ ?_
        · show 2 ≤ |((u : ℂ) + (T' : ℂ) * Complex.I).im|
          rw [show ((u : ℂ) + (T' : ℂ) * Complex.I).im = T' by simp]
          exact hT'2
        · show 1 - cZ / Real.log (|((u : ℂ) + (T' : ℂ) * Complex.I).im| + 2) ^ 2
              ≤ ((u : ℂ) + (T' : ℂ) * Complex.I).re
          rw [show ((u : ℂ) + (T' : ℂ) * Complex.I).im = T' by simp,
            show ((u : ℂ) + (T' : ℂ) * Complex.I).re = u by simp, hT'abs]
          have h1 : 1 - cZ / Real.log (T + 2) ^ 2 ≤ σ₀ := by
            rw [hσ]
            have h2 : cZ / (3 * Real.log (T + 2) ^ 2) ≤ cZ / Real.log (T + 2) ^ 2 := by
              apply div_le_div_of_nonneg_left hcZ.le (by positivity)
              nlinarith [sq_nonneg (Real.log (T + 2))]
            linarith
          linarith [hu.1]
      have hH := norm_mellinHorizontal238_logDerivBound239 (x := x) (σ₀ := σ₀) (c := c)
        (T := T') (A := (K : ℝ)) (B := BLD) (cl := cLD)
        hx1 hσhalf hσ0c.le hc2 hT'2 hBLD.le hLDK (by
          rw [hlogT', hσ]
          have hlogpos : 0 < Real.log (T + 2) := hlogTpos
          have hC3' : cZ ≤ 3 * cLD * Real.log (T + 2) := by
            have h0 : cZ / (3 * cLD) ≤ Real.log L := by
              have h := Real.log_le_log (Real.exp_pos _) hC3
              rwa [Real.log_exp] at h
            have h1 : Real.log L ≤ Real.log (T + 2) :=
              Real.log_le_log (by linarith) (by linarith)
            have hmul : cZ / (3 * cLD) * (3 * cLD) ≤ Real.log (T + 2) * (3 * cLD) :=
              mul_le_mul_of_nonneg_right (le_trans h0 h1) (by positivity)
            have heq : cZ / (3 * cLD) * (3 * cLD) = cZ := by field_simp
            linarith [hmul, heq]
          have hkey : cZ / (3 * Real.log (T + 2) ^ 2) ≤ cLD / Real.log (T + 2) := by
            rw [div_le_div_iff₀ (by positivity) hlogpos]
            nlinarith [hC3', hlogpos]
          linarith) hX
      rw [hlogT'] at hH
      have hT'2sq : T' ^ 2 = T ^ 2 := by rw [← sq_abs T', hT'abs]
      have h1 : c - σ₀ ≤ 2 := by linarith [hσ0pos, hc2]
      have h2 : x ^ (c + 1) ≤ x ^ 2 * Real.exp 1 := le_of_eq hxpowc
      have h3 : Real.log (T + 2) ^ (K : ℝ) ≤ (2 * (M : ℝ)) ^ K * (Real.log L) ^ K := by
        refine (Real.rpow_le_rpow hlogTpos.le hlogTle (Nat.cast_nonneg K)).trans ?_
        have heq : (2 * (M : ℝ) * Real.log L) ^ (K : ℝ)
            = (2 * (M : ℝ)) ^ K * (Real.log L) ^ K := by
          rw [Real.mul_rpow (x := 2 * (M : ℝ)) (y := Real.log L) (by positivity) hlogL0.le,
            Real.rpow_natCast, Real.rpow_natCast]
        exact heq.le
      have h4 : 4 / (1 + T' ^ 2) ≤ 4 / L ^ (2 * M) := by
        rw [hT'2sq]
        have heq : (L ^ M) ^ 2 = L ^ (2 * M) := by rw [← pow_mul]; ring_nf
        have hTM2 : L ^ (2 * M) ≤ T ^ 2 := by rw [← heq]; exact pow_le_pow_left₀ (by positivity) hTM 2
        calc 4 / (1 + T ^ 2) ≤ 4 / T ^ 2 := by
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
              nlinarith [sq_nonneg T]
          _ ≤ 4 / L ^ (2 * M) := by
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
              exact hTM2
      have h5 : (c - σ₀) * x ^ (c + 1) * BLD * Real.log (T + 2) ^ (K : ℝ)
            * (4 / (1 + T' ^ 2))
          ≤ 2 * (x ^ 2 * Real.exp 1) * BLD
              * ((2 * (M : ℝ)) ^ K * (Real.log L) ^ K) * (4 / L ^ (2 * M)) := by
        gcongr
      have h6 : 2 * (x ^ 2 * Real.exp 1) * BLD
            * ((2 * (M : ℝ)) ^ K * (Real.log L) ^ K) * (4 / L ^ (2 * M))
          = x ^ 2 * (8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K * (Real.log L) ^ K
              / L ^ (2 * M)) := by
        field_simp
        ring
      have h7 : 8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K * (Real.log L) ^ K / L ^ (2 * M)
          ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h8 : 8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K ≤ L := by linarith [hCons]
        have h9 : (Real.log L) ^ K ≤ L ^ K :=
          pow_le_pow_left₀ hlogL0.le (Real.log_le_self hL0.le) K
        have h10 : 8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K * (Real.log L) ^ K * L ^ A
            ≤ L * L ^ K * L ^ A := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul h8 h9 (by positivity) (by linarith)
        have h11 : L * L ^ K * L ^ A = L ^ (1 + K + A) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        have h12 : L ^ (1 + K + A) ≤ L ^ (2 * M) :=
          pow_le_pow_right₀ hL1 (by omega)
        linarith [h10, h11, h12]
      refine hH.trans ?_
      calc (c - σ₀) * x ^ (c + 1) * BLD * Real.log (T + 2) ^ (K : ℝ)
            * (4 / (1 + T' ^ 2))
          ≤ 2 * (x ^ 2 * Real.exp 1) * BLD
              * ((2 * (M : ℝ)) ^ K * (Real.log L) ^ K) * (4 / L ^ (2 * M)) := h5
        _ = x ^ 2 * (8 * Real.exp 1 * BLD * (2 * (M : ℝ)) ^ K * (Real.log L) ^ K
              / L ^ (2 * M)) := by rw [h6]
        _ ≤ x ^ 2 * (1 / L ^ A) := by
            apply mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = x ^ 2 / L ^ A := by rw [mul_one_div]
    have hHorT : ‖mellinHorizontal238 x σ₀ c T‖ ≤ x ^ 2 / L ^ A :=
      hHor T (abs_of_nonneg hT0)
    have hHorNegT : ‖mellinHorizontal238 x σ₀ c (-T)‖ ≤ x ^ 2 / L ^ A :=
      hHor (-T) (by rw [abs_neg]; exact abs_of_nonneg hT0)
    -- the log-derivative bound on `|t| ≥ T`, from `LogDerivBound177`
    have hLDc : ∀ t : ℝ, T ≤ |t| →
        ‖logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ BLD * Real.log (|t| + 2) ^ (K : ℝ) := by
      intro t ht
      have hre : ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by simp
      have him : ((c : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      have hlogpos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith [abs_nonneg t])
      have h2 : 2 ≤ |((c : ℂ) + (t : ℂ) * Complex.I).im| := by
        rw [him]; linarith [abs_nonneg t]
      have hs1 : ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
        intro h
        have him' := congrArg Complex.im h
        rw [him, Complex.one_im] at him'
        rw [him', abs_zero] at ht
        linarith
      have hlo : 1 - cLD / Real.log (|((c : ℂ) + (t : ℂ) * Complex.I).im| + 2)
          ≤ ((c : ℂ) + (t : ℂ) * Complex.I).re := by
        rw [him, hre]
        have h0 : 0 ≤ cLD / Real.log (|t| + 2) := by positivity
        linarith [hc1.le]
      have hhi : ((c : ℂ) + (t : ℂ) * Complex.I).re ≤ 2 := by rw [hre]; exact hc2
      have hz : riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 :=
        riemannZeta_ne_zero_of_one_lt_re (by rw [hre]; exact hc1)
      have h := hLDK ((c : ℂ) + (t : ℂ) * Complex.I) h2 hs1 hlo hhi hz
      simpa only [logDeriv_apply, him] using h
    have hintInt : MeasureTheory.IntegrableOn
        (fun t : ℝ => Real.log (t + 2) ^ (K : ℝ) / (1 + t ^ 2)) (Set.Ioi T) :=
      integrableOn_log_rpow_div_one_add_sq239 (Nat.cast_nonneg K) (by linarith)
    have hvalInt : ∫ t in Set.Ioi T, Real.log (t + 2) ^ (K : ℝ) / (1 + t ^ 2)
        ≤ CtailK * T ^ (-(1/2) : ℝ) :=
      htailK T (le_trans hTtailL (le_trans hLT hTM))
    have hTtailT := norm_setIntegral_Ioi_mellin238_le239 (x := x) (c := c) (T := T)
      (B := BLD) (C := CtailK * T ^ (-(1/2) : ℝ)) (K := (K : ℝ))
      hx0 hc1 hc2 hT0 hBLD.le hLDc hintInt hvalInt
    have hTtailN := norm_setIntegral_Iic_neg_mellin238_le239 (x := x) (c := c) (T := T)
      (B := BLD) (C := CtailK * T ^ (-(1/2) : ℝ)) (K := (K : ℝ))
      hx0 hc1 hc2 hT0 hBLD.le hLDc hintInt hvalInt
    -- numerical decay of the tail constant
    have hTinv : T ^ (-(1/2) : ℝ) ≤ 1 / L ^ (A + 5 + 2 * K) := by
      have hTpos : 0 < T := by linarith
      have hsq : (L ^ (A + 5 + 2 * K)) ^ 2 ≤ T := by
        have heq : (L ^ (A + 5 + 2 * K)) ^ 2 = L ^ M := by
          rw [← pow_mul]
          congr 1
          rw [hM]
          ring
        rw [heq]
        exact hTM
      have hsqrt : L ^ (A + 5 + 2 * K) ≤ Real.sqrt T :=
        (Real.le_sqrt (by positivity) hTpos.le).mpr hsq
      rw [Real.sqrt_eq_rpow] at hsqrt
      rw [Real.rpow_neg hTpos.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hsqrt
    have hconst : Real.exp 1 * BLD * 4 * CtailK ≤ L ^ (5 + 2 * K) := by
      calc Real.exp 1 * BLD * 4 * CtailK ≤ L := hTailKL
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (5 + 2 * K) := pow_le_pow_right₀ hL1 (by omega)
    have hnum : ∀ w : ℂ, ‖w‖ ≤ x ^ (c + 1) * BLD * 4 * (CtailK * T ^ (-(1/2) : ℝ)) →
        ‖w‖ ≤ x ^ 2 / L ^ A := by
      intro w hw
      refine hw.trans ?_
      calc x ^ (c + 1) * BLD * 4 * (CtailK * T ^ (-(1/2) : ℝ))
          = x ^ 2 * (Real.exp 1 * BLD * 4 * CtailK) * T ^ (-(1/2) : ℝ) := by
            rw [hxpowc]; ring
        _ ≤ x ^ 2 * L ^ (5 + 2 * K) * (1 / L ^ (A + 5 + 2 * K)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hconst (by positivity)) hTinv
              (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = x ^ 2 / L ^ A := by
            rw [mul_one_div, show A + 5 + 2 * K = A + (5 + 2 * K) from by ring]
            have hc' : ∀ a b : ℕ, x ^ 2 * L ^ b / L ^ (a + b) = x ^ 2 / L ^ a := by
              intro a b
              rw [pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hL0.ne')]
            exact hc' A (5 + 2 * K)
    have hTailTb : ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ x ^ 2 / L ^ A :=
      hnum _ hTtailT
    have hTailNb : ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ x ^ 2 / L ^ A :=
      hnum _ hTtailN
    -- split the full-line Mellin integral
    obtain ⟨hIntc, hvalc⟩ := mellinIdentity238_at hc1 hc2 x hx1'
    have hleft : MeasureTheory.IntegrableOn
        (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) (Set.Iic (-T)) :=
      hIntc.integrableOn
    have hright : MeasureTheory.IntegrableOn
        (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioi (-T)) :=
      hIntc.integrableOn
    have hII := intervalIntegral.integral_Iic_add_Ioi hleft hright
    have hIoc : MeasureTheory.IntegrableOn
        (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioc (-T) T) :=
      hIntc.integrableOn
    have hIoiT : MeasureTheory.IntegrableOn
        (fun t : ℝ => mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) (Set.Ioi T) :=
      hIntc.integrableOn
    have hsplitIoi : (∫ t in Set.Ioi (-T),
          mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        = (∫ t in Set.Ioc (-T) T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
          + ∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : -T ≤ T)]
      have hdisj : Disjoint (Set.Ioc (-T) T) (Set.Ioi T) :=
        Set.disjoint_left.mpr (fun a ha hb => (not_lt.mpr (Set.mem_Ioc.mp ha).2) hb)
      rw [setIntegral_union hdisj measurableSet_Ioi hIoc hIoiT]
    have hIocEq : (∫ t in Set.Ioc (-T) T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        = mellinVertical238 x c T := by
      rw [mellinVertical238, intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    have hsplit : (∫ t : ℝ, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        = mellinVertical238 x c T
          + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
          + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [← hII, hsplitIoi, hIocEq]
      ring
    -- the zero-free rectangle
    have hboundary : ∀ ρ ∈ (finite_zeroSet182 T).toFinset,
        (ρ : ℂ).re ≠ σ₀ ∧ (ρ : ℂ).re ≠ c ∧ (ρ : ℂ).im ≠ T ∧ (ρ : ℂ).im ≠ -T := by
      intro ρ hρ
      have hρmem : ρ ∈ zeroSet182 T := ((finite_zeroSet182 T).mem_toFinset).mp hρ
      obtain ⟨hρ0, hρ1, hρim, hρζ⟩ := hρmem
      have hlt : ρ.re < σ₀ := hre_lt ⟨ρ, hρ0, hρ1, hρζ⟩ hρim
      have hρmem' : ρ ∈ zeroSet182 (L ^ M + 1) :=
        zeroSet182_mono (by linarith) ⟨hρ0, hρ1, hρim, hρζ⟩
      have hgood := hθgood ρ (((finite_zeroSet182 (L ^ M + 1)).mem_toFinset).mpr hρmem')
      exact ⟨ne_of_lt hlt, ne_of_lt (lt_trans hlt hσ0c),
        by simpa [hT] using hgood.1, by simpa [hT] using hgood.2⟩
    -- `ζ` is nonzero on the whole closed rectangle except the pole `1`
    have hZF : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ c → |s.im| ≤ T → s ≠ 1 →
        riemannZeta s ≠ 0 := by
      intro s hs1 hs2 him hs1ne hz
      have hsre0 : 0 < s.re := lt_of_lt_of_le hσ0pos hs1
      have hsre1 : s.re < 1 := by
        by_contra h
        push Not at h
        exact riemannZeta_ne_zero_of_one_le_re h hz
      have hρ : NontrivialZero189 s := ⟨hsre0, hsre1, hz⟩
      have hlt := hre_lt ⟨s, hρ⟩ him
      exact absurd hlt (not_lt.mpr hs1)
    have hrect := hR x c T σ₀ hx1' hc1 hT2 hσ0pos hσlt1 hσ0c hZF
    -- solve the rectangle identity for the vertical piece at `c`
    have hVc : mellinVertical238 x c T
        = (Real.pi : ℂ) * (x : ℂ) ^ 2 + mellinVertical238 x σ₀ T
          - Complex.I * mellinHorizontal238 x σ₀ c T
          + Complex.I * mellinHorizontal238 x σ₀ c (-T) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h := congrArg (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) * z) hrect
      push_cast at h
      field_simp at h
      linear_combination h
    -- assemble `ψ₁(x) − x²/2`
    have hpsi : (psiOne238 x : ℂ) - (x : ℂ) ^ 2 / 2
        = (1 / (2 * Real.pi)) * (mellinVertical238 x σ₀ T
            - Complex.I * mellinHorizontal238 x σ₀ c T
            + Complex.I * mellinHorizontal238 x σ₀ c (-T)
            + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
            + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [hvalc, hsplit, hVc]
      push_cast
      field_simp
      ring
    have hnormZ : ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
        + Complex.I * mellinHorizontal238 x σ₀ c (-T)
        + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ 5 * x ^ 2 / L ^ A := by
      have htri : ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
            + Complex.I * mellinHorizontal238 x σ₀ c (-T)
            + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
            + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ ‖mellinVertical238 x σ₀ T‖ + ‖Complex.I * mellinHorizontal238 x σ₀ c T‖
            + ‖Complex.I * mellinHorizontal238 x σ₀ c (-T)‖
            + ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
        have ha := norm_add_le (mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
              + Complex.I * mellinHorizontal238 x σ₀ c (-T)
              + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)))
            (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        have hb := norm_add_le (mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
              + Complex.I * mellinHorizontal238 x σ₀ c (-T))
            (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
        have hc' := norm_add_le (mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T)
            (Complex.I * mellinHorizontal238 x σ₀ c (-T))
        have hd := norm_sub_le (mellinVertical238 x σ₀ T)
            (Complex.I * mellinHorizontal238 x σ₀ c T)
        have he := norm_sub_le (mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T)
            (-(Complex.I * mellinHorizontal238 x σ₀ c (-T)))
        have hf : ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T‖
            ≤ ‖mellinVertical238 x σ₀ T‖ + ‖mellinHorizontal238 x σ₀ c T‖ := by
          calc ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T‖
              ≤ ‖mellinVertical238 x σ₀ T‖ + ‖Complex.I * mellinHorizontal238 x σ₀ c T‖ := by
                simpa using hd
            _ = ‖mellinVertical238 x σ₀ T‖ + ‖mellinHorizontal238 x σ₀ c T‖ := by
                simp
        have hg : ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
              + Complex.I * mellinHorizontal238 x σ₀ c (-T)‖
            ≤ ‖mellinVertical238 x σ₀ T‖ + ‖mellinHorizontal238 x σ₀ c T‖
              + ‖mellinHorizontal238 x σ₀ c (-T)‖ := by
          calc _ ≤ ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T‖
                + ‖Complex.I * mellinHorizontal238 x σ₀ c (-T)‖ := hc'
            _ = ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T‖
                + ‖mellinHorizontal238 x σ₀ c (-T)‖ := by
                rw [norm_mul, Complex.norm_I, one_mul]
            _ ≤ _ := by linarith [hf]
        have hh : ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
              + Complex.I * mellinHorizontal238 x σ₀ c (-T)
              + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))‖
            ≤ ‖mellinVertical238 x σ₀ T‖ + ‖mellinHorizontal238 x σ₀ c T‖
              + ‖mellinHorizontal238 x σ₀ c (-T)‖
              + ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
          calc _ ≤ _ + ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := hb
            _ ≤ _ := by linarith [hg]
        calc _ ≤ _ + ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := ha
          _ ≤ _ := by
              simp only [norm_mul, Complex.norm_I, one_mul]
              linarith [hh]
      calc _ ≤ ‖mellinVertical238 x σ₀ T‖ + ‖Complex.I * mellinHorizontal238 x σ₀ c T‖
            + ‖Complex.I * mellinHorizontal238 x σ₀ c (-T)‖
            + ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := htri
        _ = ‖mellinVertical238 x σ₀ T‖ + ‖mellinHorizontal238 x σ₀ c T‖
            + ‖mellinHorizontal238 x σ₀ c (-T)‖
            + ‖∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖
            + ‖∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
            simp only [norm_mul, Complex.norm_I, one_mul]
        _ ≤ x ^ 2 / L ^ A + x ^ 2 / L ^ A + x ^ 2 / L ^ A + x ^ 2 / L ^ A + x ^ 2 / L ^ A := by
            gcongr
        _ = 5 * x ^ 2 / L ^ A := by ring
    have hfin : |psiOne238 x - x ^ 2 / 2| ≤ 5 * x ^ 2 / L ^ A := by
      have h1 : ‖(psiOne238 x : ℂ) - (x : ℂ) ^ 2 / 2‖ ≤ 5 * x ^ 2 / L ^ A := by
        rw [hpsi]
        calc ‖(1 / (2 * ↑Real.pi) : ℂ)
              * (mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
                + Complex.I * mellinHorizontal238 x σ₀ c (-T)
                + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
                + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I)))‖
            = (1 / (2 * Real.pi)) * ‖mellinVertical238 x σ₀ T - Complex.I * mellinHorizontal238 x σ₀ c T
                + Complex.I * mellinHorizontal238 x σ₀ c (-T)
                + (∫ t in Set.Ioi T, mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))
                + (∫ t in Set.Iic (-T), mellinIntegrand238 x ((c : ℂ) + (t : ℂ) * Complex.I))‖ := by
              rw [norm_mul]
              congr 1
              rw [show (1 : ℂ) / (2 * ↑Real.pi) = ↑(1 / (2 * Real.pi)) by push_cast; ring]
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          _ ≤ 1 * (5 * x ^ 2 / L ^ A) := by
              gcongr
              rw [div_le_one (by positivity)]
              linarith [Real.pi_gt_three]
          _ = 5 * x ^ 2 / L ^ A := one_mul _
      calc |psiOne238 x - x ^ 2 / 2|
          = ‖((psiOne238 x - x ^ 2 / 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖(psiOne238 x : ℂ) - (x : ℂ) ^ 2 / 2‖ := by
            congr 1
            push_cast
            ring
        _ ≤ 5 * x ^ 2 / L ^ A := h1
    exact hfin

  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hmain
  exact ⟨5, by norm_num, x₀, hx₀⟩

/-- **The `ψ`-rate from the zero-free rectangle shift identity.** The zero-free
variant `RectangleShiftZeroFree238` suffices for the only consumer of
`RectangleShift238`. -/
theorem psiRate173_of_rectangleZeroFree239 (hR : RectangleShiftZeroFree238) : psiRate173 :=
  psiRate173_of_psiOneRate238 (le_refl 4) (psiOneRate238_of_rectangleZeroFree249 hR 4)

/-- **`psiRate173` is unconditional**: the zero-free rectangle-shift identity is proved. -/
theorem psiRate173_proved249 : psiRate173 :=
  psiRate173_of_rectangleZeroFree239 rectangleShift_zeroFree249

end ProofGen.Erdos479
