module

public import ProofGen.Erdos479.Phase177SharpWidth
public import ProofGen.Erdos479.Phase173PsiRate

/-!
# Erdős Problem 479: Phase 178 — ψ-rate from the sharp-width package

## Goal

Phase 173 proved the Λ-Perron kernel bound (`tsum_boundLam173_le`) and the
β = 5/8 contour obstruction, but its sharp-width route
`Re s ≥ 1 − c/log(|Im s|+2) ⟹ ψ(X) = X + O(X/(log X)²)` was documented only,
with **no Lean declarations**. This phase turns that documented route into a
real conditional theorem.

## What is delivered

* `SharpWidth173 c'` — the zero-free width produced by Phase 177's
  `exists_riemannZeta_ne_zero_sharp177`, together with
  `exists_sharpWidth173` (the bridge from the Phase 177 hypotheses
  `LogDerivBound177 c A B` + `ZeroPrincipalPartHyp177 K`).
* `SmallLogDerivHyp178 Cpp Bs` — the honest named input for the compact
  piece `|Im s| ≤ 2` of the shifted line (Phase 177's zero-free region and
  log-derivative bound only cover `|Im s| ≥ 2`): nonvanishing plus
  `‖ζ'/ζ s‖ ≤ Cpp/‖s−1‖ + Bs` there.
* `PerronRectHyp178 c'` — the named contour-assembly identity (truncated
  Perron formula for ψ plus the rectangle shift from `Re = 1+1/log X` to
  `Re = 1 − c'/log(T+2)`, whose only crossed singularity is the pole of
  `−ζ'/ζ` at `s = 1` with residue `X`; the `s = 0` pole of `X^s/s` is not
  crossed). The identity is stated with the *actual* contour integrals, so
  no estimate is hidden in it.
* Proved unconditionally from the named inputs: the vertical-segment bound
  (`vertical_integral_bound178`), the horizontal-segment bound
  (`horizontal_integral_bound178`), the exponential balance
  (`balance178`), and the final conditional rate
  (`psiRate_of_sharp178 : … → psiRate173`).

The balance height is `T(X) = exp(η·√(log X))` with `η = min(c'/4, 1/2)`,
so `c'/η ≥ 4 > 2`: the vertical term
`T·X^{1−c'/log(T+2)}·(log(T+2))^A` is at most `X·exp(−(3/2)√log X)·polylog`,
which beats `X/(log X)²` (an exponential in `√log X` beats every power of
`log X`). The Perron term `X(1+log X)²/T` and the horizontal term
`X·(log(T+2))^A/T` are killed the same way.

## Honest status

Conditional: `psiRate173` is proved from `LogDerivBound177`, `SharpWidth173`,
`SmallLogDerivHyp178` and `PerronRectHyp178`. The first three are open
analytic inputs (the sharp zero-free region is classical-quality and far
beyond the proved β = 5/8 width); the fourth is the contour assembly that
Phase 173 documented but did not formalize (Perron inversion for Λ plus the
rectangle identity). No unconditional rate is claimed; Erdős 479 remains
open. No `sorry`/`admit`/`native_decide`/axioms are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology ArithmeticFunction

/-! ## Shifted abscissa, balance height, and the Perron integrand -/

/-- Shifted contour abscissa: `σ₀(T) = 1 − c'/log(T+2)` (the left edge of the
rectangle, at distance `c'/log(T+2)` from the pole `s = 1`). -/
noncomputable def sharpSigma178 (c' T : ℝ) : ℝ :=
  1 - c' / Real.log (T + 2)

/-- Balance exponent `η = min(c'/4, 1/2)`. It satisfies `η ≤ 1/2` and
`c'/η ≥ 4` (indeed `c'/η > 2`), which is exactly what makes the shifted
vertical term decay exponentially in `√log X`. -/
noncomputable def eta178 (c' : ℝ) : ℝ := min (c' / 4) (1 / 2)

/-- Balance height `T(X) = exp(η·√(log X))`. -/
noncomputable def sharpHeight178 (c' : ℝ) (X : ℕ) : ℝ :=
  Real.exp (eta178 c' * Real.sqrt (Real.log (X : ℝ)))

/-- The Perron integrand for `ψ`: `X^s/s · (−ζ'/ζ)(s)`. Its only pole in
`Re s > 0` is `s = 1` (residue `X`), provided `ζ` has no zeros there. -/
noncomputable def perronIntegrand178 (X : ℕ) (s : ℂ) : ℂ :=
  ((X : ℂ)) ^ s / s * (-(deriv riemannZeta s / riemannZeta s))

/-! ## Named inputs -/

/-- **Sharp zero-free width** (Phase 177 shape): there is `c' > 0` such that
`ζ(s) ≠ 0` for `|Im s| ≥ 2` and `Re s ≥ 1 − c'/log(|Im s|+2)`. This is exactly
the conclusion of `exists_riemannZeta_ne_zero_sharp177`, split into a named
constant so that the balance can depend on it. -/
def SharpWidth173 (c' : ℝ) : Prop :=
  0 < c' ∧ ∀ s : ℂ, 2 ≤ |s.im| →
    1 - c' / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0

/-- **Named small-imaginary-part input.** On the compact piece
`|Im s| ≤ 2`, `1/2 ≤ Re s ≤ 2`, away from `s = 1`, `ζ` does not vanish and
`‖ζ'/ζ s‖ ≤ Cpp/‖s−1‖ + Bs` (the principal part at the pole plus a constant).
Phase 177's `LogDerivBound177` only covers `|Im s| ≥ 2`; this is the honest
separate input for the rest. It holds if `ζ` has no zeros in that compact
region (the first nontrivial zero has `|Im| ≈ 14`), which is not formalized
here. -/
def SmallLogDerivHyp178 (Cpp Bs : ℝ) : Prop :=
  0 ≤ Cpp ∧ 0 ≤ Bs ∧ ∀ s : ℂ, |s.im| ≤ 2 → s ≠ 1 → 1 / 2 ≤ s.re → s.re ≤ 2 →
    riemannZeta s ≠ 0 ∧ ‖deriv riemannZeta s / riemannZeta s‖ ≤ Cpp / ‖s - 1‖ + Bs

/-- **Named contour-assembly input** (the Phase 173 documented gap, stated
precisely). For `X ≥ 3`, `T ≥ 2`, the rectangle `[σ₀, 1+1/log X] × [−T,T]`
with `σ₀ = 1 − c'/log(T+2)` gives

`|ψ(X) − X| ≤ 200·X(1+log X)²/T + (2π)⁻¹·(∫_vertical + ∫_top + ∫_bottom)`

where the three integrals are the norms of `X^s/s·(−ζ'/ζ)(s)` over the left
edge and the two horizontal edges. The `200·X(1+log X)²/T` term is Phase 173's
proved Λ-Perron kernel bound; the `X` is the residue of `X^s/s·(−ζ'/ζ)(s)` at
`s = 1` (the `s = 0` pole is outside because `σ₀ > 0`, and zeros of `ζ` are
excluded by the sharp width). This is the conjunction of Perron inversion for
`ψ` and the rectangle identity; both are analytic work that is not formalized
here. -/
def PerronRectHyp178 (c' : ℝ) : Prop :=
  ∀ (X : ℕ) (T : ℝ), 3 ≤ X → 2 ≤ T →
    |psiNat173 X - (X : ℝ)| ≤
      200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / T
      + (2 * Real.pi)⁻¹ *
          ((∫ t in (-T)..T,
              ‖perronIntegrand178 X ((sharpSigma178 c' T : ℝ) + (t : ℂ) * Complex.I)‖)
          + (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
              ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
          + (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
              ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖))

/-! ## The pole at `s = 1`: residue `X` -/

/-- **Residue of the Perron integrand at `s = 1`.**
`(s−1)·X^s/s·(−ζ'/ζ)(s) → X` as `s → 1`, `s ≠ 1`: the residue of `−ζ'/ζ`
at the pole `1` is `1` and `X^s/s` tends to `X`. This is the pole component of
the rectangle identity in `PerronRectHyp178` (the `s = 0` pole of `X^s/s` is
outside the rectangle since `σ₀ > 0`). -/
theorem tendsto_residue178 (X : ℕ) :
    Tendsto (fun s : ℂ => (s - 1) * perronIntegrand178 X s) (𝓝[≠] (1 : ℂ))
      (𝓝 (X : ℂ)) := by
  have hpow : Tendsto (fun s : ℂ => ((X : ℂ)) ^ s) (𝓝[≠] (1 : ℂ)) (𝓝 ((X : ℂ))) := by
    have h := (continuousAt_const_cpow' (a := (X : ℂ)) (b := (1 : ℂ)) one_ne_zero)
    have h' := h.mono_left (nhdsWithin_le_nhds (a := (1 : ℂ)) (s := {1}ᶜ))
    simpa using h'
  have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
    have h : ContinuousAt (fun s : ℂ => s) 1 := continuousAt_id
    have h' := h.mono_left (nhdsWithin_le_nhds (a := (1 : ℂ)) (s := {1}ᶜ))
    simpa using h'
  have hζ₁cont : ContinuousAt (fun s : ℂ => deriv riemannZeta₁ s / riemannZeta₁ s) 1 := by
    apply ContinuousAt.div
    · exact differentiable_riemannZeta₁.deriv.continuous.continuousAt
    · exact differentiable_riemannZeta₁.continuous.continuousAt
    · simp
  have hζ₁t : Tendsto (fun s : ℂ => deriv riemannZeta₁ s / riemannZeta₁ s)
      (𝓝[≠] (1 : ℂ)) (𝓝 ((deriv riemannZeta₁ 1) / riemannZeta₁ 1)) := by
    have h' := hζ₁cont.mono_left (nhdsWithin_le_nhds (a := (1 : ℂ)) (s := {1}ᶜ))
    simpa using h'
  have hsub : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℂ => s - 1) 1 := continuousAt_id.sub continuousAt_const
    have h' := h.mono_left (nhdsWithin_le_nhds (a := (1 : ℂ)) (s := {1}ᶜ))
    simpa using h'
  have hprod : Tendsto (fun s : ℂ => (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s))
      (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have h := hsub.mul hζ₁t
    simpa using h
  have hev : (fun s : ℂ => (s - 1) * perronIntegrand178 X s)
      =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun s : ℂ => ((X : ℂ) ^ s / s)
        * (1 - (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s))) := by
    filter_upwards [log_deriv_riemannZeta_eq_neg_inv_sub_add, self_mem_nhdsWithin]
      with s hs hsne
    rw [perronIntegrand178, hs]
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hsne
    field_simp
    ring
  have hlim : Tendsto (fun s : ℂ => ((X : ℂ) ^ s / s)
      * (1 - (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s)))
      (𝓝[≠] (1 : ℂ)) (𝓝 (X : ℂ)) := by
    have h1 : Tendsto (fun s : ℂ => (X : ℂ) ^ s / s) (𝓝[≠] (1 : ℂ)) (𝓝 (X : ℂ)) := by
      have h := hpow.div hid one_ne_zero
      have hfun : ((fun s : ℂ => (X : ℂ) ^ s) / fun s : ℂ => s)
          = fun s : ℂ => (X : ℂ) ^ s / s := rfl
      rw [hfun, div_one] at h
      exact h
    have h2 : Tendsto (fun s : ℂ => 1 - (s - 1) * (deriv riemannZeta₁ s / riemannZeta₁ s))
        (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
      have hc : Tendsto (fun _ : ℂ => (1 : ℂ)) (𝓝[≠] (1 : ℂ)) (𝓝 1) := tendsto_const_nhds
      have h := hc.sub hprod
      simpa using h
    have h := h1.mul h2
    simpa using h
  exact Tendsto.congr' hev.symm hlim

/-! ## Bridging Phase 177 -/

/-- The sharp width of Phase 177, as a named constant: from
`LogDerivBound177 c A B` (`A ≤ 1`) and `ZeroPrincipalPartHyp177 K` there is
`c' > 0` with `SharpWidth173 c'`. -/
theorem exists_sharpWidth173 {c A B K : ℝ} (hc : 0 ≤ c) (hA : A ≤ 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hLD : LogDerivBound177 c A B)
    (hZ : ZeroPrincipalPartHyp177 K) :
    ∃ c' : ℝ, SharpWidth173 c' := by
  obtain ⟨c', hc'pos, hc'⟩ := exists_riemannZeta_ne_zero_sharp177 hc hA hB hK hLD hZ
  exact ⟨c', hc'pos, fun s ht hreg => hc' ht hreg⟩

/-- Monotonicity of the log-derivative bound in the width constant: a bound
on the wider strip `1 − c/log` gives one on `1 − c'/log` when `c' ≤ c`. -/
theorem logDerivBound_mono178 {c c' A B : ℝ} (hcc : c' ≤ c)
    (h : LogDerivBound177 c A B) : LogDerivBound177 c' A B := by
  intro s ht hne hlo hhi hζ
  refine h s ht hne ?_ hhi hζ
  have hlog : 0 ≤ Real.log (|s.im| + 2) := by
    apply Real.log_nonneg
    linarith [abs_nonneg s.im]
  have hdiv : c' / Real.log (|s.im| + 2) ≤ c / Real.log (|s.im| + 2) :=
    div_le_div_of_nonneg_right hcc hlog
  linarith

/-! ## Elementary facts about the shifted abscissa -/

/-- `σ₀ ≤ 1` for `c' ≥ 0`. -/
theorem sharpSigma178_le_one {c' T : ℝ} (hc' : 0 ≤ c')
    (hT : -1 < T) : sharpSigma178 c' T ≤ 1 := by
  have hlog : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have : 0 ≤ c' / Real.log (T + 2) := div_nonneg hc' hlog
  unfold sharpSigma178
  linarith

/-- `σ₀ < 1` for `c' > 0` and `T > −1`. -/
theorem sharpSigma178_lt_one {c' T : ℝ} (hc' : 0 < c')
    (hT : -1 < T) : sharpSigma178 c' T < 1 := by
  have hlog : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have : 0 < c' / Real.log (T + 2) := div_pos hc' hlog
  unfold sharpSigma178
  linarith

/-- `σ₀ ≠ 1` for `c' > 0` and `T > −1`. -/
theorem sharpSigma178_ne_one {c' T : ℝ} (hc' : 0 < c')
    (hT : -1 < T) : sharpSigma178 c' T ≠ 1 :=
  (sharpSigma178_lt_one hc' hT).ne

/-- `1/2 ≤ σ₀` when the width is at most `1/2`. -/
theorem half_le_sharpSigma178 {c' T : ℝ}
    (hδ : c' / Real.log (T + 2) ≤ 1 / 2) : 1 / 2 ≤ sharpSigma178 c' T := by
  unfold sharpSigma178
  linarith

/-- `σ₀ > 0` when the width is less than `1`. -/
theorem sharpSigma178_pos {c' T : ℝ}
    (hδ : c' / Real.log (T + 2) < 1) : 0 < sharpSigma178 c' T := by
  unfold sharpSigma178
  linarith

/-- The width is positive for `c' > 0`, `T > −1`. -/
theorem sharpSigma178_width_pos {c' T : ℝ} (hc' : 0 < c')
    (hT : -1 < T) : 0 < c' / Real.log (T + 2) :=
  div_pos hc' (Real.log_pos (by linarith))

/-! ## The vertical line as a path -/

/-- The shifted vertical line `σ + it` as a path in `ℂ`. -/
noncomputable def line178 (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I

theorem continuous_line178 (σ : ℝ) : Continuous (line178 σ) := by
  unfold line178
  fun_prop

theorem line178_re (σ t : ℝ) : (line178 σ t).re = σ := by simp [line178]

theorem line178_im (σ t : ℝ) : (line178 σ t).im = t := by simp [line178]

theorem line178_ne_zero {σ t : ℝ} (hσ : 0 < σ) : line178 σ t ≠ 0 := by
  intro h
  have := line178_re σ t
  rw [h] at this
  simp at this
  linarith

theorem line178_ne_one {σ t : ℝ} (hσ : σ ≠ 1) : line178 σ t ≠ 1 := by
  intro h
  apply hσ
  have := congrArg Complex.re h
  simpa [line178_re] using this

/-! ## Continuity of `ζ'/ζ` where `ζ` does not vanish -/

/-- `deriv ζ` is continuous at every `s ≠ 1`: `ζ` is analytic there and the
derivative of an analytic function is analytic. -/
theorem continuousAt_deriv_zeta178 {s : ℂ} (hs : s ≠ 1) :
    ContinuousAt (deriv riemannZeta) s := by
  have hmem : s ∈ ({1}ᶜ : Set ℂ) := by simpa using hs
  have han : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hmem
  exact han.deriv.continuousAt

/-- `ζ'/ζ` is continuous at `s ≠ 1` with `ζ(s) ≠ 0`. -/
theorem continuousAt_logDeriv_zeta178 {s : ℂ} (hs : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    ContinuousAt (fun z => deriv riemannZeta z / riemannZeta z) s :=
  (continuousAt_deriv_zeta178 hs).div
    (differentiableAt_riemannZeta hs).continuousAt hζ

/-! ## Vertical-segment bound from the sharp width and `LogDerivBound177` -/

/-- **Pointwise bound on the shifted vertical line.** -/
theorem vertical_pointwise178 {X : ℕ} {T c c' A B Cpp Bs t : ℝ}
    (hX : 3 ≤ X) (hT : 2 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hcc : c' ≤ c)
    (hLD : LogDerivBound177 c A B) (hZFR : SharpWidth173 c')
    (hSmall : SmallLogDerivHyp178 Cpp Bs)
    (hδ : c' / Real.log (T + 2) ≤ 1 / 2)
    (ht : t ∈ Set.uIcc (-T) T) :
    ‖perronIntegrand178 X ((sharpSigma178 c' T : ℝ) + (t : ℂ) * Complex.I)‖
      ≤ 2 * (X : ℝ) ^ sharpSigma178 c' T
          * (Cpp / (c' / Real.log (T + 2)) + Bs + B * (Real.log (T + 2)) ^ A) := by
  have hc'pos : 0 < c' := hZFR.1
  have hc'nn : 0 ≤ c' := hc'pos.le
  have hT2 : -1 < T := by linarith
  set δ : ℝ := c' / Real.log (T + 2) with hδdef
  set L : ℝ := Real.log (T + 2) with hLdef
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hL1 : 1 ≤ L := by
    have h4 : Real.log 4 ≤ L := by
      rw [hLdef]
      exact Real.log_le_log (by norm_num) (by linarith)
    have h1 : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hδpos : 0 < δ := div_pos hc'pos hLpos
  have hσeq : sharpSigma178 c' T = 1 - δ := rfl
  have hσpos : 0 < sharpSigma178 c' T := by rw [hσeq]; linarith
  have hσhalf : 1 / 2 ≤ sharpSigma178 c' T := by rw [hσeq]; linarith
  have hσle1 : sharpSigma178 c' T ≤ 1 := by rw [hσeq]; linarith
  have hσne1 : sharpSigma178 c' T ≠ 1 := by rw [hσeq]; linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  set σ : ℝ := sharpSigma178 c' T with hσdef
  set s : ℂ := line178 σ t with hsdef
  have hsre : s.re = σ := line178_re σ t
  have hsim : s.im = t := line178_im σ t
  have hsne1 : s ≠ 1 := line178_ne_one hσne1
  have hsne0 : s ≠ 0 := line178_ne_zero hσpos
  have htT : |t| ≤ T := by
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    exact abs_le.mpr ht
  have htab : 0 ≤ |t| := abs_nonneg t
  -- nonvanishing of ζ on the segment
  have hζne : riemannZeta s ≠ 0 := by
    by_cases ht2 : |t| ≤ 2
    · exact (hSmall.2.2 s (by rw [hsim]; exact ht2) hsne1
        (by rw [hsre]; exact hσhalf) (by rw [hsre]; linarith)).1
    · apply hZFR.2 s
      · rw [hsim]; exact le_of_not_ge ht2
      · rw [hsre, hsim, hσeq]
        have hlog : Real.log (|t| + 2) ≤ L := by
          rw [hLdef]
          exact Real.log_le_log (by positivity) (by linarith)
        have hdiv : c' / L ≤ c' / Real.log (|t| + 2) :=
          div_le_div_of_nonneg_left hc'nn (Real.log_pos (by linarith)) hlog
        linarith
  -- norm of `X^s`
  have hpow : ‖((X : ℂ)) ^ s‖ = (X : ℝ) ^ σ := by
    have hcast : ((X : ℂ)) = (((X : ℝ)) : ℂ) := by push_cast; ring
    rw [hcast, norm_ofReal_cpow163 hXpos, hsre]
  -- `1/‖s‖ ≤ 2`
  have hnorm_ge : σ ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [hsre, abs_of_pos hσpos] at h
    exact h
  have hinv_le : ‖s‖⁻¹ ≤ 2 := by
    have h1 : ‖s‖⁻¹ ≤ σ⁻¹ := inv_anti₀ hσpos hnorm_ge
    have h2 : σ⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hσpos]
      nlinarith [hσhalf]
    linarith
  -- the log-derivative bound
  have hld : ‖deriv riemannZeta s / riemannZeta s‖ ≤ Cpp / δ + Bs + B * L ^ A := by
    by_cases ht2 : |t| ≤ 2
    · obtain ⟨-, hb⟩ := hSmall.2.2 s (by rw [hsim]; exact ht2) hsne1
        (by rw [hsre]; exact hσhalf) (by rw [hsre]; linarith)
      have hnorm_sub : δ ≤ ‖s - 1‖ := by
        have h := Complex.abs_re_le_norm (s - 1)
        rw [Complex.sub_re, hsre, Complex.one_re] at h
        have habs : |σ - 1| = δ := by
          rw [hσeq]
          have : 1 - δ - 1 = -δ := by ring
          rw [this, abs_neg, abs_of_pos hδpos]
        linarith [h, habs]
      have hdiv : Cpp / ‖s - 1‖ ≤ Cpp / δ :=
        div_le_div_of_nonneg_left hSmall.1 hδpos hnorm_sub
      have hBLA : (0 : ℝ) ≤ B * L ^ A :=
        mul_nonneg hB (Real.rpow_nonneg hLpos.le _)
      linarith
    · have ht2' : 2 ≤ |t| := le_of_not_ge ht2
      have hlog : Real.log (|t| + 2) ≤ L := by
        rw [hLdef]
        exact Real.log_le_log (by positivity) (by linarith)
      have hreg : 1 - c / Real.log (|s.im| + 2) ≤ s.re := by
        rw [hsre, hsim, hσeq]
        have hdiv : c' / L ≤ c / Real.log (|t| + 2) := by
          refine (div_le_div_of_nonneg_right hcc hLpos.le).trans ?_
          exact div_le_div_of_nonneg_left (hc'nn.trans hcc)
            (Real.log_pos (by linarith)) hlog
        linarith
      have hbound := hLD s (by rw [hsim]; exact ht2') hsne1 hreg
        (by rw [hsre]; linarith) hζne
      have hbase1 : 1 ≤ Real.log (|t| + 2) := by
        have h4 : Real.log 4 ≤ Real.log (|t| + 2) :=
          Real.log_le_log (by norm_num) (by linarith)
        have h1 : (1 : ℝ) < Real.log 4 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          linarith [Real.exp_one_lt_d9]
        linarith
      have hpow : (Real.log (|t| + 2)) ^ A ≤ L ^ A :=
        Real.rpow_le_rpow (by linarith) hlog hA
      have := mul_le_mul_of_nonneg_left hpow hB
      rw [hsim] at hbound
      have hCppδ : (0 : ℝ) ≤ Cpp / δ := div_nonneg hSmall.1 hδpos.le
      have hBs : (0 : ℝ) ≤ Bs := hSmall.2.1
      linarith
  -- assemble
  have hsarg : s = ((sharpSigma178 c' T : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
    rw [hsdef]
    simp only [line178, hσdef]
  have hXσnn : (0 : ℝ) ≤ (X : ℝ) ^ σ := Real.rpow_nonneg hXpos.le _
  calc ‖perronIntegrand178 X ((sharpSigma178 c' T : ℝ) + (t : ℂ) * Complex.I)‖
      = ‖((X : ℂ)) ^ s‖ / ‖s‖ * ‖deriv riemannZeta s / riemannZeta s‖ := by
        rw [← hsarg, perronIntegrand178, norm_mul, norm_div, norm_neg]
    _ = (X : ℝ) ^ σ / ‖s‖ * ‖deriv riemannZeta s / riemannZeta s‖ := by rw [hpow]
    _ ≤ (X : ℝ) ^ σ * 2 * (Cpp / δ + Bs + B * L ^ A) := by
        have h1 : (X : ℝ) ^ σ / ‖s‖ ≤ (X : ℝ) ^ σ * 2 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv_le hXσnn
        exact mul_le_mul h1 hld (norm_nonneg _) (by positivity)
    _ = 2 * (X : ℝ) ^ sharpSigma178 c' T
          * (Cpp / (c' / Real.log (T + 2)) + Bs + B * (Real.log (T + 2)) ^ A) := by
        rw [hσdef, hδdef, hLdef]
        ring

/-- The vertical integrand is continuous on `[−T, T]`. -/
theorem continuousOn_vertical178 {X : ℕ} {T c c' A B Cpp Bs : ℝ}
    (hX : 3 ≤ X) (hT : 2 ≤ T) (_hcc : c' ≤ c)
    (_hLD : LogDerivBound177 c A B) (hZFR : SharpWidth173 c')
    (hSmall : SmallLogDerivHyp178 Cpp Bs)
    (hδ : c' / Real.log (T + 2) ≤ 1 / 2) :
    ContinuousOn
      (fun t : ℝ => ‖perronIntegrand178 X
        ((sharpSigma178 c' T : ℝ) + (t : ℂ) * Complex.I)‖)
      (Set.uIcc (-T) T) := by
  have hc'pos : 0 < c' := hZFR.1
  have hT2 : -1 < T := by linarith
  have hXne : ((X : ℂ)) ≠ 0 := by
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have : (0 : ℝ) < (X : ℝ) := by linarith
    exact_mod_cast this.ne'
  have hδpos : 0 < c' / Real.log (T + 2) := sharpSigma178_width_pos hc'pos hT2
  have hσeq : sharpSigma178 c' T = 1 - c' / Real.log (T + 2) := rfl
  have hσpos : 0 < sharpSigma178 c' T := by rw [hσeq]; linarith
  have hσhalf : 1 / 2 ≤ sharpSigma178 c' T := by rw [hσeq]; linarith
  have hσne1 : sharpSigma178 c' T ≠ 1 := by rw [hσeq]; linarith
  have hpath : Continuous (line178 (sharpSigma178 c' T)) := continuous_line178 _
  -- nonvanishing of ζ on the segment
  have hζne : ∀ t ∈ Set.uIcc (-T) T, riemannZeta (line178 (sharpSigma178 c' T) t) ≠ 0 := by
    intro t ht
    have htT : |t| ≤ T := by
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
      exact abs_le.mpr ht
    by_cases ht2 : |t| ≤ 2
    · exact (hSmall.2.2 _ (by rw [line178_im]; exact ht2)
        (line178_ne_one hσne1) (by rw [line178_re]; exact hσhalf)
        (by rw [line178_re]; linarith)).1
    · apply hZFR.2 _
      · rw [line178_im]; exact le_of_not_ge ht2
      · rw [line178_re, line178_im, hσeq]
        have hlog : Real.log (|t| + 2) ≤ Real.log (T + 2) :=
          Real.log_le_log (by positivity) (by linarith)
        have hdiv : c' / Real.log (T + 2) ≤ c' / Real.log (|t| + 2) :=
          div_le_div_of_nonneg_left hZFR.1.le (Real.log_pos (by linarith)) hlog
        linarith
  have hcont : ContinuousOn
      (fun t : ℝ => ((X : ℂ)) ^ line178 (sharpSigma178 c' T) t
        / line178 (sharpSigma178 c' T) t
        * (-(deriv riemannZeta (line178 (sharpSigma178 c' T) t)
            / riemannZeta (line178 (sharpSigma178 c' T) t))))
      (Set.uIcc (-T) T) := by
    have h1 : ContinuousOn (fun t : ℝ => ((X : ℂ)) ^ line178 (sharpSigma178 c' T) t)
        (Set.uIcc (-T) T) :=
      (Continuous.continuousOn ((continuous_const_cpow' hXne).comp hpath))
    have h2 : ContinuousOn (fun t : ℝ => line178 (sharpSigma178 c' T) t)
        (Set.uIcc (-T) T) := hpath.continuousOn
    have h3 : ContinuousOn (fun t : ℝ => (line178 (sharpSigma178 c' T) t)⁻¹)
        (Set.uIcc (-T) T) :=
      ContinuousOn.inv₀ h2 (fun t _ => line178_ne_zero hσpos)
    have h4 : ContinuousOn
        (fun t : ℝ => deriv riemannZeta (line178 (sharpSigma178 c' T) t))
        (Set.uIcc (-T) T) := by
      intro t _
      exact (continuousAt_deriv_zeta178 (line178_ne_one hσne1)).comp hpath.continuousAt
        |>.continuousWithinAt
    have h2' : ContinuousOn
        (fun t : ℝ => riemannZeta (line178 (sharpSigma178 c' T) t))
        (Set.uIcc (-T) T) := by
      intro t _
      exact (differentiableAt_riemannZeta (line178_ne_one hσne1)).continuousAt.comp
        hpath.continuousAt |>.continuousWithinAt
    have h5 : ContinuousOn
        (fun t : ℝ => deriv riemannZeta (line178 (sharpSigma178 c' T) t)
          / riemannZeta (line178 (sharpSigma178 c' T) t)) (Set.uIcc (-T) T) :=
      ContinuousOn.div h4 h2' (fun t ht => hζne t ht)
    exact (h1.div h2 (fun t _ => line178_ne_zero hσpos)).mul h5.neg
  have heq : (fun t : ℝ => ‖perronIntegrand178 X
        ((sharpSigma178 c' T : ℝ) + (t : ℂ) * Complex.I)‖)
      = (fun t : ℝ => ‖((X : ℂ)) ^ line178 (sharpSigma178 c' T) t
        / line178 (sharpSigma178 c' T) t
        * (-(deriv riemannZeta (line178 (sharpSigma178 c' T) t)
            / riemannZeta (line178 (sharpSigma178 c' T) t)))‖) := by
    funext t
    rfl
  rw [heq]
  exact hcont.norm

/-- **Vertical-segment bound.** With `σ₀ = 1 − c'/log(T+2)`, the sharp width
(`|Im| ≥ 2` zero-free region) and `LogDerivBound177` (`c' ≤ c`) bound the left
edge of the rectangle by
`4T·X^{σ₀}·(Cpp/δ + Bs + B·(log(T+2))^A)`, where the `Cpp/δ + Bs` part is the
named small-imaginary input. -/
theorem vertical_integral_bound178 {X : ℕ} {T c c' A B Cpp Bs : ℝ}
    (hX : 3 ≤ X) (hT : 2 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hcc : c' ≤ c)
    (hLD : LogDerivBound177 c A B) (hZFR : SharpWidth173 c')
    (hSmall : SmallLogDerivHyp178 Cpp Bs)
    (hδ : c' / Real.log (T + 2) ≤ 1 / 2) :
    (∫ t in (-T)..T,
        ‖perronIntegrand178 X ((sharpSigma178 c' T : ℝ) + (t : ℂ) * Complex.I)‖)
      ≤ 4 * T * (X : ℝ) ^ sharpSigma178 c' T
          * (Cpp / (c' / Real.log (T + 2)) + Bs + B * (Real.log (T + 2)) ^ A) := by
  have hTpos : (0 : ℝ) < T := by linarith
  have hcont := continuousOn_vertical178 hX hT hcc hLD hZFR hSmall hδ
  have hint : IntervalIntegrable
      (fun t : ℝ => ‖perronIntegrand178 X
        ((sharpSigma178 c' T : ℝ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) T :=
    hcont.intervalIntegrable
  have hconst : IntervalIntegrable
      (fun _ : ℝ => 2 * (X : ℝ) ^ sharpSigma178 c' T
        * (Cpp / (c' / Real.log (T + 2)) + Bs + B * (Real.log (T + 2)) ^ A))
      MeasureTheory.volume (-T) T :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hint hconst
    (fun t ht => vertical_pointwise178 hX hT hA hB hcc hLD hZFR hSmall hδ
      (by rw [Set.uIcc_of_le (by linarith : -T ≤ T)]; exact ht))
  have hconst_val : (∫ _t in (-T)..T,
      2 * (X : ℝ) ^ sharpSigma178 c' T
        * (Cpp / (c' / Real.log (T + 2)) + Bs + B * (Real.log (T + 2)) ^ A))
      = 2 * T * (2 * (X : ℝ) ^ sharpSigma178 c' T
        * (Cpp / (c' / Real.log (T + 2)) + Bs + B * (Real.log (T + 2)) ^ A)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst_val] at hmono
  calc (∫ t in (-T)..T,
      ‖perronIntegrand178 X ((sharpSigma178 c' T : ℝ) + (t : ℂ) * Complex.I)‖)
      ≤ 2 * T * (2 * (X : ℝ) ^ sharpSigma178 c' T
          * (Cpp / (c' / Real.log (T + 2)) + Bs + B * (Real.log (T + 2)) ^ A)) := hmono
    _ = 4 * T * (X : ℝ) ^ sharpSigma178 c' T
          * (Cpp / (c' / Real.log (T + 2)) + Bs + B * (Real.log (T + 2)) ^ A) := by ring

/-! ## Horizontal-segment bound from the sharp width and `LogDerivBound177` -/

/-- `X^{1+1/log X} = e·X` for `X ≥ 3`. -/
theorem rpow_one_add_inv_log178 {X : ℕ} (hX : 3 ≤ X) :
    (X : ℝ) ^ (1 + 1 / Real.log (X : ℝ)) = Real.exp 1 * (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hLpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  rw [Real.rpow_add hXpos, Real.rpow_one]
  have hpow : (X : ℝ) ^ ((1 : ℝ) / Real.log (X : ℝ)) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hXpos, mul_one_div_cancel hLpos.ne']
  rw [hpow, mul_comm]

/-- **Pointwise bound on the horizontal edges.** For `|t| = T ≥ 2` and
`σ₀ ≤ σ ≤ 1 + 1/log X`, the integrand is at most `e·X·B·(log(T+2))^A / T`:
the sharp width gives nonvanishing, `LogDerivBound177` bounds `ζ'/ζ`, and
`‖X^s‖ = X^σ ≤ X^{1+1/log X} = eX`, `‖s‖ ≥ |Im s| = T`. -/
theorem horizontal_pointwise178 {X : ℕ} {T t c c' A B σ : ℝ} (hX : 3 ≤ X)
    (hT : 2 ≤ T) (ht : |t| = T) (_hA : 0 ≤ A) (_hB : 0 ≤ B) (hcc : c' ≤ c)
    (hLD : LogDerivBound177 c A B) (hZFR : SharpWidth173 c')
    (hδ : c' / Real.log (T + 2) ≤ 1 / 2)
    (hσ : σ ∈ Set.uIcc (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ))) :
    ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T := by
  have hc'pos : 0 < c' := hZFR.1
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hLpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hXpos]
    have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hTpos : (0 : ℝ) < T := by linarith
  have hT2 : -1 < T := by linarith
  have hσ0half : 1 / 2 ≤ sharpSigma178 c' T := half_le_sharpSigma178 hδ
  have hσ0le1 : sharpSigma178 c' T ≤ 1 := sharpSigma178_le_one hc'pos.le hT2
  have hσ0ne1 : sharpSigma178 c' T ≠ 1 := sharpSigma178_ne_one hc'pos hT2
  -- bounds on σ
  have h1log : 0 < 1 / Real.log (X : ℝ) := one_div_pos.mpr hLpos
  have hσbounds : sharpSigma178 c' T ≤ σ ∧ σ ≤ 1 + 1 / Real.log (X : ℝ) := by
    rw [Set.uIcc_of_le (by linarith : sharpSigma178 c' T ≤ 1 + 1 / Real.log (X : ℝ))]
      at hσ
    exact hσ
  obtain ⟨hσσ0, hσc⟩ := hσbounds
  have hσhalf : 1 / 2 ≤ σ := le_trans hσ0half hσσ0
  have hσc2 : σ ≤ 2 := by
    have h1 : 1 / Real.log (X : ℝ) ≤ 1 := by
      rw [div_le_one hLpos]
      exact hL1
    linarith [hσc]
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hsdef
  have hsre : s.re = σ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have htne0 : t ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at ht
    linarith
  have hsne1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [hsim] at him
    simp only [Complex.one_im] at him
    exact htne0 him
  -- nonvanishing via the sharp width
  have hζne : riemannZeta s ≠ 0 := by
    apply hZFR.2 s
    · rw [hsim, ht]; exact hT
    · rw [hsre, hsim, ht]
      have h1 : sharpSigma178 c' T = 1 - c' / Real.log (T + 2) := rfl
      linarith [hσσ0, h1]
  have hreg : 1 - c / Real.log (|s.im| + 2) ≤ s.re := by
    rw [hsre, hsim, ht]
    have hlog : (0 : ℝ) < Real.log (T + 2) := Real.log_pos (by linarith)
    have hdiv : c' / Real.log (T + 2) ≤ c / Real.log (T + 2) :=
      div_le_div_of_nonneg_right hcc hlog.le
    have h1 : sharpSigma178 c' T = 1 - c' / Real.log (T + 2) := rfl
    linarith [hσσ0, h1]
  have hLDs := hLD s (by rw [hsim, ht]; exact hT) hsne1 hreg (by rw [hsre]; linarith) hζne
  -- norm of X^s
  have hpow : ‖((X : ℂ)) ^ s‖ = (X : ℝ) ^ σ := by
    have hcast : ((X : ℂ)) = (((X : ℝ)) : ℂ) := by push_cast; ring
    rw [hcast, norm_ofReal_cpow163 hXpos, hsre]
  have hpow_le : (X : ℝ) ^ σ ≤ Real.exp 1 * (X : ℝ) := by
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
      have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hmono : (X : ℝ) ^ σ ≤ (X : ℝ) ^ (1 + 1 / Real.log (X : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 hσc
    rwa [rpow_one_add_inv_log178 hX] at hmono
  -- `1/‖s‖ ≤ 1/T`
  have hnorm_ge : T ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s
    rwa [hsim, ht] at h
  have hinv_le : ‖s‖⁻¹ ≤ T⁻¹ := inv_anti₀ hTpos hnorm_ge
  -- `(log(T+2))^A` base ≥ 1
  have hbase1 : 1 ≤ Real.log (T + 2) := by
    have h4 : Real.log 4 ≤ Real.log (T + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h1 : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  -- assemble
  have hA' : ‖deriv riemannZeta s / riemannZeta s‖ ≤ B * (Real.log (T + 2)) ^ A := by
    have h := hLDs
    rw [hsim, ht] at h
    exact h
  calc ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      = ‖((X : ℂ)) ^ s‖ / ‖s‖ * ‖deriv riemannZeta s / riemannZeta s‖ := by
        rw [← hsdef, perronIntegrand178, norm_mul, norm_div, norm_neg]
    _ = (X : ℝ) ^ σ / ‖s‖ * ‖deriv riemannZeta s / riemannZeta s‖ := by rw [hpow]
    _ ≤ (Real.exp 1 * (X : ℝ)) * T⁻¹ * (B * (Real.log (T + 2)) ^ A) := by
        have h1 : (X : ℝ) ^ σ / ‖s‖ ≤ (Real.exp 1 * (X : ℝ)) * T⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul hpow_le hinv_le (inv_nonneg.mpr (norm_nonneg s))
            (by positivity)
        exact mul_le_mul h1 hA' (norm_nonneg _)
          (mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg X))
            (inv_nonneg.mpr hTpos.le))
    _ = Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T := by
        rw [inv_eq_one_div]
        ring

/-- The horizontal integrand is continuous on the interval. -/
theorem continuousOn_horizontal178 {X : ℕ} {T c c' A B t : ℝ}
    (hX : 3 ≤ X) (hT : 2 ≤ T) (ht : |t| = T)
    (_hcc : c' ≤ c) (_hLD : LogDerivBound177 c A B) (hZFR : SharpWidth173 c')
    (hδ : c' / Real.log (T + 2) ≤ 1 / 2) :
    ContinuousOn
      (fun σ : ℝ => ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      (Set.uIcc (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ))) := by
  have hc'pos : 0 < c' := hZFR.1
  have hTpos : (0 : ℝ) < T := by linarith
  have hT2 : -1 < T := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hXne : ((X : ℂ)) ≠ 0 := by
    exact_mod_cast hXpos.ne'
  have hLpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hσ0half : 1 / 2 ≤ sharpSigma178 c' T := half_le_sharpSigma178 hδ
  have hσ0le1 : sharpSigma178 c' T ≤ 1 := sharpSigma178_le_one hc'pos.le hT2
  have hσ0ne1 : sharpSigma178 c' T ≠ 1 := sharpSigma178_ne_one hc'pos hT2
  have h1log : 0 < 1 / Real.log (X : ℝ) := one_div_pos.mpr hLpos
  -- the path `σ ↦ σ + it` stays in the rectangle
  have hpath : Continuous (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) := by
    fun_prop
  have hζne : ∀ σ ∈ Set.uIcc (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ)),
      riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ
    rw [Set.uIcc_of_le (by linarith : sharpSigma178 c' T ≤ 1 + 1 / Real.log (X : ℝ))]
      at hσ
    have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    apply hZFR.2 _
    · rw [him, ht]; exact hT
    · rw [him, hre, ht]
      have h1 : sharpSigma178 c' T = 1 - c' / Real.log (T + 2) := rfl
      linarith [hσ.1, h1]
  have hσne1 : ∀ σ ∈ Set.uIcc (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ)),
      ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro σ _ h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, Complex.one_im] at him
    have ht0 : t = 0 := by simpa using him
    rw [ht0, abs_zero] at ht
    linarith
  have hcont : ContinuousOn
      (fun σ : ℝ => ((X : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)
        / ((σ : ℂ) + (t : ℂ) * Complex.I)
        * (-(deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)
            / riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))))
      (Set.uIcc (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ))) := by
    have h1 : ContinuousOn (fun σ : ℝ => ((X : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))
        (Set.uIcc (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ))) :=
      (Continuous.continuousOn ((continuous_const_cpow' hXne).comp hpath))
    have h2 : ContinuousOn (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I)
        (Set.uIcc (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ))) :=
      hpath.continuousOn
    have h2' : ContinuousOn (fun σ : ℝ => riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))
        (Set.uIcc (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ))) := by
      intro σ hσ
      have hpσ : ContinuousAt (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) σ := by
        fun_prop
      exact (differentiableAt_riemannZeta (hσne1 σ hσ)).continuousAt.comp (x := σ) hpσ
        |>.continuousWithinAt
    have h4 : ContinuousOn
        (fun σ : ℝ => deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))
        (Set.uIcc (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ))) := by
      intro σ hσ
      have hpσ : ContinuousAt (fun σ : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) σ := by
        fun_prop
      exact (continuousAt_deriv_zeta178 (hσne1 σ hσ)).comp (x := σ) hpσ
        |>.continuousWithinAt
    have h5 : ContinuousOn
        (fun σ : ℝ => deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)
          / riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I))
        (Set.uIcc (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ))) :=
      ContinuousOn.div h4 h2' (fun σ hσ => hζne σ hσ)
    refine (h1.div h2 (fun σ hσ => ?_)).mul h5.neg
    have hσσ0 : sharpSigma178 c' T ≤ σ := by
      have h := hσ
      rw [Set.uIcc_of_le (by linarith : sharpSigma178 c' T ≤ 1 + 1 / Real.log (X : ℝ))]
        at h
      exact h.1
    intro hzero
    have hre := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.zero_re] at hre
    linarith [hσ0half, hσσ0]
  have heq : (fun σ : ℝ => ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      = (fun σ : ℝ => ‖((X : ℂ)) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)
        / ((σ : ℂ) + (t : ℂ) * Complex.I)
        * (-(deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)
            / riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)))‖) := by
    funext σ
    rfl
  rw [heq]
  exact hcont.norm

/-- **One horizontal edge.** For `|t| = T`, the edge integral is at most
`2·e·X·B·(log(T+2))^A / T` (length at most `2`, pointwise bound). -/
theorem horizontal_integral_one178 {X : ℕ} {T c c' A B t : ℝ}
    (hX : 3 ≤ X) (hT : 2 ≤ T) (ht : |t| = T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcc : c' ≤ c) (hLD : LogDerivBound177 c A B) (hZFR : SharpWidth173 c')
    (hδ : c' / Real.log (T + 2) ≤ 1 / 2) :
    (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ 2 * Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T := by
  have hTpos : (0 : ℝ) < T := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hLpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hXpos]
    have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  have hδhalf : c' / Real.log (T + 2) ≤ 1 / 2 := hδ
  have hσ0le1 : sharpSigma178 c' T ≤ 1 :=
    sharpSigma178_le_one hZFR.1.le (by linarith)
  have h1log : 0 < 1 / Real.log (X : ℝ) := one_div_pos.mpr hLpos
  have hlen : (1 + 1 / Real.log (X : ℝ)) - sharpSigma178 c' T ≤ 2 := by
    have h1 : 1 / Real.log (X : ℝ) ≤ 1 := by
      rw [div_le_one hLpos]
      exact hL1
    have h2 : 1 - sharpSigma178 c' T = c' / Real.log (T + 2) := by
      unfold sharpSigma178
      ring
    linarith [hδhalf]
  have hcont := continuousOn_horizontal178 hX hT ht hcc hLD hZFR hδ
  have hint : IntervalIntegrable
      (fun σ : ℝ => ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ)) :=
    hcont.intervalIntegrable
  have hconst : IntervalIntegrable
      (fun _ : ℝ => Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T)
      MeasureTheory.volume (sharpSigma178 c' T) (1 + 1 / Real.log (X : ℝ)) :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on
    (by linarith : sharpSigma178 c' T ≤ 1 + 1 / Real.log (X : ℝ)) hint hconst
    (fun σ hσ => horizontal_pointwise178 hX hT ht hA hB hcc hLD hZFR hδ
      (by rw [Set.uIcc_of_le (by linarith :
        sharpSigma178 c' T ≤ 1 + 1 / Real.log (X : ℝ))]; exact hσ))
  have hconst_val : (∫ _σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
      Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T)
      = ((1 + 1 / Real.log (X : ℝ)) - sharpSigma178 c' T)
        * (Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst_val] at hmono
  have hCnn : (0 : ℝ) ≤ Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T := by
    have hlog : 0 ≤ Real.log (T + 2) := by
      apply Real.log_nonneg
      linarith
    have : 0 ≤ Real.log (T + 2) ^ A := Real.rpow_nonneg hlog A
    positivity
  calc (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrand178 X ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      ≤ ((1 + 1 / Real.log (X : ℝ)) - sharpSigma178 c' T)
          * (Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T) := hmono
    _ ≤ 2 * (Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T) :=
        mul_le_mul_of_nonneg_right hlen hCnn
    _ = 2 * Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T := by ring

/-- **Horizontal-segment bound.** The two horizontal edges of the rectangle
sum to at most `4·e·X·B·(log(T+2))^A / T`. -/
theorem horizontal_integral_bound178 {X : ℕ} {T c c' A B : ℝ}
    (hX : 3 ≤ X) (hT : 2 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hcc : c' ≤ c)
    (hLD : LogDerivBound177 c A B) (hZFR : SharpWidth173 c')
    (hδ : c' / Real.log (T + 2) ≤ 1 / 2) :
    (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
      + (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖)
      ≤ 4 * Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T := by
  have h1 := horizontal_integral_one178 (X := X) (T := T) (c := c) (c' := c')
    (A := A) (B := B) (t := T) hX hT (abs_of_pos (by linarith : (0 : ℝ) < T)) hA hB hcc hLD hZFR hδ
  have h2 := horizontal_integral_one178 (X := X) (T := T) (c := c) (c' := c')
    (A := A) (B := B) (t := -T) hX hT (by rw [abs_neg]; exact abs_of_pos (by linarith : (0 : ℝ) < T))
    hA hB hcc hLD hZFR hδ
  rw [show (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖)
      = ∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖ from by
    apply intervalIntegral.integral_congr
    intro σ _
    show ‖perronIntegrand178 X ((σ : ℂ) - (T : ℂ) * Complex.I)‖
      = ‖perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
    have heq : ((σ : ℂ) - (T : ℂ) * Complex.I)
        = ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [heq]]
  calc (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrand178 X ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
      + (∫ σ in sharpSigma178 c' T..(1 + 1 / Real.log (X : ℝ)),
        ‖perronIntegrand178 X ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖)
      ≤ 2 * Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T
        + 2 * Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T :=
        add_le_add h1 h2
    _ = 4 * Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T := by ring

/-! ## Balance: exponential decay beats every power of `log` -/

/-- **Master decay bound.** For `ε > 0` and `k ≥ 0`,
`exp(−ε√L)·(1+L)^k ≤ C/L²` for all `L ≥ 1`. Proof: the factorial lower
bound `(ε√L)^{2m+4}/(2m+4)! ≤ exp(ε√L)` with `m = ⌈k⌉₊` gives
`(1+L)^k L² ≤ 2^m L^{m+2} L²/L² ≤ 2^m (2m+4)!/ε^{2m+4}`. -/
theorem exp_decay_mul_pow_le178 {ε : ℝ} (hε : 0 < ε) {k : ℝ} (_hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      Real.exp (-(ε * Real.sqrt L)) * (1 + L) ^ k ≤ C / L ^ 2 := by
  set m : ℕ := ⌈k⌉₊ with hm
  have hkm : k ≤ (m : ℝ) := Nat.le_ceil k
  set n : ℕ := 2 * m + 4 with hn
  have hn2 : n = 2 * (m + 2) := by rw [hn]; ring
  refine ⟨(n.factorial : ℝ) / ε ^ n * 2 ^ m, by positivity, fun L hL => ?_⟩
  have hLpos : 0 < L := by linarith
  have hLnn : 0 ≤ L := hLpos.le
  have hs_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hs_sq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hLnn
  have hεs_nn : 0 ≤ ε * Real.sqrt L := by positivity
  have hexp := Real.pow_div_factorial_le_exp (ε * Real.sqrt L) hεs_nn n
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hεn_pos : (0 : ℝ) < ε ^ n := pow_pos hε n
  have hexp_pos : 0 < Real.exp (ε * Real.sqrt L) := Real.exp_pos _
  have hpow_n : (ε * Real.sqrt L) ^ n = ε ^ n * L ^ (m + 2) := by
    rw [mul_pow]
    congr 1
    rw [hn2, pow_mul, hs_sq]
  have hkey : L ^ (m + 2) ≤ ((n.factorial : ℝ) / ε ^ n) * Real.exp (ε * Real.sqrt L) := by
    have h := hexp
    rw [hpow_n, div_le_iff₀ hnf_pos] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hεn_pos]
    calc L ^ (m + 2) * ε ^ n = ε ^ n * L ^ (m + 2) := by ring
      _ ≤ Real.exp (ε * Real.sqrt L) * (n.factorial : ℝ) := h
      _ = (n.factorial : ℝ) * Real.exp (ε * Real.sqrt L) := by ring
  have hpow_m : (1 + L) ^ k ≤ (1 + L) ^ m := by
    have h1 : (1 : ℝ) ≤ 1 + L := by linarith
    have h := Real.rpow_le_rpow_of_exponent_le h1 hkm
    simpa using h
  have hmain : (1 + L) ^ m * L ^ 2 ≤ 2 ^ m * L ^ (m + 2) := by
    have h2 : (1 + L) ^ m ≤ (2 * L) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    calc (1 + L) ^ m * L ^ 2 ≤ (2 * L) ^ m * L ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 ^ m * L ^ (m + 2) := by
          rw [mul_pow, mul_assoc, ← pow_add]
  have haux : Real.exp (-(ε * Real.sqrt L)) = (Real.exp (ε * Real.sqrt L))⁻¹ := by
    rw [← Real.exp_neg]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 2)]
  calc Real.exp (-(ε * Real.sqrt L)) * (1 + L) ^ k * L ^ 2
      = ((1 + L) ^ k * Real.exp (-(ε * Real.sqrt L))) * L ^ 2 := by ring
    _ ≤ ((1 + L) ^ m * Real.exp (-(ε * Real.sqrt L))) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hpow_m (Real.exp_pos _).le
    _ = ((1 + L) ^ m * L ^ 2) * Real.exp (-(ε * Real.sqrt L)) := by ring
    _ ≤ (2 ^ m * L ^ (m + 2)) * Real.exp (-(ε * Real.sqrt L)) :=
        mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
    _ = 2 ^ m * (L ^ (m + 2) * Real.exp (-(ε * Real.sqrt L))) := by ring
    _ ≤ 2 ^ m * ((n.factorial : ℝ) / ε ^ n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [haux, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
        exact hkey
    _ = (n.factorial : ℝ) / ε ^ n * 2 ^ m := by ring

/-! ## The balance height `η` and its properties -/

theorem eta178_pos {c' : ℝ} (hc' : 0 < c') : 0 < eta178 c' :=
  lt_min (by linarith) (by norm_num)

theorem eta178_le_half (c' : ℝ) : eta178 c' ≤ 1 / 2 := min_le_right _ _

theorem eta178_le_quarter (c' : ℝ) : eta178 c' ≤ c' / 4 := min_le_left _ _

/-- `c'/η ≥ 4` (the key largeness making the vertical term decay). -/
theorem four_le_div_eta178 {c' : ℝ} (hc' : 0 < c') : 4 ≤ c' / eta178 c' := by
  have hηpos : 0 < eta178 c' := eta178_pos hc'
  rw [le_div_iff₀ hηpos]
  linarith [eta178_le_quarter (c' := c')]

theorem sharpHeight178_eq_exp (c' : ℝ) (X : ℕ) :
    sharpHeight178 c' X = Real.exp (eta178 c' * Real.sqrt (Real.log (X : ℝ))) := rfl

/-- Eventually the balance height is at least `2` and the width is at most
`1/2`, so that the shifted line is in `[1/2, 1]`. -/
theorem exists_height_conditions178 {c' : ℝ} (hc' : 0 < c') :
    ∃ X1 : ℕ, ∀ X ≥ X1,
      2 ≤ sharpHeight178 c' X ∧
        c' / Real.log (sharpHeight178 c' X + 2) ≤ 1 / 2 := by
  have h1 : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  have h3 : Tendsto (fun X : ℕ => eta178 c' * Real.sqrt (Real.log (X : ℝ)))
      atTop atTop :=
    h2.const_mul_atTop (eta178_pos hc')
  have h4 : Tendsto (fun X : ℕ => sharpHeight178 c' X) atTop atTop :=
    Real.tendsto_exp_atTop.comp h3
  have h5 : Tendsto (fun X : ℕ => Real.log (sharpHeight178 c' X)) atTop atTop :=
    Real.tendsto_log_atTop.comp h4
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp
    ((h4.eventually_ge_atTop 2).and (h5.eventually_ge_atTop (2 * c')))
  refine ⟨X1, fun X hX => ?_⟩
  obtain ⟨hT2, hlog2⟩ := hX1 X hX
  refine ⟨hT2, ?_⟩
  have hTpos : 0 < sharpHeight178 c' X := Real.exp_pos _
  have hlogmono : Real.log (sharpHeight178 c' X) ≤ Real.log (sharpHeight178 c' X + 2) :=
    Real.log_le_log hTpos (by linarith)
  rw [div_le_iff₀ (Real.log_pos (by linarith))]
  nlinarith [hlog2, hlogmono]

/-! ## Full balance of the three contour terms -/

/-- The assembled contour error: Phase 173's Λ-Perron term plus the
vertical and horizontal contributions bounded in this phase. -/
noncomputable def psiSharpErr178 (c' A B Cpp Bs : ℝ) (X : ℕ) : ℝ :=
  200 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 / sharpHeight178 c' X
    + (2 * Real.pi)⁻¹ *
        (4 * sharpHeight178 c' X
            * (X : ℝ) ^ (1 - c' / Real.log (sharpHeight178 c' X + 2))
            * (Cpp / (c' / Real.log (sharpHeight178 c' X + 2)) + Bs
              + B * (Real.log (sharpHeight178 c' X + 2)) ^ A)
          + 4 * Real.exp 1 * (X : ℝ) * B
              * (Real.log (sharpHeight178 c' X + 2)) ^ A / sharpHeight178 c' X)

/-- **Balance theorem.** With `η = min(c'/4, 1/2)` and `T = exp(η√log X)`,
the assembled error is `≤ C·X/(log X)²` eventually. The three terms decay
as `exp(−√log X)` (vertical, using `c'/η ≥ 4`), `exp(−η√log X)` (Perron and
horizontal), and exponential decay beats every power of `log X`
(`exp_decay_mul_pow_le178`). -/
theorem exists_psiSharpErr178_le {c' A B Cpp Bs : ℝ} (hc' : 0 < c') (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hCpp : 0 ≤ Cpp) (hBs : 0 ≤ Bs) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X ≥ X0,
      psiSharpErr178 c' A B Cpp Bs X ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨X1, hX1⟩ := exists_height_conditions178 hc'
  have hηpos : 0 < eta178 c' := eta178_pos hc'
  have hηhalf : eta178 c' ≤ 1 / 2 := eta178_le_half c'
  have hfourη : 4 * eta178 c' ≤ c' := by linarith [eta178_le_quarter (c' := c')]
  obtain ⟨C1, hC1pos, hC1⟩ := exp_decay_mul_pow_le178 hηpos (k := 2) (by norm_num)
  obtain ⟨C2, hC2pos, hC2⟩ := exp_decay_mul_pow_le178 (ε := 1) (by norm_num) (k := A + 1) (by linarith)
  obtain ⟨C3, hC3pos, hC3⟩ := exp_decay_mul_pow_le178 hηpos (k := A) hA
  set K2 : ℝ := 2 * Cpp * eta178 c' / c' + Bs + B * (2 * eta178 c') ^ A with hK2
  have hK2nn : 0 ≤ K2 := by
    have h1 : 0 ≤ 2 * Cpp * eta178 c' / c' := by
      apply div_nonneg (by nlinarith [hCpp, hηpos.le]) hc'.le
    have h2 : 0 ≤ B * (2 * eta178 c') ^ A :=
      mul_nonneg hB (Real.rpow_nonneg (by linarith) A)
    rw [hK2]
    linarith
  refine ⟨200 * C1 + (2 * Real.pi)⁻¹ * (4 * K2 * C2 + 4 * Real.exp 1 * B * C3),
    by
      have h1 : 0 < 200 * C1 := by linarith
      have h2 : 0 ≤ 4 * K2 * C2 := by nlinarith [hK2nn, hC2pos]
      have h3 : 0 ≤ 4 * Real.exp 1 * B * C3 := by
        apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) hB)
          hC3pos.le
      have h4 : 0 ≤ (2 * Real.pi)⁻¹ * (4 * K2 * C2 + 4 * Real.exp 1 * B * C3) :=
        mul_nonneg (by positivity) (by linarith)
      linarith,
    max X1 3, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXX1 : X1 ≤ X := le_trans (le_max_left _ _) hX
  obtain ⟨hT2, hδhalf⟩ := hX1 X hXX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := hXpos.le
  have hLpos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hXpos]
    have hexp : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    linarith
  rw [psiSharpErr178]
  set L : ℝ := Real.log (X : ℝ) with hLdef
  set T : ℝ := sharpHeight178 c' X with hTdef
  set δ : ℝ := c' / Real.log (T + 2) with hδdef
  have hLnn : 0 ≤ L := hLpos.le
  have hTpos : 0 < T := Real.exp_pos _
  have hTexp : T = Real.exp (eta178 c' * Real.sqrt L) := by
    rw [hTdef, sharpHeight178, hLdef]
  have hlogTp_pos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  have hδpos : 0 < δ := div_pos hc' hlogTp_pos
  have hδeq : δ = c' / Real.log (T + 2) := hδdef
  have hinvT : T⁻¹ = Real.exp (-(eta178 c' * Real.sqrt L)) := by
    rw [hTexp, ← Real.exp_neg]
  have hsqrt_le : Real.sqrt L ≤ 1 + L := by
    nlinarith [Real.sq_sqrt hLnn, Real.sqrt_nonneg L, hLpos]
  have hsqrt_nn : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  -- log(T+2) ≤ 2η√L since T + 2 ≤ T²
  have hlogTp_le : Real.log (T + 2) ≤ 2 * eta178 c' * Real.sqrt L := by
    have hsq : T + 2 ≤ T ^ 2 := by nlinarith [hT2]
    have h := Real.log_le_log (by linarith) hsq
    rw [Real.log_pow] at h
    have hlogT : Real.log T = eta178 c' * Real.sqrt L := by
      rw [hTexp, Real.log_exp]
    calc Real.log (T + 2) ≤ ↑2 * Real.log T := h
      _ = 2 * eta178 c' * Real.sqrt L := by rw [hlogT]; ring
  -- δ·L ≥ 2√L
  have hδL : 2 * Real.sqrt L ≤ δ * L := by
    rw [hδeq, div_mul_eq_mul_div, le_div_iff₀ hlogTp_pos]
    have h1 : 2 * Real.sqrt L * Real.log (T + 2)
        ≤ 2 * Real.sqrt L * (2 * eta178 c' * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hlogTp_le (by positivity)
    have h2 : 2 * Real.sqrt L * (2 * eta178 c' * Real.sqrt L) = 4 * eta178 c' * L := by
      have hs := Real.mul_self_sqrt hLnn
      calc 2 * Real.sqrt L * (2 * eta178 c' * Real.sqrt L)
          = 4 * eta178 c' * (Real.sqrt L * Real.sqrt L) := by ring
        _ = 4 * eta178 c' * L := by rw [hs]
    have h3 : 4 * eta178 c' * L ≤ c' * L :=
      mul_le_mul_of_nonneg_right hfourη hLpos.le
    linarith
  -- exp(−δL) ≤ exp(−√L) after multiplying by T
  have hTexp_le : T * Real.exp (-(δ * L)) ≤ Real.exp (-Real.sqrt L) := by
    have h1 : T * Real.exp (-(δ * L))
        = Real.exp (eta178 c' * Real.sqrt L - δ * L) := by
      rw [hTexp, ← Real.exp_add]
      ring_nf
    rw [h1]
    apply Real.exp_le_exp.mpr
    have h2 : eta178 c' * Real.sqrt L ≤ (1 / 2) * Real.sqrt L :=
      mul_le_mul_of_nonneg_right hηhalf hsqrt_nn
    linarith [hδL, h2]
  -- polynomial factors
  have hpoly1 : Cpp / δ ≤ 2 * Cpp * eta178 c' / c' * (1 + L) := by
    have h1 : Cpp / δ ≤ Cpp * (2 * eta178 c' * Real.sqrt L) / c' := by
      rw [hδeq, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogTp_le hCpp) hc'.le
    have h2 : Cpp * (2 * eta178 c' * Real.sqrt L) / c'
        ≤ 2 * Cpp * eta178 c' / c' * (1 + L) := by
      have h3 : Cpp * (2 * eta178 c' * Real.sqrt L)
          ≤ Cpp * (2 * eta178 c') * (1 + L) := by
        have h4 : Cpp * (2 * eta178 c') * Real.sqrt L
            ≤ Cpp * (2 * eta178 c') * (1 + L) :=
          mul_le_mul_of_nonneg_left hsqrt_le
            (mul_nonneg hCpp (by linarith [hηpos.le]))
        calc Cpp * (2 * eta178 c' * Real.sqrt L)
            = Cpp * (2 * eta178 c') * Real.sqrt L := by ring
          _ ≤ Cpp * (2 * eta178 c') * (1 + L) := h4
      have h4 := div_le_div_of_nonneg_right h3 hc'.le
      calc Cpp * (2 * eta178 c' * Real.sqrt L) / c'
          ≤ Cpp * (2 * eta178 c') * (1 + L) / c' := h4
        _ = 2 * Cpp * eta178 c' / c' * (1 + L) := by ring
    linarith
  have hpoly2 : Bs ≤ Bs * (1 + L) :=
    le_mul_of_one_le_right hBs (by linarith)
  have hpoly3 : B * (Real.log (T + 2)) ^ A ≤ B * (2 * eta178 c') ^ A * (1 + L) ^ A := by
    have hbase : Real.log (T + 2) ≤ 2 * eta178 c' * (1 + L) := by
      calc Real.log (T + 2) ≤ 2 * eta178 c' * Real.sqrt L := hlogTp_le
        _ ≤ 2 * eta178 c' * (1 + L) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by linarith [hηpos.le])
    have h := Real.rpow_le_rpow hlogTp_pos.le hbase hA
    rw [Real.mul_rpow (by linarith) (by linarith : (0 : ℝ) ≤ 1 + L)] at h
    calc B * (Real.log (T + 2)) ^ A ≤ B * ((2 * eta178 c') ^ A * (1 + L) ^ A) :=
          mul_le_mul_of_nonneg_left h hB
      _ = B * (2 * eta178 c') ^ A * (1 + L) ^ A := by ring
  have hpoly : Cpp / δ + Bs + B * (Real.log (T + 2)) ^ A ≤ K2 * (1 + L) ^ (A + 1) := by
    have h4 : (1 + L) ^ A ≤ (1 + L) ^ (A + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h5 : (1 + L) ≤ (1 + L) ^ (A + 1) := by
      have h := Real.rpow_le_rpow_of_exponent_le
        (by linarith : (1 : ℝ) ≤ 1 + L) (by linarith : (1 : ℝ) ≤ A + 1)
      rwa [Real.rpow_one] at h
    have h6 : 2 * Cpp * eta178 c' / c' * (1 + L)
        ≤ 2 * Cpp * eta178 c' / c' * (1 + L) ^ (A + 1) := by
      apply mul_le_mul_of_nonneg_left h5
      apply div_nonneg (by nlinarith [hCpp, hηpos.le]) hc'.le
    have h7 : Bs * (1 + L) ≤ Bs * (1 + L) ^ (A + 1) :=
      mul_le_mul_of_nonneg_left h5 hBs
    have h8 : B * (2 * eta178 c') ^ A * (1 + L) ^ A
        ≤ B * (2 * eta178 c') ^ A * (1 + L) ^ (A + 1) := by
      apply mul_le_mul_of_nonneg_left h4
      exact mul_nonneg hB (Real.rpow_nonneg (by linarith) A)
    rw [hK2]
    linarith
  -- Perron term
  have hP : 200 * (X : ℝ) * (1 + L) ^ 2 / T ≤ 200 * C1 * (X : ℝ) / L ^ 2 := by
    have hstep : (1 + L) ^ 2 / T ≤ C1 / L ^ 2 := by
      rw [div_eq_mul_inv, hinvT]
      simpa [mul_comm] using hC1 L hL1
    calc 200 * (X : ℝ) * (1 + L) ^ 2 / T = 200 * (X : ℝ) * ((1 + L) ^ 2 / T) := by ring
      _ ≤ 200 * (X : ℝ) * (C1 / L ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 200 * C1 * (X : ℝ) / L ^ 2 := by ring
  -- Vertical term
  have hXpow : (X : ℝ) ^ (1 - δ) = (X : ℝ) * Real.exp (-(δ * L)) := by
    rw [Real.rpow_def_of_pos hXpos]
    rw [show Real.log (X : ℝ) * (1 - δ) = L + -(δ * L) by rw [← hLdef]; ring]
    rw [Real.exp_add, Real.exp_log hXpos]
  have hV : 4 * T * (X : ℝ) ^ (1 - δ)
        * (Cpp / δ + Bs + B * (Real.log (T + 2)) ^ A)
      ≤ 4 * K2 * C2 * (X : ℝ) / L ^ 2 := by
    rw [hXpow]
    have hstep : T * Real.exp (-(δ * L)) * (1 + L) ^ (A + 1) ≤ C2 / L ^ 2 := by
      have h2 : (0 : ℝ) ≤ (1 + L) ^ (A + 1) := by positivity
      have h3 := mul_le_mul hTexp_le le_rfl h2 (Real.exp_pos _).le
      exact h3.trans (by simpa using hC2 L hL1)
    calc 4 * T * ((X : ℝ) * Real.exp (-(δ * L)))
          * (Cpp / δ + Bs + B * (Real.log (T + 2)) ^ A)
        = 4 * (X : ℝ) * (T * Real.exp (-(δ * L))
            * (Cpp / δ + Bs + B * (Real.log (T + 2)) ^ A)) := by ring
      _ ≤ 4 * (X : ℝ) * (T * Real.exp (-(δ * L)) * (K2 * (1 + L) ^ (A + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = 4 * K2 * (X : ℝ) * (T * Real.exp (-(δ * L)) * (1 + L) ^ (A + 1)) := by ring
      _ ≤ 4 * K2 * (X : ℝ) * (C2 / L ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 4 * K2 * C2 * (X : ℝ) / L ^ 2 := by ring
  -- Horizontal term
  have hHA : (Real.log (T + 2)) ^ A ≤ (1 + L) ^ A := by
    have hbase : Real.log (T + 2) ≤ 1 + L := by nlinarith [hlogTp_le, hηhalf]
    exact Real.rpow_le_rpow hlogTp_pos.le hbase hA
  have hH : 4 * Real.exp 1 * (X : ℝ) * B
        * (Real.log (T + 2)) ^ A / T
      ≤ 4 * Real.exp 1 * B * C3 * (X : ℝ) / L ^ 2 := by
    have hstep : (Real.log (T + 2)) ^ A / T ≤ C3 / L ^ 2 := by
      rw [div_eq_mul_inv, hinvT]
      have h1 : Real.exp (-(eta178 c' * Real.sqrt L)) * (Real.log (T + 2)) ^ A
          ≤ Real.exp (-(eta178 c' * Real.sqrt L)) * (1 + L) ^ A :=
        mul_le_mul_of_nonneg_left hHA (Real.exp_pos _).le
      calc Real.log (T + 2) ^ A * Real.exp (-(eta178 c' * Real.sqrt L))
          = Real.exp (-(eta178 c' * Real.sqrt L)) * Real.log (T + 2) ^ A := by ring
        _ ≤ Real.exp (-(eta178 c' * Real.sqrt L)) * (1 + L) ^ A := h1
        _ ≤ C3 / L ^ 2 := hC3 L hL1
    calc 4 * Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T
        = 4 * Real.exp 1 * B * (X : ℝ) * ((Real.log (T + 2)) ^ A / T) := by ring
      _ ≤ 4 * Real.exp 1 * B * (X : ℝ) * (C3 / L ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 4 * Real.exp 1 * B * C3 * (X : ℝ) / L ^ 2 := by ring
  -- assemble
  have hsum := add_le_add hP (add_le_add hV hH)
  calc 200 * (X : ℝ) * (1 + L) ^ 2 / T
        + (2 * Real.pi)⁻¹ * (4 * T * (X : ℝ) ^ (1 - δ)
            * (Cpp / δ + Bs + B * (Real.log (T + 2)) ^ A)
          + 4 * Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T)
      = 200 * (X : ℝ) * (1 + L) ^ 2 / T
        + (2 * Real.pi)⁻¹ * (4 * T * (X : ℝ) ^ (1 - δ)
            * (Cpp / δ + Bs + B * (Real.log (T + 2)) ^ A)
          + 4 * Real.exp 1 * (X : ℝ) * B * (Real.log (T + 2)) ^ A / T) := rfl
    _ ≤ 200 * C1 * (X : ℝ) / L ^ 2
        + (2 * Real.pi)⁻¹ * (4 * K2 * C2 * (X : ℝ) / L ^ 2
          + 4 * Real.exp 1 * B * C3 * (X : ℝ) / L ^ 2) := by
        apply add_le_add hP
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add hV hH
    _ = (200 * C1 + (2 * Real.pi)⁻¹ * (4 * K2 * C2 + 4 * Real.exp 1 * B * C3))
          * (X : ℝ) / L ^ 2 := by
        rw [hLdef]
        ring

/-! ## The conditional ψ-rate -/

/-- **Conditional ψ-rate from the sharp-width package (Phase 178).** Assume

* `LogDerivBound177 c A B` and `SharpWidth173 c'` with `c' ≤ c` (Phase 177's
  log-derivative bound and the sharp zero-free width),
* `SmallLogDerivHyp178 Cpp Bs` (the compact `|Im s| ≤ 2` piece),
* `PerronRectHyp178 c'` (the Perron inversion + rectangle identity with the
  single crossed pole `s = 1`),

together with `A, B, Cpp, Bs ≥ 0`. Then Phase 173's target rate
`psiRate173 : ∃ C X₀, ∀ X ≥ X₀, |ψ(X) − X| ≤ C·X/(log X)²` holds.

The proof takes `T = exp(η√log X)`, `η = min(c'/4, 1/2)`, applies the named
contour identity, bounds the vertical edge (`vertical_integral_bound178`),
the horizontal edges (`horizontal_integral_bound178`), and balances
(`exists_psiSharpErr178_le`). No unconditional rate is claimed. -/
theorem psiRate_of_sharp178 {c c' A B Cpp Bs : ℝ} (_hc : 0 ≤ c) (hcc : c' ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCpp : 0 ≤ Cpp) (hBs : 0 ≤ Bs)
    (hLD : LogDerivBound177 c A B) (hZFR : SharpWidth173 c')
    (hSmall : SmallLogDerivHyp178 Cpp Bs) (hPerron : PerronRectHyp178 c') :
    psiRate173 := by
  obtain ⟨C, hCpos, X0, hX0⟩ := exists_psiSharpErr178_le hZFR.1 hA hB hCpp hBs
  obtain ⟨X1, hX1⟩ := exists_height_conditions178 hZFR.1
  refine ⟨C, hCpos, max X0 (max X1 3), fun X hX => ?_⟩
  have hXX0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hXX1 : X1 ≤ X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hX3 : 3 ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  obtain ⟨hT2, hδhalf⟩ := hX1 X hXX1
  have hperr := hPerron X (sharpHeight178 c' X) hX3 hT2
  have hV := vertical_integral_bound178 hX3 hT2 hA hB hcc hLD hZFR hSmall hδhalf
  have hH := horizontal_integral_bound178 hX3 hT2 hA hB hcc hLD hZFR hδhalf
  have hmain : |psiNat173 X - (X : ℝ)| ≤ psiSharpErr178 c' A B Cpp Bs X := by
    rw [psiSharpErr178]
    unfold sharpSigma178 at hperr hH hV
    have hsum :
        (∫ t in (-sharpHeight178 c' X)..sharpHeight178 c' X,
            ‖perronIntegrand178 X
              (((1 - c' / Real.log (sharpHeight178 c' X + 2) : ℝ)) + (t : ℂ) * Complex.I)‖)
          + ((∫ σ in (1 - c' / Real.log (sharpHeight178 c' X + 2))..(1 + 1 / Real.log (X : ℝ)),
              ‖perronIntegrand178 X ((σ : ℂ) + (sharpHeight178 c' X : ℂ) * Complex.I)‖)
            + (∫ σ in (1 - c' / Real.log (sharpHeight178 c' X + 2))..(1 + 1 / Real.log (X : ℝ)),
              ‖perronIntegrand178 X ((σ : ℂ) - (sharpHeight178 c' X : ℂ) * Complex.I)‖))
        ≤ 4 * sharpHeight178 c' X
            * (X : ℝ) ^ (1 - c' / Real.log (sharpHeight178 c' X + 2))
            * (Cpp / (c' / Real.log (sharpHeight178 c' X + 2)) + Bs
              + B * (Real.log (sharpHeight178 c' X + 2)) ^ A)
          + 4 * Real.exp 1 * (X : ℝ) * B
              * (Real.log (sharpHeight178 c' X + 2)) ^ A / sharpHeight178 c' X := by
      linarith [hV, hH]
    have hπ : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left hsum hπ
    linarith [hperr, this]
  exact hmain.trans (hX0 X hXX0)

end ProofGen.Erdos479
