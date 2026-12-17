module

public import ProofGen.Erdos479.Phase182LogDerivBounds

/-!
# Erdős Problem 479: Phase 185 — sharper digamma bounds

## Goal and outcome

Goal: a logarithmic bound `∃ C, ∀ s, -1 ≤ Re s ≤ 2 → 2 ≤ |Im s| →
‖digamma s‖ ≤ C * log (|Im s| + 2)`.

Outcome: **tier B**. The logarithmic bound is *not* proved: it is equivalent
to Stirling asymptotics for `Γ'/Γ`, which Mathlib does not have
(`Mathlib/Analysis/SpecialFunctions/Gamma/Digamma.lean` has a `## TODO` for
Gauss' integral representation only; `Stirling.lean` is factorial-only, with
no complex Stirling formula). What is proved here is a much sharper
polynomial bound than Phase 182's `(|Im s|+2)^9`: the exponent drops from
`9` to `9/8`.

* `sum_log_one_add_sq_ge_rpow`: the sum–integral comparison with the sharp
  `σ`-dependent loss `πu - 2σ log(u+2) - 4 ≤ ∑ log(1+u²/(σ+j)²)`
  (Phase 152 proves the weaker `πu - 8 log(u+2) - 6`).
* `norm_Gamma_le_sharp_decay_rpow`: `‖Γ s‖ ≤ (4e²)·(|Im s|+2)^{Re s}·e^{-(π/2)|Im s|}`
  on `1/4 ≤ Re s ≤ 2` (Phase 152 has exponent `4` in place of `Re s`).
* `exists_norm_Gamma_le_rpow_exp`: the same bound on `-1 ≤ Re s ≤ 2` by the
  recurrence (exponent `Re s`, no constant loss in the exponent);
  `exists_norm_Gamma_le_rpow_exp'` extends it to `-1 ≤ Re s ≤ 9/4` (needed on
  the Cauchy circle).
* `exists_norm_Gamma_ge_rpow_exp`: the reflection lower bound with exponent
  `Re s - 1`.
* `exists_norm_deriv_Gamma_le_rpow`: the Cauchy derivative bound with
  exponent `Re s + 1/8`.
* `exists_norm_digamma_le_poly185`: `∃ C, ∀ s, 1/4 ≤ Re s → Re s ≤ 2 →
  2 ≤ |Im s| → ‖digamma s‖ ≤ C·(|Im s|+2)^(9/8)`;
  `exists_norm_digamma_le_poly185_of_mem` extends it to `-1 ≤ Re s ≤ 2`.
* `exists_norm_digamma_le_const_of_im_le185`: the constant bound on the
  bounded-height range `2 ≤ |Im s| ≤ 3`.

The exponent arithmetic: `digamma = Γ'/Γ`, the derivative contributes
`Re s + 1/8` and the reflection lower bound `Re s - 1`, so the exponents
cancel: `(Re s + 1/8) - (Re s - 1) = 9/8`.

## Honest gaps (tier C for the log bound)

* No Gauss integral representation of `digamma` is in Mathlib
  (Digamma.lean's `## TODO`), so no integral-based log bound is available.
* No asymptotics of `digamma` at large imaginary part exist; the only route
  from the current API is `Γ'/Γ` with `Γ` upper/lower bounds, which is
  polynomial by nature.
* The literal Phase 185 request `∀ s, -1 ≤ Re s ≤ 2 → |Im s| ≤ 3 →
  (∀ m : ℕ, s ≠ -m) → ‖digamma s‖ ≤ C` is **false**: `digamma` has a pole at
  `0` and `-1`, and `‖digamma s‖ → ∞` as `s → 0` along the real axis, so no
  uniform constant exists without a positive lower bound on `|Im s|` (or a
  positive distance from the nonpositive integers). The corrected statement
  proved here keeps `2 ≤ |Im s|`.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-! ## Part 1: the sharp sum–integral lower bound with `σ`-dependent loss -/

/-- **Sharp sum lower bound, `σ`-dependent form:** for `1/4 ≤ σ ≤ 2`, `u > 0`,
`u² ≤ σ+N`,
`∑_{j<N} log(1+u²/(σ+j)²) ≥ πu - 2σ·log(u+2) - 4`.
Same comparison as Phase 152's `sum_log_one_add_sq_ge`, but the upper bound
for `F(σ) = σ·log(1+u²/σ²) + 2u·arctan(σ/u)` keeps the exact
`2σ·log(u+2)` loss instead of the uniform `8·log(u+2) + 4`. -/
theorem sum_log_one_add_sq_ge_rpow {σ u : ℝ} (hσ1 : (1 : ℝ) / 4 ≤ σ) (hσ2 : σ ≤ 2)
    (hu : 0 < u) (N : ℕ) (hN : u ^ 2 ≤ σ + (N : ℝ)) :
    Real.pi * u - 2 * σ * Real.log (u + 2) - 4
      ≤ ∑ j ∈ Finset.range N, Real.log (1 + u ^ 2 / (σ + (j : ℝ)) ^ 2) := by
  have hσ : (0 : ℝ) < σ := by linarith
  set b : ℝ := σ + (N : ℝ) with hbdef
  have hb : (0 : ℝ) < b := by rw [hbdef]; positivity
  have hanti := antitoneOn_log_one_add_sq_div_sq (u := u) hσ N
  have hsumge : (∫ x in σ..b, Real.log (1 + u ^ 2 / x ^ 2))
      ≤ ∑ j ∈ Finset.range N, Real.log (1 + u ^ 2 / (σ + (j : ℝ)) ^ 2) :=
    hanti.integral_le_sum
  have hint := integral_log_one_add_sq_div_sq (u := u) (a := σ) (b := b) hu hσ
    (by rw [hbdef]; simp [Nat.cast_nonneg])
  -- Lower bound for `F(b)` (identical to Phase 152).
  have hFb : Real.pi * u - 2
      ≤ b * Real.log (1 + u ^ 2 / b ^ 2) + 2 * u * Real.arctan (b / u) := by
    have hterm : (0 : ℝ) ≤ b * Real.log (1 + u ^ 2 / b ^ 2) :=
      mul_nonneg hb.le (Real.log_nonneg (by
        have : (0:ℝ) ≤ u ^ 2 / b ^ 2 := by positivity
        linarith))
    have harctan_eq : Real.arctan (b / u) = Real.pi / 2 - Real.arctan (u / b) := by
      have h := Real.arctan_inv_of_pos (show (0:ℝ) < b / u by positivity)
      rw [inv_div] at h
      linarith [h]
    have harctan_le : Real.arctan (u / b) ≤ u / b :=
      Real.arctan_le_self (by positivity)
    have hmul := mul_le_mul_of_nonneg_left harctan_le
      (show (0:ℝ) ≤ 2 * u by positivity)
    have hub : u ^ 2 / b ≤ 1 := by
      rw [div_le_one hb]
      rw [hbdef] at hN ⊢
      exact hN
    have heq1 : 2 * u * (u / b) = 2 * (u ^ 2 / b) := by field_simp
    have heq2 : 2 * u * Real.arctan (b / u)
        = Real.pi * u - 2 * u * Real.arctan (u / b) := by
      rw [harctan_eq]; ring
    linarith [hterm, hmul, heq1, heq2, hub, hu]
  -- Upper bound for `F(σ)`, refined: `2σ·log(u+2) + 2`.
  have hFσ : σ * Real.log (1 + u ^ 2 / σ ^ 2) + 2 * u * Real.arctan (σ / u)
      ≤ 2 * σ * Real.log (u + 2) + 2 := by
    have hlog_le : σ * Real.log (1 + u ^ 2 / σ ^ 2)
        ≤ 2 * σ * Real.log (u + 2) - 2 * σ * Real.log σ := by
      have harg : (1 : ℝ) + u ^ 2 / σ ^ 2 ≤ (u + σ) ^ 2 / σ ^ 2 := by
        rw [show (1 : ℝ) + u ^ 2 / σ ^ 2 = (σ ^ 2 + u ^ 2) / σ ^ 2 by field_simp]
        gcongr
        nlinarith
      have h2 : Real.log (1 + u ^ 2 / σ ^ 2) ≤ Real.log ((u + σ) ^ 2 / σ ^ 2) :=
        Real.log_le_log (by positivity) harg
      have h3 : Real.log ((u + σ) ^ 2 / σ ^ 2)
          = 2 * Real.log (u + σ) - 2 * Real.log σ := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        ring
      have h4 : Real.log (u + σ) ≤ Real.log (u + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2' := mul_le_mul_of_nonneg_left h2 hσ.le
      rw [h3] at h2'
      have h4' : σ * Real.log (u + σ) ≤ σ * Real.log (u + 2) :=
        mul_le_mul_of_nonneg_left h4 hσ.le
      linarith [h2', h4']
    have harctan : 2 * u * Real.arctan (σ / u) ≤ 2 * σ := by
      have h := Real.arctan_le_self (show (0:ℝ) ≤ σ / u by positivity)
      have hmul := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2 * u by positivity)
      have heq : 2 * u * (σ / u) = 2 * σ := by field_simp
      linarith [hmul, heq]
    have hg : -2 * σ * Real.log σ + 2 * σ ≤ 2 := by
      have hlog : 1 - 1 / σ ≤ Real.log σ := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / σ by positivity)
        rw [Real.log_div one_ne_zero (ne_of_gt hσ)] at h
        simp only [Real.log_one] at h
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ 2 * σ by positivity)
      have hcancel : 2 * σ * (1 - 1 / σ) = 2 * σ - 2 := by field_simp
      linarith [hmul, hcancel]
    linarith [hlog_le, harctan, hg]
  rw [hint] at hsumge
  linarith [hsumge, hFb, hFσ]

/-! ## Part 2: Γ decay with exponent `Re s` -/

/-- **Sharp Γ decay with real exponent:** for `1/4 ≤ Re s ≤ 2`,
`‖Γ(s)‖ ≤ (4e²)·(|Im s|+2)^{Re s}·exp(-(π/2)|Im s|)`.
This sharpens Phase 152's `norm_Gamma_le_sharp_decay` (exponent `4`) using
`sum_log_one_add_sq_ge_rpow`: the product formula gives
`‖Γ s‖ ≤ Γ(Re s)·exp(-½∑log(1+u²/(Re s+j)²))` and the sum is at least
`πu - 2·Re s·log(u+2) - 4`. -/
theorem norm_Gamma_le_sharp_decay_rpow {s : ℂ} (h1 : (1 : ℝ) / 4 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖Complex.Gamma s‖ ≤ (4 * Real.exp 2) * (|s.im| + 2) ^ s.re
      * Real.exp (-(Real.pi / 2) * |s.im|) := by
  have hspos : 0 < s.re := by linarith
  have hΓσ : Real.Gamma s.re ≤ 4 := realGamma_le_four_of_mem h1 h2
  rcases eq_or_ne s.im 0 with him0 | him0
  · -- `Im s = 0`: `s` is real, `Γ(s) = Γ(Re s) ≤ 4 ≤ 4e²·2^{Re s}`.
    have hsreal : s = ((s.re : ℝ) : ℂ) := by
      rw [← Complex.re_add_im s, him0]
      simp
    have hnorm : ‖Complex.Gamma s‖ = Real.Gamma s.re := by
      rw [hsreal, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.Gamma_nonneg_of_nonneg hspos.le)]
      simp
    rw [hnorm, him0]
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one, zero_add]
    have h2σ : (1 : ℝ) ≤ (2 : ℝ) ^ s.re := Real.one_le_rpow (by norm_num) (by linarith)
    have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
    have h4 : (4 : ℝ) ≤ (4 * Real.exp 2) * (2 : ℝ) ^ s.re := by
      nlinarith [h2σ, he2]
    linarith [hΓσ, h4]
  · set u : ℝ := |s.im| with hudef
    have hu : 0 < u := abs_pos.mpr him0
    set N : ℕ := ⌈u ^ 2⌉₊ + 1 with hNdef
    have hN : u ^ 2 ≤ s.re + (N : ℝ) := by
      have hceil : u ^ 2 ≤ ((⌈u ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have hNge : ((⌈u ^ 2⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [hNdef]; push_cast
        have hnn : (0 : ℝ) ≤ ((⌈u ^ 2⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith [hnn]
      linarith [hceil, hNge, hspos]
    have hprod := norm_Gamma_le_realGamma_mul_prod hspos N
    have hfactorlog : ∀ j : ℕ,
        Real.log ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
          = -(1 / 2) * Real.log (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2) := by
      intro j
      have hσj : (0 : ℝ) < s.re + (j : ℝ) := by
        have : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hsq : ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖) ^ 2
          = (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2)⁻¹ := by
        rw [div_pow, norm_add_natCast_sq]
        have hnormsq : (s.re + (j : ℝ)) ^ 2 + s.im ^ 2
            = (s.re + (j : ℝ)) ^ 2 + u ^ 2 := by
          rw [hudef, sq_abs]
        rw [hnormsq]
        field_simp [ne_of_gt hσj]
      calc Real.log ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
          = (1 / 2) * Real.log (((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖) ^ 2) := by
            rw [Real.log_pow]; push_cast; ring
        _ = -(1 / 2) * Real.log (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2) := by
            rw [hsq, Real.log_inv]; ring
    have hprod_eq : (∏ j ∈ Finset.range N, (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
        = Real.exp (∑ j ∈ Finset.range N,
            Real.log ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)) := by
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j _
      have hσj : (0 : ℝ) < s.re + (j : ℝ) := by
        have : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hne : s + (j : ℂ) ≠ 0 := by
        intro hzero
        have hre := congrArg Complex.re hzero
        simp at hre
        have : (0:ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith [hspos, hre]
      rw [Real.exp_log (div_pos hσj (norm_pos_iff.mpr hne))]
    have hsumlog : (∑ j ∈ Finset.range N,
          Real.log ((s.re + (j : ℝ)) / ‖s + (j : ℂ)‖))
        = -(1 / 2) * ∑ j ∈ Finset.range N,
            Real.log (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hfactorlog j
    have hsumge := sum_log_one_add_sq_ge_rpow (σ := s.re) (u := u) h1 h2 hu N hN
    have hprod_le : (∏ j ∈ Finset.range N, (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
        ≤ Real.exp 2 * (u + 2) ^ s.re * Real.exp (-(Real.pi / 2) * u) := by
      have hexp_le : Real.exp (-(1 / 2) * ∑ j ∈ Finset.range N,
            Real.log (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2))
          ≤ Real.exp (-(1 / 2) * (Real.pi * u - 2 * s.re * Real.log (u + 2) - 4)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hsumge
          (show (0:ℝ) ≤ (1 : ℝ) / 2 by norm_num)
        linarith [h]
      have harg_eq : -(1 / 2) * (Real.pi * u - 2 * s.re * Real.log (u + 2) - 4)
          = 2 + s.re * Real.log (u + 2) + (-(Real.pi / 2) * u) := by ring
      have hpow : Real.exp (s.re * Real.log (u + 2)) = (u + 2) ^ s.re := by
        rw [Real.rpow_def_of_pos (by linarith [abs_nonneg s.im] : (0:ℝ) < u + 2)]
        ring_nf
      calc (∏ j ∈ Finset.range N, (s.re + (j : ℝ)) / ‖s + (j : ℂ)‖)
          = Real.exp (-(1 / 2) * ∑ j ∈ Finset.range N,
              Real.log (1 + u ^ 2 / (s.re + (j : ℝ)) ^ 2)) := by
            rw [hprod_eq, hsumlog]
        _ ≤ Real.exp (-(1 / 2) * (Real.pi * u - 2 * s.re * Real.log (u + 2) - 4)) := hexp_le
        _ = Real.exp 2 * (u + 2) ^ s.re * Real.exp (-(Real.pi / 2) * u) := by
            rw [harg_eq, Real.exp_add, Real.exp_add, hpow]
    refine hprod.trans ?_
    refine (mul_le_mul hΓσ hprod_le
      (Finset.prod_nonneg fun j _ => div_nonneg (by
        have hj0 : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
        linarith [hspos]) (norm_nonneg _)) (by norm_num)).trans_eq ?_
    rw [hudef]
    ring

/-- **Γ upper bound on `-1 ≤ Re s ≤ 2` with exponent `Re s`:** for `1 ≤ |Im s|`,
`‖Γ(s)‖ ≤ (36e²)·(|Im s|+2)^{Re s}·exp(-(π/2)|Im s|)`, by the refined sharp decay on
`1/4 ≤ Re ≤ 2` and the shifts `Γ(z) = Γ(z+1)/z`, `Γ(z) = Γ(z+2)/((z+1)z)` for
`Re s < 1/4`, where the denominator factors have modulus `≥ |Im s| ≥ 1`. -/
theorem exists_norm_Gamma_le_rpow_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖Complex.Gamma s‖
        ≤ C * (|s.im| + 2) ^ s.re * Real.exp (-(Real.pi / 2) * |s.im|) := by
  refine ⟨36 * Real.exp 2, by positivity, fun s h1 h2 ht => ?_⟩
  have hupos : (0 : ℝ) < |s.im| := lt_of_lt_of_le zero_lt_one ht
  have hratio : (|s.im| + 2) / |s.im| ≤ 3 := by
    rw [div_le_iff₀ hupos]
    linarith [abs_nonneg s.im]
  have hexpnn : (0 : ℝ) ≤ Real.exp (-(Real.pi / 2) * |s.im|) := (Real.exp_pos _).le
  rcases le_or_gt (1 / 4) s.re with hq | hq
  · -- `1/4 ≤ Re s ≤ 2`: the refined sharp decay directly.
    have h := norm_Gamma_le_sharp_decay_rpow (s := s) hq h2
    refine h.trans ?_
    have hC : (4 * Real.exp 2) ≤ 36 * Real.exp 2 := by
      have := Real.exp_pos 2
      nlinarith
    have hpow : (0 : ℝ) ≤ (|s.im| + 2) ^ s.re := Real.rpow_nonneg (by linarith) _
    calc (4 * Real.exp 2) * (|s.im| + 2) ^ s.re * Real.exp (-(Real.pi / 2) * |s.im|)
        ≤ (36 * Real.exp 2) * (|s.im| + 2) ^ s.re
            * Real.exp (-(Real.pi / 2) * |s.im|) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hpow) hexpnn
          linarith [this]
      _ = _ := rfl
  · rcases le_or_gt 0 s.re with h0 | h0
    · -- `0 ≤ Re s < 1/4`: `ψ`-free shift `Γ(s) = Γ(s+1)/s`.
      have hs0 : s ≠ 0 := by
        intro h
        rw [h] at ht
        simp at ht
        linarith
      have hshift : Complex.Gamma s = Complex.Gamma (s + 1) / s := by
        rw [Complex.Gamma_add_one s hs0]
        field_simp
      have hbound : ‖Complex.Gamma (s + 1)‖
          ≤ (4 * Real.exp 2) * (|s.im| + 2) ^ (s.re + 1)
            * Real.exp (-(Real.pi / 2) * |s.im|) := by
        have h := norm_Gamma_le_sharp_decay_rpow (s := s + 1)
          (by rw [Complex.add_re]; norm_num; linarith)
          (by rw [Complex.add_re]; norm_num; linarith)
        rwa [show (s + 1).im = s.im by simp] at h
      have hnorm1 : (1 : ℝ) ≤ ‖s‖ := le_trans ht (Complex.abs_im_le_norm s)
      have hsplit : (|s.im| + 2) ^ (s.re + 1) = (|s.im| + 2) ^ s.re * (|s.im| + 2) := by
        rw [Real.rpow_add_one (by linarith : (|s.im| + 2) ≠ 0)]
      rw [hshift, norm_div]
      calc ‖Complex.Gamma (s + 1)‖ / ‖s‖
          ≤ ‖Complex.Gamma (s + 1)‖ / |s.im| :=
            div_le_div_of_nonneg_left (norm_nonneg _) hupos (Complex.abs_im_le_norm s)
        _ ≤ ((4 * Real.exp 2) * (|s.im| + 2) ^ (s.re + 1)
              * Real.exp (-(Real.pi / 2) * |s.im|)) / |s.im| :=
            div_le_div_of_nonneg_right hbound hupos.le
        _ = 4 * Real.exp 2 * (|s.im| + 2) ^ s.re * ((|s.im| + 2) / |s.im|)
              * Real.exp (-(Real.pi / 2) * |s.im|) := by
            rw [hsplit]; field_simp
        _ ≤ 4 * Real.exp 2 * (|s.im| + 2) ^ s.re * 3
              * Real.exp (-(Real.pi / 2) * |s.im|) := by
            have hpow : (0 : ℝ) ≤ (|s.im| + 2) ^ s.re := Real.rpow_nonneg (by linarith) _
            have hfac : (0 : ℝ) ≤ 4 * Real.exp 2 * (|s.im| + 2) ^ s.re
                * Real.exp (-(Real.pi / 2) * |s.im|) := by positivity
            calc 4 * Real.exp 2 * (|s.im| + 2) ^ s.re * ((|s.im| + 2) / |s.im|)
                  * Real.exp (-(Real.pi / 2) * |s.im|)
                = (4 * Real.exp 2 * (|s.im| + 2) ^ s.re
                    * Real.exp (-(Real.pi / 2) * |s.im|)) * ((|s.im| + 2) / |s.im|) := by
                  ring
              _ ≤ (4 * Real.exp 2 * (|s.im| + 2) ^ s.re
                    * Real.exp (-(Real.pi / 2) * |s.im|)) * 3 :=
                  mul_le_mul_of_nonneg_left hratio hfac
              _ = 4 * Real.exp 2 * (|s.im| + 2) ^ s.re * 3
                    * Real.exp (-(Real.pi / 2) * |s.im|) := by ring
        _ ≤ 36 * Real.exp 2 * (|s.im| + 2) ^ s.re * Real.exp (-(Real.pi / 2) * |s.im|) := by
            have hpow : (0 : ℝ) ≤ (|s.im| + 2) ^ s.re := Real.rpow_nonneg (by linarith) _
            have hPE : (0 : ℝ) ≤ (|s.im| + 2) ^ s.re * Real.exp (-(Real.pi / 2) * |s.im|) :=
              mul_nonneg hpow hexpnn
            have he2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
            nlinarith [hPE, he2]
    · -- `-1 ≤ Re s < 0`: `Γ(s) = Γ(s+2)/((s+1)s)`.
      have hs0 : s ≠ 0 := by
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
          ≤ (4 * Real.exp 2) * (|s.im| + 2) ^ (s.re + 2)
            * Real.exp (-(Real.pi / 2) * |s.im|) := by
        have h := norm_Gamma_le_sharp_decay_rpow (s := s + 2)
          (by rw [Complex.add_re]; norm_num; linarith)
          (by rw [Complex.add_re]; norm_num; linarith)
        rwa [show (s + 2).im = s.im by simp] at h
      have hden : (|s.im| : ℝ) ^ 2 ≤ ‖s + 1‖ * ‖s‖ := by
        have h1' : |s.im| ≤ ‖s + 1‖ := by
          refine le_trans ?_ (Complex.abs_im_le_norm (s + 1))
          simp only [Complex.add_im, Complex.one_im, add_zero]
          exact le_rfl
        have h0' : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
        nlinarith [norm_nonneg (s + 1), norm_nonneg s, abs_nonneg s.im]
      have hsplit : (|s.im| + 2) ^ (s.re + 2)
          = (|s.im| + 2) ^ s.re * (|s.im| + 2) ^ 2 := by
        rw [show s.re + 2 = s.re + (2 : ℝ) by norm_num, Real.rpow_add (by linarith)]
        norm_num
      rw [hshift, norm_div, norm_mul]
      calc ‖Complex.Gamma (s + 2)‖ / (‖s + 1‖ * ‖s‖)
          ≤ ‖Complex.Gamma (s + 2)‖ / |s.im| ^ 2 :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
        _ ≤ ((4 * Real.exp 2) * (|s.im| + 2) ^ (s.re + 2)
              * Real.exp (-(Real.pi / 2) * |s.im|)) / |s.im| ^ 2 :=
            div_le_div_of_nonneg_right hbound (by positivity)
        _ = 4 * Real.exp 2 * (|s.im| + 2) ^ s.re * ((|s.im| + 2) / |s.im|) ^ 2
              * Real.exp (-(Real.pi / 2) * |s.im|) := by
            rw [hsplit]; field_simp
        _ ≤ 4 * Real.exp 2 * (|s.im| + 2) ^ s.re * 3 ^ 2
              * Real.exp (-(Real.pi / 2) * |s.im|) := by
            have hpow : (0 : ℝ) ≤ (|s.im| + 2) ^ s.re := Real.rpow_nonneg (by linarith) _
            have hfac : (0 : ℝ) ≤ 4 * Real.exp 2 * (|s.im| + 2) ^ s.re
                * Real.exp (-(Real.pi / 2) * |s.im|) := by positivity
            have hsq : ((|s.im| + 2) / |s.im|) ^ 2 ≤ 3 ^ 2 := by
              apply pow_le_pow_left₀ (by positivity)
              exact hratio
            calc 4 * Real.exp 2 * (|s.im| + 2) ^ s.re * ((|s.im| + 2) / |s.im|) ^ 2
                  * Real.exp (-(Real.pi / 2) * |s.im|)
                = (4 * Real.exp 2 * (|s.im| + 2) ^ s.re
                    * Real.exp (-(Real.pi / 2) * |s.im|)) * ((|s.im| + 2) / |s.im|) ^ 2 := by
                  ring
              _ ≤ (4 * Real.exp 2 * (|s.im| + 2) ^ s.re
                    * Real.exp (-(Real.pi / 2) * |s.im|)) * 3 ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq hfac
              _ = 4 * Real.exp 2 * (|s.im| + 2) ^ s.re * 3 ^ 2
                    * Real.exp (-(Real.pi / 2) * |s.im|) := by ring
        _ = 36 * Real.exp 2 * (|s.im| + 2) ^ s.re * Real.exp (-(Real.pi / 2) * |s.im|) := by
            ring

/-- **Γ upper bound with exponent `Re s` on `-1 ≤ Re s ≤ 9/4`:** the previous bound
extended past `2` by the shift `Γ(z) = (z-1)·Γ(z-1)`: the factor `‖z-1‖ ≤ |Im z|+2`
is exactly the extra power `(u+2)^{Re z - Re(z-1)}`. -/
theorem exists_norm_Gamma_le_rpow_exp' :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 9 / 4 → 1 ≤ |s.im| →
      ‖Complex.Gamma s‖
        ≤ C * (|s.im| + 2) ^ s.re * Real.exp (-(Real.pi / 2) * |s.im|) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_Gamma_le_rpow_exp
  refine ⟨C, hCpos, fun s h1 h2 ht => ?_⟩
  by_cases h2' : s.re ≤ 2
  · exact hC s h1 h2' ht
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
    have hnorm : ‖s - 1‖ ≤ (|s.im| + 2) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have h2' : |s.re - 1| ≤ 5 / 4 := by
        rw [abs_le]; constructor <;> linarith
      have heq : s - 1 = (((s.re - 1 : ℝ)) : ℂ) + ((s.im : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.re_add_im (s - 1)]
        simp
      rw [heq]
      have h3 := norm_add_le (((s.re - 1 : ℝ)) : ℂ) ((((s.im : ℝ)) : ℂ) * Complex.I)
      rw [Complex.norm_real, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at h3
      linarith [abs_nonneg s.im]
    have h' : ‖Complex.Gamma (s - 1)‖
        ≤ C * (|s.im| + 2) ^ (s.re - 1) * Real.exp (-(Real.pi / 2) * |s.im|) := by
      rw [show (s - 1).re = s.re - 1 by simp] at h
      rwa [show (s - 1).im = s.im by simp] at h
    have hnorm' : ‖s - 1‖ ≤ |s.im| + 2 := by
      simpa using hnorm
    calc ‖Complex.Gamma s‖ = ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖ := by rw [hshift, norm_mul]
      _ ≤ (|s.im| + 2)
            * (C * (|s.im| + 2) ^ (s.re - 1) * Real.exp (-(Real.pi / 2) * |s.im|)) :=
          mul_le_mul hnorm' h' (norm_nonneg _) (by linarith [abs_nonneg s.im])
      _ = C * (|s.im| + 2) ^ s.re * Real.exp (-(Real.pi / 2) * |s.im|) := by
          rw [show s.re = (s.re - 1) + 1 by ring,
            Real.rpow_add_one (by linarith [abs_nonneg s.im] : (|s.im| + 2) ≠ 0)]
          ring

/-! ## Part 4: the reflection lower bound with exponent `Re s - 1` -/

/-- **Γ lower bound with real exponent:** for `1/4 ≤ Re s ≤ 2` and `|Im s| ≥ 2`,
`(π/C)·(|Im s|+2)^{Re s - 1}·exp(-(π/2)|Im s|) ≤ ‖Γ(s)‖`, from Euler's reflection
formula, `‖sin(πs)‖ ≤ exp(π|Im s|)` and the exponent-`Re` upper bound at `1-s`. -/
theorem exists_norm_Gamma_ge_rpow_exp :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      c * (|s.im| + 2) ^ (s.re - 1) * Real.exp (-(Real.pi / 2) * |s.im|)
        ≤ ‖Complex.Gamma s‖ := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_Gamma_le_rpow_exp
  refine ⟨Real.pi / C, by positivity, fun s h1 h2 ht => ?_⟩
  have h1s1 : -1 ≤ (1 - s).re := by simp; linarith
  have h1s2 : (1 - s).re ≤ 2 := by simp; linarith
  have h1st : 1 ≤ |(1 - s).im| := by
    have h : (1 - s).im = -s.im := by simp
    rw [h, abs_neg]
    linarith
  have hΓ1 : ‖Complex.Gamma (1 - s)‖
      ≤ C * (|s.im| + 2) ^ (1 - s.re) * Real.exp (-(Real.pi / 2) * |s.im|) := by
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
        * (C * (|s.im| + 2) ^ (1 - s.re) * Real.exp (-(Real.pi / 2) * |s.im|)) :=
    mul_le_mul hsin hΓ1 hΓ1pos.le (Real.exp_pos _).le
  have hstep : Real.pi / (Real.exp (Real.pi * |s.im|)
      * (C * (|s.im| + 2) ^ (1 - s.re) * Real.exp (-(Real.pi / 2) * |s.im|)))
      ≤ ‖Complex.Gamma s‖ := by
    have h1 : Real.pi / (Real.exp (Real.pi * |s.im|)
        * (C * (|s.im| + 2) ^ (1 - s.re) * Real.exp (-(Real.pi / 2) * |s.im|)))
        ≤ Real.pi / (‖Complex.sin (Real.pi * s)‖ * ‖Complex.Gamma (1 - s)‖) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hsinpos hΓ1pos) hden
    have h2 : Real.pi / (‖Complex.sin (Real.pi * s)‖ * ‖Complex.Gamma (1 - s)‖)
        = ‖Complex.Gamma s‖ := by
      rw [← div_div, ← hnorm]
      field_simp
    exact h1.trans_eq h2
  refine hstep.trans_eq' ?_
  have hden2 : Real.exp (Real.pi * |s.im|)
      * (C * (|s.im| + 2) ^ (1 - s.re) * Real.exp (-(Real.pi / 2) * |s.im|))
      = C * (|s.im| + 2) ^ (1 - s.re) * Real.exp (Real.pi / 2 * |s.im|) := by
    have hexp : Real.exp (Real.pi * |s.im|) * Real.exp (-(Real.pi / 2) * |s.im|)
        = Real.exp (Real.pi / 2 * |s.im|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (Real.pi * |s.im|)
          * (C * (|s.im| + 2) ^ (1 - s.re) * Real.exp (-(Real.pi / 2) * |s.im|))
        = C * (|s.im| + 2) ^ (1 - s.re)
          * (Real.exp (Real.pi * |s.im|) * Real.exp (-(Real.pi / 2) * |s.im|)) := by ring
      _ = C * (|s.im| + 2) ^ (1 - s.re) * Real.exp (Real.pi / 2 * |s.im|) := by rw [hexp]
  rw [hden2]
  have hbase : (0 : ℝ) < |s.im| + 2 := by linarith [abs_nonneg s.im]
  have hpow : (|s.im| + 2) ^ (s.re - 1) = ((|s.im| + 2) ^ (1 - s.re))⁻¹ := by
    rw [show s.re - 1 = -(1 - s.re) by ring, Real.rpow_neg hbase.le]
  have hexp : Real.exp (-(Real.pi / 2) * |s.im|) = (Real.exp (Real.pi / 2 * |s.im|))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hpow, hexp]
  field_simp

/-! ## Part 5: the Cauchy derivative bound with exponent `Re s + 1/8` -/

/-- **Derivative bound for Γ with real exponent:** for `1/4 ≤ Re s ≤ 2`, `|Im s| ≥ 2`,
`‖Γ'(s)‖ ≤ C·(|Im s|+2)^{Re s + 1/8}·exp(-(π/2)|Im s|)`, by Cauchy's estimate on the
circle of radius `1/8` with `exists_norm_Gamma_le_rpow_exp` on the sphere. -/
theorem exists_norm_deriv_Gamma_le_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖deriv Complex.Gamma s‖
        ≤ C * (|s.im| + 2) ^ (s.re + 1 / 8) * Real.exp (-(Real.pi / 2) * |s.im|) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_Gamma_le_rpow_exp'
  refine ⟨8 * (C * (2 : ℝ) ^ ((17 : ℝ) / 8) * Real.exp (Real.pi / 16)), by positivity,
    fun s h1 h2 ht => ?_⟩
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
      ≤ (C * (2 : ℝ) ^ ((17 : ℝ) / 8) * Real.exp (Real.pi / 16)) * (|s.im| + 2) ^ (s.re + 1 / 8)
        * Real.exp (-(Real.pi / 2) * |s.im|) := by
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
    have hzre_low : -1 ≤ z.re := by
      have h := Complex.re_le_norm (s - z)
      rw [Complex.sub_re] at h
      have h' : ‖s - z‖ = 1 / 8 := by rw [norm_sub_rev]; exact hz
      linarith
    have hzre_up : z.re ≤ 9 / 4 := by
      have h := Complex.re_le_norm (z - s)
      rw [Complex.sub_re] at h
      linarith
    have hzre_nonneg : (0 : ℝ) ≤ z.re := by
      have h := Complex.re_le_norm (s - z)
      rw [Complex.sub_re] at h
      have h' : ‖s - z‖ = 1 / 8 := by rw [norm_sub_rev]; exact hz
      linarith
    have hzre_le : z.re ≤ s.re + 1 / 8 := by
      have h := Complex.re_le_norm (z - s)
      rw [Complex.sub_re] at h
      linarith
    have hzG := hC z hzre_low hzre_up hzt
    refine hzG.trans ?_
    -- exponent bookkeeping
    have hbase1 : (0 : ℝ) ≤ |z.im| + 2 := by linarith [abs_nonneg z.im]
    have hbase2 : (0 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
    have hpowA : (|z.im| + 2) ^ z.re ≤ (|s.im| + 1 / 8 + 2) ^ (s.re + 1 / 8) := by
      calc (|z.im| + 2) ^ z.re ≤ (|s.im| + 1 / 8 + 2) ^ z.re :=
            Real.rpow_le_rpow hbase1 (by linarith) hzre_nonneg
        _ ≤ (|s.im| + 1 / 8 + 2) ^ (s.re + 1 / 8) :=
            @Real.rpow_le_rpow_of_exponent_le (|s.im| + 1 / 8 + 2) z.re (s.re + 1 / 8)
              (by linarith) hzre_le
    have hpowB : (|s.im| + 1 / 8 + 2) ^ (s.re + 1 / 8)
        ≤ (2 : ℝ) ^ ((17 : ℝ) / 8) * (|s.im| + 2) ^ (s.re + 1 / 8) := by
      have hstep : (|s.im| + 1 / 8 + 2) ^ (s.re + 1 / 8)
          ≤ ((2 : ℝ) * (|s.im| + 2)) ^ (s.re + 1 / 8) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have hstep' : (|s.im| + 1 / 8 + 2) ^ (s.re + 1 / 8)
          ≤ (2 : ℝ) ^ (s.re + 1 / 8) * (|s.im| + 2) ^ (s.re + 1 / 8) := by
        rwa [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hbase2] at hstep
      have h2exp : (2 : ℝ) ^ (s.re + 1 / 8) ≤ (2 : ℝ) ^ ((17 : ℝ) / 8) :=
        @Real.rpow_le_rpow_of_exponent_le (2 : ℝ) (s.re + 1 / 8) (17 / 8)
          (by norm_num) (by linarith)
      have hpos : (0 : ℝ) ≤ (|s.im| + 2) ^ (s.re + 1 / 8) := Real.rpow_nonneg hbase2 _
      exact hstep'.trans (mul_le_mul_of_nonneg_right h2exp hpos)
    have hexpB : Real.exp (-(Real.pi / 2) * |z.im|)
        ≤ Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (Real.pi / 16) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [him_ge, Real.pi_pos]
    have hAB : (|z.im| + 2) ^ z.re * Real.exp (-(Real.pi / 2) * |z.im|)
        ≤ ((2 : ℝ) ^ ((17 : ℝ) / 8) * (|s.im| + 2) ^ (s.re + 1 / 8))
          * (Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (Real.pi / 16)) :=
      mul_le_mul (hpowA.trans hpowB) hexpB (Real.exp_pos _).le (by positivity)
    calc C * (|z.im| + 2) ^ z.re * Real.exp (-(Real.pi / 2) * |z.im|)
        = C * ((|z.im| + 2) ^ z.re * Real.exp (-(Real.pi / 2) * |z.im|)) := by ring
      _ ≤ C * (((2 : ℝ) ^ ((17 : ℝ) / 8) * (|s.im| + 2) ^ (s.re + 1 / 8))
            * (Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (Real.pi / 16))) :=
          mul_le_mul_of_nonneg_left hAB hCpos.le
      _ = (C * (2 : ℝ) ^ ((17 : ℝ) / 8) * Real.exp (Real.pi / 16))
            * (|s.im| + 2) ^ (s.re + 1 / 8) * Real.exp (-(Real.pi / 2) * |s.im|) := by ring
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := Complex.Gamma)
    (c := s) (R := 1 / 8) (C := C * (2 : ℝ) ^ ((17 : ℝ) / 8) * Real.exp (Real.pi / 16)
      * (|s.im| + 2) ^ (s.re + 1 / 8) * Real.exp (-(Real.pi / 2) * |s.im|)) hR hd hCbound
  calc ‖deriv Complex.Gamma s‖
      ≤ (C * (2 : ℝ) ^ ((17 : ℝ) / 8) * Real.exp (Real.pi / 16)
          * (|s.im| + 2) ^ (s.re + 1 / 8) * Real.exp (-(Real.pi / 2) * |s.im|)) / (1 / 8) := h
    _ = 8 * (C * (2 : ℝ) ^ ((17 : ℝ) / 8) * Real.exp (Real.pi / 16))
          * (|s.im| + 2) ^ (s.re + 1 / 8) * Real.exp (-(Real.pi / 2) * |s.im|) := by
        field_simp

/-! ## Part 6: the digamma bound with exponent `9/8` -/

/-- **Digamma bound, exponent `9/8`:** for `1/4 ≤ Re s ≤ 2` and `|Im s| ≥ 2`,
`‖Γ'/Γ s‖ ≤ C·(|Im s|+2)^{9/8}`. The exponents cancel: the derivative bound has
exponent `Re s + 1/8` and the reflection lower bound `Re s - 1`. -/
theorem exists_norm_digamma_le_poly185 :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖Complex.digamma s‖ ≤ C * (|s.im| + 2) ^ ((9 : ℝ) / 8) := by
  obtain ⟨A, hApos, hA⟩ := exists_norm_deriv_Gamma_le_rpow
  obtain ⟨c, hcpos, hc⟩ := exists_norm_Gamma_ge_rpow_exp
  refine ⟨A / c, by positivity, fun s h1 h2 ht => ?_⟩
  have hΓ0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hΓpos : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr hΓ0
  rw [Complex.digamma_def, logDeriv_apply, norm_div]
  have hbase : (0 : ℝ) < |s.im| + 2 := by linarith [abs_nonneg s.im]
  have hdenpos : (0 : ℝ) < c * (|s.im| + 2) ^ (s.re - 1) * Real.exp (-(Real.pi / 2) * |s.im|) := by
    have := Real.rpow_pos_of_pos hbase (s.re - 1)
    positivity
  have hnumpos : (0 : ℝ) ≤ A * (|s.im| + 2) ^ (s.re + 1 / 8) * Real.exp (-(Real.pi / 2) * |s.im|) := by
    have := Real.rpow_pos_of_pos hbase (s.re + 1 / 8)
    positivity
  calc ‖deriv Complex.Gamma s‖ / ‖Complex.Gamma s‖
      ≤ (A * (|s.im| + 2) ^ (s.re + 1 / 8) * Real.exp (-(Real.pi / 2) * |s.im|))
          / ‖Complex.Gamma s‖ :=
        div_le_div_of_nonneg_right (hA s h1 h2 ht) hΓpos.le
    _ ≤ (A * (|s.im| + 2) ^ (s.re + 1 / 8) * Real.exp (-(Real.pi / 2) * |s.im|))
          / (c * (|s.im| + 2) ^ (s.re - 1) * Real.exp (-(Real.pi / 2) * |s.im|)) :=
        div_le_div_of_nonneg_left hnumpos hdenpos (hc s h1 h2 ht)
    _ = A / c * (|s.im| + 2) ^ ((9 : ℝ) / 8) := by
        have hE : Real.exp (-(Real.pi / 2) * |s.im|) ≠ 0 := (Real.exp_pos _).ne'
        have hQ : (|s.im| + 2) ^ (s.re - 1) ≠ 0 := (Real.rpow_pos_of_pos hbase _).ne'
        have hP : (|s.im| + 2) ^ (s.re + 1 / 8)
            = (|s.im| + 2) ^ (s.re - 1) * (|s.im| + 2) ^ ((9 : ℝ) / 8) := by
          rw [show s.re + 1 / 8 = (s.re - 1) + ((9 : ℝ) / 8) by ring]
          exact Real.rpow_add hbase (s.re - 1) ((9 : ℝ) / 8)
        rw [hP]
        field_simp

/-- **Digamma bound, exponent `9/8`, on `-1 ≤ Re s ≤ 2`:** extended from
`[1/4, 2]` by the recurrence `ψ(s) = ψ(s+2) - 1/(s+1) - 1/s`
(`Complex.digamma_apply_add_nat`); the shift terms are `≤ 1` since `|Im s| ≥ 2`. -/
theorem exists_norm_digamma_le_poly185_of_mem :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖Complex.digamma s‖ ≤ C * (|s.im| + 2) ^ ((9 : ℝ) / 8) := by
  obtain ⟨A, hApos, hA⟩ := exists_norm_digamma_le_poly185
  refine ⟨A + 2, by positivity, fun s h1 h2 ht => ?_⟩
  have hp1 : (1 : ℝ) ≤ (|s.im| + 2) ^ ((9 : ℝ) / 8) :=
    @Real.one_le_rpow (|s.im| + 2) ((9 : ℝ) / 8) (by linarith [abs_nonneg s.im]) (by norm_num)
  rcases le_or_gt (1 / 4) s.re with hq | hq
  · have h := hA s hq h2 ht
    calc ‖Complex.digamma s‖ ≤ A * (|s.im| + 2) ^ ((9 : ℝ) / 8) := h
      _ ≤ (A + 2) * (|s.im| + 2) ^ ((9 : ℝ) / 8) := by nlinarith
  · have hs : ∀ m : ℕ, s ≠ -(m : ℂ) := by
      intro m hm
      have him := congrArg Complex.im hm
      simp at him
      rw [him] at ht
      norm_num at ht
    rcases le_or_gt 0 s.re with h0 | h0
    · -- `0 ≤ Re s < 1/4`: `ψ s = ψ (s+1) - 1/s`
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
        _ ≤ A * (|s.im| + 2) ^ ((9 : ℝ) / 8) + 1 := by linarith
        _ ≤ (A + 2) * (|s.im| + 2) ^ ((9 : ℝ) / 8) := by nlinarith
    · -- `-1 ≤ Re s < 0`: `ψ s = ψ (s+2) - 1/(s+1) - 1/s`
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
        _ ≤ A * (|s.im| + 2) ^ ((9 : ℝ) / 8) + 1 + 1 := by linarith
        _ ≤ (A + 2) * (|s.im| + 2) ^ ((9 : ℝ) / 8) := by nlinarith

/-- **Constant bound on the bounded-height range `2 ≤ |Im s| ≤ 3`:**
`‖ψ(s)‖ ≤ C` for `-1 ≤ Re s ≤ 2`, from the exponent-`9/8` bound and
`|Im s| + 2 ≤ 5`.

Note: without the lower bound `2 ≤ |Im s|` the statement is false, since `ψ`
has a pole at `0` (and `-1`): `ψ(ε) = ψ(1+ε) - 1/ε → ∞` as `ε → 0⁺`, while
`ε ≠ -m` for every `m : ℕ`. -/
theorem exists_norm_digamma_le_const_of_im_le185 :
    ∃ C : ℝ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| → |s.im| ≤ 3 →
      ‖Complex.digamma s‖ ≤ C := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_digamma_le_poly185_of_mem
  refine ⟨C * 5 ^ ((9 : ℝ) / 8), fun s h1 h2 h3 h4 => ?_⟩
  refine (hC s h1 h2 h3).trans ?_
  apply mul_le_mul_of_nonneg_left _ hCpos.le
  exact @Real.rpow_le_rpow (|s.im| + 2) 5 ((9 : ℝ) / 8) (by positivity) (by linarith) (by norm_num)

end ProofGen.Erdos479
