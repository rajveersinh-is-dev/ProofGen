module

public import ProofGen.Erdos479.Phase185DigammaLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Erdős Problem 479: Phase 202 — interval-arithmetic probe: explicit lower bounds

**Gate outcome (read first): tier (B).** No general interval arithmetic exists in
Mathlib (inventory below), so no *validated-numerics* zero-free result is claimed.
What is proved here are two explicit, rigorous lower bounds that are the
analytic ingredients of the compact-strip route to `ζ(s) ≠ 0`:

* `norm_Gamma_quarter_add_mul_I_ge202`:
  `1/3000 ≤ ‖Γ(1/4 + t·I)‖` for every `|t| ≤ 2` (the whole compact strip on the
  vertical line `Re s = 1/4`, which is the Γ factor of `Ξ(s)` at `s = 1/2 + it`
  since `Γ(s/2)` with `Re s = 1/2` has argument `1/4 + (t/2)·I`);
* `norm_Gamma_quarter_add_half_mul_I_ge202`: the same statement in the requested
  parametrization `1/4 + y·I/2`, `|y| ≤ 2`;
* `norm_one_sub_two_cpow_ge202`: `1/100 ≤ ‖1 - 2^(1-s)‖` for `|Im s| ≤ 2` and
  `‖s - 1‖ ≥ 1/4` (the Euler-factor denominator of the eta identity
  `η(s) = (1 - 2^(1-s))·ζ(s)`);
* `exists_norm_one_sub_two_cpow_ge202`: the existential form of the same.

The constants are deliberately crude; the point is that they are *explicit and
rigorous*, obtained from Mathlib's existing `Real.exp_*_d9`, `Real.log_two_*_d9`,
`Real.pi_*` bounds and Phase 185's Γ decay bound, not from numerical sampling.
The requested constant `1/10` for the Γ bound is *not* reached (the crude
reflection estimate gives `1/3000`); reaching a constant of that size would need
much sharper certified upper bounds for `‖Γ(3/4 - it)‖` and `‖sin(πs)‖`, i.e.
exactly the validated numerics Mathlib does not provide.

## Mathlib inventory (searched under `.lake/packages/mathlib/Mathlib`)

* **Interval arithmetic: EMPTY.** There is no `IntervalArithmetic`, `Ival`, or
  verified interval/ball-arithmetic library. `Mathlib/Order/Interval/Basic.lean`
  defines the order-theoretic `NonemptyInterval`/`Interval` (sets of the form
  `[a, b]`), and `Mathlib/Tactic/Inclusion/Extension/IntervalInt/` +
  `IntervalDyadicReal/` are internal machinery of the `inclusion` tactic
  (`Inclusion.IntervalDyadicReal.exp`, `.../Exp.lean:129`, computes an interval
  enclosure of `exp` for tactic use); none of this is a public API for
  certificate-style analytic estimates.
* **Ball arithmetic: EMPTY.** `Ball` occurs only as metric `ball`/`closedBall`
  (`Mathlib/Topology/MetricSpace/Pseudo/Defs.lean:420`,
  `Mathlib/Analysis/Normed/Module/Seminorm/Basic.lean:609`), not as rounded
  ball arithmetic. `ULift` (`Mathlib/Data/ULift.lean`) is universe lifting.
* **Rigorous transcendental bounds: PRESENT but hard-coded.**
  `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`, `Real.exp_neg_one_gt_d9`,
  `Real.exp_neg_one_lt_d9`, `Real.log_two_gt_d9`, `Real.log_two_lt_d9`,
  `Real.log_three_*`, `Real.log_five_*`
  (`Mathlib/Analysis/Complex/ExponentialBounds.lean`);
  `Real.pi_gt_three`, `Real.pi_lt_four`, `Real.pi_gt_d2` … `Real.pi_lt_d20`
  (`Mathlib/Analysis/Real/Pi/Bounds.lean`);
  Taylor-remainder machinery `Real.exp_bound`, `Real.exp_bound'`,
  `Real.exp_approx_start/succ/end` (`Mathlib/Analysis/Complex/Exponential.lean`).
* **`norm_num` transcendental extension: EMPTY.** The only analysis-flavoured
  `norm_num` extension is `Mathlib/Tactic/NormNum/RealSqrt.lean`; `exp`, `log`,
  `π` and `rpow` have no `norm_num` support.
* **`Mathlib.Analysis.Interval`: does not exist** (no file of that name).

## What remains for full compact zero-freeness of `ζ`/`Ξ`

The Γ factor is handled here. The missing piece is a lower bound for `‖ζ(s)‖` on
the compact strip. The two available routes are both open:

1. **Eta route.** `η(s) = (1 - 2^(1-s))·ζ(s)` (`dirichletEta_eq`,
   `Phase153MiddleStrip.lean`), so `‖ζ‖ = ‖η‖ / ‖1 - 2^(1-s)‖`. The denominator
   is bounded here (`norm_one_sub_two_cpow_ge202`, away from `s = 1`); the hard
   part is a *lower* bound for `‖η‖`. The alternating series
   `∑ (-1)^(n-1) n^(-s)` gives only upper bounds (`norm_etaPartial_le`, Phase
   153), and no lower-bound machinery for `η` exists in the project or Mathlib.
2. **Rigorous numerics.** A certified computation (interval arithmetic) could
   prove `ζ(s) ≠ 0` on `|Im s| ≤ 2` directly, but Mathlib has no interval
   arithmetic (inventory above), so this would require importing or building a
   validated-computation library first.

For reference, the non-compact part already has a polynomial lower bound:
Phase 160 (`Phase160StripLower.lean`) proves `ζ(s) ≠ 0` with an explicit
`‖1/ζ‖` bound for `|Im s| ≥ 2`; its header (lines 15-17) explicitly leaves the
compact piece `|Im s| < 2` uncovered. No `sorry`/`admit`/`axiom`/`native_decide`
is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset Asymptotics
open scoped Topology

/-! ## Part 1: an explicit Γ lower bound on the compact strip -/

/-- **Γ lower bound on `Re s = 1/4`, `|Im s| ≤ 2`:** `1/3000 ≤ ‖Γ(1/4 + t·I)‖`.

From Euler's reflection formula `Γ(s)Γ(1-s) = π/sin(πs)`:
`‖Γ(s)‖ = π/(‖sin(πs)‖·‖Γ(1-s)‖)`, then `‖sin(πs)‖ ≤ exp(π|t|)` and Phase 185's
decay bound `‖Γ(1-s)‖ ≤ 4e²·(|t|+2)^(3/4)·exp(-(π/2)|t|)`. The product is at most
`4e²·3·exp(π) ≤ 36·3·81 = 8748`, and `π/8748 ≥ 3/8748 = 1/2916 ≥ 1/3000`. -/
theorem norm_Gamma_quarter_add_mul_I_ge202 (t : ℝ) (ht : |t| ≤ 2) :
    (1 / 3000 : ℝ) ≤ ‖Complex.Gamma ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * Complex.I with hs
  have hsim : s.im = t := by simp [hs]
  have hsre : s.re = 1 / 4 := by simp [hs]
  -- Nonvanishing of the three factors in the reflection formula.
  have hΓs : Complex.Gamma s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [hsre]; norm_num)
  have hΓ1s : Complex.Gamma (1 - s) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.sub_re, Complex.one_re, hsre]
    norm_num
  have hsin0 : Complex.sin (Real.pi * s) ≠ 0 := by
    intro hsin
    have hπ : (Real.pi : ℂ) / Complex.sin (Real.pi * s) = 0 := by rw [hsin]; simp
    rw [← Complex.Gamma_mul_Gamma_one_sub s] at hπ
    exact mul_ne_zero hΓs hΓ1s hπ
  have hsinpos : 0 < ‖Complex.sin (Real.pi * s)‖ := norm_pos_iff.mpr hsin0
  have hΓ1pos : 0 < ‖Complex.Gamma (1 - s)‖ := norm_pos_iff.mpr hΓ1s
  -- Exact value of `‖Γ s‖` from the reflection formula.
  have hnorm : ‖Complex.Gamma s‖
      = Real.pi / (‖Complex.sin (Real.pi * s)‖ * ‖Complex.Gamma (1 - s)‖) := by
    have h := congrArg norm (Complex.Gamma_mul_Gamma_one_sub s)
    rw [norm_mul, norm_div] at h
    rw [show ‖(Real.pi : ℂ)‖ = Real.pi by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]] at h
    rw [eq_div_iff (mul_ne_zero hsinpos.ne' hΓ1pos.ne')]
    calc ‖Complex.Gamma s‖ * (‖Complex.sin (Real.pi * s)‖ * ‖Complex.Gamma (1 - s)‖)
        = ‖Complex.Gamma s‖ * ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (Real.pi * s)‖ := by
          ring
      _ = Real.pi := by
          rw [h]
          exact div_mul_cancel₀ _ hsinpos.ne'
  -- Upper bound for `‖Γ(1-s)‖`.
  have him1 : (1 - s).im = -t := by simp [hsim]
  have hre1 : (1 - s).re = 3 / 4 := by
    rw [Complex.sub_re, Complex.one_re, hsre]
    norm_num
  have hupper : ‖Complex.Gamma (1 - s)‖
      ≤ 4 * Real.exp 2 * (|t| + 2) ^ (3 / 4 : ℝ) * Real.exp (-(Real.pi / 2) * |t|) := by
    have h := norm_Gamma_le_sharp_decay_rpow (s := 1 - s)
      (by rw [hre1]; norm_num) (by rw [hre1]; norm_num)
    rw [hre1, him1, abs_neg] at h
    exact h
  -- `(|t|+2)^(3/4) ≤ 4^(3/4) = 2√2 ≤ 3`.
  have hbase : (|t| + 2) ^ (3 / 4 : ℝ) ≤ 3 := by
    have h1 : |t| + 2 ≤ 4 := by linarith
    have h2 : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 := by
      have h64 : ((4 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      have hle : ((4 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ (3 : ℝ) ^ 4 := by
        rw [h64]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) hle
    calc (|t| + 2) ^ (3 / 4 : ℝ) ≤ (4 : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ ≤ 3 := h2
  -- `exp 2 ≤ 9`.
  have hexp2 : Real.exp 2 ≤ 9 := by
    have h := Real.exp_nat_mul (1 : ℝ) 2
    rw [show (2 : ℕ) * (1 : ℝ) = 2 by norm_num] at h
    rw [h]
    calc Real.exp 1 ^ 2 ≤ 3 ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
      _ = 9 := by norm_num
  -- `exp (π/2·|t|) ≤ 81`.
  have hexppi : Real.exp (Real.pi / 2 * |t|) ≤ 81 := by
    have hle : Real.pi / 2 * |t| ≤ 4 := by
      have := Real.pi_lt_four
      nlinarith [abs_nonneg t, ht]
    refine (Real.exp_le_exp.mpr hle).trans ?_
    have h := Real.exp_nat_mul (1 : ℝ) 4
    rw [show (4 : ℕ) * (1 : ℝ) = 4 by norm_num] at h
    rw [h]
    calc Real.exp 1 ^ 4 ≤ 3 ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
      _ = 81 := by norm_num
  -- Product bound.
  have hprod : ‖Complex.sin (Real.pi * s)‖ * ‖Complex.Gamma (1 - s)‖ ≤ 8748 := by
    have hsin : ‖Complex.sin (Real.pi * s)‖ ≤ Real.exp (Real.pi * |t|) := by
      have h := norm_sin_le_exp_abs_im (Real.pi * s)
      rwa [show (Real.pi * s).im = Real.pi * t by simp [hsim], abs_mul,
        abs_of_pos Real.pi_pos] at h
    -- absorb the decay factor into the exponential growth
    have hmul : ‖Complex.Gamma (1 - s)‖ * Real.exp (Real.pi / 2 * |t|)
        ≤ 4 * Real.exp 2 * (|t| + 2) ^ (3 / 4 : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hupper
        (Real.exp_pos (Real.pi / 2 * |t|)).le
      calc ‖Complex.Gamma (1 - s)‖ * Real.exp (Real.pi / 2 * |t|)
          ≤ (4 * Real.exp 2 * (|t| + 2) ^ (3 / 4 : ℝ)
              * Real.exp (-(Real.pi / 2) * |t|)) * Real.exp (Real.pi / 2 * |t|) := h
        _ = 4 * Real.exp 2 * (|t| + 2) ^ (3 / 4 : ℝ)
              * (Real.exp (-(Real.pi / 2) * |t|) * Real.exp (Real.pi / 2 * |t|)) := by ring
        _ = 4 * Real.exp 2 * (|t| + 2) ^ (3 / 4 : ℝ) := by
            rw [← Real.exp_add, show -(Real.pi / 2) * |t| + Real.pi / 2 * |t| = 0 by ring,
              Real.exp_zero, mul_one]
    have hBnn : (0 : ℝ) ≤ 4 * Real.exp 2 * (|t| + 2) ^ (3 / 4 : ℝ) := by positivity
    have h2 : Real.exp (Real.pi * |t|) * ‖Complex.Gamma (1 - s)‖
        ≤ 81 * (4 * Real.exp 2 * (|t| + 2) ^ (3 / 4 : ℝ)) := by
      rw [show Real.exp (Real.pi * |t|)
          = Real.exp (Real.pi / 2 * |t|) * Real.exp (Real.pi / 2 * |t|) by
        rw [← Real.exp_add]
        congr 1
        ring]
      calc Real.exp (Real.pi / 2 * |t|) * Real.exp (Real.pi / 2 * |t|)
            * ‖Complex.Gamma (1 - s)‖
          = Real.exp (Real.pi / 2 * |t|)
              * (‖Complex.Gamma (1 - s)‖ * Real.exp (Real.pi / 2 * |t|)) := by ring
        _ ≤ Real.exp (Real.pi / 2 * |t|)
              * (4 * Real.exp 2 * (|t| + 2) ^ (3 / 4 : ℝ)) := by
            gcongr
        _ ≤ 81 * (4 * Real.exp 2 * (|t| + 2) ^ (3 / 4 : ℝ)) := by
            gcongr
    calc ‖Complex.sin (Real.pi * s)‖ * ‖Complex.Gamma (1 - s)‖
        ≤ Real.exp (Real.pi * |t|) * ‖Complex.Gamma (1 - s)‖ :=
          mul_le_mul_of_nonneg_right hsin (norm_nonneg _)
      _ ≤ 81 * (4 * Real.exp 2 * (|t| + 2) ^ (3 / 4 : ℝ)) := h2
      _ ≤ 8748 := by
          nlinarith [hexp2, hbase, Real.exp_pos 2,
            Real.rpow_nonneg (by linarith [abs_nonneg t] : (0 : ℝ) ≤ |t| + 2) (3 / 4 : ℝ)]
  -- Assemble.
  calc (1 / 3000 : ℝ) ≤ Real.pi / 8748 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8748)]
        nlinarith [Real.pi_gt_three]
    _ ≤ Real.pi / (‖Complex.sin (Real.pi * s)‖ * ‖Complex.Gamma (1 - s)‖) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hsinpos hΓ1pos) hprod
    _ = ‖Complex.Gamma s‖ := hnorm.symm

/-- **Γ lower bound, requested parametrization:** for `|y| ≤ 2`,
`1/3000 ≤ ‖Γ(1/4 + y·I/2)‖`. Immediate from
`norm_Gamma_quarter_add_mul_I_ge202` at `t = y/2`. -/
theorem norm_Gamma_quarter_add_half_mul_I_ge202 (y : ℝ) (hy : |y| ≤ 2) :
    (1 / 3000 : ℝ) ≤ ‖Complex.Gamma ((1 / 4 : ℂ) + (y : ℂ) * Complex.I / 2)‖ := by
  have h := norm_Gamma_quarter_add_mul_I_ge202 (y / 2) (by
    rw [abs_div]
    norm_num
    linarith)
  convert h using 2
  push_cast
  ring_nf

/-- **Lower bound for `1 - 2^(1-s)` on the compact strip, away from `s = 1`:**
for `|Im s| ≤ 2` and `‖s - 1‖ ≥ 1/4`, `1/100 ≤ ‖1 - 2^(1-s)‖`.

Write `2^(1-s) = exp(a + b·I)` with `a = log 2·(1 - Re s)`,
`b = -log 2·Im s`, so `‖2^(1-s)‖ = exp a` and
`2^(1-s) = exp a·(cos b + sin b·I)`. Two lower bounds follow:
`‖1 - w‖ ≥ |1 - ‖w‖| = |1 - exp a|` and `‖1 - w‖ ≥ |Im w| = exp a·|sin b|`.
If `|b| ≥ log 2/8`, either `a ≥ -1` gives
`exp a·|sin b| ≥ (1/3)·(|b|/2) ≥ 1/100` (using `sin x ≥ x - x³/6 ≥ x/2`
for `0 ≤ x ≤ 3/2`), or `a < -1` gives `|1 - exp a| ≥ 1/2`. If `|b| < log 2/8`,
then `|Im s| < 1/8`, hence `|Re s - 1| ≥ 1/8` from `‖s-1‖ ≥ 1/4`, so
`|a| ≥ log 2/8`, and `|1 - exp a| ≥ 1/100` in all three ranges of `a`
(`a ≥ 0`, `-1 ≤ a < 0`, `a < -1`). -/
theorem norm_one_sub_two_cpow_ge202 (s : ℂ) (him : |s.im| ≤ 2)
    (hdist : 1 / 4 ≤ ‖s - 1‖) :
    (1 / 100 : ℝ) ≤ ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
  -- `2 ^ (1-s) = exp ((log 2) * (1-s))`
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    have h := Complex.ofReal_log (x := (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at h
    exact h.symm
  have hw : (2 : ℂ) ^ (1 - s) = Complex.exp ((Real.log 2 : ℂ) * (1 - s)) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), hlog2]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- real and imaginary parts of the exponent
  set a : ℝ := Real.log 2 * (1 - s.re) with ha
  set b : ℝ := -(Real.log 2 * s.im) with hb
  have hs_decomp : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
  have hz_eq : (Real.log 2 : ℂ) * (1 - s) = (a : ℂ) + (b : ℂ) * Complex.I := by
    conv_lhs => rw [hs_decomp]
    rw [ha, hb]
    push_cast
    ring
  have hw_eq : (2 : ℂ) ^ (1 - s)
      = (Real.exp a : ℂ) * (Real.cos b + Real.sin b * Complex.I) := by
    rw [hw, hz_eq, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
  have hw_split : (Real.exp a : ℂ) * (Real.cos b + Real.sin b * Complex.I)
      = (Real.exp a * Real.cos b : ℂ) + (Real.exp a * Real.sin b : ℂ) * Complex.I := by
    push_cast
    ring
  have habs : |b| = Real.log 2 * |s.im| := by
    rw [hb, abs_neg, abs_mul, abs_of_pos hlog2pos]
  have hb_le : |b| ≤ 2 * Real.log 2 := by
    rw [habs]
    nlinarith [abs_nonneg (s.im), him]
  have hb_le' : |b| ≤ 3 / 2 := by
    have := Real.log_two_lt_d9
    nlinarith
  -- `|sin b| ≥ |b|/2` on `|b| ≤ 3/2`
  have hsin_ge : |b| / 2 ≤ |Real.sin b| := by
    by_cases hb0 : 0 ≤ b
    · have hb_abs : |b| = b := abs_of_nonneg hb0
      rw [hb_abs]
      have h1 : b - b ^ 3 / 6 ≤ Real.sin b := Real.sin_ge_sub_cube hb0
      have h2 : b / 2 ≤ b - b ^ 3 / 6 := by nlinarith [hb0, hb_le', sq_nonneg b]
      have h3 : 0 ≤ Real.sin b := by linarith
      rw [abs_of_nonneg h3]
      linarith
    · have hb0' : b < 0 := not_le.mp hb0
      have hb_abs : |b| = -b := abs_of_neg hb0'
      rw [hb_abs]
      have hc0 : 0 ≤ -b := by linarith
      have h1 : -b - (-b) ^ 3 / 6 ≤ Real.sin (-b) := Real.sin_ge_sub_cube hc0
      rw [Real.sin_neg] at h1
      have h2 : (-b) / 2 ≤ -b - (-b) ^ 3 / 6 := by
        nlinarith [hc0, hb_le', sq_nonneg (-b)]
      have h3 : Real.sin b ≤ 0 := by linarith
      rw [abs_of_nonpos h3]
      linarith
  -- the two elementary lower bounds
  have h_im : Real.exp a * |Real.sin b| ≤ ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
    rw [hw_eq]
    have him' : (1 - (Real.exp a : ℂ) * (Real.cos b + Real.sin b * Complex.I)).im
        = -(Real.exp a * Real.sin b) := by
      rw [hw_split]
      simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
        add_zero, zero_add]
      ring
    calc Real.exp a * |Real.sin b|
        = |Real.exp a * Real.sin b| := by rw [abs_mul, abs_of_pos (Real.exp_pos a)]
      _ = |(1 - (Real.exp a : ℂ) * (Real.cos b + Real.sin b * Complex.I)).im| := by
          rw [him', abs_neg]
      _ ≤ ‖1 - (Real.exp a : ℂ) * (Real.cos b + Real.sin b * Complex.I)‖ :=
          Complex.abs_im_le_norm _
  have h_re : |1 - Real.exp a| ≤ ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
    rw [hw_eq]
    have h := abs_norm_sub_norm_le (1 : ℂ)
      ((Real.exp a : ℂ) * (Real.cos b + Real.sin b * Complex.I))
    have hnorm : ‖(Real.exp a : ℂ) * (Real.cos b + Real.sin b * Complex.I)‖
        = Real.exp a := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos a)]
      have hone : ‖((Real.cos b + Real.sin b * Complex.I) : ℂ)‖ = 1 := by
        rw [← Complex.exp_ofReal_mul_I b, Complex.norm_exp_ofReal_mul_I]
      rw [hone, mul_one]
    rwa [norm_one, hnorm] at h
  -- case analysis
  by_cases hbc : Real.log 2 / 8 ≤ |b|
  · -- `|b| ≥ log 2 / 8`
    by_cases ha1 : (-1 : ℝ) ≤ a
    · -- `a ≥ -1`: exponential growth dominates
      have hexp_a : (1 / 3 : ℝ) ≤ Real.exp a := by
        have h1 : Real.exp (-1) ≤ Real.exp a := Real.exp_le_exp.mpr ha1
        have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          have := Real.exp_neg_one_gt_d9
          norm_num at this ⊢
          linarith
        linarith
      have hmain : (1 / 100 : ℝ) ≤ Real.exp a * |Real.sin b| := by
        have h1 : (1 / 3 : ℝ) * (|b| / 2) ≤ Real.exp a * |Real.sin b| :=
          mul_le_mul hexp_a hsin_ge (by positivity) (Real.exp_pos a).le
        have h2 : (1 / 100 : ℝ) ≤ (1 / 3 : ℝ) * (|b| / 2) := by
          have h3 : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
          nlinarith
        linarith
      linarith [h_im]
    · -- `a < -1`: `|1 - exp a| ≥ 1/2`
      have ha1' : a < -1 := not_le.mp ha1
      have hmain : (1 / 100 : ℝ) ≤ |1 - Real.exp a| := by
        have hexp_lt : Real.exp a < 1 / 2 := by
          have h1 : Real.exp a ≤ Real.exp (-1) := Real.exp_le_exp.mpr ha1'.le
          have h2 := Real.exp_neg_one_lt_half
          linarith
        rw [abs_of_pos (by linarith)]
        linarith
      linarith [h_re]
  · -- `|b| < log 2 / 8`
    have hbc' : |b| < Real.log 2 / 8 := not_le.mp hbc
    have ht_lt : |s.im| < 1 / 8 := by
      have h1 : Real.log 2 * |s.im| < Real.log 2 / 8 := by
        rw [← habs]
        exact hbc'
      nlinarith
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ (s.re - 1) ^ 2 + s.im ^ 2 := by
      have hnorm : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        ring
      rw [← hnorm]
      exact pow_le_pow_left₀ (by norm_num) hdist 2
    have hsigma : (1 / 8 : ℝ) ≤ |s.re - 1| := by
      have h2 : s.im ^ 2 < 1 / 64 := by
        have h3 : |s.im| < 1 / 8 := ht_lt
        nlinarith [abs_nonneg (s.im), sq_abs (s.im)]
      have h3 : (1 / 8 : ℝ) ^ 2 ≤ (s.re - 1) ^ 2 := by nlinarith
      nlinarith [abs_nonneg (s.re - 1), sq_abs (s.re - 1)]
    have ha_abs : Real.log 2 / 8 ≤ |a| := by
      rw [ha, abs_mul, abs_of_pos hlog2pos, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left hsigma hlog2pos.le
      linarith
    by_cases ha0 : 0 ≤ a
    · -- `a ≥ 0`: `exp a - 1 ≥ a`
      have hmain : (1 / 100 : ℝ) ≤ |1 - Real.exp a| := by
        have hexp1 : 1 ≤ Real.exp a := Real.one_le_exp ha0
        have h1 : a ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
        have h2 : (1 / 100 : ℝ) ≤ a := by
          have h3 : |a| = a := abs_of_nonneg ha0
          rw [h3] at ha_abs
          have := Real.log_two_gt_d9
          nlinarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      linarith [h_re]
    · have ha0' : a < 0 := not_le.mp ha0
      by_cases ha2 : (-1 : ℝ) ≤ a
      · -- `-1 ≤ a < 0`: `1 - exp a ≥ (-a)/2`
        have hmain : (1 / 100 : ℝ) ≤ |1 - Real.exp a| := by
          have hexp_lt1 : Real.exp a < 1 := Real.exp_lt_one_iff.mpr ha0'
          have hpos : 0 < 1 - Real.exp a := by linarith
          rw [abs_of_pos hpos]
          have hexp_le : Real.exp a ≤ 1 / (1 - a) := by
            rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 - a)]
            have h := Real.add_one_le_exp (-a)
            rw [Real.exp_neg] at h
            have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos a).le
            rw [mul_inv_cancel₀ (Real.exp_ne_zero a)] at hmul
            nlinarith [hmul]
          have h2 : (1 / 100 : ℝ) ≤ (-a) / 2 := by
            have h3 : |a| = -a := abs_of_neg ha0'
            rw [h3] at ha_abs
            have := Real.log_two_gt_d9
            nlinarith
          have h3 : (-a) / 2 ≤ 1 - 1 / (1 - a) := by
            have h4 : 1 - 1 / (1 - a) = (-a) / (1 - a) := by
              rw [one_sub_div (by linarith : (1 : ℝ) - a ≠ 0)]
              congr 1
              ring
            rw [h4]
            exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
          linarith
        linarith [h_re]
      · -- `a < -1`
        have ha2' : a < -1 := not_le.mp ha2
        have hmain : (1 / 100 : ℝ) ≤ |1 - Real.exp a| := by
          have hexp_lt : Real.exp a < 1 / 2 := by
            have h1 : Real.exp a ≤ Real.exp (-1) := Real.exp_le_exp.mpr ha2'.le
            have h2 := Real.exp_neg_one_lt_half
            linarith
          rw [abs_of_pos (by linarith)]
          linarith
        linarith [h_re]

/-- Existential form of `norm_one_sub_two_cpow_ge202`: there is an explicit
`c1 > 0` (namely `1/100`) with `c1 ≤ ‖1 - 2^(1-s)‖` on `|Im s| ≤ 2`,
`‖s - 1‖ ≥ 1/4`. -/
theorem exists_norm_one_sub_two_cpow_ge202 :
    ∃ c1 : ℝ, 0 < c1 ∧ ∀ s : ℂ, |s.im| ≤ 2 → 1 / 4 ≤ ‖s - 1‖ →
      c1 ≤ ‖1 - (2 : ℂ) ^ (1 - s)‖ :=
  ⟨1 / 100, by norm_num, norm_one_sub_two_cpow_ge202⟩

end ProofGen.Erdos479

