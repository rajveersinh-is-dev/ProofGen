module

public import ProofGen.Erdos479.Phase175PiPsi
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Erdős Problem 479: Phase 176 — completing the two-sided `π ↔ ψ` conversion

## What is proved

Phase 175 left two items open: the `√`-split additivity of
`∫_2^x dt / log²t` (and its `O(x/log²x)` consequence), and the two-sided
conversion `|π(X;q,a) − X/(φ(q) log X)| ≤ …` from the ψ-rate
`PsiAPDevBound175`.

1. **Split additivity** (`integral_log_sq_split176`): for `x ≥ 2`,
   `∫_2^x dt/log²t = ∫_2^{√x} dt/log²t + ∫_{√x}^x dt/log²t`, proved from
   `intervalIntegral.integral_add_adjacent_intervals` with explicit
   endpoints `a = 2`, `b = √x`, `c = x` after establishing the two
   interval-integrability facts by `ContinuousOn.intervalIntegrable`.
2. **Crude bound** (`integral_log_sq_le176`): for `x ≥ 2`,
   `∫_2^x dt/log²t ≤ 4x/log²x + 4√x`. The tail `∫_{√x}^x` is at most
   `(x−√x)/log²(√x) = 4(x−√x)/log²x`, and the head `∫_2^{√x}` is at most
   `(√x−2)/log²2 ≤ 4√x` (using `log 2 ≥ 1/2`).
3. **θ deviation** (`thetaAP_sub_div_totient_le176`, floor form
   `thetaAP_floor_sub_div_totient_le176`): from `|ψ(n) − n/φ| ≤ E` and
   `ψ = θ + ppCorr`, `ppCorr ≤ √n log n`, `0 ≤ ppCorr`, one gets
   `|θ(n) − n/φ| ≤ E + √n log n`.
4. **Two-sided conversion** (`piAP_sub_main_le176`): for `X ≥ 2`, `1 ≤ q`
   and `E` with `PsiAPDevBound175 X q a E`,
   `|π(X;q,a) − X/(φ(q) log X)| ≤ E/log X + E/log 2 + 4X/log²X + 11√X`.
   The proof uses the exact Abel identity of Phase 175, compares the Abel
   integral against `(1/φ)∫_2^X dt/log²t`, and bounds the deviation
   integrand by `(E + √t log t + 1)/(t log²t)`; the `√t log t` piece is
   `∫ dt/(√t log t) ≤ (2/log 2)√X`.

The constants are honest but not optimised: the `4X/log²X` comes from the
crude `√`-split bound, and `11√X` absorbs `9√X + 2` (the `√X` from the
`θ(X)/log X` term, `4√x` from the head of the split, `(2/log 2)√X ≤ 4√X`
from the deviation, and the `1/log 2 ≤ 2` constant).

## Honest limits

`APDevSmallHyp172` is **not** claimed: summing the per-level conversion
with the `ℓ⁻¹` weights of `apDev172` still produces `ℓ`-independent
residuals. Erdős 479 remains open.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped ArithmeticFunction Topology

/-! ## θ deviation from the ψ-rate -/

/-- **θ deviation (Phase 176):** if `|ψ(n;q,a) − n/φ(q)| ≤ E` for all
`n ∈ [1,X]`, then for such `n`,
`|θ(n;q,a) − n/φ(q)| ≤ E + √n log n`. -/
theorem thetaAP_sub_div_totient_le176 {X q a : ℕ} {E : ℝ}
    (hE : PsiAPDevBound175 X q a E) {n : ℕ} (hn : n ∈ Finset.Icc 1 X) :
    |thetaAP n q a - (n : ℝ) / (q.totient : ℝ)| ≤ E + Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hψ := hE n hn
  have hpp := ppCorr175_le_sqrt_mul_log n q a
  have hpp0 := ppCorr175_nonneg n q a
  have hθψ := psiAP_eq_thetaAP_add_ppCorr175 n q a
  have htri : |thetaAP n q a - (n : ℝ) / (q.totient : ℝ)|
      ≤ |psiAP n q a - (n : ℝ) / (q.totient : ℝ)| + ppCorr175 n q a := by
    have heq : thetaAP n q a - (n : ℝ) / (q.totient : ℝ)
        = (psiAP n q a - (n : ℝ) / (q.totient : ℝ)) - ppCorr175 n q a := by
      rw [hθψ]
      ring
    rw [heq]
    have h := abs_add_le ((psiAP n q a - (n : ℝ) / (q.totient : ℝ)))
      (-(ppCorr175 n q a))
    rw [abs_neg, abs_of_nonneg hpp0] at h
    simpa only [sub_eq_add_neg] using h
  linarith

/-- **θ deviation, floor form (Phase 176):** for `2 ≤ t ≤ X`,
`|θ(⌊t⌋;q,a) − t/φ(q)| ≤ E + √t log t + 1`, using `|⌊t⌋ − t| ≤ 1` and
`φ(q) ≥ 1`. -/
theorem thetaAP_floor_sub_div_totient_le176 {X q a : ℕ} {E : ℝ}
    (hE : PsiAPDevBound175 X q a E) (hq : 1 ≤ q) {t : ℝ}
    (ht : t ∈ Set.Icc (2 : ℝ) (X : ℝ)) :
    |thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)| ≤ E + Real.sqrt t * Real.log t + 1 := by
  have ht2 : (2 : ℝ) ≤ t := ht.1
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hfl1 : 1 ≤ ⌊t⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hflX : ⌊t⌋₊ ≤ X := by
    have h := Nat.floor_le ht0
    exact_mod_cast le_trans h ht.2
  have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hφ0 : (0 : ℝ) < (q.totient : ℝ) := by linarith
  have hθ := thetaAP_sub_div_totient_le176 hE (Finset.mem_Icc.mpr ⟨hfl1, hflX⟩)
  -- `√⌊t⌋ log⌊t⌋ ≤ √t log t`
  have hfloor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hlog_le : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := Real.log_le_log (by positivity) hfloor_le
  have hlog0 : 0 ≤ Real.log (⌊t⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hfl1)
  have hsqrt_le : Real.sqrt (⌊t⌋₊ : ℝ) ≤ Real.sqrt t := Real.sqrt_le_sqrt hfloor_le
  have hprod : Real.sqrt (⌊t⌋₊ : ℝ) * Real.log (⌊t⌋₊ : ℝ) ≤ Real.sqrt t * Real.log t :=
    mul_le_mul hsqrt_le hlog_le hlog0 (Real.sqrt_nonneg t)
  -- `|⌊t⌋/φ − t/φ| ≤ 1`
  have hfl_abs : |(⌊t⌋₊ : ℝ) - t| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [hfloor_le]
    · have := Nat.lt_floor_add_one t
      linarith
  have hflt : |(⌊t⌋₊ : ℝ) / (q.totient : ℝ) - t / (q.totient : ℝ)| ≤ 1 := by
    rw [div_sub_div_same, abs_div, abs_of_pos hφ0, div_le_one hφ0]
    exact hfl_abs.trans hφ1
  have htri : |thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)|
      ≤ |thetaAP ⌊t⌋₊ q a - (⌊t⌋₊ : ℝ) / (q.totient : ℝ)|
        + |(⌊t⌋₊ : ℝ) / (q.totient : ℝ) - t / (q.totient : ℝ)| := by
    have heq : thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)
        = (thetaAP ⌊t⌋₊ q a - (⌊t⌋₊ : ℝ) / (q.totient : ℝ))
          + ((⌊t⌋₊ : ℝ) / (q.totient : ℝ) - t / (q.totient : ℝ)) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

/-! ## Integrability and the `√`-split of `∫_2^x dt/log²t` -/

/-- `1/log²t` is interval integrable on any interval whose endpoints are `> 1`. -/
theorem intervalIntegrable_log_sq_inv176 {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have h1 : (1 : ℝ) < t := lt_of_lt_of_le (lt_inf_iff.mpr ⟨ha, hb⟩) ht.1
  have htpos : (0 : ℝ) < t := by linarith
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith)
  exact ContinuousAt.continuousWithinAt <|
    ContinuousAt.div continuousAt_const ((Real.continuousAt_log htpos.ne').pow 2)
      (pow_ne_zero _ hlog)

/-- **`√`-split of `∫_2^x dt/log²t` (Phase 176):** for `x ≥ 2`,
`∫_2^x dt/log²t = ∫_2^{√x} dt/log²t + ∫_{√x}^x dt/log²t`, by
`integral_add_adjacent_intervals` with `a = 2`, `b = √x`, `c = x` after
establishing the two interval-integrability facts. -/
theorem integral_log_sq_split176 {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2
      = (∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2)
        + ∫ t in Real.sqrt x..x, 1 / (Real.log t) ^ 2 := by
  have hsqrt1 : (1 : ℝ) < Real.sqrt x := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    linarith
  have hab : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2) MeasureTheory.volume
      (2 : ℝ) (Real.sqrt x) := intervalIntegrable_log_sq_inv176 (by norm_num) hsqrt1
  have hbc : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2) MeasureTheory.volume
      (Real.sqrt x) x := intervalIntegrable_log_sq_inv176 hsqrt1 (by linarith)
  exact (intervalIntegral.integral_add_adjacent_intervals hab hbc).symm

/-- `1/(log 2)² ≤ 4`, from `log 2 ≥ 1/2`. -/
theorem inv_log_two_sq_le_four176 : 1 / (Real.log 2) ^ 2 ≤ 4 := by
  have h := log_two_ge_half175
  have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : (1 : ℝ) / 4 ≤ (Real.log 2) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Crude bound on `∫_2^x dt/log²t` (Phase 176):** for `x ≥ 2`,
`∫_2^x dt/log²t ≤ 4x/log²x + 4√x`. For `x ≥ 4` split at `√x` and use
`log²t ≥ log²2` on the head and `log²t ≥ log²(√x) = log²x/4` on the tail;
for `x ≤ 4`, `1/log²t ≤ 1/log²2 ≤ 4` directly. -/
theorem integral_log_sq_le176 {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 ≤ 4 * x / (Real.log x) ^ 2 + 4 * Real.sqrt x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt 4 x with hx4 | hx4
  · -- `x ≥ 4`: split at `√x`
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have hsqrt1 : (1 : ℝ) < Real.sqrt x := by linarith
    rw [integral_log_sq_split176 hx]
    have hhead : ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2 ≤ 4 * Real.sqrt x := by
      have hmono : ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2
          ≤ ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log 2) ^ 2 := by
        apply intervalIntegral.integral_mono_on hsqrt2
          (intervalIntegrable_log_sq_inv176 (by norm_num) hsqrt1) intervalIntegrable_const
        intro t ht
        have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
        have hpos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hlog2pos.le hlog 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have h4 := inv_log_two_sq_le_four176
      have hstep : (Real.sqrt x - 2) * (1 / (Real.log 2) ^ 2) ≤ (Real.sqrt x - 2) * 4 :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have hstep2 : (Real.sqrt x - 2) * 4 ≤ Real.sqrt x * 4 := by nlinarith
      linarith
    have htail : ∫ t in Real.sqrt x..x, 1 / (Real.log t) ^ 2
        ≤ 4 * x / (Real.log x) ^ 2 := by
      have hsqrtxpos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have hlogsqrtpos : (0 : ℝ) < Real.log (Real.sqrt x) := Real.log_pos (by linarith)
      have hsqrt_le : Real.sqrt x ≤ x :=
        Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
      have hmono : ∫ t in Real.sqrt x..x, 1 / (Real.log t) ^ 2
          ≤ ∫ t in Real.sqrt x..x, 1 / (Real.log (Real.sqrt x)) ^ 2 := by
        apply intervalIntegral.integral_mono_on hsqrt_le
          (intervalIntegrable_log_sq_inv176 hsqrt1 (by linarith)) intervalIntegrable_const
        intro t ht
        have hlog : Real.log (Real.sqrt x) ≤ Real.log t := Real.log_le_log hsqrtxpos ht.1
        have hpos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ hlogsqrtpos.le hlog 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlogsqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0
      rw [hlogsqrt] at hmono
      have heq : (x - Real.sqrt x) * (1 / (Real.log x / 2) ^ 2)
          = 4 * (x - Real.sqrt x) / (Real.log x) ^ 2 := by
        have hxpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
        field_simp
        ring
      rw [heq] at hmono
      have h4 : 4 * (x - Real.sqrt x) / (Real.log x) ^ 2 ≤ 4 * x / (Real.log x) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) (by positivity)
      linarith
    linarith
  · -- `2 ≤ x < 4`: direct bound
    have hx4' : x ≤ 4 := le_of_lt hx4
    have hlogxpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
    have hlogx_le_two : Real.log x ≤ 2 :=
      (Real.log_le_log (by linarith) hx4').trans log_four_le_two135
    have hlogx_sq_le : (Real.log x) ^ 2 ≤ 4 := by
      have := hlogxpos.le
      nlinarith
    have hmono : ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2
        ≤ ∫ t in (2 : ℝ)..x, 1 / (Real.log 2) ^ 2 := by
      apply intervalIntegral.integral_mono_on hx
        (intervalIntegrable_log_sq_inv176 (by norm_num) (by linarith)) intervalIntegrable_const
      intro t ht
      have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      have hpos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hlog2pos.le hlog 2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have h4 := inv_log_two_sq_le_four176
    have hx4div : x / 4 ≤ x / (Real.log x) ^ 2 :=
      div_le_div_of_nonneg_left hx0 (by positivity) hlogx_sq_le
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
    have h1 : (x - 2) * (1 / (Real.log 2) ^ 2) ≤ (x - 2) * 4 :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    have h3 : x ≤ 4 * x / (Real.log x) ^ 2 := by
      calc x = 4 * (x / 4) := by ring
        _ ≤ 4 * (x / (Real.log x) ^ 2) := mul_le_mul_of_nonneg_left hx4div (by norm_num)
        _ = 4 * x / (Real.log x) ^ 2 := by ring
    have h2 : (x - 2) * 4 ≤ 4 * x / (Real.log x) ^ 2 + 4 * Real.sqrt x := by
      nlinarith [hsqrt1, h3, hx4']
    linarith

/-! ## The `√t log t` integral -/

/-- **`∫_2^x √t log t /(t log²t) dt ≤ 4√x` (Phase 176):** the integrand is
`1/(√t log t) ≤ (1/log 2)·t^{-1/2}` on `[2,x]`, and
`∫_2^x t^{-1/2} dt = 2(√x − √2) ≤ 2√x`. -/
theorem integral_sqrt_mul_log_div_log_sq_le176 {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, Real.sqrt t * Real.log t / (t * (Real.log t) ^ 2) ≤ 4 * Real.sqrt x := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcongr : ∫ t in (2 : ℝ)..x, Real.sqrt t * Real.log t / (t * (Real.log t) ^ 2)
      = ∫ t in (2 : ℝ)..x, 1 / (Real.sqrt t * Real.log t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htpos.le
    field_simp
    nlinarith [hsq]
  have hleft : IntervalIntegrable (fun t : ℝ => 1 / (Real.sqrt t * Real.log t))
      MeasureTheory.volume (2 : ℝ) x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hsqrtpos : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr htpos
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    exact ContinuousAt.continuousWithinAt <|
      ContinuousAt.div continuousAt_const
        ((Real.continuous_sqrt.continuousAt).mul (Real.continuousAt_log htpos.ne'))
        (mul_ne_zero hsqrtpos.ne' hlog)
  have hright : IntervalIntegrable (fun t : ℝ => (1 / Real.log 2) * t ^ (-1 / 2 : ℝ))
      MeasureTheory.volume (2 : ℝ) x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt <|
      (Real.continuousAt_rpow_const t (-1 / 2) (Or.inl htpos.ne')).const_mul (1 / Real.log 2)
  have hmono : ∫ t in (2 : ℝ)..x, 1 / (Real.sqrt t * Real.log t)
      ≤ ∫ t in (2 : ℝ)..x, (1 / Real.log 2) * t ^ (-1 / 2 : ℝ) := by
    apply intervalIntegral.integral_mono_on hx hleft hright
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := ht.1
    have htpos : (0 : ℝ) < t := by linarith
    have hlog_le : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
    have hsqrtpos : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr htpos
    have hrpow : t ^ (-1 / 2 : ℝ) = 1 / Real.sqrt t := by
      rw [show (-1 / 2 : ℝ) = (1 / 2) * (-1) by norm_num, Real.rpow_mul htpos.le,
        Real.rpow_neg_one, Real.sqrt_eq_rpow, inv_eq_one_div]
    rw [hrpow]
    have h2 : 1 / (Real.sqrt t * Real.log t) ≤ 1 / (Real.log 2 * Real.sqrt t) :=
      one_div_le_one_div_of_le (by positivity) (by
        have h := mul_le_mul_of_nonneg_right hlog_le hsqrtpos.le
        rwa [mul_comm (Real.log t)] at h)
    have h3 : 1 / (Real.log 2 * Real.sqrt t) = 1 / Real.log 2 * (1 / Real.sqrt t) :=
      (one_div_mul_one_div _ _).symm
    linarith
  have hcongr_rpow : ∫ t in (2 : ℝ)..x, t ^ (-1 / 2 : ℝ)
      = ∫ t in (2 : ℝ)..x, 1 / Real.sqrt t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    show t ^ (-1 / 2 : ℝ) = 1 / Real.sqrt t
    rw [show (-1 / 2 : ℝ) = (1 / 2) * (-1) by norm_num, Real.rpow_mul htpos.le,
      Real.rpow_neg_one, Real.sqrt_eq_rpow, inv_eq_one_div]
  have hsqrt_int : ∫ t in (2 : ℝ)..x, 1 / Real.sqrt t = 2 * Real.sqrt x - 2 * Real.sqrt 2 := by
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) (1 / Real.sqrt t) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hsqrtpos : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr htpos
      have hd := (Real.hasDerivAt_sqrt htpos.ne').const_mul 2
      convert hd using 1
      field_simp
    have hint : IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt t) MeasureTheory.volume 2 x := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      exact ContinuousAt.continuousWithinAt <|
        ContinuousAt.div continuousAt_const Real.continuous_sqrt.continuousAt
          (Real.sqrt_pos.mpr htpos).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hrpow_int : ∫ t in (2 : ℝ)..x, t ^ (-1 / 2 : ℝ) = 2 * Real.sqrt x - 2 * Real.sqrt 2 := by
    rw [hcongr_rpow, hsqrt_int]
  have hrpow_le : ∫ t in (2 : ℝ)..x, t ^ (-1 / 2 : ℝ) ≤ 2 * Real.sqrt x := by
    rw [hrpow_int]
    have h := Real.sqrt_nonneg 2
    linarith
  calc ∫ t in (2 : ℝ)..x, Real.sqrt t * Real.log t / (t * (Real.log t) ^ 2)
      = ∫ t in (2 : ℝ)..x, 1 / (Real.sqrt t * Real.log t) := hcongr
    _ ≤ ∫ t in (2 : ℝ)..x, (1 / Real.log 2) * t ^ (-1 / 2 : ℝ) := hmono
    _ = (1 / Real.log 2) * ∫ t in (2 : ℝ)..x, t ^ (-1 / 2 : ℝ) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ (1 / Real.log 2) * (2 * Real.sqrt x) := by
        apply mul_le_mul_of_nonneg_left hrpow_le
        positivity
    _ ≤ 4 * Real.sqrt x := by
        have h := log_two_ge_half175
        have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        have hsp := Real.sqrt_nonneg x
        rw [div_mul_eq_mul_div]
        rw [div_le_iff₀ h2]
        nlinarith

/-! ## The deviation integral -/

/-- The Abel step function of `θ` is interval integrable on `[2,X]`
(Phase 175's `intervalIntegrable_abelStep175` plus
`sum_Icc_zero_thetaAP175`). -/
theorem intervalIntegrable_thetaAP_abel176 (X q a : ℕ) (hX : 2 ≤ X) :
    IntervalIntegrable (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
  have hfun : (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2))
      = fun t : ℝ => (∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
          (if k.Prime ∧ k ≡ a [MOD q] then Real.log (k : ℝ) else 0)) / (t * (Real.log t) ^ 2) := by
    funext t
    rw [sum_Icc_zero_thetaAP175]
  rw [hfun]
  exact intervalIntegrable_abelStep175 _ hX

/-- **Deviation integral bound (Phase 176):**
`|∫_2^X (θ(⌊t⌋) − t/φ)/(t log²t) dt| ≤ E/log 2 + 4√X + 2`. Pointwise
`|θ(⌊t⌋) − t/φ| ≤ E + √t log t + 1`; then
`∫ √t log t/(t log²t) ≤ 4√X` (`integral_sqrt_mul_log_div_log_sq_le176`)
and `∫ dt/(t log²t) ≤ 1/log 2` (Phase 175), with `1/log 2 ≤ 2`. -/
theorem integral_abel_dev_le176 {X q a : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) {E : ℝ}
    (hE : PsiAPDevBound175 X q a E) :
    |∫ t in (2 : ℝ)..(X : ℝ),
        (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|
      ≤ E / Real.log 2 + 4 * Real.sqrt (X : ℝ) + 2 := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hE0 : 0 ≤ E :=
    (abs_nonneg _).trans (hE 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hFint : IntervalIntegrable (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := intervalIntegrable_thetaAP_abel176 X q a hX
  have hHint : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
    intervalIntegrable_log_sq_inv176 (by norm_num) (by linarith : (1 : ℝ) < (X : ℝ))
  have hGint : IntervalIntegrable
      (fun t : ℝ => (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
    have hbase : IntervalIntegrable
        (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)
          - (1 / (q.totient : ℝ)) * (1 / (Real.log t) ^ 2))
        MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
      hFint.sub (hHint.const_mul _)
    refine (intervalIntegrable_congr ?_).mp hbase
    intro t ht
    rw [Set.uIoc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    field_simp
  have hGabs : IntervalIntegrable
      (fun t : ℝ => |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := hGint.abs
  have hmajint : IntervalIntegrable
      (fun t : ℝ => (E + Real.sqrt t * Real.log t + 1) / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero htpos.ne' (pow_ne_zero _ hlog)
    exact ContinuousAt.continuousWithinAt <|
      ContinuousAt.div (by
        exact (continuousAt_const.add
          (Real.continuous_sqrt.continuousAt.mul (Real.continuousAt_log htpos.ne'))).add
          continuousAt_const)
        (continuousAt_id.mul ((Real.continuousAt_log htpos.ne').pow 2)) hden
  have h1 : |∫ t in (2 : ℝ)..(X : ℝ),
        (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|
      ≤ ∫ t in (2 : ℝ)..(X : ℝ),
        |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)| :=
    intervalIntegral.abs_integral_le_integral_abs hX2
  have h2 : ∫ t in (2 : ℝ)..(X : ℝ),
        |(thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|
      ≤ ∫ t in (2 : ℝ)..(X : ℝ), (E + Real.sqrt t * Real.log t + 1) / (t * (Real.log t) ^ 2) := by
    apply intervalIntegral.integral_mono_on hX2 hGabs hmajint
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlogpos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
    have hdev := thetaAP_floor_sub_div_totient_le176 hE hq ht
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < t * (Real.log t) ^ 2)]
    exact div_le_div_of_nonneg_right hdev (by positivity)
  have hKint : IntervalIntegrable (fun t : ℝ => 1 / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero htpos.ne' (pow_ne_zero _ hlog)
    exact ContinuousAt.continuousWithinAt <|
      ContinuousAt.div continuousAt_const
        (continuousAt_id.mul ((Real.continuousAt_log htpos.ne').pow 2)) hden
  have hSint : IntervalIntegrable
      (fun t : ℝ => Real.sqrt t * Real.log t / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero htpos.ne' (pow_ne_zero _ hlog)
    exact ContinuousAt.continuousWithinAt <|
      ContinuousAt.div (Real.continuous_sqrt.continuousAt.mul (Real.continuousAt_log htpos.ne'))
        (continuousAt_id.mul ((Real.continuousAt_log htpos.ne').pow 2)) hden
  have h3 : ∫ t in (2 : ℝ)..(X : ℝ), (E + Real.sqrt t * Real.log t + 1) / (t * (Real.log t) ^ 2)
      = (E + 1) * (∫ t in (2 : ℝ)..(X : ℝ), 1 / (t * (Real.log t) ^ 2))
        + ∫ t in (2 : ℝ)..(X : ℝ), Real.sqrt t * Real.log t / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hX2] at ht
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
      field_simp
      ring
    · exact hKint.const_mul _
    · exact hSint
  have h4 : ∫ t in (2 : ℝ)..(X : ℝ), (E + Real.sqrt t * Real.log t + 1) / (t * (Real.log t) ^ 2)
      ≤ E / Real.log 2 + 4 * Real.sqrt (X : ℝ) + 2 := by
    rw [h3]
    have hK := integral_one_div_mul_log_sq_le175 hX2
    have hS := integral_sqrt_mul_log_div_log_sq_le176 hX2
    have hstep1 : (E + 1) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (t * (Real.log t) ^ 2)
        ≤ (E + 1) * (1 / Real.log 2) :=
      mul_le_mul_of_nonneg_left hK (by linarith)
    have hstep2 : (E + 1) * (1 / Real.log 2) = E / Real.log 2 + 1 / Real.log 2 := by ring
    have hstep3 : 1 / Real.log 2 ≤ 2 := by
      have h := log_two_ge_half175
      rw [div_le_iff₀ hlog2pos]
      linarith
    linarith
  linarith

/-! ## The two-sided conversion -/

/-- **Two-sided `π ↔ ψ` conversion (Phase 176):** if
`|ψ(n;q,a) − n/φ(q)| ≤ E` for all `n ≤ X`, `X ≥ 2` and `q ≥ 1`, then
`|π(X;q,a) − X/(φ(q) log X)| ≤ E/log X + E/log 2 + 4X/log²X + 11√X`.
This closes G3 of Phase 174's assessment in the two-sided form: the
`θ(X)/log X` term gives `E/log X + √X`, the Abel integral splits into the
deviation part (`integral_abel_dev_le176`) and the main part
`(1/φ)∫ dt/log²t ≤ 4X/log²X + 4√X` (`integral_log_sq_le176`). -/
theorem piAP_sub_main_le176 {X q a : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) {E : ℝ}
    (hE : PsiAPDevBound175 X q a E) :
    |(piAP X q a : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))| ≤
      E / Real.log (X : ℝ) + E / Real.log 2 + 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        + 11 * Real.sqrt (X : ℝ) := by
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hφ0 : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have habel := piAP_eq_thetaAP_div_log_add_integral175 (q := q) (a := a) hX
  -- the `θ(X)/log X` term
  have hθX : |thetaAP X q a - (X : ℝ) / (q.totient : ℝ)|
      ≤ E + Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    thetaAP_sub_div_totient_le176 hE (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hA : |thetaAP X q a / Real.log (X : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))|
      ≤ E / Real.log (X : ℝ) + Real.sqrt (X : ℝ) := by
    have hEq : thetaAP X q a / Real.log (X : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        = (thetaAP X q a - (X : ℝ) / (q.totient : ℝ)) / Real.log (X : ℝ) := by
      field_simp
    rw [hEq, abs_div, abs_of_pos hlogX]
    have hdiv := div_le_div_of_nonneg_right hθX hlogX.le
    have hEq2 : (E + Real.sqrt (X : ℝ) * Real.log (X : ℝ)) / Real.log (X : ℝ)
        = E / Real.log (X : ℝ) + Real.sqrt (X : ℝ) := by
      field_simp
    linarith
  -- integrability
  have hFint : IntervalIntegrable (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := intervalIntegrable_thetaAP_abel176 X q a hX
  have hHint : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2)
      MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
    intervalIntegrable_log_sq_inv176 (by norm_num) (by linarith : (1 : ℝ) < (X : ℝ))
  have hGint : IntervalIntegrable
      (fun t : ℝ => (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2))
      MeasureTheory.volume (2 : ℝ) (X : ℝ) := by
    have hbase : IntervalIntegrable
        (fun t : ℝ => thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)
          - (1 / (q.totient : ℝ)) * (1 / (Real.log t) ^ 2))
        MeasureTheory.volume (2 : ℝ) (X : ℝ) :=
      hFint.sub (hHint.const_mul _)
    refine (intervalIntegrable_congr ?_).mp hbase
    intro t ht
    rw [Set.uIoc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    field_simp
  -- the Abel integral against the main part
  have hsplit : ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)
      = (∫ t in (2 : ℝ)..(X : ℝ), (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2))
        + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hGint (hHint.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hX2] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos (by linarith [ht.1])
    field_simp
    ring
  have hHnonneg : 0 ≤ ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 :=
    intervalIntegral.integral_nonneg hX2 (fun t ht => by
      have hpos : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
      positivity)
  have hmain : (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2
      ≤ 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ) := by
    have h1 : 1 / (q.totient : ℝ) ≤ 1 := by
      rw [div_le_one hφ0]
      exact hφ1
    calc (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2
        ≤ 1 * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hHnonneg
      _ ≤ 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ) := by
          rw [one_mul]
          exact integral_log_sq_le176 hX2
  have hdev := integral_abel_dev_le176 hX hq hE
  -- combined bound on the Abel integral
  have hint : |∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)|
      ≤ E / Real.log 2 + 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 8 * Real.sqrt (X : ℝ) + 2 := by
    rw [hsplit]
    calc |(∫ t in (2 : ℝ)..(X : ℝ), (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2))
          + (1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2|
        ≤ |∫ t in (2 : ℝ)..(X : ℝ), (thetaAP ⌊t⌋₊ q a - t / (q.totient : ℝ)) / (t * (Real.log t) ^ 2)|
          + |(1 / (q.totient : ℝ)) * ∫ t in (2 : ℝ)..(X : ℝ), 1 / (Real.log t) ^ 2| :=
          abs_add_le _ _
      _ ≤ (E / Real.log 2 + 4 * Real.sqrt (X : ℝ) + 2)
          + (4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 4 * Real.sqrt (X : ℝ)) := by
          rw [abs_of_nonneg (mul_nonneg (by positivity) hHnonneg)]
          linarith
      _ = E / Real.log 2 + 4 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + 8 * Real.sqrt (X : ℝ) + 2 := by
          ring
  -- final assembly
  have hπ : |(piAP X q a : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))|
      ≤ |thetaAP X q a / Real.log (X : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))|
        + |∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2)| := by
    rw [habel]
    have hEq : (thetaAP X q a / Real.log (X : ℝ)
          + ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2))
          - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        = (thetaAP X q a / Real.log (X : ℝ) - (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ)))
          + ∫ t in (2 : ℝ)..(X : ℝ), thetaAP ⌊t⌋₊ q a / (t * (Real.log t) ^ 2) := by abel
    rw [hEq]
    exact abs_add_le _ _
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  linarith

end ProofGen.Erdos479
