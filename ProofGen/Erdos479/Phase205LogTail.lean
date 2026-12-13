module

public import ProofGen.Erdos479.Phase204Interval
public import ProofGen.Erdos479.Phase204EtaNumeric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Erdős 479: Phase 205 — logarithmic grid and the complex eta tail

This file proves three pieces of the validated-numerics programme for the
Dirichlet eta function on the strip `Re s ≥ 1/2`:

1. **Complex eta tail.** For `s` with `1/2 ≤ Re s` and `K ≥ 1`,
   `‖η(s) - ∑_{k<K} [(2k+1)^{-s} - (2k+2)^{-s}]‖ ≤ ‖s‖ (2K)^{-Re s} / Re s`.
   Each paired term is bounded by `‖s‖ (2k+1)^{-σ-1}` (Phase 203,
   `norm_eta_term_sub_le`), and the odd `p`-tail is compared with the
   telescoping series `(2(K+k))^{-σ} - (2(K+k)+1)^{-σ}` obtained from the
   secant bound `σ (a+1)^{-σ-1} ≤ a^{-σ} - (a+1)^{-σ}`.
2. **Complex power identity.** `n^{-(σ + it)} = n^{-σ} · exp(-(t log n) I)`
   for `n ≥ 1`, together with a rational box enclosure of the exponent pair
   `(-σ log n, -t log n)`.
3. **Logarithm grid.** For every `2 ≤ n ≤ 64` a rational interval of width
   `1/4` containing `Real.log n`, obtained from the validated `exp`
   inclusion of Phase 204 (`exp_mem_expRatAll` / the fixed-scale variant
   `exp_mem_expGrid205`).

No `sorry`/`admit`/`axiom`/`native_decide` is used in this file.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Finset MeasureTheory Filter
open scoped Topology Interval

noncomputable section

/-! ## 1. The complex eta tail -/

/-- For `0 < x ≤ y` and `e ≤ 0`, `y ^ e ≤ x ^ e`: negative powers are antitone. -/
theorem rpow_le_rpow_of_nonpos205 {x y e : ℝ} (hx : 0 < x) (hxy : x ≤ y) (he : e ≤ 0) :
    y ^ e ≤ x ^ e := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hinv : y⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hy hx).mpr hxy
  have h1 : y ^ e = (y⁻¹) ^ (-e) := by
    rw [Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv]
  have h2 : x ^ e = (x⁻¹) ^ (-e) := by
    rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
  rw [h1, h2]
  exact Real.rpow_le_rpow (by positivity) hinv (by linarith)

/-- Negative powers are antitone on `(0, ∞)`. -/
theorem antitoneOn_rpow_of_nonpos205 {e : ℝ} (he : e ≤ 0) :
    AntitoneOn (fun x : ℝ => x ^ e) (Set.Ioi 0) :=
  fun _ hx _ _ hxy => rpow_le_rpow_of_nonpos205 hx hxy he

/-- **Secant bound.** For `σ > 0` and `a > 0`,
`σ (a+1)^{-σ-1} ≤ a^{-σ} - (a+1)^{-σ}`; equivalently the average of
`x^{-σ-1}` over `[a, a+1]` is at least its value at the right endpoint. -/
theorem rpow_secant205 {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 < a) :
    σ * (a + 1) ^ (-σ - 1) ≤ a ^ (-σ) - (a + 1) ^ (-σ) := by
  have hab : a ≤ a + 1 := by linarith
  have hmem : (0 : ℝ) ∉ Set.uIcc a (a + 1) := by
    rw [Set.uIcc_of_le hab]
    exact fun h => (not_le.mpr ha) h.1
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (-σ - 1)) volume a (a + 1) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hmem)
  have hconst : IntervalIntegrable (fun _ : ℝ => (a + 1) ^ (-σ - 1)) volume a (a + 1) :=
    intervalIntegrable_const
  have hmono : ∫ x in a..(a + 1), (a + 1) ^ (-σ - 1) ≤ ∫ x in a..(a + 1), x ^ (-σ - 1) := by
    apply intervalIntegral.integral_mono_on hab hconst hint
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have hle : (a + 1)⁻¹ ≤ x⁻¹ := (inv_le_inv₀ (by linarith) hx0).mpr hx.2
    calc (a + 1) ^ (-σ - 1) = ((a + 1)⁻¹) ^ (σ + 1) := by
          rw [show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg (by linarith), Real.inv_rpow
            (by linarith)]
      _ ≤ (x⁻¹) ^ (σ + 1) := Real.rpow_le_rpow (by positivity) hle (by linarith)
      _ = x ^ (-σ - 1) := by
          rw [show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg hx0.le, Real.inv_rpow hx0.le]
  have hval : ∫ x in a..(a + 1), x ^ (-σ - 1) = (a ^ (-σ) - (a + 1) ^ (-σ)) / σ := by
    rw [integral_rpow (Or.inr ⟨by intro h; linarith, hmem⟩)]
    rw [show -σ - 1 + 1 = -σ by ring]
    field_simp
    ring
  have hval2 : ∫ x in a..(a + 1), (a + 1) ^ (-σ - 1) = (a + 1) ^ (-σ - 1) := by
    rw [intervalIntegral.integral_const]
    ring
  rw [hval, hval2] at hmono
  rw [le_div_iff₀ hσ] at hmono
  linarith

/-- Norm bound for the `k`-th paired eta term when `Re s ≥ 1/2`:
`‖(2k+1)^{-s} - (2k+2)^{-s}‖ ≤ ‖s‖ (2k+1)^{-Re s - 1}`. -/
theorem norm_etaPair_le205 {s : ℂ} (hσ : 1 / 2 ≤ s.re) (k : ℕ) :
    ‖etaPair203 s k‖ ≤ ‖s‖ * (((2 * k + 1 : ℕ)) : ℝ) ^ (-s.re - 1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hσ
    simp at hσ
    linarith
  have h := norm_eta_term_sub_le hs0 (by linarith : 0 ≤ s.re) (2 * k)
  rw [etaPair203_eq_neg, norm_neg]
  exact h

/-- Summability of the odd `p`-tail `k ↦ (2(K+k)+1)^{-σ-1}` for `σ > 0`. -/
theorem summable_odd_rpow205 {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    Summable (fun k : ℕ => (((2 * (k + K) + 1 : ℕ)) : ℝ) ^ (-σ - 1)) := by
  have hg : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-σ - 1)) := by
    have h2 : Summable (fun k : ℕ => (k : ℝ) ^ (-σ - 1)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have h1 := (summable_nat_add_iff 1).mpr h2
    simpa using h1
  refine hg.of_nonneg_of_le (fun k => Real.rpow_nonneg (by positivity) _) (fun k => ?_)
  have h1 : ((k : ℝ) + 1) ≤ ((2 * (k + K) + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact rpow_le_rpow_of_nonpos205 (by positivity) h1 (by linarith : -σ - 1 ≤ 0)

/-- **Odd `p`-tail bound.** For `σ > 0` and `K ≥ 1`,
`∑_{k} (2(K+k)+1)^{-σ-1} ≤ (2K)^{-σ}/σ`. -/
theorem tsum_odd_rpow_le205 {σ : ℝ} (hσ : 0 < σ) {K : ℕ} (hK : 1 ≤ K) :
    ∑' k : ℕ, (((2 * (k + K) + 1 : ℕ)) : ℝ) ^ (-σ - 1) ≤ (2 * K : ℝ) ^ (-σ) / σ := by
  have hterm : ∀ k : ℕ, (((2 * (k + K) + 1 : ℕ)) : ℝ) ^ (-σ - 1) ≤
      (1 / σ) * ((((2 * K + k : ℕ)) : ℝ) ^ (-σ) - (((2 * K + k + 1 : ℕ)) : ℝ) ^ (-σ)) := by
    intro k
    have hbase : (0 : ℝ) < ((2 * K + k : ℕ) : ℝ) := by
      have h : 0 < 2 * K + k := by omega
      exact_mod_cast h
    have hsec : σ * (((2 * K + k + 1 : ℕ)) : ℝ) ^ (-σ - 1)
        ≤ (((2 * K + k : ℕ)) : ℝ) ^ (-σ) - (((2 * K + k + 1 : ℕ)) : ℝ) ^ (-σ) := by
      have e : (((2 * K + k + 1 : ℕ)) : ℝ) = (((2 * K + k : ℕ)) : ℝ) + 1 := by
        push_cast
        ring
      rw [e]
      exact rpow_secant205 hσ hbase
    have hle : (((2 * K + k + 1 : ℕ)) : ℝ) ≤ (((2 * (k + K) + 1 : ℕ)) : ℝ) := by
      exact_mod_cast (by omega : 2 * K + k + 1 ≤ 2 * (k + K) + 1)
    have hmono : (((2 * (k + K) + 1 : ℕ)) : ℝ) ^ (-σ - 1)
        ≤ (((2 * K + k + 1 : ℕ)) : ℝ) ^ (-σ - 1) :=
      rpow_le_rpow_of_nonpos205 (by positivity) hle (by linarith : -σ - 1 ≤ 0)
    calc (((2 * (k + K) + 1 : ℕ)) : ℝ) ^ (-σ - 1)
        = (1 / σ) * (σ * (((2 * (k + K) + 1 : ℕ)) : ℝ) ^ (-σ - 1)) := by
          field_simp
      _ ≤ (1 / σ) * (σ * (((2 * K + k + 1 : ℕ)) : ℝ) ^ (-σ - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hmono hσ.le
      _ ≤ (1 / σ) * ((((2 * K + k : ℕ)) : ℝ) ^ (-σ) - (((2 * K + k + 1 : ℕ)) : ℝ) ^ (-σ)) := by
          apply mul_le_mul_of_nonneg_left hsec (by positivity)
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      ((((2 * K + k : ℕ)) : ℝ) ^ (-σ) - (((2 * K + k + 1 : ℕ)) : ℝ) ^ (-σ))
      = (((2 * K : ℕ)) : ℝ) ^ (-σ) - (((2 * K + N : ℕ)) : ℝ) ^ (-σ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have e : ((2 * K + (N + 1) : ℕ)) = (2 * K + N + 1) := by omega
        rw [e]
        ring
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      (((2 * (k + K) + 1 : ℕ)) : ℝ) ^ (-σ - 1) ≤ (2 * K : ℝ) ^ (-σ) / σ := by
    intro N
    calc ∑ k ∈ Finset.range N, (((2 * (k + K) + 1 : ℕ)) : ℝ) ^ (-σ - 1)
        ≤ ∑ k ∈ Finset.range N,
            (1 / σ) * ((((2 * K + k : ℕ)) : ℝ) ^ (-σ) - (((2 * K + k + 1 : ℕ)) : ℝ) ^ (-σ)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = (1 / σ) * ∑ k ∈ Finset.range N,
            ((((2 * K + k : ℕ)) : ℝ) ^ (-σ) - (((2 * K + k + 1 : ℕ)) : ℝ) ^ (-σ)) := by
          rw [Finset.mul_sum]
      _ = (1 / σ) * ((((2 * K : ℕ)) : ℝ) ^ (-σ) - (((2 * K + N : ℕ)) : ℝ) ^ (-σ)) := by
          rw [htel N]
      _ ≤ (1 / σ) * ((((2 * K : ℕ)) : ℝ) ^ (-σ)) := by
          have h0 : (0 : ℝ) ≤ ((((2 * K + N : ℕ)) : ℝ) ^ (-σ)) :=
            Real.rpow_nonneg (by positivity) _
          have h1 : (0 : ℝ) ≤ (1 / σ) := by positivity
          nlinarith
      _ = (2 * K : ℝ) ^ (-σ) / σ := by
          have e : (((2 * K : ℕ)) : ℝ) = (2 * K : ℝ) := by push_cast; ring
          rw [e, div_eq_mul_inv]
          ring
  exact le_of_tendsto_of_tendsto (summable_odd_rpow205 hσ K).hasSum.tendsto_sum_nat
    tendsto_const_nhds (eventually_atTop.mpr ⟨0, fun N _ => hpart N⟩)

/-- **Complex eta tail bound.** For `s` with `1/2 ≤ Re s` and `K ≥ 1`,
`‖η(s) - ∑_{k<K} [(2k+1)^{-s} - (2k+2)^{-s}]‖ ≤ ‖s‖ (2K)^{-Re s} / Re s`. -/
theorem norm_dirichletEta_tail_le205 (s : ℂ) (hσ : 1 / 2 ≤ s.re) {K : ℕ} (hK : 1 ≤ K) :
    ‖dirichletEta s - ∑ k ∈ Finset.range K, etaPair203 s k‖
      ≤ ‖s‖ * (2 * K : ℝ) ^ (-s.re) / s.re := by
  have hσ0 : 0 < s.re := by linarith
  have hsumm : Summable (fun k : ℕ => etaPair203 s k) := summable_etaPair203 hσ0
  have hnormsumm : Summable (fun k : ℕ => ‖etaPair203 s k‖) := by
    have hg : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-s.re - 1)) := by
      have h2 : Summable (fun k : ℕ => (k : ℝ) ^ (-s.re - 1)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      have h1 := (summable_nat_add_iff 1).mpr h2
      simpa using h1
    have hmain : Summable (fun k : ℕ => etaPair203 s k) := by
      refine (hg.mul_left ‖s‖).of_norm_bounded (fun k => ?_)
      refine (norm_etaPair_le205 hσ k).trans ?_
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
      have h1 : ((k : ℝ) + 1) ≤ (((2 * k + 1 : ℕ)) : ℝ) := by
        push_cast
        nlinarith
      exact rpow_le_rpow_of_nonpos205 (by positivity) h1 (by linarith : -s.re - 1 ≤ 0)
    exact hmain.norm
  have hshift : Summable (fun k : ℕ => etaPair203 s (k + K)) :=
    (summable_nat_add_iff K).mpr hsumm
  have hshiftnorm : Summable (fun k : ℕ => ‖etaPair203 s (k + K)‖) :=
    (summable_nat_add_iff K).mpr hnormsumm
  have hsplit : dirichletEta s - ∑ k ∈ Finset.range K, etaPair203 s k
      = ∑' k : ℕ, etaPair203 s (k + K) := by
    have h := hsumm.sum_add_tsum_nat_add K
    rw [dirichletEta_eq_tsum_etaPair203 hσ0, ← h]
    ring
  rw [hsplit]
  calc ‖∑' k : ℕ, etaPair203 s (k + K)‖
      ≤ ∑' k : ℕ, ‖etaPair203 s (k + K)‖ := norm_tsum_le_tsum_norm hshiftnorm
    _ ≤ ∑' k : ℕ, ‖s‖ * (((2 * (k + K) + 1 : ℕ)) : ℝ) ^ (-s.re - 1) := by
        refine Summable.tsum_le_tsum (fun k => norm_etaPair_le205 hσ (k + K)) hshiftnorm ?_
        exact (summable_odd_rpow205 hσ0 K).mul_left ‖s‖
    _ = ‖s‖ * ∑' k : ℕ, (((2 * (k + K) + 1 : ℕ)) : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ ‖s‖ * ((2 * K : ℝ) ^ (-s.re) / s.re) := by
        apply mul_le_mul_of_nonneg_left (tsum_odd_rpow_le205 hσ0 hK) (norm_nonneg s)
    _ = ‖s‖ * (2 * K : ℝ) ^ (-s.re) / s.re := by ring

/-- The tail bound in the parametrisation `s = σ + it` of the task statement. -/
theorem norm_dirichletEta_tail_le205' (σ t : ℝ) (hσ : 1 / 2 ≤ σ) {K : ℕ} (hK : 1 ≤ K) :
    ‖dirichletEta (σ + t * Complex.I) -
        ∑ k ∈ Finset.range K, etaPair203 (σ + t * Complex.I) k‖
      ≤ ‖σ + t * Complex.I‖ * (2 * K : ℝ) ^ (-σ) / σ := by
  have hre : (σ + t * Complex.I).re = σ := by simp
  simpa [hre] using norm_dirichletEta_tail_le205 (σ + t * Complex.I) (by simpa [hre] using hσ) hK

/-! ## 2. The complex power identity and the box enclosure -/

/-- Rational box enclosure of the exponent pair of `n^{-s}`: for
`s = σ + i t`, the modulus exponent is `-σ log n` and the phase is `-t log n`.
If `si ∋ σ`, `ti ∋ t` and `logI ∋ log n`, the first component of
`cpowBox205 si ti logI` encloses `-σ log n` and the second `-t log n`
(`mem_cpowBox205`). The hypothesis `1/2 ≤ si.lo` of the strip is not needed for
the enclosure itself; it enters in the eta tail bound. -/
def cpowBox205 (si ti logI : RatInterval) : RatInterval × RatInterval :=
  (si.neg.mul logI, ti.neg.mul logI)

/-- Membership in the box: from `σ ∈ si`, `t ∈ ti`, `L ∈ logI`, the box encloses
the exponent pair `(-σ L, -t L)`. -/
theorem mem_cpowBox205 {si ti logI : RatInterval} {σ t L : ℝ}
    (hσ : si.Mem σ) (ht : ti.Mem t) (hL : logI.Mem L) :
    (cpowBox205 si ti logI).1.Mem (-σ * L) ∧ (cpowBox205 si ti logI).2.Mem (-t * L) :=
  ⟨RatInterval.mem_mul (RatInterval.mem_neg hσ) hL,
   RatInterval.mem_mul (RatInterval.mem_neg ht) hL⟩

/-- **Complex power identity for natural bases:**
`n^{-(σ + it)} = n^{-σ} · exp(-(t log n) I)` for `n ≥ 1`. -/
theorem cpow_nat_eq205 {n : ℕ} (hn : 1 ≤ n) (σ t : ℝ) :
    (n : ℂ) ^ (-(σ + t * Complex.I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-(t * Real.log n) * Complex.I) := by
  have hnpos : (0 : ℕ) < n := by omega
  have hn0 : (n : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.cpow_def_of_ne_zero hn0]
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast]
    exact (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ n)).symm
  rw [hlog]
  have hpow : (((n : ℝ) ^ (-σ) : ℝ) : ℂ) = Complex.exp ((-σ * Real.log n : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n), Complex.ofReal_exp]
    congr 1
    ring_nf
  rw [hpow]
  have harg : (Real.log n : ℂ) * (-(σ + t * Complex.I)) =
      ((-σ * Real.log n : ℝ) : ℂ) + (-(t * Real.log n) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add]
  push_cast
  ring

/-! ## 3. The logarithm grid -/

/-- Rational enclosure of `exp a` for `|a| ≤ 6`, by range reduction to `a/6`:
`exp a = (exp (a/6))^6`, with the Taylor inclusion of Phase 204 at `a/6`. -/
def expGrid205 (a : ℚ) (ha : |(a : ℝ)| ≤ 6) : RatInterval :=
  (RatInterval.expRat (a / 6) 10 (by norm_num) (by
    rw [Rat.cast_div, abs_div]
    have h6 : |((6 : ℚ) : ℝ)| = 6 := by norm_num
    rw [h6]
    linarith [abs_nonneg (a : ℝ), ha])).pow 6

/-- The fixed-scale grid enclosure is correct: `exp a` lies in `expGrid205 a`. -/
theorem exp_mem_expGrid205 {a : ℚ} (ha : |(a : ℝ)| ≤ 6) :
    (expGrid205 a ha).Mem (Real.exp (a : ℝ)) := by
  have h6 : Real.exp (a : ℝ) = Real.exp ((a / 6 : ℚ) : ℝ) ^ 6 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [h6]
  exact RatInterval.mem_pow (RatInterval.exp_mem_expRat (a / 6) 10 (by norm_num) _) 6

/-- Integer lower bounds `⌊exp (k/4)⌋` on the quarter grid, for `k ≤ 17`. -/
def logGridLo205 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | 7 => 5
  | 8 => 7
  | 9 => 9
  | 10 => 12
  | 11 => 15
  | 12 => 20
  | 13 => 25
  | 14 => 33
  | 15 => 42
  | 16 => 54
  | 17 => 70
  | _ => 0

/-- Integer upper bounds `⌈exp (k/4)⌉` on the quarter grid, for `k ≤ 17`. -/
def logGridHi205 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 8
  | 9 => 10
  | 10 => 13
  | 11 => 16
  | 12 => 21
  | 13 => 26
  | 14 => 34
  | 15 => 43
  | 16 => 55
  | 17 => 71
  | _ => 0

/-- **Validated grid bounds:** `logGridLo205 k ≤ exp (k/4) ≤ logGridHi205 k` for
`k ≤ 17`, by the Taylor inclusion `exp_mem_expGrid205` and exact rational arithmetic. -/
theorem expGrid_bounds205 (k : ℕ) (hk : k ≤ 17) :
    (logGridLo205 k : ℝ) ≤ Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ∧
      Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (logGridHi205 k : ℝ) := by
  interval_cases k
  · have h := exp_mem_expGrid205 (a := (0/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 0 : ℚ) ≤ (expGrid205 (0/4) (by norm_num)).lo ∧
        (expGrid205 (0/4) (by norm_num)).hi ≤ (logGridHi205 0 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 0 : ℝ) ≤ (expGrid205 (0/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (0/4) (by norm_num)).hi ≤ (logGridHi205 0 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (1/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 1 : ℚ) ≤ (expGrid205 (1/4) (by norm_num)).lo ∧
        (expGrid205 (1/4) (by norm_num)).hi ≤ (logGridHi205 1 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 1 : ℝ) ≤ (expGrid205 (1/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (1/4) (by norm_num)).hi ≤ (logGridHi205 1 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (2/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 2 : ℚ) ≤ (expGrid205 (2/4) (by norm_num)).lo ∧
        (expGrid205 (2/4) (by norm_num)).hi ≤ (logGridHi205 2 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 2 : ℝ) ≤ (expGrid205 (2/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (2/4) (by norm_num)).hi ≤ (logGridHi205 2 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (3/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 3 : ℚ) ≤ (expGrid205 (3/4) (by norm_num)).lo ∧
        (expGrid205 (3/4) (by norm_num)).hi ≤ (logGridHi205 3 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 3 : ℝ) ≤ (expGrid205 (3/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (3/4) (by norm_num)).hi ≤ (logGridHi205 3 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (4/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 4 : ℚ) ≤ (expGrid205 (4/4) (by norm_num)).lo ∧
        (expGrid205 (4/4) (by norm_num)).hi ≤ (logGridHi205 4 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 4 : ℝ) ≤ (expGrid205 (4/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (4/4) (by norm_num)).hi ≤ (logGridHi205 4 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (5/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 5 : ℚ) ≤ (expGrid205 (5/4) (by norm_num)).lo ∧
        (expGrid205 (5/4) (by norm_num)).hi ≤ (logGridHi205 5 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 5 : ℝ) ≤ (expGrid205 (5/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (5/4) (by norm_num)).hi ≤ (logGridHi205 5 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (6/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 6 : ℚ) ≤ (expGrid205 (6/4) (by norm_num)).lo ∧
        (expGrid205 (6/4) (by norm_num)).hi ≤ (logGridHi205 6 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 6 : ℝ) ≤ (expGrid205 (6/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (6/4) (by norm_num)).hi ≤ (logGridHi205 6 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (7/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 7 : ℚ) ≤ (expGrid205 (7/4) (by norm_num)).lo ∧
        (expGrid205 (7/4) (by norm_num)).hi ≤ (logGridHi205 7 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 7 : ℝ) ≤ (expGrid205 (7/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (7/4) (by norm_num)).hi ≤ (logGridHi205 7 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (8/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 8 : ℚ) ≤ (expGrid205 (8/4) (by norm_num)).lo ∧
        (expGrid205 (8/4) (by norm_num)).hi ≤ (logGridHi205 8 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 8 : ℝ) ≤ (expGrid205 (8/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (8/4) (by norm_num)).hi ≤ (logGridHi205 8 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (9/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 9 : ℚ) ≤ (expGrid205 (9/4) (by norm_num)).lo ∧
        (expGrid205 (9/4) (by norm_num)).hi ≤ (logGridHi205 9 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 9 : ℝ) ≤ (expGrid205 (9/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (9/4) (by norm_num)).hi ≤ (logGridHi205 9 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (10/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 10 : ℚ) ≤ (expGrid205 (10/4) (by norm_num)).lo ∧
        (expGrid205 (10/4) (by norm_num)).hi ≤ (logGridHi205 10 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 10 : ℝ) ≤ (expGrid205 (10/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (10/4) (by norm_num)).hi ≤ (logGridHi205 10 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (11/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 11 : ℚ) ≤ (expGrid205 (11/4) (by norm_num)).lo ∧
        (expGrid205 (11/4) (by norm_num)).hi ≤ (logGridHi205 11 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 11 : ℝ) ≤ (expGrid205 (11/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (11/4) (by norm_num)).hi ≤ (logGridHi205 11 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (12/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 12 : ℚ) ≤ (expGrid205 (12/4) (by norm_num)).lo ∧
        (expGrid205 (12/4) (by norm_num)).hi ≤ (logGridHi205 12 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 12 : ℝ) ≤ (expGrid205 (12/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (12/4) (by norm_num)).hi ≤ (logGridHi205 12 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (13/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 13 : ℚ) ≤ (expGrid205 (13/4) (by norm_num)).lo ∧
        (expGrid205 (13/4) (by norm_num)).hi ≤ (logGridHi205 13 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 13 : ℝ) ≤ (expGrid205 (13/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (13/4) (by norm_num)).hi ≤ (logGridHi205 13 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (14/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 14 : ℚ) ≤ (expGrid205 (14/4) (by norm_num)).lo ∧
        (expGrid205 (14/4) (by norm_num)).hi ≤ (logGridHi205 14 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 14 : ℝ) ≤ (expGrid205 (14/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (14/4) (by norm_num)).hi ≤ (logGridHi205 14 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (15/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 15 : ℚ) ≤ (expGrid205 (15/4) (by norm_num)).lo ∧
        (expGrid205 (15/4) (by norm_num)).hi ≤ (logGridHi205 15 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 15 : ℝ) ≤ (expGrid205 (15/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (15/4) (by norm_num)).hi ≤ (logGridHi205 15 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (16/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 16 : ℚ) ≤ (expGrid205 (16/4) (by norm_num)).lo ∧
        (expGrid205 (16/4) (by norm_num)).hi ≤ (logGridHi205 16 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 16 : ℝ) ≤ (expGrid205 (16/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (16/4) (by norm_num)).hi ≤ (logGridHi205 16 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · have h := exp_mem_expGrid205 (a := (17/4 : ℚ)) (by norm_num)
    have hb : (logGridLo205 17 : ℚ) ≤ (expGrid205 (17/4) (by norm_num)).lo ∧
        (expGrid205 (17/4) (by norm_num)).hi ≤ (logGridHi205 17 : ℚ) := by
      norm_num [expGrid205, RatInterval.expRat, RatInterval.expTaylor, RatInterval.expRem,
        RatInterval.pow, RatInterval.mul, RatInterval.one, RatInterval.point, logGridLo205,
        logGridHi205]
    have h1 : (logGridLo205 17 : ℝ) ≤ (expGrid205 (17/4) (by norm_num)).lo := by
      exact_mod_cast hb.1
    have h2 : (expGrid205 (17/4) (by norm_num)).hi ≤ (logGridHi205 17 : ℝ) := by
      exact_mod_cast hb.2
    exact ⟨h1.trans h.1, h.2.trans h2⟩

/-- `exp (k/4) ≤ n` from the validated grid. -/
theorem exp_le_of_grid205 {k n : ℕ} (hk : k ≤ 17) (hkn : logGridHi205 k ≤ n) :
    Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ n := by
  have h : (logGridHi205 k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  exact (expGrid_bounds205 k hk).2.trans h

/-- `n ≤ exp (k/4)` from the validated grid. -/
theorem le_exp_of_grid205 {k n : ℕ} (hk : k ≤ 17) (hkn : n ≤ logGridLo205 k) :
    (n : ℝ) ≤ Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) := by
  have h : (n : ℝ) ≤ (logGridLo205 k : ℝ) := by exact_mod_cast hkn
  exact h.trans (expGrid_bounds205 k hk).1

/-- From `exp (k/4) ≤ n ≤ exp ((k+1)/4)`, a `1/4`-wide rational interval around `log n`. -/
theorem exists_logRat_mem205_aux {n k : ℕ} (hn : 1 ≤ n)
    (h1 : Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ n)
    (h2 : (n : ℝ) ≤ Real.exp ((((k + 1 : ℕ) : ℚ) / 4 : ℚ) : ℝ)) :
    ∃ I : RatInterval, I.Mem (Real.log n) ∧ I.hi - I.lo ≤ 1 / 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨(k : ℚ) / 4, ((k + 1 : ℕ) : ℚ) / 4, by push_cast; linarith⟩, ⟨?_, ?_⟩,
    by push_cast; linarith⟩
  · rw [Real.le_log_iff_exp_le hn0]
    exact h1
  · rw [Real.log_le_iff_le_exp hn0]
    exact h2

/-- **Logarithm grid (tier A):** for every `2 ≤ n ≤ 64`, `Real.log n` lies in a
rational interval of width `1/4`. The witness is the quarter grid point `k/4` with
`exp (k/4) ≤ n ≤ exp ((k+1)/4)`, verified by `expGrid_bounds205`. -/
theorem exists_logRat_mem205 (n : ℕ) (h2 : 2 ≤ n) (hN : n ≤ 64) :
    ∃ I : RatInterval, I.Mem (Real.log n) ∧ I.hi - I.lo ≤ 1 / 4 := by
  interval_cases n
  · exact exists_logRat_mem205_aux (n := 2) (k := 2) (by norm_num)
      (exp_le_of_grid205 (k := 2) (n := 2) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 3) (n := 2) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 3) (k := 4) (by norm_num)
      (exp_le_of_grid205 (k := 4) (n := 3) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 5) (n := 3) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 4) (k := 5) (by norm_num)
      (exp_le_of_grid205 (k := 5) (n := 4) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 6) (n := 4) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 5) (k := 6) (by norm_num)
      (exp_le_of_grid205 (k := 6) (n := 5) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 7) (n := 5) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 6) (k := 7) (by norm_num)
      (exp_le_of_grid205 (k := 7) (n := 6) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 8) (n := 6) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 7) (k := 7) (by norm_num)
      (exp_le_of_grid205 (k := 7) (n := 7) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 8) (n := 7) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 8) (k := 8) (by norm_num)
      (exp_le_of_grid205 (k := 8) (n := 8) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 9) (n := 8) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 9) (k := 8) (by norm_num)
      (exp_le_of_grid205 (k := 8) (n := 9) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 9) (n := 9) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 10) (k := 9) (by norm_num)
      (exp_le_of_grid205 (k := 9) (n := 10) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 10) (n := 10) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 11) (k := 9) (by norm_num)
      (exp_le_of_grid205 (k := 9) (n := 11) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 10) (n := 11) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 12) (k := 9) (by norm_num)
      (exp_le_of_grid205 (k := 9) (n := 12) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 10) (n := 12) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 13) (k := 10) (by norm_num)
      (exp_le_of_grid205 (k := 10) (n := 13) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 11) (n := 13) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 14) (k := 10) (by norm_num)
      (exp_le_of_grid205 (k := 10) (n := 14) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 11) (n := 14) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 15) (k := 10) (by norm_num)
      (exp_le_of_grid205 (k := 10) (n := 15) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 11) (n := 15) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 16) (k := 11) (by norm_num)
      (exp_le_of_grid205 (k := 11) (n := 16) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 12) (n := 16) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 17) (k := 11) (by norm_num)
      (exp_le_of_grid205 (k := 11) (n := 17) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 12) (n := 17) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 18) (k := 11) (by norm_num)
      (exp_le_of_grid205 (k := 11) (n := 18) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 12) (n := 18) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 19) (k := 11) (by norm_num)
      (exp_le_of_grid205 (k := 11) (n := 19) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 12) (n := 19) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 20) (k := 11) (by norm_num)
      (exp_le_of_grid205 (k := 11) (n := 20) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 12) (n := 20) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 21) (k := 12) (by norm_num)
      (exp_le_of_grid205 (k := 12) (n := 21) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 13) (n := 21) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 22) (k := 12) (by norm_num)
      (exp_le_of_grid205 (k := 12) (n := 22) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 13) (n := 22) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 23) (k := 12) (by norm_num)
      (exp_le_of_grid205 (k := 12) (n := 23) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 13) (n := 23) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 24) (k := 12) (by norm_num)
      (exp_le_of_grid205 (k := 12) (n := 24) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 13) (n := 24) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 25) (k := 12) (by norm_num)
      (exp_le_of_grid205 (k := 12) (n := 25) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 13) (n := 25) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 26) (k := 13) (by norm_num)
      (exp_le_of_grid205 (k := 13) (n := 26) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 14) (n := 26) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 27) (k := 13) (by norm_num)
      (exp_le_of_grid205 (k := 13) (n := 27) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 14) (n := 27) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 28) (k := 13) (by norm_num)
      (exp_le_of_grid205 (k := 13) (n := 28) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 14) (n := 28) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 29) (k := 13) (by norm_num)
      (exp_le_of_grid205 (k := 13) (n := 29) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 14) (n := 29) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 30) (k := 13) (by norm_num)
      (exp_le_of_grid205 (k := 13) (n := 30) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 14) (n := 30) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 31) (k := 13) (by norm_num)
      (exp_le_of_grid205 (k := 13) (n := 31) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 14) (n := 31) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 32) (k := 13) (by norm_num)
      (exp_le_of_grid205 (k := 13) (n := 32) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 14) (n := 32) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 33) (k := 13) (by norm_num)
      (exp_le_of_grid205 (k := 13) (n := 33) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 14) (n := 33) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 34) (k := 14) (by norm_num)
      (exp_le_of_grid205 (k := 14) (n := 34) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 15) (n := 34) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 35) (k := 14) (by norm_num)
      (exp_le_of_grid205 (k := 14) (n := 35) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 15) (n := 35) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 36) (k := 14) (by norm_num)
      (exp_le_of_grid205 (k := 14) (n := 36) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 15) (n := 36) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 37) (k := 14) (by norm_num)
      (exp_le_of_grid205 (k := 14) (n := 37) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 15) (n := 37) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 38) (k := 14) (by norm_num)
      (exp_le_of_grid205 (k := 14) (n := 38) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 15) (n := 38) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 39) (k := 14) (by norm_num)
      (exp_le_of_grid205 (k := 14) (n := 39) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 15) (n := 39) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 40) (k := 14) (by norm_num)
      (exp_le_of_grid205 (k := 14) (n := 40) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 15) (n := 40) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 41) (k := 14) (by norm_num)
      (exp_le_of_grid205 (k := 14) (n := 41) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 15) (n := 41) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 42) (k := 14) (by norm_num)
      (exp_le_of_grid205 (k := 14) (n := 42) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 15) (n := 42) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 43) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 43) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 43) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 44) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 44) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 44) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 45) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 45) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 45) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 46) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 46) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 46) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 47) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 47) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 47) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 48) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 48) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 48) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 49) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 49) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 49) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 50) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 50) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 50) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 51) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 51) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 51) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 52) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 52) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 52) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 53) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 53) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 53) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 54) (k := 15) (by norm_num)
      (exp_le_of_grid205 (k := 15) (n := 54) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 16) (n := 54) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 55) (k := 16) (by norm_num)
      (exp_le_of_grid205 (k := 16) (n := 55) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 17) (n := 55) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 56) (k := 16) (by norm_num)
      (exp_le_of_grid205 (k := 16) (n := 56) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 17) (n := 56) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 57) (k := 16) (by norm_num)
      (exp_le_of_grid205 (k := 16) (n := 57) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 17) (n := 57) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 58) (k := 16) (by norm_num)
      (exp_le_of_grid205 (k := 16) (n := 58) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 17) (n := 58) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 59) (k := 16) (by norm_num)
      (exp_le_of_grid205 (k := 16) (n := 59) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 17) (n := 59) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 60) (k := 16) (by norm_num)
      (exp_le_of_grid205 (k := 16) (n := 60) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 17) (n := 60) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 61) (k := 16) (by norm_num)
      (exp_le_of_grid205 (k := 16) (n := 61) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 17) (n := 61) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 62) (k := 16) (by norm_num)
      (exp_le_of_grid205 (k := 16) (n := 62) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 17) (n := 62) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 63) (k := 16) (by norm_num)
      (exp_le_of_grid205 (k := 16) (n := 63) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 17) (n := 63) (by norm_num) (by norm_num [logGridLo205]))
  · exact exists_logRat_mem205_aux (n := 64) (k := 16) (by norm_num)
      (exp_le_of_grid205 (k := 16) (n := 64) (by norm_num) (by norm_num [logGridHi205]))
      (le_exp_of_grid205 (k := 17) (n := 64) (by norm_num) (by norm_num [logGridLo205]))

end

end ProofGen.Erdos479
