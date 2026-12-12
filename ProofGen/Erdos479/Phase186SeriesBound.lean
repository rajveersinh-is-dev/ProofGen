module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Erdős Problem 479: Phase 186 — a logarithmic bound for the Gauss series of `Γ'/Γ`

## Goal

For `z : ℂ` with `-1 ≤ Re z ≤ 2` and `|Im z| ≥ 2` (and `z` not a nonpositive
integer), bound the Gauss/Weierstrass series

`g z = -γ + ∑' n, (1/(n+1) - 1/(n+z))`

by `C * log (|Im z| + 2)`, with an explicit constant `C`.

## Strategy

* The `n`-th term equals `(z-1)/((n+1)(n+z))`, so its norm is at most
  `(‖z‖+1)/((n+1)·‖n+z‖)`, and once `n+1 ≥ 2(‖z‖+1)` we have
  `‖n+z‖ ≥ (n+1)/2`, giving `‖term‖ ≤ 2(‖z‖+1)/(n+1)²`.  Comparison with
  the `p`-series `∑ 1/n²` gives summability.
* Split `∑' n, term n = ∑_{n<N} term n + ∑' n, term (n+N)` with
  `N = ⌈2(‖z‖+1)⌉₊ + 1`.  The tail is bounded by
  `2(‖z‖+1)·∑' n, 1/(n+N+1)² ≤ 2(‖z‖+1)/N ≤ 1` (the last sum is bounded by
  a telescoping comparison).
* The head is bounded by `harmonic N + 1/2 + 2·harmonic (N-1)`, using
  `‖n+z‖ ≥ (n+1)/2` for `n ≥ 1` and `‖z‖ ≥ |Im z| ≥ 2` for `n = 0`.
* `harmonic m ≤ 1 + log m` and `N ≤ 2(|Im z| + 2) + 4 ≤ 4(|Im z| + 2)`
  finish the estimate.

No `sorry`/`admit`/`axiom`/`native_decide` is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Filter Finset

/-! ## Part 1: the Gauss term, its basic identity and summability -/

/-- `n`-th term of the Gauss series: `1/(n+1) - 1/(n+z)`. -/
noncomputable def gaussTerm186 (z : ℂ) (n : ℕ) : ℂ :=
  1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z)

/-- The Gauss series `g z = -γ + ∑' n, (1/(n+1) - 1/(n+z))`. -/
noncomputable def gaussSeries186 (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) + ∑' n : ℕ, gaussTerm186 z n

/-- If `z` is not a nonpositive integer then `n + z ≠ 0` for every `n : ℕ`. -/
lemma natCast_add_ne_zero186 {z : ℂ} (h : ∀ m : ℕ, z ≠ -(m : ℂ)) (n : ℕ) :
    (n : ℂ) + z ≠ 0 := by
  intro hzero
  exact h n (by linear_combination hzero)

/-- `(n : ℂ) + 1 ≠ 0`. -/
lemma natCast_add_one_ne_zero186 (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  intro hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- The Gauss term as a single fraction: `(z-1)/((n+1)(n+z))`. -/
lemma gaussTerm186_eq (z : ℂ) (n : ℕ) (hz : (n : ℂ) + z ≠ 0) :
    gaussTerm186 z n = (z - 1) / (((n : ℂ) + 1) * ((n : ℂ) + z)) := by
  unfold gaussTerm186
  rw [div_sub_div _ _ (natCast_add_one_ne_zero186 n) hz]
  congr 1
  ring

/-- Exact per-term norm bound: `‖1/(n+1) - 1/(n+z)‖ ≤ (‖z‖+1)/((n+1)·‖n+z‖)`. -/
theorem norm_gaussTerm186_le (z : ℂ) (n : ℕ) (hz : (n : ℂ) + z ≠ 0) :
    ‖gaussTerm186 z n‖ ≤ (‖z‖ + 1) / (((n : ℝ) + 1) * ‖(n : ℂ) + z‖) := by
  rw [gaussTerm186_eq z n hz, norm_div, norm_mul]
  have hnum : ‖z - 1‖ ≤ ‖z‖ + 1 := by
    calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ + 1 := by simp
  have hden : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    have hcast : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hdenpos : (0 : ℝ) < ((n : ℝ) + 1) * ‖(n : ℂ) + z‖ := by
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact mul_pos h1 (norm_pos_iff.mpr hz)
  rw [hden]
  exact div_le_div_of_nonneg_right hnum hdenpos.le

/-- Quadratic per-term bound: for `n+1 ≥ 2(‖z‖+1)`,
`‖1/(n+1) - 1/(n+z)‖ ≤ 2(‖z‖+1)/(n+1)²`. -/
theorem norm_gaussTerm186_le_sq (z : ℂ) (n : ℕ) (hz : (n : ℂ) + z ≠ 0)
    (h2 : 2 * (‖z‖ + 1) ≤ (n : ℝ) + 1) :
    ‖gaussTerm186 z n‖ ≤ 2 * (‖z‖ + 1) / ((n : ℝ) + 1) ^ 2 := by
  refine (norm_gaussTerm186_le z n hz).trans ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- `‖n+z‖ ≥ (n+1)/2`, from `n+z = (n+1) + (z-1)` and `‖z-1‖ ≤ ‖z‖+1 ≤ (n+1)/2`
  have hden : ((n : ℝ) + 1) / 2 ≤ ‖(n : ℂ) + z‖ := by
    have hz1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by
      calc ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ + 1 := by simp
    have hmain : ((n : ℝ) + 1) - ‖z - 1‖ ≤ ‖(n : ℂ) + z‖ := by
      have h := norm_sub_le ((n : ℂ) + z) (z - 1)
      have heq : ((n : ℂ) + z) - (z - 1) = (n : ℂ) + 1 := by ring
      rw [heq] at h
      have hnorm : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
        have hcast : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [h, hnorm.le, hnorm.ge]
    linarith
  have hpos : (0 : ℝ) < ‖(n : ℂ) + z‖ := norm_pos_iff.mpr hz
  have hz1 : (0 : ℝ) ≤ ‖z‖ + 1 := by positivity
  have hstep : (‖z‖ + 1) / (((n : ℝ) + 1) * ‖(n : ℂ) + z‖)
      ≤ (‖z‖ + 1) / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) :=
    div_le_div_of_nonneg_left hz1 (by positivity)
      (mul_le_mul_of_nonneg_left hden hn1.le)
  refine hstep.trans_eq ?_
  rw [show ((n : ℝ) + 1) * (((n : ℝ) + 1) / 2) = ((n : ℝ) + 1) ^ 2 / 2 by ring]
  rw [div_div_eq_mul_div]
  ring

/-- **Summability of the Gauss term** away from the nonpositive integers. -/
theorem summable_gaussTerm186 {z : ℂ} (h : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Summable (gaussTerm186 z) := by
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr hp
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hbound : Summable (fun n : ℕ => 2 * (‖z‖ + 1) / ((n : ℝ) + 1) ^ 2) := by
    have h := hshift.mul_left (2 * (‖z‖ + 1))
    exact h.congr fun n => by ring
  refine Summable.of_norm_bounded_eventually_nat hbound ?_
  filter_upwards [eventually_ge_atTop ⌈2 * (‖z‖ + 1)⌉₊] with n hn
  have hn' : ((⌈2 * (‖z‖ + 1)⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hceil : 2 * (‖z‖ + 1) ≤ ((⌈2 * (‖z‖ + 1)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h2 : 2 * (‖z‖ + 1) ≤ (n : ℝ) + 1 := by linarith
  exact norm_gaussTerm186_le_sq z n (natCast_add_ne_zero186 h n) h2

/-! ## Part 2: auxiliary harmonic and tail estimates -/

/-- `∑_{n<M} 1/(n+1) = H_M`. -/
lemma sum_range_one_div_nat_add_one186 (M : ℕ) :
    ∑ n ∈ Finset.range M, 1 / ((n : ℝ) + 1) = (harmonic M : ℝ) := by
  rw [harmonic]
  push_cast
  exact Finset.sum_congr rfl fun n _ => by rw [one_div]

/-- `∑_{n<M} ‖1/(n+1)‖ = H_M`. -/
lemma sum_range_norm_inv_add_one186 (M : ℕ) :
    ∑ n ∈ Finset.range M, ‖(1 : ℂ) / ((n : ℂ) + 1)‖ = (harmonic M : ℝ) := by
  have hterm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1)‖ = 1 / ((n : ℝ) + 1) := by
    intro n
    rw [norm_div, norm_one]
    have hcast : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [hterm]
  exact sum_range_one_div_nat_add_one186 M

/-- `1/‖m+z‖ ≤ 2/m` for `m ≥ 1`, `Re z ≥ -1`, `|Im z| ≥ 2`. -/
lemma norm_one_div_add_le_two_div186 {z : ℂ} (h1 : -1 ≤ z.re) (ht : 2 ≤ |z.im|)
    (m : ℕ) (hm : 1 ≤ m) : ‖(1 : ℂ) / ((m : ℂ) + z)‖ ≤ 2 / (m : ℝ) := by
  rw [norm_div, norm_one]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hz : (m : ℂ) + z ≠ 0 := by
    intro hz0
    have him := congrArg Complex.im hz0
    simp only [Complex.add_im, Complex.natCast_im, zero_add, Complex.zero_im] at him
    rw [him] at ht
    norm_num at ht
  have hpos : (0 : ℝ) < ‖(m : ℂ) + z‖ := norm_pos_iff.mpr hz
  have hlow : (m : ℝ) / 2 ≤ ‖(m : ℂ) + z‖ := by
    have hre : (m : ℝ) + z.re ≤ ‖(m : ℂ) + z‖ := by
      have h := Complex.re_le_norm ((m : ℂ) + z)
      simpa using h
    have him : |z.im| ≤ ‖(m : ℂ) + z‖ := by
      have h := Complex.abs_im_le_norm ((m : ℂ) + z)
      simpa using h
    have hsum : (m : ℝ) ≤ (m : ℝ) + z.re + |z.im| := by
      have h0 : (0 : ℝ) ≤ z.re + |z.im| := by
        have := abs_nonneg z.im
        linarith
      linarith
    nlinarith
  calc 1 / ‖(m : ℂ) + z‖ ≤ 1 / ((m : ℝ) / 2) :=
        one_div_le_one_div_of_le (by positivity) hlow
    _ = 2 / (m : ℝ) := by field_simp

/-- `∑_{n<N} 1/‖n+z‖ ≤ 1/2 + 2 H_{N-1}` on the strip `-1 ≤ Re z`, `|Im z| ≥ 2`. -/
lemma sum_range_inv_norm_add_le186 {z : ℂ} (h1 : -1 ≤ z.re) (ht : 2 ≤ |z.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖(1 : ℂ) / ((n : ℂ) + z)‖ ≤ 1 / 2 + 2 * (harmonic (N - 1) : ℝ) := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_one]
    have h0 : ‖(1 : ℂ) / ((0 : ℂ) + z)‖ ≤ 1 / 2 := by
      simp only [zero_add]
      rw [norm_div, norm_one]
      have hz : (2 : ℝ) ≤ ‖z‖ := le_trans ht (Complex.abs_im_le_norm z)
      calc 1 / ‖z‖ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hz
        _ = 1 / 2 := rfl
    have hrest : ∑ n ∈ Finset.range M, ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + z)‖
        ≤ 2 * (harmonic M : ℝ) := by
      have hterm : ∀ n ∈ Finset.range M,
          ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + z)‖ ≤ 2 / ((n : ℝ) + 1) := by
        intro n _
        have h := norm_one_div_add_le_two_div186 h1 ht (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
        simpa [Nat.cast_add, Nat.cast_one] using h
      calc ∑ n ∈ Finset.range M, ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + z)‖
          ≤ ∑ n ∈ Finset.range M, 2 / ((n : ℝ) + 1) := Finset.sum_le_sum hterm
        _ = 2 * (harmonic M : ℝ) := by
            rw [show ∑ n ∈ Finset.range M, 2 / ((n : ℝ) + 1)
                = 2 * ∑ n ∈ Finset.range M, 1 / ((n : ℝ) + 1) by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => by ring]
            rw [sum_range_one_div_nat_add_one186]
    linarith

/-- Shifted `p`-series is summable. -/
lemma summable_inv_sq_shift186 (N : ℕ) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + N + 1) ^ 2) := by
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h1 := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) (N + 1)).mpr hp
  convert h1 using 1
  funext n
  push_cast
  ring

/-- Tail of the `p`-series: `∑' n, 1/(n+N+1)² ≤ 1/N` for `N ≥ 1`. -/
lemma tsum_inv_sq_add_le186 (N : ℕ) (hN : 1 ≤ N) :
    ∑' n : ℕ, 1 / ((n : ℝ) + N + 1) ^ 2 ≤ 1 / (N : ℝ) := by
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro m
  have hcmp : ∀ n : ℕ, 1 / ((n : ℝ) + N + 1) ^ 2
      ≤ 1 / ((n : ℝ) + N) - 1 / ((n : ℝ) + N + 1) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hx : (0 : ℝ) < (n : ℝ) + N := by linarith
    have hy : (0 : ℝ) < (n : ℝ) + N + 1 := by linarith
    rw [div_sub_div _ _ hx.ne' hy.ne']
    have hx1 : (0 : ℝ) < (n : ℝ) + N + 1 := by linarith
    rw [show (1 * ((n : ℝ) + N + 1) - ((n : ℝ) + N) * 1) = 1 by ring]
    apply one_div_le_one_div_of_le (mul_pos hx hx1)
    nlinarith
  calc ∑ n ∈ Finset.range m, 1 / ((n : ℝ) + N + 1) ^ 2
      ≤ ∑ n ∈ Finset.range m, (1 / ((n : ℝ) + N) - 1 / ((n : ℝ) + N + 1)) :=
        Finset.sum_le_sum fun n _ => hcmp n
    _ = 1 / (N : ℝ) - 1 / ((m : ℝ) + N) := by
        have h := Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + N)) m
        simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using h
    _ ≤ 1 / (N : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((m : ℝ) + N) := by positivity
        linarith

/-! ## Part 3: the logarithmic bound for the Gauss series -/

/-- **Headline**: the Gauss series is `O(log |Im z|)` on the strip
`-1 ≤ Re z ≤ 2`, `|Im z| ≥ 2`, uniformly away from the nonpositive integers. -/
theorem exists_norm_gauss_le_log186 :
    ∃ C : ℝ, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| →
      (∀ m : ℕ, z ≠ -(m : ℂ)) → ‖gaussSeries186 z‖ ≤ C * Real.log (|z.im| + 2) := by
  refine ⟨(Real.eulerMascheroniConstant + 9 / 2 + 3 * Real.log 4) / Real.log 4 + 3,
    fun z h1 h2 ht h => ?_⟩
  have hγ : (0 : ℝ) ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hu : (0 : ℝ) ≤ |z.im| := abs_nonneg _
  have hnormz : ‖z‖ ≤ |z.im| + 2 := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 2 + |z.im| := by
          have hre : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, h2⟩
          linarith
      _ = |z.im| + 2 := by ring
  set N : ℕ := ⌈2 * (‖z‖ + 1)⌉₊ + 1 with hNdef
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN2 : 2 * (‖z‖ + 1) ≤ (N : ℝ) := by
    have hle := Nat.le_ceil (2 * (‖z‖ + 1))
    rw [hNdef]; push_cast
    linarith
  have hN3 : (N : ℝ) ≤ 2 * |z.im| + 8 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (‖z‖ + 1) by positivity)
    rw [hNdef]; push_cast
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNlog : Real.log (N : ℝ) ≤ Real.log 4 + Real.log (|z.im| + 2) := by
    have harg : (N : ℝ) ≤ 4 * (|z.im| + 2) := by nlinarith
    calc Real.log (N : ℝ) ≤ Real.log (4 * (|z.im| + 2)) :=
          Real.log_le_log (by positivity) harg
      _ = Real.log 4 + Real.log (|z.im| + 2) := by
          rw [Real.log_mul (by norm_num) (by positivity)]
  have hs : Summable (gaussTerm186 z) := summable_gaussTerm186 h
  have hsplit : (∑' n : ℕ, gaussTerm186 z n)
      = (∑ n ∈ Finset.range N, gaussTerm186 z n) + ∑' n : ℕ, gaussTerm186 z (n + N) :=
    (hs.sum_add_tsum_nat_add N).symm
  have hconst : ‖-(Real.eulerMascheroniConstant : ℂ)‖ = Real.eulerMascheroniConstant := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ]
  -- the tail
  have htail : ∑' n : ℕ, ‖gaussTerm186 z (n + N)‖ ≤ 1 := by
    have hcomp : ∀ n : ℕ, ‖gaussTerm186 z (n + N)‖
        ≤ 2 * (‖z‖ + 1) * (1 / ((n : ℝ) + N + 1) ^ 2) := by
      intro n
      have h2' : 2 * (‖z‖ + 1) ≤ ((n + N : ℕ) : ℝ) + 1 := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        push_cast
        linarith
      refine (norm_gaussTerm186_le_sq z (n + N) (natCast_add_ne_zero186 h (n + N)) h2').trans_eq ?_
      push_cast
      ring
    have hsum1 : Summable (fun n : ℕ => ‖gaussTerm186 z (n + N)‖) :=
      (summable_nat_add_iff N).mpr hs.norm
    have hsum2 : Summable (fun n : ℕ => 2 * (‖z‖ + 1) * (1 / ((n : ℝ) + N + 1) ^ 2)) := by
      have hm := (summable_inv_sq_shift186 N).mul_left (2 * (‖z‖ + 1))
      convert hm using 1
    calc ∑' n : ℕ, ‖gaussTerm186 z (n + N)‖
        ≤ ∑' n : ℕ, 2 * (‖z‖ + 1) * (1 / ((n : ℝ) + N + 1) ^ 2) :=
          Summable.tsum_le_tsum hcomp hsum1 hsum2
      _ = 2 * (‖z‖ + 1) * (∑' n : ℕ, 1 / ((n : ℝ) + N + 1) ^ 2) := by
          rw [tsum_mul_left]
      _ ≤ 2 * (‖z‖ + 1) * (1 / (N : ℝ)) := by
          gcongr
          exact tsum_inv_sq_add_le186 N hN1
      _ ≤ 1 := by
          rw [show 2 * (‖z‖ + 1) * (1 / (N : ℝ)) = 2 * (‖z‖ + 1) / N by ring]
          rw [div_le_one hNpos]
          exact hN2
  -- the head
  have hhead : ∑ n ∈ Finset.range N, ‖gaussTerm186 z n‖
      ≤ (harmonic N : ℝ) + (1 / 2 + 2 * (harmonic (N - 1) : ℝ)) := by
    calc ∑ n ∈ Finset.range N, ‖gaussTerm186 z n‖
        ≤ ∑ n ∈ Finset.range N,
            (‖(1 : ℂ) / ((n : ℂ) + 1)‖ + ‖(1 : ℂ) / ((n : ℂ) + z)‖) :=
          Finset.sum_le_sum fun n _ => norm_sub_le _ _
      _ = (∑ n ∈ Finset.range N, ‖(1 : ℂ) / ((n : ℂ) + 1)‖)
            + ∑ n ∈ Finset.range N, ‖(1 : ℂ) / ((n : ℂ) + z)‖ :=
          Finset.sum_add_distrib
      _ = (harmonic N : ℝ) + ∑ n ∈ Finset.range N, ‖(1 : ℂ) / ((n : ℂ) + z)‖ := by
          rw [sum_range_norm_inv_add_one186]
      _ ≤ (harmonic N : ℝ) + (1 / 2 + 2 * (harmonic (N - 1) : ℝ)) := by
          linarith [sum_range_inv_norm_add_le186 h1 ht N]
  -- combining head and tail
  have hmain : ‖∑' n : ℕ, gaussTerm186 z n‖
      ≤ (harmonic N : ℝ) + (1 / 2 + 2 * (harmonic (N - 1) : ℝ)) + 1 := by
    rw [hsplit]
    calc ‖(∑ n ∈ Finset.range N, gaussTerm186 z n) + ∑' n : ℕ, gaussTerm186 z (n + N)‖
        ≤ ‖∑ n ∈ Finset.range N, gaussTerm186 z n‖
            + ‖∑' n : ℕ, gaussTerm186 z (n + N)‖ := norm_add_le _ _
      _ ≤ (∑ n ∈ Finset.range N, ‖gaussTerm186 z n‖)
            + ∑' n : ℕ, ‖gaussTerm186 z (n + N)‖ :=
          add_le_add (norm_sum_le _ _)
            (norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr hs.norm))
      _ ≤ _ := by linarith [hhead, htail]
  -- harmonic comparison
  have hmono : (harmonic (N - 1) : ℝ) ≤ (harmonic N : ℝ) := by
    rw [← sum_range_one_div_nat_add_one186, ← sum_range_one_div_nat_add_one186]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.sub_le N 1))
      fun x _ _ => by positivity
  have hHarmN : (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N
  have hHarmNm : (harmonic (N - 1) : ℝ) ≤ 1 + Real.log (N : ℝ) :=
    hmono.trans hHarmN
  have hpoly : (harmonic N : ℝ) + (1 / 2 + 2 * (harmonic (N - 1) : ℝ)) + 1
      ≤ (9 / 2 + 3 * Real.log 4) + 3 * Real.log (|z.im| + 2) := by
    have hlogN := hNlog
    nlinarith [hHarmN, hHarmNm]
  have hfinal : ‖gaussSeries186 z‖
      ≤ (Real.eulerMascheroniConstant + 9 / 2 + 3 * Real.log 4)
        + 3 * Real.log (|z.im| + 2) := by
    calc ‖gaussSeries186 z‖ = ‖-(Real.eulerMascheroniConstant : ℂ) + ∑' n : ℕ, gaussTerm186 z n‖ :=
          rfl
      _ ≤ Real.eulerMascheroniConstant + ‖∑' n : ℕ, gaussTerm186 z n‖ := by
          calc ‖-(Real.eulerMascheroniConstant : ℂ) + ∑' n : ℕ, gaussTerm186 z n‖
              ≤ ‖-(Real.eulerMascheroniConstant : ℂ)‖ + ‖∑' n : ℕ, gaussTerm186 z n‖ :=
                norm_add_le _ _
            _ = Real.eulerMascheroniConstant + ‖∑' n : ℕ, gaussTerm186 z n‖ := by rw [hconst]
      _ ≤ Real.eulerMascheroniConstant
            + ((harmonic N : ℝ) + (1 / 2 + 2 * (harmonic (N - 1) : ℝ)) + 1) := by
          linarith [hmain]
      _ ≤ Real.eulerMascheroniConstant
            + ((9 / 2 + 3 * Real.log 4) + 3 * Real.log (|z.im| + 2)) := by
          linarith [hpoly]
      _ = (Real.eulerMascheroniConstant + 9 / 2 + 3 * Real.log 4)
            + 3 * Real.log (|z.im| + 2) := by ring
  -- the constant
  have hA : (0 : ℝ) ≤ Real.eulerMascheroniConstant + 9 / 2 + 3 * Real.log 4 := by linarith
  have hlogu : Real.log 4 ≤ Real.log (|z.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hkey : Real.eulerMascheroniConstant + 9 / 2 + 3 * Real.log 4
      ≤ ((Real.eulerMascheroniConstant + 9 / 2 + 3 * Real.log 4) / Real.log 4)
        * Real.log (|z.im| + 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlogu (div_nonneg hA hlog4.le)
    rwa [div_mul_cancel₀ _ hlog4.ne'] at hmul
  nlinarith [hfinal, hkey]

end ProofGen.Erdos479
