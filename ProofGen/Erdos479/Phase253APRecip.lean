module

public import ProofGen.Erdos479.Phase249Mersenne
public import ProofGen.Erdos479.Phase240TerminalTwo
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Analysis.PSeries

/-!
# Erdős Problem 479: Phase 253 — AP reciprocal divergence and the CRT-forced
subsequence for `PPowSubseqTwo (2 ^ i)`

Implementation of `research/wave12/WALL_PPOW3.md` items R2 and R3.

## R3: `APRecipDiverges M a` from Mathlib's Λ-pole bound

`APRecipDiverges M a` says the reciprocal sum over primes in the residue class
`a mod M` diverges.  For coprime `a`, `M` this is classical (Dirichlet); it is
proved here from Mathlib's quantitative pole bound
`ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound`
(`Mathlib/NumberTheory/LSeries/PrimesInAP.lean`), with the pointwise
logarithm-to-power conversion `log p ≤ p ^ δ / δ` (`Real.log_le_rpow_div`).
No PNT in arithmetic progressions is used (and none is in Mathlib).

## R2: `PPowSubseqTwo`

`PPowSubseqTwo k` is the subsequence form of `PPowHypTwo k`: a set `S` of
admissible primes with divergent reciprocal sum on which `2 ^ p - k` always
has a prime divisor `q > p`.  The consumer
`mainDivergesTwo_of_PPowSubseqTwo` shows it suffices for the main-term
divergence `MainDivergesTwo k`, bypassing both `PPowHypTwo` and
`DensityHypTwo`.

Supplies proved here:
* `k = 2` (`i = 1`) from the quadratic-residue class `p ≡ 1 (mod 8)`;
* `k = 2 ^ i` for odd `i ≥ 3` from a CRT class forcing admissibility and
  forcing `m + 1` composite at `m = p - i`, so Bang's primitive divisor
  exceeds `p`.

Erdős 479 remains **OPEN**: nothing here claims infinitude of `A k`, and the
signed-equidistribution input of the terminal chain is not touched.
-/

@[expose] public section

open Filter
open Classical
open scoped Topology

namespace ProofGen.Erdos479

/-! ## 1. Reciprocal divergence in one residue class -/

/-- **Reciprocal divergence over one residue class** (wave 7 P1 form): the
partial sums of `1 / p` over primes `p ≡ a [MOD M]` tend to infinity. -/
def APRecipDiverges (M a : ℕ) : Prop :=
  Tendsto
    (fun X : ℕ => ∑ p ∈ (Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ p % M = a % M), (1 : ℝ) / p)
    atTop atTop

/-- **A monotone sequence that does not diverge is bounded.**  Negating
`Tendsto atTop atTop` and using monotonicity. -/
theorem exists_bound_of_not_tendsto_atTop_atTop {s : ℕ → ℝ} (hmono : Monotone s)
    (h : ¬ Tendsto s atTop atTop) : ∃ C, ∀ X, s X ≤ C := by
  rw [tendsto_atTop_atTop] at h
  push Not at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun X => le_of_lt (by
    obtain ⟨Y, hXY, hYX⟩ := hb X
    exact lt_of_le_of_lt (hmono hXY) hYX)⟩

/-- The residue-class indicator of the von Mangoldt function, in `%` form. -/
theorem vonMangoldt_residueClass_natCast_apply {M : ℕ} [NeZero M] (a n : ℕ) :
    ArithmeticFunction.vonMangoldt.residueClass (a : ZMod M) n =
      if n % M = a % M then ArithmeticFunction.vonMangoldt n else 0 := by
  rw [ArithmeticFunction.vonMangoldt.residueClass]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h : n % M = a % M
  · rw [if_pos h, if_pos ((ZMod.natCast_eq_natCast_iff' n a M).mpr h)]
  · rw [if_neg h, if_neg]
    exact fun h' => h ((ZMod.natCast_eq_natCast_iff' n a M).mp h')

/-- The `1 / p`-indicator of the residue class `a mod M` over the primes. -/
noncomputable def apPrimeIndicator (M a : ℕ) (p : ℕ) : ℝ :=
  if p.Prime ∧ p % M = a % M then (1 : ℝ) / p else 0

theorem apPrimeIndicator_nonneg (M a p : ℕ) : 0 ≤ apPrimeIndicator M a p := by
  unfold apPrimeIndicator
  split_ifs with h
  · positivity
  · exact le_refl 0

/-! ### Summability of the pieces at exponent `x > 1` -/

/-- `∑ Λ n / n ^ x` is summable for `x > 1`, by comparison with the
`p`-series (`Λ n ≤ log n ≤ n ^ ((x-1)/2) / ((x-1)/2)`). -/
theorem summable_vonMangoldt_div_rpow {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ x) := by
  have hxhalf : 0 < (x - 1) / 2 := by linarith
  have hgeom : Summable (fun n : ℕ => ((n : ℝ) ^ (-((x + 1) / 2)))) :=
    (Real.summable_nat_rpow).mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hgeom.mul_left (2 / (x - 1)))
  · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) x)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0x : (0 : ℝ) ^ x = 0 := Real.zero_rpow (by linarith)
      have h0e : (0 : ℝ) ^ (-((x + 1) / 2)) = 0 := Real.zero_rpow (by linarith)
      have hΛ0 : ArithmeticFunction.vonMangoldt 0 = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr not_isPrimePow_zero
      simp [Nat.cast_zero, hΛ0, h0x, h0e]
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hΛle : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((x - 1) / 2) / ((x - 1) / 2) :=
        Real.log_le_rpow_div hnpos.le hxhalf
      have hnx : 0 < (n : ℝ) ^ x := Real.rpow_pos_of_pos hnpos x
      refine le_trans (div_le_div_of_nonneg_right hΛle hnx.le) ?_
      refine le_trans (div_le_div_of_nonneg_right hlog hnx.le) ?_
      have heq : (n : ℝ) ^ ((x - 1) / 2) / ((x - 1) / 2) / (n : ℝ) ^ x =
          (2 / (x - 1)) * (n : ℝ) ^ (-((x + 1) / 2)) := by
        rw [div_right_comm, ← Real.rpow_sub hnpos,
          show (x - 1) / 2 - x = -((x + 1) / 2) by ring]
        field_simp
      exact le_of_eq heq

/-- The residue-class Λ-series is summable at exponent `x > 1`. -/
theorem summable_residueClass_div_rpow {M : ℕ} [NeZero M] (a : ZMod M) {x : ℝ}
    (hx : 1 < x) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (summable_vonMangoldt_div_rpow hx)
  · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) x)
  · exact div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt.residueClass_le a n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) x)

/-- The prime part of the residue-class Λ-series is summable at exponent `x > 1`. -/
theorem summable_prime_residueClass_div_rpow {M : ℕ} [NeZero M] (a : ZMod M) {x : ℝ}
    (hx : 1 < x) :
    Summable (fun n : ℕ => (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n
      else 0) / (n : ℝ) ^ x) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (summable_vonMangoldt_div_rpow hx)
  · by_cases h : n.Prime
    · rw [if_pos h]
      exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) x)
    · rw [if_neg h]
      simp
  · by_cases hnp : n.Prime
    · simp only [if_pos hnp]
      exact div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt.residueClass_le a n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) x)
    · simp only [if_neg hnp, zero_div]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg n) x)

/-- The non-prime part of the residue-class Λ-series is summable at exponent
`x ≥ 1` (it is summable at exponent one, and `n ≤ n ^ x`). -/
theorem summable_nonprime_residueClass_div_rpow {M : ℕ} [NeZero M] (a : ZMod M) {x : ℝ}
    (hx : 1 ≤ x) :
    Summable (fun n : ℕ => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n)
      / (n : ℝ) ^ x) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a)
  · by_cases h : n.Prime
    · rw [if_pos h]
      simp
    · rw [if_neg h]
      exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) x)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : (n : ℝ) ≤ (n : ℝ) ^ x := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn1 hx
      refine div_le_div_of_nonneg_left ?_ (by exact_mod_cast hn) hpow
      by_cases h : n.Prime <;> simp [h, ArithmeticFunction.vonMangoldt.residueClass_nonneg]

/-- Splitting the residue-class Λ-series into its prime and non-prime parts. -/
theorem tsum_residueClass_eq_prime_add_nonprime {M : ℕ} [NeZero M] (a : ZMod M) {x : ℝ}
    (hx : 1 < x) :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) =
      (∑' n : ℕ, (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0)
        / (n : ℝ) ^ x) +
      (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n)
        / (n : ℝ) ^ x) := by
  rw [← Summable.tsum_add (summable_prime_residueClass_div_rpow a hx)
    (summable_nonprime_residueClass_div_rpow a hx.le)]
  exact tsum_congr (fun n => by by_cases h : n.Prime <;> simp [h])

/-! ### The prime-part bound with a tail split -/

/-- **Prime-part bound.**  For `x = 1 + δ > 1` and `Y ≥ 2`:
`∑'_{p} Λ(p)[p ≡ a] / p ^ x ≤ log Y · ∑_{i < Y} [i ≡ a] / i
 + δ⁻¹ · ∑'_{k} [k + Y ≡ a] / (k + Y)`,
using `log p ≤ p ^ δ / δ` past `Y` and monotonicity of `log` below `Y`. -/
theorem tsum_prime_residueClass_div_rpow_le {M a : ℕ} [NeZero M] {x : ℝ} (hx : 1 < x)
    {Y : ℕ} (hY : 2 ≤ Y) (hgsum : Summable (apPrimeIndicator M a : ℕ → ℝ)) :
    (∑' n : ℕ, (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass (a : ZMod M) n
        else 0) / (n : ℝ) ^ x) ≤
      Real.log Y * (∑ i ∈ Finset.range Y, apPrimeIndicator M a i) +
        (1 / (x - 1)) * (∑' k, apPrimeIndicator M a (k + Y)) := by
  classical
  have hδ : 0 < x - 1 := by linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
  have hAle : ∀ n : ℕ,
      (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass (a : ZMod M) n else 0)
        / (n : ℝ) ^ x ≤
      if n < Y then Real.log Y * apPrimeIndicator M a n
        else (1 / (x - 1)) * apPrimeIndicator M a n := by
    intro n
    have hfeq : ArithmeticFunction.vonMangoldt.residueClass (a : ZMod M) n =
        if n % M = a % M then ArithmeticFunction.vonMangoldt n else 0 :=
      vonMangoldt_residueClass_natCast_apply a n
    by_cases hnY : n < Y
    · rw [if_pos hnY]
      by_cases hnp : n.Prime
      · rw [if_pos hnp]
        have hnpos : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by have := hnp.two_le; omega : 0 < n)
        by_cases hcl : n % M = a % M
        · rw [hfeq, if_pos hcl]
          simp only [apPrimeIndicator, hnp, hcl, true_and, if_pos]
          have hlogmono : Real.log (n : ℝ) ≤ Real.log Y :=
            Real.log_le_log hnpos (by exact_mod_cast hnY.le)
          have hpow : (n : ℝ) ≤ (n : ℝ) ^ x := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (by have := hnp.two_le; omega : 1 ≤ n)
            simpa using Real.rpow_le_rpow_of_exponent_le hn1 hx.le
          have hlog := ArithmeticFunction.vonMangoldt_apply_prime hnp
          calc ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ x
              = Real.log (n : ℝ) / (n : ℝ) ^ x := by rw [hlog]
            _ ≤ Real.log Y / (n : ℝ) ^ x :=
                div_le_div_of_nonneg_right hlogmono (Real.rpow_nonneg (Nat.cast_nonneg n) x)
            _ ≤ Real.log Y / (n : ℝ) :=
                div_le_div_of_nonneg_left hlogY hnpos hpow
            _ = Real.log Y * (1 / (n : ℝ)) := by ring
        · rw [hfeq, if_neg hcl]
          simp only [apPrimeIndicator, hnp, hcl, true_and, if_neg, not_false_eq_true, mul_zero,
            zero_div, le_refl]
      · rw [if_neg hnp, zero_div]
        have hg0 : apPrimeIndicator M a n = 0 := by simp [apPrimeIndicator, hnp]
        rw [hg0, mul_zero]
    · rw [if_neg hnY]
      by_cases hnp : n.Prime
      · rw [if_pos hnp]
        have hnpos : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by have := hnp.two_le; omega : 0 < n)
        by_cases hcl : n % M = a % M
        · rw [hfeq, if_pos hcl]
          simp only [apPrimeIndicator, hnp, hcl, true_and, if_pos]
          have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (x - 1) / (x - 1) :=
            Real.log_le_rpow_div hnpos.le hδ
          have hlog' := ArithmeticFunction.vonMangoldt_apply_prime hnp
          calc ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ x
              = Real.log (n : ℝ) / (n : ℝ) ^ x := by rw [hlog']
            _ ≤ ((n : ℝ) ^ (x - 1) / (x - 1)) / (n : ℝ) ^ x :=
                div_le_div_of_nonneg_right hlog (Real.rpow_nonneg (Nat.cast_nonneg n) x)
            _ = (1 / (x - 1)) * (1 / (n : ℝ)) := by
                rw [div_right_comm, ← Real.rpow_sub hnpos,
                  show x - 1 - x = -1 by ring, Real.rpow_neg_one]
                field_simp
        · rw [hfeq, if_neg hcl]
          simp only [apPrimeIndicator, hnp, hcl, true_and, if_neg, not_false_eq_true, mul_zero,
            zero_div, le_refl]
      · rw [if_neg hnp, zero_div]
        have hg0 : apPrimeIndicator M a n = 0 := by simp [apPrimeIndicator, hnp]
        rw [hg0, mul_zero]
  -- the comparison series is summable
  have hB1 : Summable (fun n : ℕ => if n < Y then Real.log Y * apPrimeIndicator M a n
      else 0) :=
    summable_of_ne_finset_zero (s := Finset.range Y) (fun n hn => by
      rw [if_neg]
      simpa using hn)
  have hB2 : Summable (fun n : ℕ => if n < Y then 0
      else (1 / (x - 1)) * apPrimeIndicator M a n) := by
    have htailf : Summable (fun n : ℕ => if n < Y then 0 else apPrimeIndicator M a n) := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgsum
      · by_cases h : n < Y <;> simp [h, apPrimeIndicator_nonneg]
      · by_cases h : n < Y <;> simp [h, apPrimeIndicator_nonneg]
    have h : (fun n : ℕ => if n < Y then 0 else (1 / (x - 1)) * apPrimeIndicator M a n) =
        fun n => (1 / (x - 1)) * (if n < Y then 0 else apPrimeIndicator M a n) := by
      ext n; by_cases h : n < Y <;> simp [h]
    rw [h]
    exact htailf.mul_left _
  have hB : Summable (fun n : ℕ => if n < Y then Real.log Y * apPrimeIndicator M a n
      else (1 / (x - 1)) * apPrimeIndicator M a n) := by
    have heq : (fun n : ℕ => if n < Y then Real.log Y * apPrimeIndicator M a n
        else (1 / (x - 1)) * apPrimeIndicator M a n) = fun n =>
        (if n < Y then Real.log Y * apPrimeIndicator M a n else 0) +
        (if n < Y then 0 else (1 / (x - 1)) * apPrimeIndicator M a n) := by
      ext n; by_cases h : n < Y <;> simp [h]
    rw [heq]
    exact hB1.add hB2
  have hle := Summable.tsum_le_tsum hAle
    (summable_prime_residueClass_div_rpow (a : ZMod M) hx) hB
  -- compute the comparison tsum
  have htsumB : (∑' n : ℕ, (if n < Y then Real.log Y * apPrimeIndicator M a n
        else (1 / (x - 1)) * apPrimeIndicator M a n)) =
      Real.log Y * (∑ i ∈ Finset.range Y, apPrimeIndicator M a i) +
        (1 / (x - 1)) * (∑' k, apPrimeIndicator M a (k + Y)) := by
    have heq : (fun n : ℕ => if n < Y then Real.log Y * apPrimeIndicator M a n
        else (1 / (x - 1)) * apPrimeIndicator M a n) = fun n =>
        (if n < Y then Real.log Y * apPrimeIndicator M a n else 0) +
        (if n < Y then 0 else (1 / (x - 1)) * apPrimeIndicator M a n) := by
      ext n; by_cases h : n < Y <;> simp [h]
    rw [heq, Summable.tsum_add hB1 hB2]
    congr 1
    · rw [tsum_eq_sum (s := Finset.range Y) (fun n hn => by
        rw [if_neg (by simpa using hn)])]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n hn => by
        rw [if_pos (Finset.mem_range.mp hn)])
    · have htail_eq : (∑' n : ℕ, (if n < Y then 0 else apPrimeIndicator M a n)) =
          ∑' k, apPrimeIndicator M a (k + Y) := by
        have hfin' : Summable (fun n : ℕ => if n < Y then apPrimeIndicator M a n else 0) :=
          summable_of_ne_finset_zero (s := Finset.range Y) (fun n hn => by
            rw [if_neg]
            simpa using hn)
        have h1 : (∑' n : ℕ, (if n < Y then 0 else apPrimeIndicator M a n)) =
            (∑' n, apPrimeIndicator M a n) - ∑ i ∈ Finset.range Y, apPrimeIndicator M a i := by
          have hsub : (fun n : ℕ => if n < Y then 0 else apPrimeIndicator M a n) =
              fun n => apPrimeIndicator M a n -
                (if n < Y then apPrimeIndicator M a n else 0) := by
            ext n; by_cases h : n < Y <;> simp [h]
          rw [hsub, Summable.tsum_sub hgsum hfin']
          have hfin_eq : (∑ i ∈ Finset.range Y, (if i < Y then apPrimeIndicator M a i else 0)) =
              ∑ i ∈ Finset.range Y, apPrimeIndicator M a i :=
            Finset.sum_congr rfl (fun i hi => by rw [if_pos (Finset.mem_range.mp hi)])
          rw [tsum_eq_sum (s := Finset.range Y)
            (f := fun n => if n < Y then apPrimeIndicator M a n else 0)
            (fun n hn => by rw [if_neg (by simpa using hn)]), hfin_eq]
        have h2 : (∑' n, apPrimeIndicator M a n) -
              ∑ i ∈ Finset.range Y, apPrimeIndicator M a i =
            ∑' k, apPrimeIndicator M a (k + Y) := by
          have := Summable.sum_add_tsum_nat_add' (f := apPrimeIndicator M a) (k := Y)
            ((summable_nat_add_iff Y).mpr hgsum)
          linarith
        exact h1.trans h2
      calc (∑' n : ℕ, (if n < Y then 0 else (1 / (x - 1)) * apPrimeIndicator M a n))
          = ∑' n : ℕ, (1 / (x - 1)) * (if n < Y then 0 else apPrimeIndicator M a n) :=
            tsum_congr (fun n => by by_cases h : n < Y <;> simp [h])
        _ = (1 / (x - 1)) * (∑' n : ℕ, (if n < Y then 0 else apPrimeIndicator M a n)) :=
            tsum_mul_left
        _ = (1 / (x - 1)) * (∑' k, apPrimeIndicator M a (k + Y)) := by rw [htail_eq]
  exact hle.trans (le_of_eq htsumB)

/-! ### The non-prime bound -/

theorem tsum_nonprime_residueClass_div_rpow_le {M : ℕ} [NeZero M] (a : ZMod M) {x : ℝ}
    (hx : 1 ≤ x) :
    (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n)
        / (n : ℝ) ^ x) ≤
      ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n)
        / (n : ℝ) := by
  refine Summable.tsum_le_tsum (fun n => ?_)
    (summable_nonprime_residueClass_div_rpow a hx)
    (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hx
    refine div_le_div_of_nonneg_left ?_ (by exact_mod_cast hn) hpow
    by_cases h : n.Prime <;> simp [h, ArithmeticFunction.vonMangoldt.residueClass_nonneg]

/-! ### Main theorem -/

/-- **Reciprocal divergence in a coprime residue class**, from Mathlib's
quantitative Λ-pole bound: if the reciprocal sum over `p ≡ a [MOD M]`
converged, then `∑' n, Λ(n)·[n ≡ a] / n ^ x` would be uniformly bounded as
`x → 1⁺` (prime part by `log p ≤ p ^ δ / δ` and a tail split, prime-power part
by summability at exponent one), contradicting
`LSeries_residueClass_lower_bound` with its exact pole coefficient
`(φ M)⁻¹ / (x - 1)`. -/
theorem apRecipDiverges_of_coprime {M a : ℕ} (hM : 0 < M) (ha : a.Coprime M) :
    APRecipDiverges M a := by
  classical
  letI : NeZero M := ⟨hM.ne'⟩
  by_contra hconv
  -- The partial sums do not diverge, hence the indicator series is summable.
  have hmono : Monotone (fun X : ℕ => ∑ p ∈ Finset.range (X + 1), apPrimeIndicator M a p) := by
    refine monotone_nat_of_le_succ (fun X => ?_)
    have h := Finset.sum_range_succ (apPrimeIndicator M a) (X + 1)
    rw [show X + 1 + 1 = (X + 1) + 1 from rfl, h]
    exact le_add_of_nonneg_right (apPrimeIndicator_nonneg M a _)
  have hAPsum : ∀ X : ℕ, (∑ p ∈ Finset.range (X + 1), apPrimeIndicator M a p) =
      ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % M = a % M),
        (1 : ℝ) / p := by
    intro X
    rw [Finset.sum_filter]
    rfl
  have hnot : ¬ Tendsto (fun X : ℕ => ∑ p ∈ Finset.range (X + 1), apPrimeIndicator M a p)
      atTop atTop := by
    intro h
    exact hconv (by simpa only [APRecipDiverges, hAPsum] using h)
  obtain ⟨C, hC⟩ := exists_bound_of_not_tendsto_atTop_atTop hmono hnot
  have hC0 : 0 ≤ C := le_trans (by simpa using apPrimeIndicator_nonneg M a 0) (hC 0)
  have hgsum : Summable (apPrimeIndicator M a : ℕ → ℝ) :=
    summable_of_sum_range_le (apPrimeIndicator_nonneg M a) (fun n => by
      rcases n with _ | n
      · simpa using hC0
      · simpa [Nat.succ_eq_add_one] using hC n)
  -- A small tail of the series.
  have hphi : 0 < (M.totient : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hM)
  obtain ⟨Y, hYtail, hY2⟩ : ∃ Y : ℕ,
      (∑' k, apPrimeIndicator M a (k + Y)) < (M.totient : ℝ)⁻¹ / 2 ∧ 2 ≤ Y := by
    have hev : ∀ᶠ Y : ℕ in atTop,
        (∑' k, apPrimeIndicator M a (k + Y)) < (M.totient : ℝ)⁻¹ / 2 := by
      have hmem : Set.Iio ((M.totient : ℝ)⁻¹ / 2) ∈ 𝓝 (0 : ℝ) :=
        isOpen_Iio.mem_nhds (by simp only [Set.mem_Iio]; linarith)
      exact (tendsto_sum_nat_add (apPrimeIndicator M a)).eventually hmem
    obtain ⟨Y, hY⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 2))
    exact ⟨Y, (hY Y le_rfl).1, (hY Y le_rfl).2⟩
  -- The Λ-series in the residue class.
  have hunit : IsUnit ((a : ZMod M)) := (ZMod.isUnit_iff_coprime a M).mpr ha
  obtain ⟨C', hC'⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound
    (a := (a : ZMod M)) hunit
  -- Bound the Λ-series uniformly for `x ∈ (1, 2]`.
  have key : ∀ x : ℝ, x ∈ Set.Ioc 1 2 →
      (M.totient : ℝ)⁻¹ / (x - 1) - C' ≤
        Real.log Y * (∑ i ∈ Finset.range Y, apPrimeIndicator M a i) +
          (∑' k, apPrimeIndicator M a (k + Y)) / (x - 1) +
          (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass
            (a : ZMod M) n) / (n : ℝ)) := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hpole := hC' hx
    have hsplit := tsum_residueClass_eq_prime_add_nonprime (a := (a : ZMod M)) hx1
    have hprime := tsum_prime_residueClass_div_rpow_le (M := M) (a := a) hx1 hY2 hgsum
    have hnonprime := tsum_nonprime_residueClass_div_rpow_le (a := (a : ZMod M)) hx1.le
    have heqT : 1 / (x - 1) * (∑' k, apPrimeIndicator M a (k + Y)) =
        (∑' k, apPrimeIndicator M a (k + Y)) / (x - 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
    linarith
  -- Final contradiction: the coefficient of `1 / (x - 1)` is positive.
  have hA : 0 < (M.totient : ℝ)⁻¹ - (∑' k, apPrimeIndicator M a (k + Y)) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (((Real.log Y * (∑ i ∈ Finset.range Y, apPrimeIndicator M a i) +
    C' + (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass
      (a : ZMod M) n) / (n : ℝ)))) / ((M.totient : ℝ)⁻¹ - (∑' k, apPrimeIndicator M a (k + Y))))
  have hnA : Real.log Y * (∑ i ∈ Finset.range Y, apPrimeIndicator M a i) + C' +
      (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass
        (a : ZMod M) n) / (n : ℝ)) <
      ((M.totient : ℝ)⁻¹ - (∑' k, apPrimeIndicator M a (k + Y))) * ((n : ℝ) + 1) := by
    have h1 : Real.log Y * (∑ i ∈ Finset.range Y, apPrimeIndicator M a i) + C' +
        (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass
          (a : ZMod M) n) / (n : ℝ)) <
        ((M.totient : ℝ)⁻¹ - (∑' k, apPrimeIndicator M a (k + Y))) * (n : ℝ) := by
      have h := mul_lt_mul_of_pos_right hn hA
      rw [div_mul_cancel₀ _ hA.ne'] at h
      simpa [mul_comm] using h
    nlinarith
  -- instantiate the key inequality at `x = 1 + 1/(n+1)`
  have hx : (1 + 1 / ((n : ℝ) + 1)) ∈ Set.Ioc 1 2 := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨by linarith, ?_⟩
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hk := key _ hx
  have hδeq : (1 + 1 / ((n : ℝ) + 1)) - 1 = 1 / ((n : ℝ) + 1) := by ring
  rw [hδeq] at hk
  field_simp at hk
  have hMt : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have hMtinv : (M.totient : ℝ) * (M.totient : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hMt.ne'
  have hscaled := mul_lt_mul_of_pos_left hnA hMt
  have heq : (M.totient : ℝ) * ((M.totient : ℝ)⁻¹ - (∑' k, apPrimeIndicator M a (k + Y))) =
      1 - (M.totient : ℝ) * (∑' k, apPrimeIndicator M a (k + Y)) := by
    rw [mul_sub, hMtinv]
  rw [← mul_assoc, heq] at hscaled
  nlinarith [hscaled, hk]

/-! ## 2. The subsequence target `PPowSubseqTwo` and its consumer -/

/-- **Subsequence target at base 2** (wave 12 R2 form): a set `S` of admissible
primes, all larger than `k.natAbs`, on which `2 ^ p - k` always has a prime
divisor `q > p`, and whose reciprocal sum diverges.  This is the subsequence
form of `PPowHypTwo k`: it suffices for `MainDivergesTwo k` while needing
neither `PPowHypTwo` nor `DensityHypTwo`. -/
def PPowSubseqTwo (k : ℤ) : Prop :=
  ∃ S : Set ℕ, S ⊆ admissibleTwoPrimes k ∧ (∀ p ∈ S, k.natAbs < p) ∧
    (∀ p ∈ S, ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (2 : ℤ) ^ p - k) ∧
    Tendsto (fun X : ℕ => ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p ∈ S), (1 : ℝ) / p)
      atTop atTop

/-- For admissible `p`, `ordTwo p ∣ p - 1`, hence `ordTwo p ≤ p - 1`. -/
theorem ordTwo_le_sub_one {k : ℤ} {p : ℕ} (hp : p ∈ admissibleTwoPrimes k) :
    ordTwo p ≤ p - 1 := by
  obtain ⟨hpPrime, hp2gt, -, -⟩ := hp
  haveI : Fact p.Prime := ⟨hpPrime⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  exact Nat.le_of_dvd (by omega) (ZMod.orderOf_dvd_card_sub_one h2ne0)

/-- **Consumer** (wave 12 R2): if a subsequence `S` of admissible primes has
divergent reciprocal sum and `2 ^ p - k` has a prime divisor `q > p` at every
`p ∈ S`, then the main term diverges.  Pointwise, `q` is a retained divisor
(`mem_bigPrimeDivsTwo_iff` + `not_dvd_ordTwo_of_gt`), so `omegaTwo k p ≥ 1` and
`mainTermTwo k p ≥ 1 / φ(ordTwo p) ≥ 1 / p`. -/
theorem mainDivergesTwo_of_PPowSubseqTwo {k : ℤ} (h : PPowSubseqTwo k) :
    MainDivergesTwo k := by
  classical
  obtain ⟨S, hS, hkS, hsupply, hdiv⟩ := h
  have hle : ∀ X : ℕ,
      (∑ p ∈ (Finset.range (X + 1)).filter (fun p => p ∈ S), (1 : ℝ) / p) ≤ mainTwo k X := by
    intro X
    have h1 : (∑ p ∈ (Finset.range (X + 1)).filter (fun p => p ∈ S), (1 : ℝ) / p) ≤
        ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p ∈ S), mainTermTwo k p := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      rw [Finset.mem_filter] at hp
      obtain ⟨-, hpS⟩ := hp
      have hpadm : p ∈ admissibleTwoPrimes k := hS hpS
      have hpk : k.natAbs < p := hkS p hpS
      obtain ⟨q, hq, hpq, hqdvd⟩ := hsupply p hpS
      have hN : (2 : ℤ) ^ p - k ≠ 0 :=
        two_pow_sub_ne_zero_of_natAbs_add_one_le (by omega)
      have hqmem : q ∈ bigPrimeDivsTwo k p := by
        rw [mem_bigPrimeDivsTwo_iff hN]
        exact ⟨hq, hpq, not_dvd_ordTwo_of_gt hpadm hpq, hqdvd⟩
      have hω : (1 : ℕ) ≤ omegaTwo k p := by
        rw [omegaTwo]
        exact Finset.card_pos.mpr ⟨q, hqmem⟩
      have hωR : (1 : ℝ) ≤ (omegaTwo k p : ℝ) := by exact_mod_cast hω
      have hφpos : 0 < Nat.totient (ordTwo p) :=
        Nat.totient_pos.mpr (ordTwo_pos_of_mem_admFour hpadm)
      have hφp : (Nat.totient (ordTwo p) : ℝ) ≤ (p : ℝ) := by
        have h1 : Nat.totient (ordTwo p) ≤ ordTwo p := Nat.totient_le _
        have h2 : ordTwo p ≤ p - 1 := ordTwo_le_sub_one hpadm
        have h3 : p - 1 ≤ p := Nat.sub_le _ _
        exact_mod_cast le_trans h1 (le_trans h2 h3)
      have hφposR : (0 : ℝ) < (Nat.totient (ordTwo p) : ℝ) := by exact_mod_cast hφpos
      have hstep : (1 : ℝ) / p ≤ 1 / (Nat.totient (ordTwo p) : ℝ) :=
        one_div_le_one_div_of_le hφposR hφp
      have hstep2 : (1 : ℝ) / (Nat.totient (ordTwo p) : ℝ) ≤ mainTermTwo k p := by
        rw [mainTermTwo]
        exact div_le_div_of_nonneg_right hωR (Nat.cast_nonneg _)
      exact le_trans hstep hstep2
    have h2 : (∑ p ∈ (Finset.range (X + 1)).filter (fun p => p ∈ S), mainTermTwo k p) ≤
        mainTwo k X := by
      rw [mainTwo]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => mainTermTwo_nonneg)
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact mem_admLeTwo_iff.mpr ⟨by omega, hS hp.2⟩
    exact le_trans h1 h2
  unfold MainDivergesTwo
  rw [tendsto_atTop_atTop] at hdiv ⊢
  intro b
  obtain ⟨N, hN⟩ := hdiv b
  exact ⟨N, fun n hn => le_trans (hN n hn) (hle n)⟩

/-! ## 3. Transfer of reciprocal divergence to a superset residue class -/

/-- **Divergence transfers past a constant deficit.**  If `f → ∞` and
eventually `f X - C ≤ g X`, then `g → ∞`. -/
theorem tendsto_atTop_of_le_sub_const {f g : ℕ → ℝ} (h : Tendsto f atTop atTop)
    (C : ℝ) (he : ∀ᶠ X in atTop, f X - C ≤ g X) : Tendsto g atTop atTop := by
  rw [tendsto_atTop_atTop] at h ⊢
  intro b
  obtain ⟨N, hN⟩ := h (b + C)
  obtain ⟨N', hN'⟩ := eventually_atTop.mp he
  exact ⟨max N N', fun n hn => by
    have h1 := hN n (le_trans (le_max_left _ _) hn)
    have h2 := hN' n (le_trans (le_max_right _ _) hn)
    linarith⟩

/-- **A superset of a residue class has divergent reciprocal sum.**  If
`S` contains every prime `p > B` in the class `a mod M`, then the reciprocal
sum over `S` diverges whenever the class sum does (Dirichlet).  The difference
between the two sums is the finite initial segment up to `B`. -/
theorem tendsto_sum_filter_of_APRecipDiverges {M a B : ℕ} (h : APRecipDiverges M a)
    {S : Set ℕ} (hS : ∀ p : ℕ, B < p → p.Prime → p % M = a % M → p ∈ S) :
    Tendsto (fun X : ℕ => ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p ∈ S), (1 : ℝ) / p)
      atTop atTop := by
  classical
  set T : ℕ → Finset ℕ := fun X => (Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ p % M = a % M) with hT
  set U : ℕ → Finset ℕ := fun X => (Finset.range (X + 1)).filter (fun p => p ∈ S) with hU
  have hTsum : Tendsto (fun X : ℕ => ∑ p ∈ T X, (1 : ℝ) / p) atTop atTop := h
  have hsub : ∀ X, B ≤ X → T B ⊆ T X := by
    intro X hX
    refine Finset.filter_subset_filter _ ?_
    exact Finset.range_mono (by omega)
  have hdiff : ∀ X, T X \ T B ⊆ U X := by
    intro X p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpTX, hpTB⟩ := hp
    rw [hT, Finset.mem_filter] at hpTX
    rw [hU, Finset.mem_filter]
    obtain ⟨hpX, hpprime, hpmodeq⟩ := hpTX
    refine ⟨hpX, hS p ?_ hpprime hpmodeq⟩
    by_contra hle
    exact hpTB (by
      rw [hT, Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), hpprime, hpmodeq⟩)
  have hsumle : ∀ X, (∑ p ∈ T X \ T B, (1 : ℝ) / p) ≤ ∑ p ∈ U X, (1 : ℝ) / p :=
    fun X => Finset.sum_le_sum_of_subset_of_nonneg (hdiff X) (fun p _ _ => by positivity)
  have hsplit : ∀ X, B ≤ X → (∑ p ∈ T X, (1 : ℝ) / p) =
      (∑ p ∈ T B, (1 : ℝ) / p) + ∑ p ∈ T X \ T B, (1 : ℝ) / p := by
    intro X hX
    rw [← Finset.sum_sdiff (hsub X hX)]
    exact add_comm _ _
  refine tendsto_atTop_of_le_sub_const hTsum (∑ p ∈ T B, (1 : ℝ) / p) ?_
  filter_upwards [eventually_ge_atTop B] with X hX
  have h1 := hsumle X
  have h2 := hsplit X hX
  linarith

/-! ## 4. Supply at `k = 2` from the quadratic-residue class `p ≡ 1 (mod 8)` -/

/-- A prime `p ≡ 1 (mod 8)` exceeds `7`. -/
theorem seven_lt_of_prime_mod_eight_eq_one {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1) :
    7 < p := by
  by_contra h7
  have hmod : p % 8 = p := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at h8
  have h2 := hp.two_le
  omega

/-- **Mod-8 supply**: `PPowSubseqTwo 2` on the primes `p ≡ 1 (mod 8)`, where `2`
is a quadratic residue so Bang's primitive divisor of `2 ^ (p-1) - 1` cannot be
`p` itself; then `q ≥ 2p - 1 > p`.  The reciprocal divergence is
`APRecipDiverges 8 1` (Dirichlet, §1). -/
theorem ppowSubseqTwo_two : PPowSubseqTwo (2 : ℤ) := by
  classical
  have hAP : APRecipDiverges 8 1 := apRecipDiverges_of_coprime (by norm_num) (by norm_num)
  have hsub : ({p : ℕ | p.Prime ∧ p % 8 = 1} : Set ℕ) ⊆ admissibleTwoPrimes 2 := by
    rintro p ⟨hpp, hp8⟩
    have hp7 : 7 < p := seven_lt_of_prime_mod_eight_eq_one hpp hp8
    refine ⟨hpp, by omega, ?_, ?_⟩
    · rintro hdvd
      have hpdvd : p ∣ 2 := by exact_mod_cast hdvd
      have := Nat.le_of_dvd (by norm_num) hpdvd
      omega
    · show orderOf (((2 : ℤ) : ZMod p)) = orderOf (2 : ZMod p)
      push_cast
      rfl
  have hbig : ∀ p ∈ ({p : ℕ | p.Prime ∧ p % 8 = 1} : Set ℕ), (2 : ℤ).natAbs < p := by
    rintro p ⟨hpp, hp8⟩
    have hp7 : 7 < p := seven_lt_of_prime_mod_eight_eq_one hpp hp8
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    omega
  have hsupply : ∀ p ∈ ({p : ℕ | p.Prime ∧ p % 8 = 1} : Set ℕ),
      ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (2 : ℤ) ^ p - 2 := by
    rintro p ⟨hpp, hp8⟩
    have hp7 : 7 < p := seven_lt_of_prime_mod_eight_eq_one hpp hp8
    have hp2 : p ≠ 2 := by omega
    have hm3 : 3 ≤ p - 1 := by omega
    have hm6 : p - 1 ≠ 6 := by omega
    obtain ⟨q, hq, hqdvd, hqord, hmdvd, hmq⟩ :=
      exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one hm3 hm6
    -- `2` is a square modulo `p`, so `ord_p(2) ∣ (p-1)/2`, excluding `q = p`.
    haveI : Fact p.Prime := ⟨hpp⟩
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hisq : IsSquare (2 : ZMod p) :=
      (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
    have hpow : (2 : ZMod p) ^ (p / 2) = 1 := (ZMod.euler_criterion p h2ne0).mp hisq
    have hhalf : orderOf (2 : ZMod p) ∣ p / 2 := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have hqne : q ≠ p := by
      intro hqp
      rw [hqp] at hqord
      rw [hqord] at hhalf
      have hle := Nat.le_of_dvd (by omega) hhalf
      omega
    have h2p : 2 * (p - 1) + 1 ≤ q :=
      two_mul_add_one_le_of_dvd_sub_one (m := p - 1) (q := q) (by omega) (by omega) hmdvd
        (by omega)
    refine ⟨q, hq, by omega, ?_⟩
    have hdvdZ : (q : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := by
      have hdvdNat : (q : ℤ) ∣ (((2 : ℕ) ^ (p - 1) - 1 : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hqdvd
      have hcast : (((2 : ℕ) ^ (p - 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (p - 1) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
        norm_num
      rwa [hcast] at hdvdNat
    have hfac : (2 : ℤ) ^ p - 2 = 2 * ((2 : ℤ) ^ (p - 1) - 1) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1]
      rw [pow_succ]
      ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hdvdZ 2
  refine ⟨_, hsub, hbig, hsupply, ?_⟩
  exact tendsto_sum_filter_of_APRecipDiverges (M := 8) (a := 1) (B := 7) hAP
    (S := {p : ℕ | p.Prime ∧ p % 8 = 1}) (by
      intro p _ hpp hmod
      refine ⟨hpp, ?_⟩
      have h1 : (1 : ℕ) % 8 = 1 := by norm_num
      rw [hmod, h1])

/-- The mod-8 supply gives main-term divergence at `k = 2`. -/
theorem mainDivergesTwo_two : MainDivergesTwo (2 : ℤ) :=
  mainDivergesTwo_of_PPowSubseqTwo ppowSubseqTwo_two

/-! ## 5. Mod-arithmetic helpers for the CRT class -/

/-- If `x ≡ 2 (mod i)` and `ℓ ∣ i`, then `x ≡ 2 (mod ℓ)`. -/
theorem mod_eq_two_mod_of_modEq_two {i x ℓ : ℕ} (hxi : x % i = 2 % i) (hℓi : ℓ ∣ i) :
    x % ℓ = 2 % ℓ := by
  rw [← Nat.mod_mod_of_dvd x hℓi, hxi, Nat.mod_mod_of_dvd 2 hℓi]

/-- If `x ≡ 2 (mod i)` and `ℓ > 2` divides `i`, then `x % ℓ = 2`. -/
theorem mod_eq_two_of_modEq_two {i x ℓ : ℕ} (hxi : x % i = 2 % i) (hℓ2 : 2 < ℓ)
    (hℓi : ℓ ∣ i) : x % ℓ = 2 := by
  rw [mod_eq_two_mod_of_modEq_two hxi hℓi, Nat.mod_eq_of_lt hℓ2]

/-- A prime divisor `ℓ` of the odd number `i` is not `2`. -/
theorem ne_two_of_dvd_odd {ℓ i : ℕ} (hi : Odd i) (hℓi : ℓ ∣ i) : ℓ ≠ 2 := by
  rintro rfl
  obtain ⟨t, ht⟩ := hi
  obtain ⟨s, hs⟩ := hℓi
  omega

/-- `ℓ ∤ x` when `x ≡ 2 (mod i)` and the odd prime `ℓ` divides `i`. -/
theorem not_dvd_of_modEq_two {i x ℓ : ℕ} (hxi : x % i = 2 % i) (hℓ : ℓ.Prime)
    (hℓne2 : ℓ ≠ 2) (hℓi : ℓ ∣ i) : ¬ ℓ ∣ x := by
  have hx := mod_eq_two_of_modEq_two hxi (by have := hℓ.two_le; omega) hℓi
  intro hdvd
  rw [Nat.mod_eq_zero_of_dvd hdvd] at hx
  exact two_ne_zero hx.symm

/-- `ℓ ∤ x - 1` when `x ≡ 2 (mod i)` and the odd prime `ℓ` divides `i`: write
`x = ℓ * (x / ℓ) + 2`, so `x - 1 = ℓ * (x / ℓ) + 1`. -/
theorem not_dvd_sub_one_of_modEq_two {i x ℓ : ℕ} (hxi : x % i = 2 % i) (hℓ : ℓ.Prime)
    (hℓne2 : ℓ ≠ 2) (hℓi : ℓ ∣ i) : ¬ ℓ ∣ x - 1 := by
  have hx := mod_eq_two_of_modEq_two hxi (by have := hℓ.two_le; omega) hℓi
  have hx_eq : x = ℓ * (x / ℓ) + 2 := by
    have := Nat.div_add_mod x ℓ
    omega
  have hx1 : x - 1 = ℓ * (x / ℓ) + 1 := by omega
  intro hdvd
  have hdvd2 : ℓ ∣ ℓ * (x / ℓ) := dvd_mul_right ℓ _
  have hdvd1 : ℓ ∣ (x - 1) - ℓ * (x / ℓ) := Nat.dvd_sub hdvd hdvd2
  rw [show (x - 1) - ℓ * (x / ℓ) = 1 by omega] at hdvd1
  have hle1 := Nat.le_of_dvd (by norm_num) hdvd1
  have := hℓ.two_le
  omega

/-! ## 6. Admissibility forced by the congruence `p ≡ 2 (mod i)` -/

/-- **Admissibility is congruence-forced at `k = 2 ^ i`**: if `p` is an odd
prime with `p ≡ 2 (mod i)` (`i` odd), then every prime `ℓ ∣ i` satisfies
`ℓ ∤ p - 1`, so `gcd (ord_p 2) i = 1` and
`ord_p(2 ^ i) = ord_p(2) / gcd (ord_p 2) i = ord_p(2)`. -/
theorem admissibleTwoPrimes_two_pow_of_odd_of_modEq {i p : ℕ} (hi : Odd i) (hp : p.Prime)
    (hp2 : 2 < p) (hpi : p % i = 2 % i) : p ∈ admissibleTwoPrimes ((2 : ℤ) ^ i) := by
  have hi0 : i ≠ 0 := by obtain ⟨t, ht⟩ := hi; omega
  refine ⟨hp, hp2, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hpdvd : p ∣ 2 ^ i := by
      have hZ : (p : ℤ) ∣ (2 : ℤ) ^ i := ⟨c, hc⟩
      exact_mod_cast hZ
    have h2dvd : p ∣ 2 := hp.dvd_of_dvd_pow hpdvd
    have hle := Nat.le_of_dvd (by norm_num) h2dvd
    omega
  · haveI : Fact p.Prime := ⟨hp⟩
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have horddvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hgcd : Nat.gcd (orderOf (2 : ZMod p)) i = 1 := by
      by_contra hne
      obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
      have hℓi : ℓ ∣ i := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
      have hℓne2 : ℓ ≠ 2 := ne_two_of_dvd_odd hi hℓi
      have hℓord : ℓ ∣ orderOf (2 : ZMod p) := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
      exact not_dvd_sub_one_of_modEq_two hpi hℓ hℓne2 hℓi (dvd_trans hℓord horddvd)
    have hcast : (((2 : ℤ) ^ i : ℤ) : ZMod p) = (2 : ZMod p) ^ i := by
      push_cast
      rfl
    rw [hcast, orderOf_pow' (x := (2 : ZMod p)) hi0, hgcd, Nat.div_one]

/-! ## 7. Bang supply for `k = 2 ^ i` -/

/-- **Bang supply**: for an odd prime `p` with `p ≡ i (mod 8)`, `i + 6 < p` and
`2 i ≤ p`, the number `2 ^ p - 2 ^ i = 2 ^ i (2 ^ (p-i) - 1)` has a prime divisor
`q > p`.  Bang at `m = p - i` gives `q ≥ m + 1`; `q = m + 1` is impossible
because then `q ≡ 1 (mod 8)`, `2` is a square mod `q`, and Euler's criterion
gives `ord_q(2) ∣ (q-1)/2 = m/2 < m = ord_q(2)`. -/
theorem exists_prime_gt_dvd_two_pow_sub_two_pow {i p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = i % 8) (hpi6 : i + 6 < p) (hp2i : 2 * i ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (2 : ℤ) ^ p - (2 : ℤ) ^ i := by
  have hm3 : 3 ≤ p - i := by omega
  have hm6 : p - i ≠ 6 := by omega
  obtain ⟨q, hq, hqdvd, hqord, hmdvd, hmq⟩ :=
    exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one hm3 hm6
  have hqne : q ≠ p - i + 1 := by
    intro hqeq
    have hm8 : (p - i) % 8 = 0 := Nat.sub_mod_eq_zero_of_mod_eq hp8
    have hq8 : q % 8 = 1 := by
      rw [hqeq, Nat.add_mod, hm8]
    haveI : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := by omega
    have h2ne0 : (2 : ZMod q) ≠ 0 := by
      intro hz
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hisq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
    have hpow : (2 : ZMod q) ^ (q / 2) = 1 := (ZMod.euler_criterion q h2ne0).mp hisq
    have hhalf : orderOf (2 : ZMod q) ∣ q / 2 := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [hqord, hqeq] at hhalf
    have hle := Nat.le_of_dvd (by omega) hhalf
    omega
  have h2m : 2 * (p - i) + 1 ≤ q :=
    two_mul_add_one_le_of_dvd_sub_one (m := p - i) (q := q) (by omega) (by omega) hmdvd
      (by omega)
  refine ⟨q, hq, by omega, ?_⟩
  have hdvdZ : (q : ℤ) ∣ (2 : ℤ) ^ (p - i) - 1 := by
    have hdvdNat : (q : ℤ) ∣ (((2 : ℕ) ^ (p - i) - 1 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hqdvd
    have hcast : (((2 : ℕ) ^ (p - i) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (p - i) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
      norm_num
    rwa [hcast] at hdvdNat
  have hfac : (2 : ℤ) ^ p - (2 : ℤ) ^ i = (2 : ℤ) ^ i * ((2 : ℤ) ^ (p - i) - 1) := by
    have hip : i ≤ p := by omega
    have h1 : (2 : ℤ) ^ p = (2 : ℤ) ^ i * (2 : ℤ) ^ (p - i) := by
      rw [← pow_add, show i + (p - i) = p by omega]
    rw [h1]
    ring
  rw [hfac]
  exact dvd_mul_of_dvd_right hdvdZ _

/-! ## 8. The CRT class for odd `i ≥ 3` -/

/-- **CRT supply for odd `i ≥ 3`**: on the class `p ≡ i [MOD 8]`,
`p ≡ 2 [MOD i]`, admissibility is forced, Bang beats `p`, and the class has
divergent reciprocal sum (`apRecipDiverges_of_coprime`, §1). -/
theorem ppowSubseqTwo_two_pow_of_odd {i : ℕ} (hi : Odd i) (hi3 : 3 ≤ i) :
    PPowSubseqTwo ((2 : ℤ) ^ i) := by
  classical
  have hco : Nat.Coprime 8 i := by
    rw [show 8 = 2 ^ 3 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact hi.coprime_two_left
  let a := (Nat.chineseRemainder hco i 2).val
  have ha8 : a % 8 = i % 8 := (Nat.chineseRemainder hco i 2).prop.1
  have hai : a % i = 2 % i := (Nat.chineseRemainder hco i 2).prop.2
  let B := 2 ^ i + 2 * i + 6
  let S : Set ℕ := {p : ℕ | p.Prime ∧ p % (8 * i) = a % (8 * i) ∧ B < p}
  have hBval : B = 2 ^ i + 2 * i + 6 := rfl
  have hSB : ∀ p : ℕ, B < p → p.Prime → p % (8 * i) = a % (8 * i) → p ∈ S :=
    fun p hB hp hmod => ⟨hp, hmod, hB⟩
  have hpi_of : ∀ p : ℕ, p % (8 * i) = a % (8 * i) → p % i = 2 % i := by
    intro p hpmod
    rw [← Nat.mod_mod_of_dvd p (dvd_mul_left i 8), hpmod,
      Nat.mod_mod_of_dvd a (dvd_mul_left i 8), hai]
  have hp8_of : ∀ p : ℕ, p % (8 * i) = a % (8 * i) → p % 8 = i % 8 := by
    intro p hpmod
    rw [← Nat.mod_mod_of_dvd p (dvd_mul_right 8 i), hpmod,
      Nat.mod_mod_of_dvd a (dvd_mul_right 8 i), ha8]
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    calc a % 2 = a % 8 % 2 := (Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 8)).symm
      _ = i % 8 % 2 := by rw [ha8]
      _ = i % 2 := Nat.mod_mod_of_dvd i (by norm_num)
      _ = 1 := Nat.odd_iff.mp hi
  have h8a : Nat.Coprime 8 a := by
    rw [show 8 = 2 ^ 3 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact ha_odd.coprime_two_left
  have hia : Nat.Coprime i a := by
    by_contra hne
    rw [Nat.coprime_iff_gcd_eq_one] at hne
    obtain ⟨ℓ, hℓ, hℓdvd⟩ := Nat.exists_prime_and_dvd hne
    have hℓi : ℓ ∣ i := dvd_trans hℓdvd (Nat.gcd_dvd_left _ _)
    have hℓa : ℓ ∣ a := dvd_trans hℓdvd (Nat.gcd_dvd_right _ _)
    exact not_dvd_of_modEq_two hai hℓ (ne_two_of_dvd_odd hi hℓi) hℓi hℓa
  have hacop : Nat.Coprime a (8 * i) := h8a.symm.mul_right hia.symm
  refine ⟨S, ?hsub, ?hbig, ?hsupply, ?hdiv⟩
  · intro p hpS
    obtain ⟨hp, hpmod, hB⟩ := hpS
    exact admissibleTwoPrimes_two_pow_of_odd_of_modEq hi hp
      (by rw [hBval] at hB; have h := Nat.one_le_two_pow (n := i); omega)
      (hpi_of p hpmod)
  · intro p hpS
    obtain ⟨hp, hpmod, hB⟩ := hpS
    show ((2 : ℤ) ^ i).natAbs < p
    have hlt : 2 ^ i < p := by rw [hBval] at hB; omega
    have h2 : ((2 : ℤ) ^ i).natAbs = 2 ^ i := by
      rw [Int.natAbs_pow]
      rfl
    rw [h2]
    exact hlt
  · intro p hpS
    obtain ⟨hp, hpmod, hB⟩ := hpS
    exact exists_prime_gt_dvd_two_pow_sub_two_pow hp (hp8_of p hpmod)
      (by rw [hBval] at hB; have h := Nat.one_le_two_pow (n := i); omega)
      (by rw [hBval] at hB; have h := Nat.one_le_two_pow (n := i); omega)
  · exact tendsto_sum_filter_of_APRecipDiverges (M := 8 * i) (a := a) (B := B)
      (apRecipDiverges_of_coprime (by omega) hacop) hSB

/-- **Odd-`i` CRT supply gives main-term divergence** at `k = 2 ^ i`. -/
theorem mainDivergesTwo_two_pow_of_odd_of_three_le {i : ℕ} (hi : Odd i) (hi3 : 3 ≤ i) :
    MainDivergesTwo ((2 : ℤ) ^ i) :=
  mainDivergesTwo_of_PPowSubseqTwo (ppowSubseqTwo_two_pow_of_odd hi hi3)

/-- **Main-term divergence at `k = 2 ^ i` for every odd `i`** (`i = 1` is the
mod-8 case `mainDivergesTwo_two`). -/
theorem mainDivergesTwo_two_pow_of_odd {i : ℕ} (hi : Odd i) :
    MainDivergesTwo ((2 : ℤ) ^ i) := by
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · have hi1 : i = 1 := by obtain ⟨t, ht⟩ := hi; omega
    subst hi1
    simpa using mainDivergesTwo_two
  · exact mainDivergesTwo_two_pow_of_odd_of_three_le hi h3

end ProofGen.Erdos479
