module

public import ProofGen.Erdos479.Phase101MasterCorollaries
public import ProofGen.Erdos479.Phase82MoreK
public import ProofGen.Erdos479.Phase76Capstone

/-!
# Erdős Problem 479: Phase 102 — Master corollaries at `k = 12, 14, 22, 26, -10, -14`

This file extends the Phase 101 master corollaries to the six values
`k ∈ {12, 14, 22, 26, -10, -14}` by the Phase 76/82 finite-check
machinery.  For each `k` it discharges unconditionally:

- `HrAll k` via an odd prime witness `r₀` with
  `padicValRat r₀ (k : ℚ) = 1` (`r₀ = 3, 7, 11, 13, 5, 7` respectively),
  using Phase 82's generic criterion `HrAll_of_val_mem`;
- `DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational
  value of `deltaSumOver k (primeSetUpTo yB)` recorded in the
  `deltaSumOver_<k>_primeSetUpTo_<yB>` theorem: primes `∤ k` are
  factored out by Phase 75's `deltaSumOver_insert_prime` (with
  `d2InvAtPrime_of_not_dvd`), leaving the base alternating sum over
  `{2, r₀}`, whose sixteen `arithC` terms are evaluated from the
  `d2arith` values.  Every `quarticArith` condition is false since
  `sqfInt k = sqfInt (4k) ∉ {±1}` for all six values.

It then applies the Phase 100 master theorem
`A_infinite_of_uniformSplit_abc_HTAD` to obtain
`A_<k>_infinite_of_uniformSplit_abc_HTAD` under exactly the three
open named hypotheses `UniformSplitPrimeUpperHypFour k`,
`AbcConjecture`, and `HTADFour k`.

Conditional only; Erdős 479 remains open.  No infinitude is claimed
unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## k = 12 (witness prime 3, base primes {2, 3}) -/
theorem squarefree102_twelve_nat_6 : Squarefree (6 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 6 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 3 := by
    by_contra h
    have hb : 3 ≤ x := by omega
    have hbb : 3 * 3 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx

theorem sqfInt102_twelve_base_3 : sqfInt (3 : ℤ) = 3 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 3).squarefree)

theorem sqfInt102_twelve_base_6 : sqfInt (6 : ℤ) = 6 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree102_twelve_nat_6)

theorem sqfInt102_twelve_self : sqfInt (12 : ℤ) = 3 := by
  rw [show (12 : ℤ) = 3 * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt102_twelve_base_3]

theorem sqfInt102_twelve_four : sqfInt (48 : ℤ) = 3 := by
  rw [show (48 : ℤ) = (12 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt102_twelve_self]

theorem sqfInt102_twelve_12 : sqfInt (12 : ℤ) = 3 := by
  rw [show (12 : ℤ) = (3 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twelve_base_3]
theorem sqfInt102_twelve_neg_12 : sqfInt (-12 : ℤ) = -3 := by
  rw [show (-12 : ℤ) = -(12 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twelve_12]

theorem sqfInt102_twelve_24 : sqfInt (24 : ℤ) = 6 := by
  rw [show (24 : ℤ) = (6 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twelve_base_6]
theorem sqfInt102_twelve_neg_24 : sqfInt (-24 : ℤ) = -6 := by
  rw [show (-24 : ℤ) = -(24 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twelve_24]

theorem sqfInt102_twelve_96 : sqfInt (96 : ℤ) = 6 := by
  rw [show (96 : ℤ) = (6 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twelve_base_6]
theorem sqfInt102_twelve_neg_96 : sqfInt (-96 : ℤ) = -6 := by
  rw [show (-96 : ℤ) = -(96 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twelve_96]

theorem sqfInt102_twelve_1728 : sqfInt (1728 : ℤ) = 3 := by
  rw [show (1728 : ℤ) = (3 : ℤ) * (24 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twelve_base_3]
theorem sqfInt102_twelve_neg_1728 : sqfInt (-1728 : ℤ) = -3 := by
  rw [show (-1728 : ℤ) = -(1728 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twelve_1728]

theorem sqfInt102_twelve_3456 : sqfInt (3456 : ℤ) = 6 := by
  rw [show (3456 : ℤ) = (6 : ℤ) * (24 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twelve_base_6]
theorem sqfInt102_twelve_neg_3456 : sqfInt (-3456 : ℤ) = -6 := by
  rw [show (-3456 : ℤ) = -(3456 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twelve_3456]

theorem disc102_twelve_12 : (quadDisc (sqfInt (12 : ℤ))).natAbs = 12 := by
  rw [sqfInt102_twelve_12]; norm_num [quadDisc]
theorem disc102_twelve_neg_12 : (quadDisc (sqfInt (-12 : ℤ))).natAbs = 3 := by
  rw [sqfInt102_twelve_neg_12]; norm_num [quadDisc]

theorem disc102_twelve_24 : (quadDisc (sqfInt (24 : ℤ))).natAbs = 24 := by
  rw [sqfInt102_twelve_24]; norm_num [quadDisc]
theorem disc102_twelve_neg_24 : (quadDisc (sqfInt (-24 : ℤ))).natAbs = 24 := by
  rw [sqfInt102_twelve_neg_24]; norm_num [quadDisc]

theorem disc102_twelve_96 : (quadDisc (sqfInt (96 : ℤ))).natAbs = 24 := by
  rw [sqfInt102_twelve_96]; norm_num [quadDisc]
theorem disc102_twelve_neg_96 : (quadDisc (sqfInt (-96 : ℤ))).natAbs = 24 := by
  rw [sqfInt102_twelve_neg_96]; norm_num [quadDisc]

theorem disc102_twelve_1728 : (quadDisc (sqfInt (1728 : ℤ))).natAbs = 12 := by
  rw [sqfInt102_twelve_1728]; norm_num [quadDisc]
theorem disc102_twelve_neg_1728 : (quadDisc (sqfInt (-1728 : ℤ))).natAbs = 3 := by
  rw [sqfInt102_twelve_neg_1728]; norm_num [quadDisc]

theorem disc102_twelve_3456 : (quadDisc (sqfInt (3456 : ℤ))).natAbs = 24 := by
  rw [sqfInt102_twelve_3456]; norm_num [quadDisc]
theorem disc102_twelve_neg_3456 : (quadDisc (sqfInt (-3456 : ℤ))).natAbs = 24 := by
  rw [sqfInt102_twelve_neg_3456]; norm_num [quadDisc]

theorem not_quarticArith102_twelve (l : ℕ) : ¬ quarticArith l (12 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_twelve_self] at h <;> norm_num at h

theorem not_quarticArith102_twelve_four (l : ℕ) : ¬ quarticArith l (48 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_twelve_four] at h <;> norm_num at h

theorem factorization102_twelve_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization102_twelve_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization102_twelve_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem multiplicity102_twelve_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization102_twelve_6

theorem multiplicity102_twelve_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization102_twelve_12

theorem oddPart102_twelve_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization102_twelve_3]; norm_num
theorem oddPart102_twelve_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization102_twelve_6]; norm_num
theorem totient102_twelve_6 : (6 : ℕ).totient = 2 := by decide
theorem totient102_twelve_12 : (12 : ℕ).totient = 4 := by decide

theorem d2arith_twelve_1_1 : d2arith 1 1 12 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_1_2 : d2arith 1 2 12 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_1_3 : d2arith 1 3 12 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_1_6 : d2arith 1 6 12 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_2_1 : d2arith 2 1 12 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_2_2 : d2arith 2 2 12 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_2_3 : d2arith 2 3 12 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_2_6 : d2arith 2 6 12 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_3_1 : d2arith 3 1 12 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_3_2 : d2arith 3 2 12 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_3_3 : d2arith 3 3 12 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_3_6 : d2arith 3 6 12 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_6_1 : d2arith 6 1 12 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_6_2 : d2arith 6 2 12 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_6_3 : d2arith 6 3 12 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twelve_6_6 : d2arith 6 6 12 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twelve_neg_3456, disc102_twelve_neg_1728, disc102_twelve_neg_96, disc102_twelve_neg_24, disc102_twelve_neg_12, disc102_twelve_12, disc102_twelve_24, disc102_twelve_96, disc102_twelve_1728, disc102_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twelve_6, multiplicity102_twelve_12, not_quarticArith102_twelve, not_quarticArith102_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_twelve_1_1 : arithC 12 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_1_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_1_2 : arithC 12 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_1_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_1_3 : arithC 12 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_1_3, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_1_6 : arithC 12 1 6 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_1_6, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_2_1 : arithC 12 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_2_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_2_2 : arithC 12 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_2_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_2_3 : arithC 12 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_2_3, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_2_6 : arithC 12 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_2_6, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_3_1 : arithC 12 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_3_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_3_2 : arithC 12 3 2 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_3_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_3_3 : arithC 12 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_3_3, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_3_6 : arithC 12 3 6 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_3_6, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_6_1 : arithC 12 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_6_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_6_2 : arithC 12 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_6_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_6_3 : arithC 12 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_6_3, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

theorem arithC_twelve_6_6 : arithC 12 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twelve_6_6, oddPartN_one_val, oddPartN_two_val, oddPart102_twelve_3, oddPart102_twelve_6, totient_two_val, totient_four_val, totient102_twelve_6, totient102_twelve_12]

/-- The base alternating sum over `{2, 3}` at `k = 12`: exact value `5 / 18`. -/
theorem deltaSumOver_twelve_two_3 : deltaSumOver 12 {2, 3} = 5 / 18 := by
  have hpow : ({2, 3} : Finset ℕ).powerset = {∅, {2}, {3}, {2, 3}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_twelve_1_1, arithC_twelve_1_2, arithC_twelve_1_3, arithC_twelve_1_6, arithC_twelve_2_1, arithC_twelve_2_2, arithC_twelve_2_3, arithC_twelve_2_6, arithC_twelve_3_1, arithC_twelve_3_2, arithC_twelve_3_3, arithC_twelve_3_6, arithC_twelve_6_1, arithC_twelve_6_2, arithC_twelve_6_3, arithC_twelve_6_6]

theorem primeSetUpTo_twelve_eq : primeSetUpTo 12 = insert 11 (insert 7 (insert 5 ({2, 3}))) := by decide

/-- The base sum at `k = 12`, `yB = 12`: exact value `4343417 / 18295200 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_twelve_primeSetUpTo_12 :
    deltaSumOver 12 (primeSetUpTo 12) = 4343417 / 18295200 := by
  have hP102_twelve_11 : ∀ q' ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_twelve_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3})) : Finset ℕ) := by decide
  have hD2102_twelve_11 : D2InvAtPrime (12 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twelve_7 : ∀ q' ∈ (insert 5 ({2, 3}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm102_twelve_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hD2102_twelve_7 : D2InvAtPrime (12 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twelve_5 : ∀ q' ∈ ({2, 3} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm102_twelve_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hD2102_twelve_5 : D2InvAtPrime (12 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_twelve_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm102_twelve_11 hP102_twelve_11 hD2102_twelve_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm102_twelve_7 hP102_twelve_7 hD2102_twelve_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm102_twelve_5 hP102_twelve_5 hD2102_twelve_5, deltaSumOver_twelve_two_3]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 12`** (`yB = 12`, value `4343417 / 18295200 > 0`). -/
theorem deltaBasePosFour_twelve : DeltaBasePosFour (12 : ℤ) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [deltaSumOver_twelve_primeSetUpTo_12]
  norm_num

/-- `padicValRat 3 (12 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_twelve : padicValRat 3 (12 : ℚ) = 1 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (12 : ℚ) = 2 ^ 2 * 3 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 12` discharged** (witness prime `3`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_twelve : HrAll (12 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_twelve⟩

/-- **Master-route corollary at `k = 12`: `(A 12).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 12`, `AbcConjecture`, and `HTADFour 12`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_twelve_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (12 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (12 : ℤ)) :
    (A (12 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨6, by norm_num⟩ hrAll_twelve deltaBasePosFour_twelve hU habc hhtad
/-! ## k = 14 (witness prime 7, base primes {2, 7}) -/
theorem squarefree102_fourteen_nat_14 : Squarefree (14 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 14 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 4 := by
    by_contra h
    have hb : 4 ≤ x := by omega
    have hbb : 4 * 4 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx

theorem sqfInt102_fourteen_base_7 : sqfInt (7 : ℤ) = 7 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 7).squarefree)

theorem sqfInt102_fourteen_base_14 : sqfInt (14 : ℤ) = 14 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree102_fourteen_nat_14)

theorem sqfInt102_fourteen_self : sqfInt (14 : ℤ) = 14 := by
  exact sqfInt102_fourteen_base_14

theorem sqfInt102_fourteen_four : sqfInt (56 : ℤ) = 14 := by
  rw [show (56 : ℤ) = (14 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt102_fourteen_self]

theorem sqfInt102_fourteen_14 : sqfInt (14 : ℤ) = 14 := by
  exact sqfInt102_fourteen_base_14
theorem sqfInt102_fourteen_neg_14 : sqfInt (-14 : ℤ) = -14 := by
  rw [show (-14 : ℤ) = -(14 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_fourteen_14]

theorem sqfInt102_fourteen_28 : sqfInt (28 : ℤ) = 7 := by
  rw [show (28 : ℤ) = (7 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_fourteen_base_7]
theorem sqfInt102_fourteen_neg_28 : sqfInt (-28 : ℤ) = -7 := by
  rw [show (-28 : ℤ) = -(28 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_fourteen_28]

theorem sqfInt102_fourteen_1792 : sqfInt (1792 : ℤ) = 7 := by
  rw [show (1792 : ℤ) = (7 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_fourteen_base_7]
theorem sqfInt102_fourteen_neg_1792 : sqfInt (-1792 : ℤ) = -7 := by
  rw [show (-1792 : ℤ) = -(1792 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_fourteen_1792]

theorem sqfInt102_fourteen_105413504 : sqfInt (105413504 : ℤ) = 14 := by
  rw [show (105413504 : ℤ) = (14 : ℤ) * (2744 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_fourteen_base_14]
theorem sqfInt102_fourteen_neg_105413504 : sqfInt (-105413504 : ℤ) = -14 := by
  rw [show (-105413504 : ℤ) = -(105413504 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_fourteen_105413504]

theorem sqfInt102_fourteen_210827008 : sqfInt (210827008 : ℤ) = 7 := by
  rw [show (210827008 : ℤ) = (7 : ℤ) * (5488 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_fourteen_base_7]
theorem sqfInt102_fourteen_neg_210827008 : sqfInt (-210827008 : ℤ) = -7 := by
  rw [show (-210827008 : ℤ) = -(210827008 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_fourteen_210827008]

theorem disc102_fourteen_14 : (quadDisc (sqfInt (14 : ℤ))).natAbs = 56 := by
  rw [sqfInt102_fourteen_14]; norm_num [quadDisc]
theorem disc102_fourteen_neg_14 : (quadDisc (sqfInt (-14 : ℤ))).natAbs = 56 := by
  rw [sqfInt102_fourteen_neg_14]; norm_num [quadDisc]

theorem disc102_fourteen_28 : (quadDisc (sqfInt (28 : ℤ))).natAbs = 28 := by
  rw [sqfInt102_fourteen_28]; norm_num [quadDisc]
theorem disc102_fourteen_neg_28 : (quadDisc (sqfInt (-28 : ℤ))).natAbs = 7 := by
  rw [sqfInt102_fourteen_neg_28]; norm_num [quadDisc]

theorem disc102_fourteen_1792 : (quadDisc (sqfInt (1792 : ℤ))).natAbs = 28 := by
  rw [sqfInt102_fourteen_1792]; norm_num [quadDisc]
theorem disc102_fourteen_neg_1792 : (quadDisc (sqfInt (-1792 : ℤ))).natAbs = 7 := by
  rw [sqfInt102_fourteen_neg_1792]; norm_num [quadDisc]

theorem disc102_fourteen_105413504 : (quadDisc (sqfInt (105413504 : ℤ))).natAbs = 56 := by
  rw [sqfInt102_fourteen_105413504]; norm_num [quadDisc]
theorem disc102_fourteen_neg_105413504 : (quadDisc (sqfInt (-105413504 : ℤ))).natAbs = 56 := by
  rw [sqfInt102_fourteen_neg_105413504]; norm_num [quadDisc]

theorem disc102_fourteen_210827008 : (quadDisc (sqfInt (210827008 : ℤ))).natAbs = 28 := by
  rw [sqfInt102_fourteen_210827008]; norm_num [quadDisc]
theorem disc102_fourteen_neg_210827008 : (quadDisc (sqfInt (-210827008 : ℤ))).natAbs = 7 := by
  rw [sqfInt102_fourteen_neg_210827008]; norm_num [quadDisc]

theorem not_quarticArith102_fourteen (l : ℕ) : ¬ quarticArith l (14 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_fourteen_self] at h <;> norm_num at h

theorem not_quarticArith102_fourteen_four (l : ℕ) : ¬ quarticArith l (56 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_fourteen_four] at h <;> norm_num at h

theorem factorization102_fourteen_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization102_fourteen_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization102_fourteen_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem multiplicity102_fourteen_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization102_fourteen_14

theorem multiplicity102_fourteen_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization102_fourteen_28

theorem oddPart102_fourteen_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization102_fourteen_7]; norm_num
theorem oddPart102_fourteen_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization102_fourteen_14]; norm_num
theorem totient102_fourteen_14 : (14 : ℕ).totient = 6 := by decide
theorem totient102_fourteen_28 : (28 : ℕ).totient = 12 := by decide

theorem d2arith_fourteen_1_1 : d2arith 1 1 14 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_1_2 : d2arith 1 2 14 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_1_7 : d2arith 1 7 14 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_1_14 : d2arith 1 14 14 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_2_1 : d2arith 2 1 14 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_2_2 : d2arith 2 2 14 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_2_7 : d2arith 2 7 14 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_2_14 : d2arith 2 14 14 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_7_1 : d2arith 7 1 14 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_7_2 : d2arith 7 2 14 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_7_7 : d2arith 7 7 14 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_7_14 : d2arith 7 14 14 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_14_1 : d2arith 14 1 14 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_14_2 : d2arith 14 2 14 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_14_7 : d2arith 14 7 14 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fourteen_14_14 : d2arith 14 14 14 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_fourteen_neg_210827008, disc102_fourteen_neg_105413504, disc102_fourteen_neg_1792, disc102_fourteen_neg_28, disc102_fourteen_neg_14, disc102_fourteen_14, disc102_fourteen_28, disc102_fourteen_1792, disc102_fourteen_105413504, disc102_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_fourteen_14, multiplicity102_fourteen_28, not_quarticArith102_fourteen, not_quarticArith102_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_fourteen_1_1 : arithC 14 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_1_1, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_1_2 : arithC 14 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_1_2, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_1_7 : arithC 14 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_1_7, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_1_14 : arithC 14 1 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_1_14, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_2_1 : arithC 14 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_2_1, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_2_2 : arithC 14 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_2_2, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_2_7 : arithC 14 2 7 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_2_7, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_2_14 : arithC 14 2 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_2_14, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_7_1 : arithC 14 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_7_1, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_7_2 : arithC 14 7 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_7_2, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_7_7 : arithC 14 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_7_7, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_7_14 : arithC 14 7 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_7_14, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_14_1 : arithC 14 14 1 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_14_1, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_14_2 : arithC 14 14 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_14_2, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_14_7 : arithC 14 14 7 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_14_7, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

theorem arithC_fourteen_14_14 : arithC 14 14 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fourteen_14_14, oddPartN_one_val, oddPartN_two_val, oddPart102_fourteen_7, oddPart102_fourteen_14, totient_two_val, totient_four_val, totient102_fourteen_14, totient102_fourteen_28]

/-- The base alternating sum over `{2, 7}` at `k = 14`: exact value `709 / 2352`. -/
theorem deltaSumOver_fourteen_two_7 : deltaSumOver 14 {2, 7} = 709 / 2352 := by
  have hpow : ({2, 7} : Finset ℕ).powerset = {∅, {2}, {7}, {2, 7}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_fourteen_1_1, arithC_fourteen_1_2, arithC_fourteen_1_7, arithC_fourteen_1_14, arithC_fourteen_2_1, arithC_fourteen_2_2, arithC_fourteen_2_7, arithC_fourteen_2_14, arithC_fourteen_7_1, arithC_fourteen_7_2, arithC_fourteen_7_7, arithC_fourteen_7_14, arithC_fourteen_14_1, arithC_fourteen_14_2, arithC_fourteen_14_7, arithC_fourteen_14_14]

theorem primeSetUpTo_fourteen_eq : primeSetUpTo 14 = insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))) := by decide

/-- The base sum at `k = 14`, `yB = 14`: exact value `1688531003 / 8781696000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_fourteen_primeSetUpTo_14 :
    deltaSumOver 14 (primeSetUpTo 14) = 1688531003 / 8781696000 := by
  have hP102_fourteen_13 : ∀ q' ∈ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_fourteen_13 : (13 : ℕ) ∉ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ) := by decide
  have hD2102_fourteen_13 : D2InvAtPrime (14 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_fourteen_11 : ∀ q' ∈ (insert 5 (insert 3 ({2, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_fourteen_11 : (11 : ℕ) ∉ (insert 5 (insert 3 ({2, 7})) : Finset ℕ) := by decide
  have hD2102_fourteen_11 : D2InvAtPrime (14 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_fourteen_5 : ∀ q' ∈ (insert 3 ({2, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm102_fourteen_5 : (5 : ℕ) ∉ (insert 3 ({2, 7}) : Finset ℕ) := by decide
  have hD2102_fourteen_5 : D2InvAtPrime (14 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_fourteen_3 : ∀ q' ∈ ({2, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm102_fourteen_3 : (3 : ℕ) ∉ ({2, 7} : Finset ℕ) := by decide
  have hD2102_fourteen_3 : D2InvAtPrime (14 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_fourteen_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm102_fourteen_13 hP102_fourteen_13 hD2102_fourteen_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm102_fourteen_11 hP102_fourteen_11 hD2102_fourteen_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm102_fourteen_5 hP102_fourteen_5 hD2102_fourteen_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm102_fourteen_3 hP102_fourteen_3 hD2102_fourteen_3, deltaSumOver_fourteen_two_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 14`** (`yB = 14`, value `1688531003 / 8781696000 > 0`). -/
theorem deltaBasePosFour_fourteen : DeltaBasePosFour (14 : ℤ) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [deltaSumOver_fourteen_primeSetUpTo_14]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 7 (14 : ℚ) = 1`, witness prime `7` for `HrAll`. -/
theorem padicValRat_7_fourteen : padicValRat 7 (14 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h2 : padicValRat 7 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 7)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (7 ∣ 2) by norm_num)]
  have hrval : padicValRat 7 (7 : ℚ) = 1 := by
    have h := padicValRat.self (p := 7) (by norm_num : (1 : ℕ) < 7)
    simpa using h
  rw [show (14 : ℚ) = 2 * 7 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 14` discharged** (witness prime `7`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_fourteen : HrAll (14 : ℤ) :=
  HrAll_of_val_mem ⟨7, by norm_num, by norm_num, Or.inl padicValRat_7_fourteen⟩

/-- **Master-route corollary at `k = 14`: `(A 14).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 14`, `AbcConjecture`, and `HTADFour 14`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_fourteen_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (14 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (14 : ℤ)) :
    (A (14 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨7, by norm_num⟩ hrAll_fourteen deltaBasePosFour_fourteen hU habc hhtad
/-! ## k = 22 (witness prime 11, base primes {2, 11}) -/
theorem squarefree102_twentytwo_nat_22 : Squarefree (22 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 22 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 5 := by
    by_contra h
    have hb : 5 ≤ x := by omega
    have hbb : 5 * 5 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt102_twentytwo_base_11 : sqfInt (11 : ℤ) = 11 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 11).squarefree)

theorem sqfInt102_twentytwo_base_22 : sqfInt (22 : ℤ) = 22 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree102_twentytwo_nat_22)

theorem sqfInt102_twentytwo_self : sqfInt (22 : ℤ) = 22 := by
  exact sqfInt102_twentytwo_base_22

theorem sqfInt102_twentytwo_four : sqfInt (88 : ℤ) = 22 := by
  rw [show (88 : ℤ) = (22 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt102_twentytwo_self]

theorem sqfInt102_twentytwo_22 : sqfInt (22 : ℤ) = 22 := by
  exact sqfInt102_twentytwo_base_22
theorem sqfInt102_twentytwo_neg_22 : sqfInt (-22 : ℤ) = -22 := by
  rw [show (-22 : ℤ) = -(22 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twentytwo_22]

theorem sqfInt102_twentytwo_44 : sqfInt (44 : ℤ) = 11 := by
  rw [show (44 : ℤ) = (11 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twentytwo_base_11]
theorem sqfInt102_twentytwo_neg_44 : sqfInt (-44 : ℤ) = -11 := by
  rw [show (-44 : ℤ) = -(44 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twentytwo_44]

theorem sqfInt102_twentytwo_45056 : sqfInt (45056 : ℤ) = 11 := by
  rw [show (45056 : ℤ) = (11 : ℤ) * (64 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twentytwo_base_11]
theorem sqfInt102_twentytwo_neg_45056 : sqfInt (-45056 : ℤ) = -11 := by
  rw [show (-45056 : ℤ) = -(45056 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twentytwo_45056]

theorem sqfInt102_twentytwo_584318301411328 : sqfInt (584318301411328 : ℤ) = 22 := by
  rw [show (584318301411328 : ℤ) = (22 : ℤ) * (5153632 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twentytwo_base_22]
theorem sqfInt102_twentytwo_neg_584318301411328 : sqfInt (-584318301411328 : ℤ) = -22 := by
  rw [show (-584318301411328 : ℤ) = -(584318301411328 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twentytwo_584318301411328]

theorem sqfInt102_twentytwo_1168636602822656 : sqfInt (1168636602822656 : ℤ) = 11 := by
  rw [show (1168636602822656 : ℤ) = (11 : ℤ) * (10307264 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twentytwo_base_11]
theorem sqfInt102_twentytwo_neg_1168636602822656 : sqfInt (-1168636602822656 : ℤ) = -11 := by
  rw [show (-1168636602822656 : ℤ) = -(1168636602822656 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twentytwo_1168636602822656]

theorem disc102_twentytwo_22 : (quadDisc (sqfInt (22 : ℤ))).natAbs = 88 := by
  rw [sqfInt102_twentytwo_22]; norm_num [quadDisc]
theorem disc102_twentytwo_neg_22 : (quadDisc (sqfInt (-22 : ℤ))).natAbs = 88 := by
  rw [sqfInt102_twentytwo_neg_22]; norm_num [quadDisc]

theorem disc102_twentytwo_44 : (quadDisc (sqfInt (44 : ℤ))).natAbs = 44 := by
  rw [sqfInt102_twentytwo_44]; norm_num [quadDisc]
theorem disc102_twentytwo_neg_44 : (quadDisc (sqfInt (-44 : ℤ))).natAbs = 11 := by
  rw [sqfInt102_twentytwo_neg_44]; norm_num [quadDisc]

theorem disc102_twentytwo_45056 : (quadDisc (sqfInt (45056 : ℤ))).natAbs = 44 := by
  rw [sqfInt102_twentytwo_45056]; norm_num [quadDisc]
theorem disc102_twentytwo_neg_45056 : (quadDisc (sqfInt (-45056 : ℤ))).natAbs = 11 := by
  rw [sqfInt102_twentytwo_neg_45056]; norm_num [quadDisc]

theorem disc102_twentytwo_584318301411328 : (quadDisc (sqfInt (584318301411328 : ℤ))).natAbs = 88 := by
  rw [sqfInt102_twentytwo_584318301411328]; norm_num [quadDisc]
theorem disc102_twentytwo_neg_584318301411328 : (quadDisc (sqfInt (-584318301411328 : ℤ))).natAbs = 88 := by
  rw [sqfInt102_twentytwo_neg_584318301411328]; norm_num [quadDisc]

theorem disc102_twentytwo_1168636602822656 : (quadDisc (sqfInt (1168636602822656 : ℤ))).natAbs = 44 := by
  rw [sqfInt102_twentytwo_1168636602822656]; norm_num [quadDisc]
theorem disc102_twentytwo_neg_1168636602822656 : (quadDisc (sqfInt (-1168636602822656 : ℤ))).natAbs = 11 := by
  rw [sqfInt102_twentytwo_neg_1168636602822656]; norm_num [quadDisc]

theorem not_quarticArith102_twentytwo (l : ℕ) : ¬ quarticArith l (22 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_twentytwo_self] at h <;> norm_num at h

theorem not_quarticArith102_twentytwo_four (l : ℕ) : ¬ quarticArith l (88 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_twentytwo_four] at h <;> norm_num at h

theorem factorization102_twentytwo_11 : (11 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization102_twentytwo_22 : (22 : ℕ).factorization 2 = 1 := by
  rw [show (22 : ℕ) = 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem factorization102_twentytwo_44 : (44 : ℕ).factorization 2 = 2 := by
  rw [show (44 : ℕ) = 2 ^ 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem multiplicity102_twentytwo_22 : multiplicity 2 (22 : ℕ) = 1 := by
  rw [← Nat.factorization_def 22 Nat.prime_two]; exact factorization102_twentytwo_22

theorem multiplicity102_twentytwo_44 : multiplicity 2 (44 : ℕ) = 2 := by
  rw [← Nat.factorization_def 44 Nat.prime_two]; exact factorization102_twentytwo_44

theorem oddPart102_twentytwo_11 : oddPartN 11 = 11 := by
  unfold oddPartN; rw [factorization102_twentytwo_11]; norm_num
theorem oddPart102_twentytwo_22 : oddPartN 22 = 11 := by
  unfold oddPartN; rw [factorization102_twentytwo_22]; norm_num
theorem totient102_twentytwo_22 : (22 : ℕ).totient = 10 := by decide
theorem totient102_twentytwo_44 : (44 : ℕ).totient = 20 := by decide

theorem d2arith_twentytwo_1_1 : d2arith 1 1 22 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_1_2 : d2arith 1 2 22 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_1_11 : d2arith 1 11 22 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_1_22 : d2arith 1 22 22 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_2_1 : d2arith 2 1 22 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_2_2 : d2arith 2 2 22 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_2_11 : d2arith 2 11 22 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_2_22 : d2arith 2 22 22 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_11_1 : d2arith 11 1 22 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_11_2 : d2arith 11 2 22 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_11_11 : d2arith 11 11 22 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_11_22 : d2arith 11 22 22 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_22_1 : d2arith 22 1 22 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_22_2 : d2arith 22 2 22 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_22_11 : d2arith 22 11 22 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentytwo_22_22 : d2arith 22 22 22 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentytwo_neg_1168636602822656, disc102_twentytwo_neg_584318301411328, disc102_twentytwo_neg_45056, disc102_twentytwo_neg_44, disc102_twentytwo_neg_22, disc102_twentytwo_22, disc102_twentytwo_44, disc102_twentytwo_45056, disc102_twentytwo_584318301411328, disc102_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentytwo_22, multiplicity102_twentytwo_44, not_quarticArith102_twentytwo, not_quarticArith102_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_twentytwo_1_1 : arithC 22 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_1_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_1_2 : arithC 22 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_1_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_1_11 : arithC 22 1 11 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_1_11, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_1_22 : arithC 22 1 22 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_1_22, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_2_1 : arithC 22 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_2_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_2_2 : arithC 22 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_2_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_2_11 : arithC 22 2 11 = 1 / 440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_2_11, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_2_22 : arithC 22 2 22 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_2_22, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_11_1 : arithC 22 11 1 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_11_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_11_2 : arithC 22 11 2 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_11_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_11_11 : arithC 22 11 11 = 1 / 2420 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_11_11, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_11_22 : arithC 22 11 22 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_11_22, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_22_1 : arithC 22 22 1 = 1 / 440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_22_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_22_2 : arithC 22 22 2 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_22_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_22_11 : arithC 22 22 11 = 1 / 4840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_22_11, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

theorem arithC_twentytwo_22_22 : arithC 22 22 22 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentytwo_22_22, oddPartN_one_val, oddPartN_two_val, oddPart102_twentytwo_11, oddPart102_twentytwo_22, totient_two_val, totient_four_val, totient102_twentytwo_22, totient102_twentytwo_44]

/-- The base alternating sum over `{2, 11}` at `k = 22`: exact value `2983 / 9680`. -/
theorem deltaSumOver_twentytwo_two_11 : deltaSumOver 22 {2, 11} = 2983 / 9680 := by
  have hpow : ({2, 11} : Finset ℕ).powerset = {∅, {2}, {11}, {2, 11}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_twentytwo_1_1, arithC_twentytwo_1_2, arithC_twentytwo_1_11, arithC_twentytwo_1_22, arithC_twentytwo_2_1, arithC_twentytwo_2_2, arithC_twentytwo_2_11, arithC_twentytwo_2_22, arithC_twentytwo_11_1, arithC_twentytwo_11_2, arithC_twentytwo_11_11, arithC_twentytwo_11_22, arithC_twentytwo_22_1, arithC_twentytwo_22_2, arithC_twentytwo_22_11, arithC_twentytwo_22_22]

theorem primeSetUpTo_twentytwo_eq : primeSetUpTo 22 = insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))) := by decide

/-- The base sum at `k = 22`, `yB = 22`: exact value `374451793798043 / 1983920615424000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_twentytwo_primeSetUpTo_22 :
    deltaSumOver 22 (primeSetUpTo 22) = 374451793798043 / 1983920615424000 := by
  have hP102_twentytwo_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_twentytwo_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))) : Finset ℕ) := by decide
  have hD2102_twentytwo_19 : D2InvAtPrime (22 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentytwo_17 : ∀ q' ∈ (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_twentytwo_17 : (17 : ℕ) ∉ (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))) : Finset ℕ) := by decide
  have hD2102_twentytwo_17 : D2InvAtPrime (22 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentytwo_13 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 11}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_twentytwo_13 : (13 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 11}))) : Finset ℕ) := by decide
  have hD2102_twentytwo_13 : D2InvAtPrime (22 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentytwo_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 11})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_twentytwo_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 11})) : Finset ℕ) := by decide
  have hD2102_twentytwo_7 : D2InvAtPrime (22 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentytwo_5 : ∀ q' ∈ (insert 3 ({2, 11}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm102_twentytwo_5 : (5 : ℕ) ∉ (insert 3 ({2, 11}) : Finset ℕ) := by decide
  have hD2102_twentytwo_5 : D2InvAtPrime (22 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentytwo_3 : ∀ q' ∈ ({2, 11} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm102_twentytwo_3 : (3 : ℕ) ∉ ({2, 11} : Finset ℕ) := by decide
  have hD2102_twentytwo_3 : D2InvAtPrime (22 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_twentytwo_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm102_twentytwo_19 hP102_twentytwo_19 hD2102_twentytwo_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm102_twentytwo_17 hP102_twentytwo_17 hD2102_twentytwo_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm102_twentytwo_13 hP102_twentytwo_13 hD2102_twentytwo_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm102_twentytwo_7 hP102_twentytwo_7 hD2102_twentytwo_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm102_twentytwo_5 hP102_twentytwo_5 hD2102_twentytwo_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm102_twentytwo_3 hP102_twentytwo_3 hD2102_twentytwo_3, deltaSumOver_twentytwo_two_11]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 22`** (`yB = 22`, value `374451793798043 / 1983920615424000 > 0`). -/
theorem deltaBasePosFour_twentytwo : DeltaBasePosFour (22 : ℤ) := by
  refine ⟨22, by norm_num, ?_⟩
  rw [deltaSumOver_twentytwo_primeSetUpTo_22]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 11 (22 : ℚ) = 1`, witness prime `11` for `HrAll`. -/
theorem padicValRat_11_twentytwo : padicValRat 11 (22 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h2 : padicValRat 11 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 11)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (11 ∣ 2) by norm_num)]
  have hrval : padicValRat 11 (11 : ℚ) = 1 := by
    have h := padicValRat.self (p := 11) (by norm_num : (1 : ℕ) < 11)
    simpa using h
  rw [show (22 : ℚ) = 2 * 11 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 22` discharged** (witness prime `11`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_twentytwo : HrAll (22 : ℤ) :=
  HrAll_of_val_mem ⟨11, by norm_num, by norm_num, Or.inl padicValRat_11_twentytwo⟩

/-- **Master-route corollary at `k = 22`: `(A 22).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 22`, `AbcConjecture`, and `HTADFour 22`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_twentytwo_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (22 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (22 : ℤ)) :
    (A (22 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨11, by norm_num⟩ hrAll_twentytwo deltaBasePosFour_twentytwo hU habc hhtad
/-! ## k = 26 (witness prime 13, base primes {2, 13}) -/
theorem squarefree102_twentysix_nat_26 : Squarefree (26 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 26 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 6 := by
    by_contra h
    have hb : 6 ≤ x := by omega
    have hbb : 6 * 6 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt102_twentysix_base_13 : sqfInt (13 : ℤ) = 13 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 13).squarefree)

theorem sqfInt102_twentysix_base_26 : sqfInt (26 : ℤ) = 26 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree102_twentysix_nat_26)

theorem sqfInt102_twentysix_self : sqfInt (26 : ℤ) = 26 := by
  exact sqfInt102_twentysix_base_26

theorem sqfInt102_twentysix_four : sqfInt (104 : ℤ) = 26 := by
  rw [show (104 : ℤ) = (26 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt102_twentysix_self]

theorem sqfInt102_twentysix_26 : sqfInt (26 : ℤ) = 26 := by
  exact sqfInt102_twentysix_base_26
theorem sqfInt102_twentysix_neg_26 : sqfInt (-26 : ℤ) = -26 := by
  rw [show (-26 : ℤ) = -(26 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twentysix_26]

theorem sqfInt102_twentysix_52 : sqfInt (52 : ℤ) = 13 := by
  rw [show (52 : ℤ) = (13 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twentysix_base_13]
theorem sqfInt102_twentysix_neg_52 : sqfInt (-52 : ℤ) = -13 := by
  rw [show (-52 : ℤ) = -(52 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twentysix_52]

theorem sqfInt102_twentysix_212992 : sqfInt (212992 : ℤ) = 13 := by
  rw [show (212992 : ℤ) = (13 : ℤ) * (128 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twentysix_base_13]
theorem sqfInt102_twentysix_neg_212992 : sqfInt (-212992 : ℤ) = -13 := by
  rw [show (-212992 : ℤ) = -(212992 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twentysix_212992]

theorem sqfInt102_twentysix_2481152873203736576 : sqfInt (2481152873203736576 : ℤ) = 26 := by
  rw [show (2481152873203736576 : ℤ) = (26 : ℤ) * (308915776 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twentysix_base_26]
theorem sqfInt102_twentysix_neg_2481152873203736576 : sqfInt (-2481152873203736576 : ℤ) = -26 := by
  rw [show (-2481152873203736576 : ℤ) = -(2481152873203736576 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twentysix_2481152873203736576]

theorem sqfInt102_twentysix_4962305746407473152 : sqfInt (4962305746407473152 : ℤ) = 13 := by
  rw [show (4962305746407473152 : ℤ) = (13 : ℤ) * (617831552 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_twentysix_base_13]
theorem sqfInt102_twentysix_neg_4962305746407473152 : sqfInt (-4962305746407473152 : ℤ) = -13 := by
  rw [show (-4962305746407473152 : ℤ) = -(4962305746407473152 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_twentysix_4962305746407473152]

theorem disc102_twentysix_26 : (quadDisc (sqfInt (26 : ℤ))).natAbs = 104 := by
  rw [sqfInt102_twentysix_26]; norm_num [quadDisc]
theorem disc102_twentysix_neg_26 : (quadDisc (sqfInt (-26 : ℤ))).natAbs = 104 := by
  rw [sqfInt102_twentysix_neg_26]; norm_num [quadDisc]

theorem disc102_twentysix_52 : (quadDisc (sqfInt (52 : ℤ))).natAbs = 13 := by
  rw [sqfInt102_twentysix_52]; norm_num [quadDisc]
theorem disc102_twentysix_neg_52 : (quadDisc (sqfInt (-52 : ℤ))).natAbs = 52 := by
  rw [sqfInt102_twentysix_neg_52]; norm_num [quadDisc]

theorem disc102_twentysix_212992 : (quadDisc (sqfInt (212992 : ℤ))).natAbs = 13 := by
  rw [sqfInt102_twentysix_212992]; norm_num [quadDisc]
theorem disc102_twentysix_neg_212992 : (quadDisc (sqfInt (-212992 : ℤ))).natAbs = 52 := by
  rw [sqfInt102_twentysix_neg_212992]; norm_num [quadDisc]

theorem disc102_twentysix_2481152873203736576 : (quadDisc (sqfInt (2481152873203736576 : ℤ))).natAbs = 104 := by
  rw [sqfInt102_twentysix_2481152873203736576]; norm_num [quadDisc]
theorem disc102_twentysix_neg_2481152873203736576 : (quadDisc (sqfInt (-2481152873203736576 : ℤ))).natAbs = 104 := by
  rw [sqfInt102_twentysix_neg_2481152873203736576]; norm_num [quadDisc]

theorem disc102_twentysix_4962305746407473152 : (quadDisc (sqfInt (4962305746407473152 : ℤ))).natAbs = 13 := by
  rw [sqfInt102_twentysix_4962305746407473152]; norm_num [quadDisc]
theorem disc102_twentysix_neg_4962305746407473152 : (quadDisc (sqfInt (-4962305746407473152 : ℤ))).natAbs = 52 := by
  rw [sqfInt102_twentysix_neg_4962305746407473152]; norm_num [quadDisc]

theorem not_quarticArith102_twentysix (l : ℕ) : ¬ quarticArith l (26 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_twentysix_self] at h <;> norm_num at h

theorem not_quarticArith102_twentysix_four (l : ℕ) : ¬ quarticArith l (104 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_twentysix_four] at h <;> norm_num at h

theorem factorization102_twentysix_13 : (13 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization102_twentysix_26 : (26 : ℕ).factorization 2 = 1 := by
  rw [show (26 : ℕ) = 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]

theorem factorization102_twentysix_52 : (52 : ℕ).factorization 2 = 2 := by
  rw [show (52 : ℕ) = 2 ^ 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]

theorem multiplicity102_twentysix_26 : multiplicity 2 (26 : ℕ) = 1 := by
  rw [← Nat.factorization_def 26 Nat.prime_two]; exact factorization102_twentysix_26

theorem multiplicity102_twentysix_52 : multiplicity 2 (52 : ℕ) = 2 := by
  rw [← Nat.factorization_def 52 Nat.prime_two]; exact factorization102_twentysix_52

theorem oddPart102_twentysix_13 : oddPartN 13 = 13 := by
  unfold oddPartN; rw [factorization102_twentysix_13]; norm_num
theorem oddPart102_twentysix_26 : oddPartN 26 = 13 := by
  unfold oddPartN; rw [factorization102_twentysix_26]; norm_num
theorem totient102_twentysix_26 : (26 : ℕ).totient = 12 := by decide
theorem totient102_twentysix_52 : (52 : ℕ).totient = 24 := by decide

theorem d2arith_twentysix_1_1 : d2arith 1 1 26 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_1_2 : d2arith 1 2 26 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_1_13 : d2arith 1 13 26 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_1_26 : d2arith 1 26 26 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_2_1 : d2arith 2 1 26 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_2_2 : d2arith 2 2 26 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_2_13 : d2arith 2 13 26 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_2_26 : d2arith 2 26 26 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_13_1 : d2arith 13 1 26 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_13_2 : d2arith 13 2 26 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_13_13 : d2arith 13 13 26 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_13_26 : d2arith 13 26 26 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_26_1 : d2arith 26 1 26 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_26_2 : d2arith 26 2 26 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_26_13 : d2arith 26 13 26 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentysix_26_26 : d2arith 26 26 26 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_twentysix_neg_4962305746407473152, disc102_twentysix_neg_2481152873203736576, disc102_twentysix_neg_212992, disc102_twentysix_neg_52, disc102_twentysix_neg_26, disc102_twentysix_26, disc102_twentysix_52, disc102_twentysix_212992, disc102_twentysix_2481152873203736576, disc102_twentysix_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_twentysix_26, multiplicity102_twentysix_52, not_quarticArith102_twentysix, not_quarticArith102_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_twentysix_1_1 : arithC 26 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_1_2 : arithC 26 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_1_13 : arithC 26 1 13 = 1 / 312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_1_13, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_1_26 : arithC 26 1 26 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_1_26, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_2_1 : arithC 26 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_2_2 : arithC 26 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_2_13 : arithC 26 2 13 = 1 / 624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_2_13, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_2_26 : arithC 26 2 26 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_2_26, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_13_1 : arithC 26 13 1 = 1 / 312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_13_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_13_2 : arithC 26 13 2 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_13_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_13_13 : arithC 26 13 13 = 1 / 4056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_13_13, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_13_26 : arithC 26 13 26 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_13_26, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_26_1 : arithC 26 26 1 = 1 / 624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_26_1, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_26_2 : arithC 26 26 2 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_26_2, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_26_13 : arithC 26 26 13 = 1 / 8112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_26_13, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

theorem arithC_twentysix_26_26 : arithC 26 26 26 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentysix_26_26, oddPartN_one_val, oddPartN_two_val, oddPart102_twentysix_13, oddPart102_twentysix_26, totient_two_val, totient_four_val, totient102_twentysix_26, totient102_twentysix_52]

/-- The base alternating sum over `{2, 13}` at `k = 26`: exact value `1255 / 4056`. -/
theorem deltaSumOver_twentysix_two_13 : deltaSumOver 26 {2, 13} = 1255 / 4056 := by
  have hpow : ({2, 13} : Finset ℕ).powerset = {∅, {2}, {13}, {2, 13}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_twentysix_1_1, arithC_twentysix_1_2, arithC_twentysix_1_13, arithC_twentysix_1_26, arithC_twentysix_2_1, arithC_twentysix_2_2, arithC_twentysix_2_13, arithC_twentysix_2_26, arithC_twentysix_13_1, arithC_twentysix_13_2, arithC_twentysix_13_13, arithC_twentysix_13_26, arithC_twentysix_26_1, arithC_twentysix_26_2, arithC_twentysix_26_13, arithC_twentysix_26_26]

theorem primeSetUpTo_twentysix_eq : primeSetUpTo 26 = insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))) := by decide

/-- The base sum at `k = 26`, `yB = 26`: exact value `4119710758650518291 / 21934424716189286400 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_twentysix_primeSetUpTo_26 :
    deltaSumOver 26 (primeSetUpTo 26) = 4119710758650518291 / 21934424716189286400 := by
  have hP102_twentysix_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_twentysix_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))) : Finset ℕ) := by decide
  have hD2102_twentysix_23 : D2InvAtPrime (26 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentysix_19 : ∀ q' ∈ (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_twentysix_19 : (19 : ℕ) ∉ (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))) : Finset ℕ) := by decide
  have hD2102_twentysix_19 : D2InvAtPrime (26 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentysix_17 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_twentysix_17 : (17 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))) : Finset ℕ) := by decide
  have hD2102_twentysix_17 : D2InvAtPrime (26 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentysix_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 13}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_twentysix_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 13}))) : Finset ℕ) := by decide
  have hD2102_twentysix_11 : D2InvAtPrime (26 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentysix_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 13})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_twentysix_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 13})) : Finset ℕ) := by decide
  have hD2102_twentysix_7 : D2InvAtPrime (26 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentysix_5 : ∀ q' ∈ (insert 3 ({2, 13}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm102_twentysix_5 : (5 : ℕ) ∉ (insert 3 ({2, 13}) : Finset ℕ) := by decide
  have hD2102_twentysix_5 : D2InvAtPrime (26 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_twentysix_3 : ∀ q' ∈ ({2, 13} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm102_twentysix_3 : (3 : ℕ) ∉ ({2, 13} : Finset ℕ) := by decide
  have hD2102_twentysix_3 : D2InvAtPrime (26 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_twentysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm102_twentysix_23 hP102_twentysix_23 hD2102_twentysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm102_twentysix_19 hP102_twentysix_19 hD2102_twentysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm102_twentysix_17 hP102_twentysix_17 hD2102_twentysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm102_twentysix_11 hP102_twentysix_11 hD2102_twentysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm102_twentysix_7 hP102_twentysix_7 hD2102_twentysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm102_twentysix_5 hP102_twentysix_5 hD2102_twentysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm102_twentysix_3 hP102_twentysix_3 hD2102_twentysix_3, deltaSumOver_twentysix_two_13]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 26`** (`yB = 26`, value `4119710758650518291 / 21934424716189286400 > 0`). -/
theorem deltaBasePosFour_twentysix : DeltaBasePosFour (26 : ℤ) := by
  refine ⟨26, by norm_num, ?_⟩
  rw [deltaSumOver_twentysix_primeSetUpTo_26]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 13 (26 : ℚ) = 1`, witness prime `13` for `HrAll`. -/
theorem padicValRat_13_twentysix : padicValRat 13 (26 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h2 : padicValRat 13 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 13)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (13 ∣ 2) by norm_num)]
  have hrval : padicValRat 13 (13 : ℚ) = 1 := by
    have h := padicValRat.self (p := 13) (by norm_num : (1 : ℕ) < 13)
    simpa using h
  rw [show (26 : ℚ) = 2 * 13 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 26` discharged** (witness prime `13`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_twentysix : HrAll (26 : ℤ) :=
  HrAll_of_val_mem ⟨13, by norm_num, by norm_num, Or.inl padicValRat_13_twentysix⟩

/-- **Master-route corollary at `k = 26`: `(A 26).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 26`, `AbcConjecture`, and `HTADFour 26`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_twentysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (26 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (26 : ℤ)) :
    (A (26 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨13, by norm_num⟩ hrAll_twentysix deltaBasePosFour_twentysix hU habc hhtad
/-! ## k = -10 (witness prime 5, base primes {2, 5}) -/
theorem squarefree102_neg_ten_nat_10 : Squarefree (10 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 10 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 4 := by
    by_contra h
    have hb : 4 ≤ x := by omega
    have hbb : 4 * 4 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx

theorem sqfInt102_neg_ten_base_5 : sqfInt (5 : ℤ) = 5 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 5).squarefree)

theorem sqfInt102_neg_ten_base_10 : sqfInt (10 : ℤ) = 10 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree102_neg_ten_nat_10)

theorem sqfInt102_neg_ten_self : sqfInt (-10 : ℤ) = -10 := by
  rw [show (-10 : ℤ) = -(10 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_ten_base_10]

theorem sqfInt102_neg_ten_four : sqfInt (-40 : ℤ) = -10 := by
  rw [show (-40 : ℤ) = (-10 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt102_neg_ten_self]

theorem sqfInt102_neg_ten_10 : sqfInt (10 : ℤ) = 10 := by
  exact sqfInt102_neg_ten_base_10
theorem sqfInt102_neg_ten_neg_10 : sqfInt (-10 : ℤ) = -10 := by
  rw [show (-10 : ℤ) = -(10 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_ten_10]

theorem sqfInt102_neg_ten_20 : sqfInt (20 : ℤ) = 5 := by
  rw [show (20 : ℤ) = (5 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_neg_ten_base_5]
theorem sqfInt102_neg_ten_neg_20 : sqfInt (-20 : ℤ) = -5 := by
  rw [show (-20 : ℤ) = -(20 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_ten_20]

theorem sqfInt102_neg_ten_320 : sqfInt (320 : ℤ) = 5 := by
  rw [show (320 : ℤ) = (5 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_neg_ten_base_5]
theorem sqfInt102_neg_ten_neg_320 : sqfInt (-320 : ℤ) = -5 := by
  rw [show (-320 : ℤ) = -(320 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_ten_320]

theorem sqfInt102_neg_ten_100000 : sqfInt (100000 : ℤ) = 10 := by
  rw [show (100000 : ℤ) = (10 : ℤ) * (100 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_neg_ten_base_10]
theorem sqfInt102_neg_ten_neg_100000 : sqfInt (-100000 : ℤ) = -10 := by
  rw [show (-100000 : ℤ) = -(100000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_ten_100000]

theorem sqfInt102_neg_ten_200000 : sqfInt (200000 : ℤ) = 5 := by
  rw [show (200000 : ℤ) = (5 : ℤ) * (200 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_neg_ten_base_5]
theorem sqfInt102_neg_ten_neg_200000 : sqfInt (-200000 : ℤ) = -5 := by
  rw [show (-200000 : ℤ) = -(200000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_ten_200000]

theorem disc102_neg_ten_10 : (quadDisc (sqfInt (10 : ℤ))).natAbs = 40 := by
  rw [sqfInt102_neg_ten_10]; norm_num [quadDisc]
theorem disc102_neg_ten_neg_10 : (quadDisc (sqfInt (-10 : ℤ))).natAbs = 40 := by
  rw [sqfInt102_neg_ten_neg_10]; norm_num [quadDisc]

theorem disc102_neg_ten_20 : (quadDisc (sqfInt (20 : ℤ))).natAbs = 5 := by
  rw [sqfInt102_neg_ten_20]; norm_num [quadDisc]
theorem disc102_neg_ten_neg_20 : (quadDisc (sqfInt (-20 : ℤ))).natAbs = 20 := by
  rw [sqfInt102_neg_ten_neg_20]; norm_num [quadDisc]

theorem disc102_neg_ten_320 : (quadDisc (sqfInt (320 : ℤ))).natAbs = 5 := by
  rw [sqfInt102_neg_ten_320]; norm_num [quadDisc]
theorem disc102_neg_ten_neg_320 : (quadDisc (sqfInt (-320 : ℤ))).natAbs = 20 := by
  rw [sqfInt102_neg_ten_neg_320]; norm_num [quadDisc]

theorem disc102_neg_ten_100000 : (quadDisc (sqfInt (100000 : ℤ))).natAbs = 40 := by
  rw [sqfInt102_neg_ten_100000]; norm_num [quadDisc]
theorem disc102_neg_ten_neg_100000 : (quadDisc (sqfInt (-100000 : ℤ))).natAbs = 40 := by
  rw [sqfInt102_neg_ten_neg_100000]; norm_num [quadDisc]

theorem disc102_neg_ten_200000 : (quadDisc (sqfInt (200000 : ℤ))).natAbs = 5 := by
  rw [sqfInt102_neg_ten_200000]; norm_num [quadDisc]
theorem disc102_neg_ten_neg_200000 : (quadDisc (sqfInt (-200000 : ℤ))).natAbs = 20 := by
  rw [sqfInt102_neg_ten_neg_200000]; norm_num [quadDisc]

theorem not_quarticArith102_neg_ten (l : ℕ) : ¬ quarticArith l (-10 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_neg_ten_self] at h <;> norm_num at h

theorem not_quarticArith102_neg_ten_four (l : ℕ) : ¬ quarticArith l (-40 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_neg_ten_four] at h <;> norm_num at h

theorem factorization102_neg_ten_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization102_neg_ten_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization102_neg_ten_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem multiplicity102_neg_ten_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization102_neg_ten_10

theorem multiplicity102_neg_ten_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization102_neg_ten_20

theorem oddPart102_neg_ten_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization102_neg_ten_5]; norm_num
theorem oddPart102_neg_ten_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization102_neg_ten_10]; norm_num
theorem totient102_neg_ten_10 : (10 : ℕ).totient = 4 := by decide
theorem totient102_neg_ten_20 : (20 : ℕ).totient = 8 := by decide

theorem d2arith_neg_ten_1_1 : d2arith 1 1 (-10) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_1_2 : d2arith 1 2 (-10) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_1_5 : d2arith 1 5 (-10) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_1_10 : d2arith 1 10 (-10) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_2_1 : d2arith 2 1 (-10) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_2_2 : d2arith 2 2 (-10) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_2_5 : d2arith 2 5 (-10) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_2_10 : d2arith 2 10 (-10) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_5_1 : d2arith 5 1 (-10) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_5_2 : d2arith 5 2 (-10) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_5_5 : d2arith 5 5 (-10) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_5_10 : d2arith 5 10 (-10) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_10_1 : d2arith 10 1 (-10) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_10_2 : d2arith 10 2 (-10) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_10_5 : d2arith 10 5 (-10) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_ten_10_10 : d2arith 10 10 (-10) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_ten_neg_200000, disc102_neg_ten_neg_100000, disc102_neg_ten_neg_320, disc102_neg_ten_neg_20, disc102_neg_ten_neg_10, disc102_neg_ten_10, disc102_neg_ten_20, disc102_neg_ten_320, disc102_neg_ten_100000, disc102_neg_ten_200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_ten_10, multiplicity102_neg_ten_20, not_quarticArith102_neg_ten, not_quarticArith102_neg_ten_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_ten_1_1 : arithC (-10) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_1_1, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_1_2 : arithC (-10) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_1_2, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_1_5 : arithC (-10) 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_1_5, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_1_10 : arithC (-10) 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_1_10, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_2_1 : arithC (-10) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_2_1, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_2_2 : arithC (-10) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_2_2, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_2_5 : arithC (-10) 2 5 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_2_5, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_2_10 : arithC (-10) 2 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_2_10, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_5_1 : arithC (-10) 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_5_1, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_5_2 : arithC (-10) 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_5_2, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_5_5 : arithC (-10) 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_5_5, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_5_10 : arithC (-10) 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_5_10, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_10_1 : arithC (-10) 10 1 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_10_1, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_10_2 : arithC (-10) 10 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_10_2, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_10_5 : arithC (-10) 10 5 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_10_5, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

theorem arithC_neg_ten_10_10 : arithC (-10) 10 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_ten_10_10, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_ten_5, oddPart102_neg_ten_10, totient_two_val, totient_four_val, totient102_neg_ten_10, totient102_neg_ten_20]

/-- The base alternating sum over `{2, 5}` at `k = -10`: exact value `29 / 100`. -/
theorem deltaSumOver_neg_ten_two_5 : deltaSumOver (-10) {2, 5} = 29 / 100 := by
  have hpow : ({2, 5} : Finset ℕ).powerset = {∅, {2}, {5}, {2, 5}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_neg_ten_1_1, arithC_neg_ten_1_2, arithC_neg_ten_1_5, arithC_neg_ten_1_10, arithC_neg_ten_2_1, arithC_neg_ten_2_2, arithC_neg_ten_2_5, arithC_neg_ten_2_10, arithC_neg_ten_5_1, arithC_neg_ten_5_2, arithC_neg_ten_5_5, arithC_neg_ten_5_10, arithC_neg_ten_10_1, arithC_neg_ten_10_2, arithC_neg_ten_10_5, arithC_neg_ten_10_10]

theorem primeSetUpTo_neg_ten_eq : primeSetUpTo 10 = insert 7 (insert 3 ({2, 5})) := by decide

/-- The base sum at `k = -10`, `yB = 10`: exact value `105937 / 529200 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_ten_primeSetUpTo_10 :
    deltaSumOver (-10) (primeSetUpTo 10) = 105937 / 529200 := by
  have hP102_neg_ten_7 : ∀ q' ∈ (insert 3 ({2, 5}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm102_neg_ten_7 : (7 : ℕ) ∉ (insert 3 ({2, 5}) : Finset ℕ) := by decide
  have hD2102_neg_ten_7 : D2InvAtPrime (-10 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_neg_ten_3 : ∀ q' ∈ ({2, 5} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm102_neg_ten_3 : (3 : ℕ) ∉ ({2, 5} : Finset ℕ) := by decide
  have hD2102_neg_ten_3 : D2InvAtPrime (-10 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_ten_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm102_neg_ten_7 hP102_neg_ten_7 hD2102_neg_ten_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm102_neg_ten_3 hP102_neg_ten_3 hD2102_neg_ten_3, deltaSumOver_neg_ten_two_5]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -10`** (`yB = 10`, value `105937 / 529200 > 0`). -/
theorem deltaBasePosFour_neg_ten : DeltaBasePosFour (-10 : ℤ) := by
  refine ⟨10, by norm_num, ?_⟩
  rw [deltaSumOver_neg_ten_primeSetUpTo_10]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 5 (-10 : ℚ) = 1`, witness prime `5` for `HrAll`. -/
theorem padicValRat_5_neg_ten : padicValRat 5 (-10 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : padicValRat 5 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 2) by norm_num)]
  have hrval : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  have hneg : padicValRat 5 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp
  rw [show (-10 : ℚ) = ((-1) * 2) * 5 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), hneg, h2, hrval]
  norm_num

/-- **`HrAll -10` discharged** (witness prime `5`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_ten : HrAll (-10 : ℤ) :=
  HrAll_of_val_mem ⟨5, by norm_num, by norm_num, Or.inl padicValRat_5_neg_ten⟩

/-- **Master-route corollary at `k = -10`: `(A -10).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -10`, `AbcConjecture`, and `HTADFour -10`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_ten_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-10 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-10 : ℤ)) :
    (A (-10 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-5, by norm_num⟩ hrAll_neg_ten deltaBasePosFour_neg_ten hU habc hhtad
/-! ## k = -14 (witness prime 7, base primes {2, 7}) -/
theorem squarefree102_neg_fourteen_nat_14 : Squarefree (14 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 14 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 4 := by
    by_contra h
    have hb : 4 ≤ x := by omega
    have hbb : 4 * 4 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx

theorem sqfInt102_neg_fourteen_base_7 : sqfInt (7 : ℤ) = 7 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 7).squarefree)

theorem sqfInt102_neg_fourteen_base_14 : sqfInt (14 : ℤ) = 14 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree102_neg_fourteen_nat_14)

theorem sqfInt102_neg_fourteen_self : sqfInt (-14 : ℤ) = -14 := by
  rw [show (-14 : ℤ) = -(14 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_fourteen_base_14]

theorem sqfInt102_neg_fourteen_four : sqfInt (-56 : ℤ) = -14 := by
  rw [show (-56 : ℤ) = (-14 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt102_neg_fourteen_self]

theorem sqfInt102_neg_fourteen_14 : sqfInt (14 : ℤ) = 14 := by
  exact sqfInt102_neg_fourteen_base_14
theorem sqfInt102_neg_fourteen_neg_14 : sqfInt (-14 : ℤ) = -14 := by
  rw [show (-14 : ℤ) = -(14 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_fourteen_14]

theorem sqfInt102_neg_fourteen_28 : sqfInt (28 : ℤ) = 7 := by
  rw [show (28 : ℤ) = (7 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_neg_fourteen_base_7]
theorem sqfInt102_neg_fourteen_neg_28 : sqfInt (-28 : ℤ) = -7 := by
  rw [show (-28 : ℤ) = -(28 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_fourteen_28]

theorem sqfInt102_neg_fourteen_1792 : sqfInt (1792 : ℤ) = 7 := by
  rw [show (1792 : ℤ) = (7 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_neg_fourteen_base_7]
theorem sqfInt102_neg_fourteen_neg_1792 : sqfInt (-1792 : ℤ) = -7 := by
  rw [show (-1792 : ℤ) = -(1792 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_fourteen_1792]

theorem sqfInt102_neg_fourteen_105413504 : sqfInt (105413504 : ℤ) = 14 := by
  rw [show (105413504 : ℤ) = (14 : ℤ) * (2744 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_neg_fourteen_base_14]
theorem sqfInt102_neg_fourteen_neg_105413504 : sqfInt (-105413504 : ℤ) = -14 := by
  rw [show (-105413504 : ℤ) = -(105413504 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_fourteen_105413504]

theorem sqfInt102_neg_fourteen_210827008 : sqfInt (210827008 : ℤ) = 7 := by
  rw [show (210827008 : ℤ) = (7 : ℤ) * (5488 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num),
    sqfInt102_neg_fourteen_base_7]
theorem sqfInt102_neg_fourteen_neg_210827008 : sqfInt (-210827008 : ℤ) = -7 := by
  rw [show (-210827008 : ℤ) = -(210827008 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt102_neg_fourteen_210827008]

theorem disc102_neg_fourteen_14 : (quadDisc (sqfInt (14 : ℤ))).natAbs = 56 := by
  rw [sqfInt102_neg_fourteen_14]; norm_num [quadDisc]
theorem disc102_neg_fourteen_neg_14 : (quadDisc (sqfInt (-14 : ℤ))).natAbs = 56 := by
  rw [sqfInt102_neg_fourteen_neg_14]; norm_num [quadDisc]

theorem disc102_neg_fourteen_28 : (quadDisc (sqfInt (28 : ℤ))).natAbs = 28 := by
  rw [sqfInt102_neg_fourteen_28]; norm_num [quadDisc]
theorem disc102_neg_fourteen_neg_28 : (quadDisc (sqfInt (-28 : ℤ))).natAbs = 7 := by
  rw [sqfInt102_neg_fourteen_neg_28]; norm_num [quadDisc]

theorem disc102_neg_fourteen_1792 : (quadDisc (sqfInt (1792 : ℤ))).natAbs = 28 := by
  rw [sqfInt102_neg_fourteen_1792]; norm_num [quadDisc]
theorem disc102_neg_fourteen_neg_1792 : (quadDisc (sqfInt (-1792 : ℤ))).natAbs = 7 := by
  rw [sqfInt102_neg_fourteen_neg_1792]; norm_num [quadDisc]

theorem disc102_neg_fourteen_105413504 : (quadDisc (sqfInt (105413504 : ℤ))).natAbs = 56 := by
  rw [sqfInt102_neg_fourteen_105413504]; norm_num [quadDisc]
theorem disc102_neg_fourteen_neg_105413504 : (quadDisc (sqfInt (-105413504 : ℤ))).natAbs = 56 := by
  rw [sqfInt102_neg_fourteen_neg_105413504]; norm_num [quadDisc]

theorem disc102_neg_fourteen_210827008 : (quadDisc (sqfInt (210827008 : ℤ))).natAbs = 28 := by
  rw [sqfInt102_neg_fourteen_210827008]; norm_num [quadDisc]
theorem disc102_neg_fourteen_neg_210827008 : (quadDisc (sqfInt (-210827008 : ℤ))).natAbs = 7 := by
  rw [sqfInt102_neg_fourteen_neg_210827008]; norm_num [quadDisc]

theorem not_quarticArith102_neg_fourteen (l : ℕ) : ¬ quarticArith l (-14 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_neg_fourteen_self] at h <;> norm_num at h

theorem not_quarticArith102_neg_fourteen_four (l : ℕ) : ¬ quarticArith l (-56 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt102_neg_fourteen_four] at h <;> norm_num at h

theorem factorization102_neg_fourteen_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization102_neg_fourteen_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization102_neg_fourteen_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem multiplicity102_neg_fourteen_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization102_neg_fourteen_14

theorem multiplicity102_neg_fourteen_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization102_neg_fourteen_28

theorem oddPart102_neg_fourteen_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization102_neg_fourteen_7]; norm_num
theorem oddPart102_neg_fourteen_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization102_neg_fourteen_14]; norm_num
theorem totient102_neg_fourteen_14 : (14 : ℕ).totient = 6 := by decide
theorem totient102_neg_fourteen_28 : (28 : ℕ).totient = 12 := by decide

theorem d2arith_neg_fourteen_1_1 : d2arith 1 1 (-14) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_1_2 : d2arith 1 2 (-14) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_1_7 : d2arith 1 7 (-14) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_1_14 : d2arith 1 14 (-14) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_2_1 : d2arith 2 1 (-14) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_2_2 : d2arith 2 2 (-14) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_2_7 : d2arith 2 7 (-14) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_2_14 : d2arith 2 14 (-14) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_7_1 : d2arith 7 1 (-14) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_7_2 : d2arith 7 2 (-14) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_7_7 : d2arith 7 7 (-14) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_7_14 : d2arith 7 14 (-14) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_14_1 : d2arith 14 1 (-14) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_14_2 : d2arith 14 2 (-14) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_14_7 : d2arith 14 7 (-14) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_fourteen_14_14 : d2arith 14 14 (-14) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc102_neg_fourteen_neg_210827008, disc102_neg_fourteen_neg_105413504, disc102_neg_fourteen_neg_1792, disc102_neg_fourteen_neg_28, disc102_neg_fourteen_neg_14, disc102_neg_fourteen_14, disc102_neg_fourteen_28, disc102_neg_fourteen_1792, disc102_neg_fourteen_105413504, disc102_neg_fourteen_210827008, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity102_neg_fourteen_14, multiplicity102_neg_fourteen_28, not_quarticArith102_neg_fourteen, not_quarticArith102_neg_fourteen_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_fourteen_1_1 : arithC (-14) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_1_1, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_1_2 : arithC (-14) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_1_2, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_1_7 : arithC (-14) 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_1_7, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_1_14 : arithC (-14) 1 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_1_14, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_2_1 : arithC (-14) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_2_1, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_2_2 : arithC (-14) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_2_2, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_2_7 : arithC (-14) 2 7 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_2_7, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_2_14 : arithC (-14) 2 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_2_14, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_7_1 : arithC (-14) 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_7_1, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_7_2 : arithC (-14) 7 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_7_2, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_7_7 : arithC (-14) 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_7_7, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_7_14 : arithC (-14) 7 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_7_14, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_14_1 : arithC (-14) 14 1 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_14_1, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_14_2 : arithC (-14) 14 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_14_2, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_14_7 : arithC (-14) 14 7 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_14_7, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

theorem arithC_neg_fourteen_14_14 : arithC (-14) 14 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fourteen_14_14, oddPartN_one_val, oddPartN_two_val, oddPart102_neg_fourteen_7, oddPart102_neg_fourteen_14, totient_two_val, totient_four_val, totient102_neg_fourteen_14, totient102_neg_fourteen_28]

/-- The base alternating sum over `{2, 7}` at `k = -14`: exact value `709 / 2352`. -/
theorem deltaSumOver_neg_fourteen_two_7 : deltaSumOver (-14) {2, 7} = 709 / 2352 := by
  have hpow : ({2, 7} : Finset ℕ).powerset = {∅, {2}, {7}, {2, 7}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC_neg_fourteen_1_1, arithC_neg_fourteen_1_2, arithC_neg_fourteen_1_7, arithC_neg_fourteen_1_14, arithC_neg_fourteen_2_1, arithC_neg_fourteen_2_2, arithC_neg_fourteen_2_7, arithC_neg_fourteen_2_14, arithC_neg_fourteen_7_1, arithC_neg_fourteen_7_2, arithC_neg_fourteen_7_7, arithC_neg_fourteen_7_14, arithC_neg_fourteen_14_1, arithC_neg_fourteen_14_2, arithC_neg_fourteen_14_7, arithC_neg_fourteen_14_14]

theorem primeSetUpTo_neg_fourteen_eq : primeSetUpTo 14 = insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))) := by decide

/-- The base sum at `k = -14`, `yB = 14`: exact value `1688531003 / 8781696000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_fourteen_primeSetUpTo_14 :
    deltaSumOver (-14) (primeSetUpTo 14) = 1688531003 / 8781696000 := by
  have hP102_neg_fourteen_13 : ∀ q' ∈ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_neg_fourteen_13 : (13 : ℕ) ∉ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ) := by decide
  have hD2102_neg_fourteen_13 : D2InvAtPrime (-14 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_neg_fourteen_11 : ∀ q' ∈ (insert 5 (insert 3 ({2, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm102_neg_fourteen_11 : (11 : ℕ) ∉ (insert 5 (insert 3 ({2, 7})) : Finset ℕ) := by decide
  have hD2102_neg_fourteen_11 : D2InvAtPrime (-14 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_neg_fourteen_5 : ∀ q' ∈ (insert 3 ({2, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm102_neg_fourteen_5 : (5 : ℕ) ∉ (insert 3 ({2, 7}) : Finset ℕ) := by decide
  have hD2102_neg_fourteen_5 : D2InvAtPrime (-14 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP102_neg_fourteen_3 : ∀ q' ∈ ({2, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm102_neg_fourteen_3 : (3 : ℕ) ∉ ({2, 7} : Finset ℕ) := by decide
  have hD2102_neg_fourteen_3 : D2InvAtPrime (-14 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_fourteen_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm102_neg_fourteen_13 hP102_neg_fourteen_13 hD2102_neg_fourteen_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm102_neg_fourteen_11 hP102_neg_fourteen_11 hD2102_neg_fourteen_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm102_neg_fourteen_5 hP102_neg_fourteen_5 hD2102_neg_fourteen_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm102_neg_fourteen_3 hP102_neg_fourteen_3 hD2102_neg_fourteen_3, deltaSumOver_neg_fourteen_two_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -14`** (`yB = 14`, value `1688531003 / 8781696000 > 0`). -/
theorem deltaBasePosFour_neg_fourteen : DeltaBasePosFour (-14 : ℤ) := by
  refine ⟨14, by norm_num, ?_⟩
  rw [deltaSumOver_neg_fourteen_primeSetUpTo_14]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 7 (-14 : ℚ) = 1`, witness prime `7` for `HrAll`. -/
theorem padicValRat_7_neg_fourteen : padicValRat 7 (-14 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h2 : padicValRat 7 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 7)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (7 ∣ 2) by norm_num)]
  have hrval : padicValRat 7 (7 : ℚ) = 1 := by
    have h := padicValRat.self (p := 7) (by norm_num : (1 : ℕ) < 7)
    simpa using h
  have hneg : padicValRat 7 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 7)]
    simp
  rw [show (-14 : ℚ) = ((-1) * 2) * 7 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), hneg, h2, hrval]
  norm_num

/-- **`HrAll -14` discharged** (witness prime `7`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_fourteen : HrAll (-14 : ℤ) :=
  HrAll_of_val_mem ⟨7, by norm_num, by norm_num, Or.inl padicValRat_7_neg_fourteen⟩

/-- **Master-route corollary at `k = -14`: `(A -14).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -14`, `AbcConjecture`, and `HTADFour -14`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_fourteen_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-14 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-14 : ℤ)) :
    (A (-14 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-7, by norm_num⟩ hrAll_neg_fourteen deltaBasePosFour_neg_fourteen hU habc hhtad
end ProofGen.Erdos479
