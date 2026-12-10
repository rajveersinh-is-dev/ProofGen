module

public import ProofGen.Erdos479.Phase102MoreK2
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 103 — Master corollaries at `k = 20, 24, 28, 34, 38, 40`

This file extends the Phase 102 master corollaries to the six values
`k ∈ {20, 24, 28, 34, 38, 40}` by exact replication of the Phase 102
template (Phase 75/82 finite-check machinery, Phase 73 `d2arith`,
Phase 76/82 `sqfInt`/`quadDisc` values).  For each `k` it discharges
unconditionally:

- `HrAll k` via an odd prime witness `r₀` with
  `padicValRat r₀ (k : ℚ) = 1` (`r₀ = 5, 3, 7, 17, 19, 5` respectively),
  using Phase 82's generic criterion `HrAll_of_val_mem`;
- `DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational
  values of `deltaSumOver k (primeSetUpTo yB)` recorded in the
  `deltaSumOver_<k>_primeSetUpTo_<yB>` theorems: primes `∤ k` are
  factored out by Phase 75's `deltaSumOver_insert_prime` (with
  `d2InvAtPrime_of_not_dvd`), leaving the base alternating sum over
  `{2, r₀}`, whose sixteen `arithC` terms are evaluated from the
  `d2arith` values.  Every `quarticArith` condition is false since
  `sqfInt k = sqfInt (4k) ∉ {±1}` for all six values
  (`sqfInt = 5, 6, 7, 34, 38, 10` respectively).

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

/-! ## k = 20 (witness prime 5, base primes {2, 5}) -/
theorem squarefree103_twenty_nat_10 : Squarefree (10 : ℕ) := by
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

theorem sqfInt103_twenty_base_5 : sqfInt (5 : ℤ) = 5 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 5).squarefree)

theorem sqfInt103_twenty_base_10 : sqfInt (10 : ℤ) = 10 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree103_twenty_nat_10)

theorem sqfInt103_twenty_self : sqfInt (20 : ℤ) = 5 := by
  rw [show (20 : ℤ) = (5 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twenty_base_5]

theorem sqfInt103_twenty_four : sqfInt (80 : ℤ) = 5 := by
  rw [show (80 : ℤ) = (20 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt103_twenty_self]

theorem sqfInt103_twenty_20 : sqfInt (20 : ℤ) = 5 := by
  rw [show (20 : ℤ) = (5 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twenty_base_5]

theorem sqfInt103_twenty_neg_20 : sqfInt (-20 : ℤ) = -5 := by
  rw [show (-20 : ℤ) = -(20 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twenty_20]

theorem sqfInt103_twenty_40 : sqfInt (40 : ℤ) = 10 := by
  rw [show (40 : ℤ) = (10 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twenty_base_10]

theorem sqfInt103_twenty_neg_40 : sqfInt (-40 : ℤ) = -10 := by
  rw [show (-40 : ℤ) = -(40 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twenty_40]

theorem sqfInt103_twenty_640 : sqfInt (640 : ℤ) = 10 := by
  rw [show (640 : ℤ) = (10 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twenty_base_10]

theorem sqfInt103_twenty_neg_640 : sqfInt (-640 : ℤ) = -10 := by
  rw [show (-640 : ℤ) = -(640 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twenty_640]

theorem sqfInt103_twenty_3200000 : sqfInt (3200000 : ℤ) = 5 := by
  rw [show (3200000 : ℤ) = (5 : ℤ) * (800 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twenty_base_5]

theorem sqfInt103_twenty_neg_3200000 : sqfInt (-3200000 : ℤ) = -5 := by
  rw [show (-3200000 : ℤ) = -(3200000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twenty_3200000]

theorem sqfInt103_twenty_6400000 : sqfInt (6400000 : ℤ) = 10 := by
  rw [show (6400000 : ℤ) = (10 : ℤ) * (800 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twenty_base_10]

theorem sqfInt103_twenty_neg_6400000 : sqfInt (-6400000 : ℤ) = -10 := by
  rw [show (-6400000 : ℤ) = -(6400000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twenty_6400000]

theorem disc103_twenty_20 : (quadDisc (sqfInt (20 : ℤ))).natAbs = 5 := by
  rw [sqfInt103_twenty_20]; norm_num [quadDisc]
theorem disc103_twenty_neg_20 : (quadDisc (sqfInt (-20 : ℤ))).natAbs = 20 := by
  rw [sqfInt103_twenty_neg_20]; norm_num [quadDisc]

theorem disc103_twenty_40 : (quadDisc (sqfInt (40 : ℤ))).natAbs = 40 := by
  rw [sqfInt103_twenty_40]; norm_num [quadDisc]
theorem disc103_twenty_neg_40 : (quadDisc (sqfInt (-40 : ℤ))).natAbs = 40 := by
  rw [sqfInt103_twenty_neg_40]; norm_num [quadDisc]

theorem disc103_twenty_640 : (quadDisc (sqfInt (640 : ℤ))).natAbs = 40 := by
  rw [sqfInt103_twenty_640]; norm_num [quadDisc]
theorem disc103_twenty_neg_640 : (quadDisc (sqfInt (-640 : ℤ))).natAbs = 40 := by
  rw [sqfInt103_twenty_neg_640]; norm_num [quadDisc]

theorem disc103_twenty_3200000 : (quadDisc (sqfInt (3200000 : ℤ))).natAbs = 5 := by
  rw [sqfInt103_twenty_3200000]; norm_num [quadDisc]
theorem disc103_twenty_neg_3200000 : (quadDisc (sqfInt (-3200000 : ℤ))).natAbs = 20 := by
  rw [sqfInt103_twenty_neg_3200000]; norm_num [quadDisc]

theorem disc103_twenty_6400000 : (quadDisc (sqfInt (6400000 : ℤ))).natAbs = 40 := by
  rw [sqfInt103_twenty_6400000]; norm_num [quadDisc]
theorem disc103_twenty_neg_6400000 : (quadDisc (sqfInt (-6400000 : ℤ))).natAbs = 40 := by
  rw [sqfInt103_twenty_neg_6400000]; norm_num [quadDisc]

theorem not_quarticArith103_twenty (l : ℕ) : ¬ quarticArith l (20 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_twenty_self] at h <;> norm_num at h

theorem not_quarticArith103_twenty_four (l : ℕ) : ¬ quarticArith l (80 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_twenty_four] at h <;> norm_num at h

theorem factorization103_twenty_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization103_twenty_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization103_twenty_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization103_twenty_40 : (40 : ℕ).factorization 2 = 3 := by
  rw [show (40 : ℕ) = 2 ^ 3 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem multiplicity103_twenty_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization103_twenty_10

theorem multiplicity103_twenty_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization103_twenty_20

theorem multiplicity103_twenty_40 : multiplicity 2 (40 : ℕ) = 3 := by
  rw [← Nat.factorization_def 40 Nat.prime_two]; exact factorization103_twenty_40

theorem oddPart103_twenty_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization103_twenty_5]; norm_num
theorem oddPart103_twenty_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization103_twenty_10]; norm_num
theorem totient103_twenty_10 : (10 : ℕ).totient = 4 := by decide
theorem totient103_twenty_20 : (20 : ℕ).totient = 8 := by decide

theorem d2arith_twenty_1_1 : d2arith 1 1 20 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_1_2 : d2arith 1 2 20 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_1_5 : d2arith 1 5 20 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_1_10 : d2arith 1 10 20 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_2_1 : d2arith 2 1 20 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_2_2 : d2arith 2 2 20 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_2_5 : d2arith 2 5 20 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_2_10 : d2arith 2 10 20 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_5_1 : d2arith 5 1 20 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_5_2 : d2arith 5 2 20 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_5_5 : d2arith 5 5 20 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_5_10 : d2arith 5 10 20 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_10_1 : d2arith 10 1 20 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_10_2 : d2arith 10 2 20 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_10_5 : d2arith 10 5 20 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twenty_10_10 : d2arith 10 10 20 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twenty_neg_6400000, disc103_twenty_neg_3200000, disc103_twenty_neg_640, disc103_twenty_neg_40, disc103_twenty_neg_20, disc103_twenty_20, disc103_twenty_40, disc103_twenty_640, disc103_twenty_3200000, disc103_twenty_6400000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twenty_10, multiplicity103_twenty_20, multiplicity103_twenty_40, not_quarticArith103_twenty, not_quarticArith103_twenty_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_twenty_1_1 : arithC 20 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_1_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_1_2 : arithC 20 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_1_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_1_5 : arithC 20 1 5 = 1 / 20 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_1_5, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_1_10 : arithC 20 1 10 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_1_10, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_2_1 : arithC 20 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_2_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_2_2 : arithC 20 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_2_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_2_5 : arithC 20 2 5 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_2_5, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_2_10 : arithC 20 2 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_2_10, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_5_1 : arithC 20 5 1 = 1 / 20 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_5_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_5_2 : arithC 20 5 2 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_5_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_5_5 : arithC 20 5 5 = 1 / 100 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_5_5, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_5_10 : arithC 20 5 10 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_5_10, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_10_1 : arithC 20 10 1 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_10_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_10_2 : arithC 20 10 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_10_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_10_5 : arithC 20 10 5 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_10_5, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

theorem arithC_twenty_10_10 : arithC 20 10 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twenty_10_10, oddPartN_one_val, oddPartN_two_val, oddPart103_twenty_5, oddPart103_twenty_10, totient_two_val, totient_four_val, totient103_twenty_10, totient103_twenty_20]

/-- The base alternating sum over `{2, 5}` at `k = 20`: exact value `41 / 160`. -/
theorem deltaSumOver_twenty_two_5 : deltaSumOver 20 {2, 5} = 41 / 160 := by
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
  norm_num [arithC_twenty_1_1, arithC_twenty_1_2, arithC_twenty_1_5, arithC_twenty_1_10, arithC_twenty_2_1, arithC_twenty_2_2, arithC_twenty_2_5, arithC_twenty_2_10, arithC_twenty_5_1, arithC_twenty_5_2, arithC_twenty_5_5, arithC_twenty_5_10, arithC_twenty_10_1, arithC_twenty_10_2, arithC_twenty_10_5, arithC_twenty_10_10]

theorem primeSetUpTo_twenty_eq : primeSetUpTo 20 = insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))) := by decide

/-- The base sum at `k = 20`, `yB = 20`: exact value `8943728807379127 / 52772288370278400 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_twenty_primeSetUpTo_20 :
    deltaSumOver 20 (primeSetUpTo 20) = 8943728807379127 / 52772288370278400 := by
  have hP103_twenty_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twenty_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))) : Finset ℕ) := by decide
  have hD2103_twenty_19 : D2InvAtPrime (20 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twenty_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twenty_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))) : Finset ℕ) := by decide
  have hD2103_twenty_17 : D2InvAtPrime (20 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twenty_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 3 ({2, 5}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twenty_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 3 ({2, 5}))) : Finset ℕ) := by decide
  have hD2103_twenty_13 : D2InvAtPrime (20 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twenty_11 : ∀ q' ∈ (insert 7 (insert 3 ({2, 5})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twenty_11 : (11 : ℕ) ∉ (insert 7 (insert 3 ({2, 5})) : Finset ℕ) := by decide
  have hD2103_twenty_11 : D2InvAtPrime (20 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twenty_7 : ∀ q' ∈ (insert 3 ({2, 5}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm103_twenty_7 : (7 : ℕ) ∉ (insert 3 ({2, 5}) : Finset ℕ) := by decide
  have hD2103_twenty_7 : D2InvAtPrime (20 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twenty_3 : ∀ q' ∈ ({2, 5} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm103_twenty_3 : (3 : ℕ) ∉ ({2, 5} : Finset ℕ) := by decide
  have hD2103_twenty_3 : D2InvAtPrime (20 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_twenty_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm103_twenty_19 hP103_twenty_19 hD2103_twenty_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm103_twenty_17 hP103_twenty_17 hD2103_twenty_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm103_twenty_13 hP103_twenty_13 hD2103_twenty_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm103_twenty_11 hP103_twenty_11 hD2103_twenty_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm103_twenty_7 hP103_twenty_7 hD2103_twenty_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm103_twenty_3 hP103_twenty_3 hD2103_twenty_3, deltaSumOver_twenty_two_5]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 20`** (`yB = 20`, value `8943728807379127 / 52772288370278400 > 0`). -/
theorem deltaBasePosFour_twenty : DeltaBasePosFour (20 : ℤ) := by
  refine ⟨20, by norm_num, ?_⟩
  rw [deltaSumOver_twenty_primeSetUpTo_20]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 5 (20 : ℚ) = 1`, witness prime `5` for `HrAll`. -/
theorem padicValRat_5_twenty : padicValRat 5 (20 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : padicValRat 5 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 2) by norm_num)]
  have hrval : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  rw [show (20 : ℚ) = 2 ^ 2 * 5 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 20` discharged** (witness prime `5`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_twenty : HrAll (20 : ℤ) :=
  HrAll_of_val_mem ⟨5, by norm_num, by norm_num, Or.inl padicValRat_5_twenty⟩

/-- **Master-route corollary at `k = 20`: `(A 20).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 20`, `AbcConjecture`, and `HTADFour 20`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_twenty_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (20 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (20 : ℤ)) :
    (A (20 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨10, by norm_num⟩ hrAll_twenty deltaBasePosFour_twenty hU habc hhtad
/-! ## k = 24 (witness prime 3, base primes {2, 3}) -/
theorem squarefree103_twentyfour_nat_6 : Squarefree (6 : ℕ) := by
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

theorem sqfInt103_twentyfour_base_3 : sqfInt (3 : ℤ) = 3 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 3).squarefree)

theorem sqfInt103_twentyfour_base_6 : sqfInt (6 : ℤ) = 6 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree103_twentyfour_nat_6)

theorem sqfInt103_twentyfour_self : sqfInt (24 : ℤ) = 6 := by
  rw [show (24 : ℤ) = (6 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyfour_base_6]

theorem sqfInt103_twentyfour_four : sqfInt (96 : ℤ) = 6 := by
  rw [show (96 : ℤ) = (24 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt103_twentyfour_self]

theorem sqfInt103_twentyfour_24 : sqfInt (24 : ℤ) = 6 := by
  rw [show (24 : ℤ) = (6 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyfour_base_6]

theorem sqfInt103_twentyfour_neg_24 : sqfInt (-24 : ℤ) = -6 := by
  rw [show (-24 : ℤ) = -(24 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twentyfour_24]

theorem sqfInt103_twentyfour_48 : sqfInt (48 : ℤ) = 3 := by
  rw [show (48 : ℤ) = (3 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyfour_base_3]

theorem sqfInt103_twentyfour_neg_48 : sqfInt (-48 : ℤ) = -3 := by
  rw [show (-48 : ℤ) = -(48 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twentyfour_48]

theorem sqfInt103_twentyfour_192 : sqfInt (192 : ℤ) = 3 := by
  rw [show (192 : ℤ) = (3 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyfour_base_3]

theorem sqfInt103_twentyfour_neg_192 : sqfInt (-192 : ℤ) = -3 := by
  rw [show (-192 : ℤ) = -(192 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twentyfour_192]

theorem sqfInt103_twentyfour_13824 : sqfInt (13824 : ℤ) = 6 := by
  rw [show (13824 : ℤ) = (6 : ℤ) * (48 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyfour_base_6]

theorem sqfInt103_twentyfour_neg_13824 : sqfInt (-13824 : ℤ) = -6 := by
  rw [show (-13824 : ℤ) = -(13824 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twentyfour_13824]

theorem sqfInt103_twentyfour_27648 : sqfInt (27648 : ℤ) = 3 := by
  rw [show (27648 : ℤ) = (3 : ℤ) * (96 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyfour_base_3]

theorem sqfInt103_twentyfour_neg_27648 : sqfInt (-27648 : ℤ) = -3 := by
  rw [show (-27648 : ℤ) = -(27648 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twentyfour_27648]

theorem disc103_twentyfour_24 : (quadDisc (sqfInt (24 : ℤ))).natAbs = 24 := by
  rw [sqfInt103_twentyfour_24]; norm_num [quadDisc]
theorem disc103_twentyfour_neg_24 : (quadDisc (sqfInt (-24 : ℤ))).natAbs = 24 := by
  rw [sqfInt103_twentyfour_neg_24]; norm_num [quadDisc]

theorem disc103_twentyfour_48 : (quadDisc (sqfInt (48 : ℤ))).natAbs = 12 := by
  rw [sqfInt103_twentyfour_48]; norm_num [quadDisc]
theorem disc103_twentyfour_neg_48 : (quadDisc (sqfInt (-48 : ℤ))).natAbs = 3 := by
  rw [sqfInt103_twentyfour_neg_48]; norm_num [quadDisc]

theorem disc103_twentyfour_192 : (quadDisc (sqfInt (192 : ℤ))).natAbs = 12 := by
  rw [sqfInt103_twentyfour_192]; norm_num [quadDisc]
theorem disc103_twentyfour_neg_192 : (quadDisc (sqfInt (-192 : ℤ))).natAbs = 3 := by
  rw [sqfInt103_twentyfour_neg_192]; norm_num [quadDisc]

theorem disc103_twentyfour_13824 : (quadDisc (sqfInt (13824 : ℤ))).natAbs = 24 := by
  rw [sqfInt103_twentyfour_13824]; norm_num [quadDisc]
theorem disc103_twentyfour_neg_13824 : (quadDisc (sqfInt (-13824 : ℤ))).natAbs = 24 := by
  rw [sqfInt103_twentyfour_neg_13824]; norm_num [quadDisc]

theorem disc103_twentyfour_27648 : (quadDisc (sqfInt (27648 : ℤ))).natAbs = 12 := by
  rw [sqfInt103_twentyfour_27648]; norm_num [quadDisc]
theorem disc103_twentyfour_neg_27648 : (quadDisc (sqfInt (-27648 : ℤ))).natAbs = 3 := by
  rw [sqfInt103_twentyfour_neg_27648]; norm_num [quadDisc]

theorem not_quarticArith103_twentyfour (l : ℕ) : ¬ quarticArith l (24 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_twentyfour_self] at h <;> norm_num at h

theorem not_quarticArith103_twentyfour_four (l : ℕ) : ¬ quarticArith l (96 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_twentyfour_four] at h <;> norm_num at h

theorem factorization103_twentyfour_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization103_twentyfour_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization103_twentyfour_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization103_twentyfour_24 : (24 : ℕ).factorization 2 = 3 := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization103_twentyfour_48 : (48 : ℕ).factorization 2 = 4 := by
  rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem multiplicity103_twentyfour_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization103_twentyfour_6

theorem multiplicity103_twentyfour_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization103_twentyfour_12

theorem multiplicity103_twentyfour_24 : multiplicity 2 (24 : ℕ) = 3 := by
  rw [← Nat.factorization_def 24 Nat.prime_two]; exact factorization103_twentyfour_24

theorem multiplicity103_twentyfour_48 : multiplicity 2 (48 : ℕ) = 4 := by
  rw [← Nat.factorization_def 48 Nat.prime_two]; exact factorization103_twentyfour_48

theorem oddPart103_twentyfour_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization103_twentyfour_3]; norm_num
theorem oddPart103_twentyfour_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization103_twentyfour_6]; norm_num
theorem totient103_twentyfour_6 : (6 : ℕ).totient = 2 := by decide
theorem totient103_twentyfour_12 : (12 : ℕ).totient = 4 := by decide

theorem d2arith_twentyfour_1_1 : d2arith 1 1 24 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_1_2 : d2arith 1 2 24 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_1_3 : d2arith 1 3 24 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_1_6 : d2arith 1 6 24 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_2_1 : d2arith 2 1 24 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_2_2 : d2arith 2 2 24 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_2_3 : d2arith 2 3 24 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_2_6 : d2arith 2 6 24 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_3_1 : d2arith 3 1 24 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_3_2 : d2arith 3 2 24 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_3_3 : d2arith 3 3 24 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_3_6 : d2arith 3 6 24 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_6_1 : d2arith 6 1 24 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_6_2 : d2arith 6 2 24 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_6_3 : d2arith 6 3 24 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyfour_6_6 : d2arith 6 6 24 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyfour_neg_27648, disc103_twentyfour_neg_13824, disc103_twentyfour_neg_192, disc103_twentyfour_neg_48, disc103_twentyfour_neg_24, disc103_twentyfour_24, disc103_twentyfour_48, disc103_twentyfour_192, disc103_twentyfour_13824, disc103_twentyfour_27648, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyfour_6, multiplicity103_twentyfour_12, multiplicity103_twentyfour_24, multiplicity103_twentyfour_48, not_quarticArith103_twentyfour, not_quarticArith103_twentyfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_twentyfour_1_1 : arithC 24 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_1_2 : arithC 24 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_1_3 : arithC 24 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_1_3, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_1_6 : arithC 24 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_1_6, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_2_1 : arithC 24 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_2_2 : arithC 24 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_2_3 : arithC 24 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_2_3, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_2_6 : arithC 24 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_2_6, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_3_1 : arithC 24 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_3_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_3_2 : arithC 24 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_3_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_3_3 : arithC 24 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_3_3, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_3_6 : arithC 24 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_3_6, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_6_1 : arithC 24 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_6_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_6_2 : arithC 24 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_6_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_6_3 : arithC 24 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_6_3, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

theorem arithC_twentyfour_6_6 : arithC 24 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyfour_6_6, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyfour_3, oddPart103_twentyfour_6, totient_two_val, totient_four_val, totient103_twentyfour_6, totient103_twentyfour_12]

/-- The base alternating sum over `{2, 3}` at `k = 24`: exact value `35 / 144`. -/
theorem deltaSumOver_twentyfour_two_3 : deltaSumOver 24 {2, 3} = 35 / 144 := by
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
  norm_num [arithC_twentyfour_1_1, arithC_twentyfour_1_2, arithC_twentyfour_1_3, arithC_twentyfour_1_6, arithC_twentyfour_2_1, arithC_twentyfour_2_2, arithC_twentyfour_2_3, arithC_twentyfour_2_6, arithC_twentyfour_3_1, arithC_twentyfour_3_2, arithC_twentyfour_3_3, arithC_twentyfour_3_6, arithC_twentyfour_6_1, arithC_twentyfour_6_2, arithC_twentyfour_6_3, arithC_twentyfour_6_6]

theorem primeSetUpTo_twentyfour_eq : primeSetUpTo 24 = insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))) := by decide

/-- The base sum at `k = 24`, `yB = 24`: exact value `17702256986527403297 / 87737698864757145600 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_twentyfour_primeSetUpTo_24 :
    deltaSumOver 24 (primeSetUpTo 24) = 17702256986527403297 / 87737698864757145600 := by
  have hP103_twentyfour_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twentyfour_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))) : Finset ℕ) := by decide
  have hD2103_twentyfour_23 : D2InvAtPrime (24 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyfour_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twentyfour_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) : Finset ℕ) := by decide
  have hD2103_twentyfour_19 : D2InvAtPrime (24 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyfour_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twentyfour_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ) := by decide
  have hD2103_twentyfour_17 : D2InvAtPrime (24 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyfour_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twentyfour_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ) := by decide
  have hD2103_twentyfour_13 : D2InvAtPrime (24 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyfour_11 : ∀ q' ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twentyfour_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3})) : Finset ℕ) := by decide
  have hD2103_twentyfour_11 : D2InvAtPrime (24 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyfour_7 : ∀ q' ∈ (insert 5 ({2, 3}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm103_twentyfour_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hD2103_twentyfour_7 : D2InvAtPrime (24 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyfour_5 : ∀ q' ∈ ({2, 3} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm103_twentyfour_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hD2103_twentyfour_5 : D2InvAtPrime (24 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_twentyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm103_twentyfour_23 hP103_twentyfour_23 hD2103_twentyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm103_twentyfour_19 hP103_twentyfour_19 hD2103_twentyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm103_twentyfour_17 hP103_twentyfour_17 hD2103_twentyfour_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm103_twentyfour_13 hP103_twentyfour_13 hD2103_twentyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm103_twentyfour_11 hP103_twentyfour_11 hD2103_twentyfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm103_twentyfour_7 hP103_twentyfour_7 hD2103_twentyfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm103_twentyfour_5 hP103_twentyfour_5 hD2103_twentyfour_5, deltaSumOver_twentyfour_two_3]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 24`** (`yB = 24`, value `17702256986527403297 / 87737698864757145600 > 0`). -/
theorem deltaBasePosFour_twentyfour : DeltaBasePosFour (24 : ℤ) := by
  refine ⟨24, by norm_num, ?_⟩
  rw [deltaSumOver_twentyfour_primeSetUpTo_24]
  norm_num

/-- `padicValRat 3 (24 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_twentyfour : padicValRat 3 (24 : ℚ) = 1 := by

  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (24 : ℚ) = 2 ^ 3 * 3 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 24` discharged** (witness prime `3`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_twentyfour : HrAll (24 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_twentyfour⟩

/-- **Master-route corollary at `k = 24`: `(A 24).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 24`, `AbcConjecture`, and `HTADFour 24`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_twentyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (24 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (24 : ℤ)) :
    (A (24 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨12, by norm_num⟩ hrAll_twentyfour deltaBasePosFour_twentyfour hU habc hhtad
/-! ## k = 28 (witness prime 7, base primes {2, 7}) -/
theorem squarefree103_twentyeight_nat_14 : Squarefree (14 : ℕ) := by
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

theorem sqfInt103_twentyeight_base_7 : sqfInt (7 : ℤ) = 7 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 7).squarefree)

theorem sqfInt103_twentyeight_base_14 : sqfInt (14 : ℤ) = 14 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree103_twentyeight_nat_14)

theorem sqfInt103_twentyeight_self : sqfInt (28 : ℤ) = 7 := by
  rw [show (28 : ℤ) = (7 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyeight_base_7]

theorem sqfInt103_twentyeight_four : sqfInt (112 : ℤ) = 7 := by
  rw [show (112 : ℤ) = (28 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt103_twentyeight_self]

theorem sqfInt103_twentyeight_28 : sqfInt (28 : ℤ) = 7 := by
  rw [show (28 : ℤ) = (7 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyeight_base_7]

theorem sqfInt103_twentyeight_neg_28 : sqfInt (-28 : ℤ) = -7 := by
  rw [show (-28 : ℤ) = -(28 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twentyeight_28]

theorem sqfInt103_twentyeight_56 : sqfInt (56 : ℤ) = 14 := by
  rw [show (56 : ℤ) = (14 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyeight_base_14]

theorem sqfInt103_twentyeight_neg_56 : sqfInt (-56 : ℤ) = -14 := by
  rw [show (-56 : ℤ) = -(56 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twentyeight_56]

theorem sqfInt103_twentyeight_3584 : sqfInt (3584 : ℤ) = 14 := by
  rw [show (3584 : ℤ) = (14 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyeight_base_14]

theorem sqfInt103_twentyeight_neg_3584 : sqfInt (-3584 : ℤ) = -14 := by
  rw [show (-3584 : ℤ) = -(3584 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twentyeight_3584]

theorem sqfInt103_twentyeight_13492928512 : sqfInt (13492928512 : ℤ) = 7 := by
  rw [show (13492928512 : ℤ) = (7 : ℤ) * (43904 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyeight_base_7]

theorem sqfInt103_twentyeight_neg_13492928512 : sqfInt (-13492928512 : ℤ) = -7 := by
  rw [show (-13492928512 : ℤ) = -(13492928512 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twentyeight_13492928512]

theorem sqfInt103_twentyeight_26985857024 : sqfInt (26985857024 : ℤ) = 14 := by
  rw [show (26985857024 : ℤ) = (14 : ℤ) * (43904 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_twentyeight_base_14]

theorem sqfInt103_twentyeight_neg_26985857024 : sqfInt (-26985857024 : ℤ) = -14 := by
  rw [show (-26985857024 : ℤ) = -(26985857024 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_twentyeight_26985857024]

theorem disc103_twentyeight_28 : (quadDisc (sqfInt (28 : ℤ))).natAbs = 28 := by
  rw [sqfInt103_twentyeight_28]; norm_num [quadDisc]
theorem disc103_twentyeight_neg_28 : (quadDisc (sqfInt (-28 : ℤ))).natAbs = 7 := by
  rw [sqfInt103_twentyeight_neg_28]; norm_num [quadDisc]

theorem disc103_twentyeight_56 : (quadDisc (sqfInt (56 : ℤ))).natAbs = 56 := by
  rw [sqfInt103_twentyeight_56]; norm_num [quadDisc]
theorem disc103_twentyeight_neg_56 : (quadDisc (sqfInt (-56 : ℤ))).natAbs = 56 := by
  rw [sqfInt103_twentyeight_neg_56]; norm_num [quadDisc]

theorem disc103_twentyeight_3584 : (quadDisc (sqfInt (3584 : ℤ))).natAbs = 56 := by
  rw [sqfInt103_twentyeight_3584]; norm_num [quadDisc]
theorem disc103_twentyeight_neg_3584 : (quadDisc (sqfInt (-3584 : ℤ))).natAbs = 56 := by
  rw [sqfInt103_twentyeight_neg_3584]; norm_num [quadDisc]

theorem disc103_twentyeight_13492928512 : (quadDisc (sqfInt (13492928512 : ℤ))).natAbs = 28 := by
  rw [sqfInt103_twentyeight_13492928512]; norm_num [quadDisc]
theorem disc103_twentyeight_neg_13492928512 : (quadDisc (sqfInt (-13492928512 : ℤ))).natAbs = 7 := by
  rw [sqfInt103_twentyeight_neg_13492928512]; norm_num [quadDisc]

theorem disc103_twentyeight_26985857024 : (quadDisc (sqfInt (26985857024 : ℤ))).natAbs = 56 := by
  rw [sqfInt103_twentyeight_26985857024]; norm_num [quadDisc]
theorem disc103_twentyeight_neg_26985857024 : (quadDisc (sqfInt (-26985857024 : ℤ))).natAbs = 56 := by
  rw [sqfInt103_twentyeight_neg_26985857024]; norm_num [quadDisc]

theorem not_quarticArith103_twentyeight (l : ℕ) : ¬ quarticArith l (28 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_twentyeight_self] at h <;> norm_num at h

theorem not_quarticArith103_twentyeight_four (l : ℕ) : ¬ quarticArith l (112 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_twentyeight_four] at h <;> norm_num at h

theorem factorization103_twentyeight_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization103_twentyeight_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization103_twentyeight_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization103_twentyeight_56 : (56 : ℕ).factorization 2 = 3 := by
  rw [show (56 : ℕ) = 2 ^ 3 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem multiplicity103_twentyeight_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization103_twentyeight_14

theorem multiplicity103_twentyeight_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization103_twentyeight_28

theorem multiplicity103_twentyeight_56 : multiplicity 2 (56 : ℕ) = 3 := by
  rw [← Nat.factorization_def 56 Nat.prime_two]; exact factorization103_twentyeight_56

theorem oddPart103_twentyeight_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization103_twentyeight_7]; norm_num
theorem oddPart103_twentyeight_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization103_twentyeight_14]; norm_num
theorem totient103_twentyeight_14 : (14 : ℕ).totient = 6 := by decide
theorem totient103_twentyeight_28 : (28 : ℕ).totient = 12 := by decide

theorem d2arith_twentyeight_1_1 : d2arith 1 1 28 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_1_2 : d2arith 1 2 28 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_1_7 : d2arith 1 7 28 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_1_14 : d2arith 1 14 28 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_2_1 : d2arith 2 1 28 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_2_2 : d2arith 2 2 28 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_2_7 : d2arith 2 7 28 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_2_14 : d2arith 2 14 28 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_7_1 : d2arith 7 1 28 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_7_2 : d2arith 7 2 28 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_7_7 : d2arith 7 7 28 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_7_14 : d2arith 7 14 28 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_14_1 : d2arith 14 1 28 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_14_2 : d2arith 14 2 28 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_14_7 : d2arith 14 7 28 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_twentyeight_14_14 : d2arith 14 14 28 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_twentyeight_neg_26985857024, disc103_twentyeight_neg_13492928512, disc103_twentyeight_neg_3584, disc103_twentyeight_neg_56, disc103_twentyeight_neg_28, disc103_twentyeight_28, disc103_twentyeight_56, disc103_twentyeight_3584, disc103_twentyeight_13492928512, disc103_twentyeight_26985857024, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_twentyeight_14, multiplicity103_twentyeight_28, multiplicity103_twentyeight_56, not_quarticArith103_twentyeight, not_quarticArith103_twentyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_twentyeight_1_1 : arithC 28 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_1_2 : arithC 28 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_1_7 : arithC 28 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_1_7, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_1_14 : arithC 28 1 14 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_1_14, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_2_1 : arithC 28 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_2_2 : arithC 28 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_2_7 : arithC 28 2 7 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_2_7, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_2_14 : arithC 28 2 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_2_14, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_7_1 : arithC 28 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_7_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_7_2 : arithC 28 7 2 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_7_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_7_7 : arithC 28 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_7_7, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_7_14 : arithC 28 7 14 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_7_14, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_14_1 : arithC 28 14 1 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_14_1, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_14_2 : arithC 28 14 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_14_2, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_14_7 : arithC 28 14 7 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_14_7, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

theorem arithC_twentyeight_14_14 : arithC 28 14 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_twentyeight_14_14, oddPartN_one_val, oddPartN_two_val, oddPart103_twentyeight_7, oddPart103_twentyeight_14, totient_two_val, totient_four_val, totient103_twentyeight_14, totient103_twentyeight_28]

/-- The base alternating sum over `{2, 7}` at `k = 28`: exact value `361 / 1176`. -/
theorem deltaSumOver_twentyeight_two_7 : deltaSumOver 28 {2, 7} = 361 / 1176 := by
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
  norm_num [arithC_twentyeight_1_1, arithC_twentyeight_1_2, arithC_twentyeight_1_7, arithC_twentyeight_1_14, arithC_twentyeight_2_1, arithC_twentyeight_2_2, arithC_twentyeight_2_7, arithC_twentyeight_2_14, arithC_twentyeight_7_1, arithC_twentyeight_7_2, arithC_twentyeight_7_7, arithC_twentyeight_7_14, arithC_twentyeight_14_1, arithC_twentyeight_14_2, arithC_twentyeight_14_7, arithC_twentyeight_14_14]

theorem primeSetUpTo_twentyeight_eq : primeSetUpTo 28 = insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))) := by decide

/-- The base sum at `k = 28`, `yB = 28`: exact value `116995089387318883 / 607601792692224000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_twentyeight_primeSetUpTo_28 :
    deltaSumOver 28 (primeSetUpTo 28) = 116995089387318883 / 607601792692224000 := by
  have hP103_twentyeight_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twentyeight_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))) : Finset ℕ) := by decide
  have hD2103_twentyeight_23 : D2InvAtPrime (28 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyeight_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twentyeight_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))) : Finset ℕ) := by decide
  have hD2103_twentyeight_19 : D2InvAtPrime (28 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyeight_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twentyeight_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))) : Finset ℕ) := by decide
  have hD2103_twentyeight_17 : D2InvAtPrime (28 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyeight_13 : ∀ q' ∈ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twentyeight_13 : (13 : ℕ) ∉ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ) := by decide
  have hD2103_twentyeight_13 : D2InvAtPrime (28 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyeight_11 : ∀ q' ∈ (insert 5 (insert 3 ({2, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_twentyeight_11 : (11 : ℕ) ∉ (insert 5 (insert 3 ({2, 7})) : Finset ℕ) := by decide
  have hD2103_twentyeight_11 : D2InvAtPrime (28 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyeight_5 : ∀ q' ∈ (insert 3 ({2, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm103_twentyeight_5 : (5 : ℕ) ∉ (insert 3 ({2, 7}) : Finset ℕ) := by decide
  have hD2103_twentyeight_5 : D2InvAtPrime (28 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_twentyeight_3 : ∀ q' ∈ ({2, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm103_twentyeight_3 : (3 : ℕ) ∉ ({2, 7} : Finset ℕ) := by decide
  have hD2103_twentyeight_3 : D2InvAtPrime (28 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_twentyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm103_twentyeight_23 hP103_twentyeight_23 hD2103_twentyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm103_twentyeight_19 hP103_twentyeight_19 hD2103_twentyeight_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm103_twentyeight_17 hP103_twentyeight_17 hD2103_twentyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm103_twentyeight_13 hP103_twentyeight_13 hD2103_twentyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm103_twentyeight_11 hP103_twentyeight_11 hD2103_twentyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm103_twentyeight_5 hP103_twentyeight_5 hD2103_twentyeight_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm103_twentyeight_3 hP103_twentyeight_3 hD2103_twentyeight_3, deltaSumOver_twentyeight_two_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 28`** (`yB = 28`, value `116995089387318883 / 607601792692224000 > 0`). -/
theorem deltaBasePosFour_twentyeight : DeltaBasePosFour (28 : ℤ) := by
  refine ⟨28, by norm_num, ?_⟩
  rw [deltaSumOver_twentyeight_primeSetUpTo_28]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 7 (28 : ℚ) = 1`, witness prime `7` for `HrAll`. -/
theorem padicValRat_7_twentyeight : padicValRat 7 (28 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h2 : padicValRat 7 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 7)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (7 ∣ 2) by norm_num)]
  have hrval : padicValRat 7 (7 : ℚ) = 1 := by
    have h := padicValRat.self (p := 7) (by norm_num : (1 : ℕ) < 7)
    simpa using h
  rw [show (28 : ℚ) = 2 ^ 2 * 7 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 28` discharged** (witness prime `7`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_twentyeight : HrAll (28 : ℤ) :=
  HrAll_of_val_mem ⟨7, by norm_num, by norm_num, Or.inl padicValRat_7_twentyeight⟩

/-- **Master-route corollary at `k = 28`: `(A 28).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 28`, `AbcConjecture`, and `HTADFour 28`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_twentyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (28 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (28 : ℤ)) :
    (A (28 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨14, by norm_num⟩ hrAll_twentyeight deltaBasePosFour_twentyeight hU habc hhtad
/-! ## k = 34 (witness prime 17, base primes {2, 17}) -/
theorem squarefree103_thirtyfour_nat_34 : Squarefree (34 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 34 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt103_thirtyfour_base_17 : sqfInt (17 : ℤ) = 17 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 17).squarefree)

theorem sqfInt103_thirtyfour_base_34 : sqfInt (34 : ℤ) = 34 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree103_thirtyfour_nat_34)

theorem sqfInt103_thirtyfour_self : sqfInt (34 : ℤ) = 34 := by
  exact sqfInt103_thirtyfour_base_34

theorem sqfInt103_thirtyfour_four : sqfInt (136 : ℤ) = 34 := by
  rw [show (136 : ℤ) = (34 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt103_thirtyfour_self]

theorem sqfInt103_thirtyfour_34 : sqfInt (34 : ℤ) = 34 := by
  exact sqfInt103_thirtyfour_base_34

theorem sqfInt103_thirtyfour_neg_34 : sqfInt (-34 : ℤ) = -34 := by
  rw [show (-34 : ℤ) = -(34 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_thirtyfour_34]

theorem sqfInt103_thirtyfour_68 : sqfInt (68 : ℤ) = 17 := by
  rw [show (68 : ℤ) = (17 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_thirtyfour_base_17]

theorem sqfInt103_thirtyfour_neg_68 : sqfInt (-68 : ℤ) = -17 := by
  rw [show (-68 : ℤ) = -(68 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_thirtyfour_68]

theorem sqfInt103_thirtyfour_4456448 : sqfInt (4456448 : ℤ) = 17 := by
  rw [show (4456448 : ℤ) = (17 : ℤ) * (512 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_thirtyfour_base_17]

theorem sqfInt103_thirtyfour_neg_4456448 : sqfInt (-4456448 : ℤ) = -17 := by
  rw [show (-4456448 : ℤ) = -(4456448 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_thirtyfour_4456448]

theorem sqfInt103_thirtyfour_108428035605965932354207744 : sqfInt (108428035605965932354207744 : ℤ) = 34 := by
  rw [show (108428035605965932354207744 : ℤ) = (34 : ℤ) * (1785793904896 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_thirtyfour_base_34]

theorem sqfInt103_thirtyfour_neg_108428035605965932354207744 : sqfInt (-108428035605965932354207744 : ℤ) = -34 := by
  rw [show (-108428035605965932354207744 : ℤ) = -(108428035605965932354207744 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_thirtyfour_108428035605965932354207744]

theorem sqfInt103_thirtyfour_216856071211931864708415488 : sqfInt (216856071211931864708415488 : ℤ) = 17 := by
  rw [show (216856071211931864708415488 : ℤ) = (17 : ℤ) * (3571587809792 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_thirtyfour_base_17]

theorem sqfInt103_thirtyfour_neg_216856071211931864708415488 : sqfInt (-216856071211931864708415488 : ℤ) = -17 := by
  rw [show (-216856071211931864708415488 : ℤ) = -(216856071211931864708415488 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_thirtyfour_216856071211931864708415488]

theorem disc103_thirtyfour_34 : (quadDisc (sqfInt (34 : ℤ))).natAbs = 136 := by
  rw [sqfInt103_thirtyfour_34]; norm_num [quadDisc]
theorem disc103_thirtyfour_neg_34 : (quadDisc (sqfInt (-34 : ℤ))).natAbs = 136 := by
  rw [sqfInt103_thirtyfour_neg_34]; norm_num [quadDisc]

theorem disc103_thirtyfour_68 : (quadDisc (sqfInt (68 : ℤ))).natAbs = 17 := by
  rw [sqfInt103_thirtyfour_68]; norm_num [quadDisc]
theorem disc103_thirtyfour_neg_68 : (quadDisc (sqfInt (-68 : ℤ))).natAbs = 68 := by
  rw [sqfInt103_thirtyfour_neg_68]; norm_num [quadDisc]

theorem disc103_thirtyfour_4456448 : (quadDisc (sqfInt (4456448 : ℤ))).natAbs = 17 := by
  rw [sqfInt103_thirtyfour_4456448]; norm_num [quadDisc]
theorem disc103_thirtyfour_neg_4456448 : (quadDisc (sqfInt (-4456448 : ℤ))).natAbs = 68 := by
  rw [sqfInt103_thirtyfour_neg_4456448]; norm_num [quadDisc]

theorem disc103_thirtyfour_108428035605965932354207744 : (quadDisc (sqfInt (108428035605965932354207744 : ℤ))).natAbs = 136 := by
  rw [sqfInt103_thirtyfour_108428035605965932354207744]; norm_num [quadDisc]
theorem disc103_thirtyfour_neg_108428035605965932354207744 : (quadDisc (sqfInt (-108428035605965932354207744 : ℤ))).natAbs = 136 := by
  rw [sqfInt103_thirtyfour_neg_108428035605965932354207744]; norm_num [quadDisc]

theorem disc103_thirtyfour_216856071211931864708415488 : (quadDisc (sqfInt (216856071211931864708415488 : ℤ))).natAbs = 17 := by
  rw [sqfInt103_thirtyfour_216856071211931864708415488]; norm_num [quadDisc]
theorem disc103_thirtyfour_neg_216856071211931864708415488 : (quadDisc (sqfInt (-216856071211931864708415488 : ℤ))).natAbs = 68 := by
  rw [sqfInt103_thirtyfour_neg_216856071211931864708415488]; norm_num [quadDisc]

theorem not_quarticArith103_thirtyfour (l : ℕ) : ¬ quarticArith l (34 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_thirtyfour_self] at h <;> norm_num at h

theorem not_quarticArith103_thirtyfour_four (l : ℕ) : ¬ quarticArith l (136 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_thirtyfour_four] at h <;> norm_num at h

theorem factorization103_thirtyfour_17 : (17 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization103_thirtyfour_34 : (34 : ℕ).factorization 2 = 1 := by
  rw [show (34 : ℕ) = 2 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]

theorem factorization103_thirtyfour_68 : (68 : ℕ).factorization 2 = 2 := by
  rw [show (68 : ℕ) = 2 ^ 2 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]

theorem multiplicity103_thirtyfour_34 : multiplicity 2 (34 : ℕ) = 1 := by
  rw [← Nat.factorization_def 34 Nat.prime_two]; exact factorization103_thirtyfour_34

theorem multiplicity103_thirtyfour_68 : multiplicity 2 (68 : ℕ) = 2 := by
  rw [← Nat.factorization_def 68 Nat.prime_two]; exact factorization103_thirtyfour_68

theorem oddPart103_thirtyfour_17 : oddPartN 17 = 17 := by
  unfold oddPartN; rw [factorization103_thirtyfour_17]; norm_num
theorem oddPart103_thirtyfour_34 : oddPartN 34 = 17 := by
  unfold oddPartN; rw [factorization103_thirtyfour_34]; norm_num
theorem totient103_thirtyfour_34 : (34 : ℕ).totient = 16 := by decide
theorem totient103_thirtyfour_68 : (68 : ℕ).totient = 32 := by decide

theorem d2arith_thirtyfour_1_1 : d2arith 1 1 34 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_1_2 : d2arith 1 2 34 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_1_17 : d2arith 1 17 34 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_1_34 : d2arith 1 34 34 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_2_1 : d2arith 2 1 34 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_2_2 : d2arith 2 2 34 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_2_17 : d2arith 2 17 34 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_2_34 : d2arith 2 34 34 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_17_1 : d2arith 17 1 34 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_17_2 : d2arith 17 2 34 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_17_17 : d2arith 17 17 34 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_17_34 : d2arith 17 34 34 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_34_1 : d2arith 34 1 34 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_34_2 : d2arith 34 2 34 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_34_17 : d2arith 34 17 34 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyfour_34_34 : d2arith 34 34 34 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyfour_neg_216856071211931864708415488, disc103_thirtyfour_neg_108428035605965932354207744, disc103_thirtyfour_neg_4456448, disc103_thirtyfour_neg_68, disc103_thirtyfour_neg_34, disc103_thirtyfour_34, disc103_thirtyfour_68, disc103_thirtyfour_4456448, disc103_thirtyfour_108428035605965932354207744, disc103_thirtyfour_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyfour_34, multiplicity103_thirtyfour_68, not_quarticArith103_thirtyfour, not_quarticArith103_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_thirtyfour_1_1 : arithC 34 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_1_2 : arithC 34 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_1_17 : arithC 34 1 17 = 1 / 544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_1_17, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_1_34 : arithC 34 1 34 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_1_34, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_2_1 : arithC 34 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_2_2 : arithC 34 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_2_17 : arithC 34 2 17 = 1 / 1088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_2_17, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_2_34 : arithC 34 2 34 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_2_34, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_17_1 : arithC 34 17 1 = 1 / 544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_17_1, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_17_2 : arithC 34 17 2 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_17_2, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_17_17 : arithC 34 17 17 = 1 / 9248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_17_17, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_17_34 : arithC 34 17 34 = 1 / 36992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_17_34, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_34_1 : arithC 34 34 1 = 1 / 1088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_34_1, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_34_2 : arithC 34 34 2 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_34_2, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_34_17 : arithC 34 34 17 = 1 / 18496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_34_17, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

theorem arithC_thirtyfour_34_34 : arithC 34 34 34 = 1 / 36992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyfour_34_34, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyfour_17, oddPart103_thirtyfour_34, totient_two_val, totient_four_val, totient103_thirtyfour_34, totient103_thirtyfour_68]

/-- The base alternating sum over `{2, 17}` at `k = 34`: exact value `5747 / 18496`. -/
theorem deltaSumOver_thirtyfour_two_17 : deltaSumOver 34 {2, 17} = 5747 / 18496 := by
  have hpow : ({2, 17} : Finset ℕ).powerset = {∅, {2}, {17}, {2, 17}} := by decide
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
  norm_num [arithC_thirtyfour_1_1, arithC_thirtyfour_1_2, arithC_thirtyfour_1_17, arithC_thirtyfour_1_34, arithC_thirtyfour_2_1, arithC_thirtyfour_2_2, arithC_thirtyfour_2_17, arithC_thirtyfour_2_34, arithC_thirtyfour_17_1, arithC_thirtyfour_17_2, arithC_thirtyfour_17_17, arithC_thirtyfour_17_34, arithC_thirtyfour_34_1, arithC_thirtyfour_34_2, arithC_thirtyfour_34_17, arithC_thirtyfour_34_34]

theorem primeSetUpTo_thirtyfour_eq : primeSetUpTo 34 = insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))) := by decide

/-- The base sum at `k = 34`, `yB = 34`: exact value `137005528090392753453532663 / 733548578898575067217920000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_thirtyfour_primeSetUpTo_34 :
    deltaSumOver 34 (primeSetUpTo 34) = 137005528090392753453532663 / 733548578898575067217920000 := by
  have hP103_thirtyfour_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyfour_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))) : Finset ℕ) := by decide
  have hD2103_thirtyfour_31 : D2InvAtPrime (34 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyfour_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyfour_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))) : Finset ℕ) := by decide
  have hD2103_thirtyfour_29 : D2InvAtPrime (34 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyfour_23 : ∀ q' ∈ (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyfour_23 : (23 : ℕ) ∉ (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))) : Finset ℕ) := by decide
  have hD2103_thirtyfour_23 : D2InvAtPrime (34 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyfour_19 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyfour_19 : (19 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))) : Finset ℕ) := by decide
  have hD2103_thirtyfour_19 : D2InvAtPrime (34 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyfour_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyfour_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))) : Finset ℕ) := by decide
  have hD2103_thirtyfour_13 : D2InvAtPrime (34 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyfour_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 17}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyfour_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 17}))) : Finset ℕ) := by decide
  have hD2103_thirtyfour_11 : D2InvAtPrime (34 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyfour_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 17})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyfour_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 17})) : Finset ℕ) := by decide
  have hD2103_thirtyfour_7 : D2InvAtPrime (34 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyfour_5 : ∀ q' ∈ (insert 3 ({2, 17}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyfour_5 : (5 : ℕ) ∉ (insert 3 ({2, 17}) : Finset ℕ) := by decide
  have hD2103_thirtyfour_5 : D2InvAtPrime (34 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyfour_3 : ∀ q' ∈ ({2, 17} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm103_thirtyfour_3 : (3 : ℕ) ∉ ({2, 17} : Finset ℕ) := by decide
  have hD2103_thirtyfour_3 : D2InvAtPrime (34 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_thirtyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm103_thirtyfour_31 hP103_thirtyfour_31 hD2103_thirtyfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm103_thirtyfour_29 hP103_thirtyfour_29 hD2103_thirtyfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm103_thirtyfour_23 hP103_thirtyfour_23 hD2103_thirtyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm103_thirtyfour_19 hP103_thirtyfour_19 hD2103_thirtyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm103_thirtyfour_13 hP103_thirtyfour_13 hD2103_thirtyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm103_thirtyfour_11 hP103_thirtyfour_11 hD2103_thirtyfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm103_thirtyfour_7 hP103_thirtyfour_7 hD2103_thirtyfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm103_thirtyfour_5 hP103_thirtyfour_5 hD2103_thirtyfour_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm103_thirtyfour_3 hP103_thirtyfour_3 hD2103_thirtyfour_3, deltaSumOver_thirtyfour_two_17]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 34`** (`yB = 34`, value `137005528090392753453532663 / 733548578898575067217920000 > 0`). -/
theorem deltaBasePosFour_thirtyfour : DeltaBasePosFour (34 : ℤ) := by
  refine ⟨34, by norm_num, ?_⟩
  rw [deltaSumOver_thirtyfour_primeSetUpTo_34]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 17 (34 : ℚ) = 1`, witness prime `17` for `HrAll`. -/
theorem padicValRat_17_thirtyfour : padicValRat 17 (34 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h2 : padicValRat 17 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 17)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (17 ∣ 2) by norm_num)]
  have hrval : padicValRat 17 (17 : ℚ) = 1 := by
    have h := padicValRat.self (p := 17) (by norm_num : (1 : ℕ) < 17)
    simpa using h
  rw [show (34 : ℚ) = 2 * 17 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 34` discharged** (witness prime `17`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_thirtyfour : HrAll (34 : ℤ) :=
  HrAll_of_val_mem ⟨17, by norm_num, by norm_num, Or.inl padicValRat_17_thirtyfour⟩

/-- **Master-route corollary at `k = 34`: `(A 34).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 34`, `AbcConjecture`, and `HTADFour 34`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_thirtyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (34 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (34 : ℤ)) :
    (A (34 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨17, by norm_num⟩ hrAll_thirtyfour deltaBasePosFour_thirtyfour hU habc hhtad
/-! ## k = 38 (witness prime 19, base primes {2, 19}) -/
theorem squarefree103_thirtyeight_nat_38 : Squarefree (38 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 38 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 7 := by
    by_contra h
    have hb : 7 ≤ x := by omega
    have hbb : 7 * 7 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt103_thirtyeight_base_19 : sqfInt (19 : ℤ) = 19 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 19).squarefree)

theorem sqfInt103_thirtyeight_base_38 : sqfInt (38 : ℤ) = 38 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree103_thirtyeight_nat_38)

theorem sqfInt103_thirtyeight_self : sqfInt (38 : ℤ) = 38 := by
  exact sqfInt103_thirtyeight_base_38

theorem sqfInt103_thirtyeight_four : sqfInt (152 : ℤ) = 38 := by
  rw [show (152 : ℤ) = (38 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt103_thirtyeight_self]

theorem sqfInt103_thirtyeight_38 : sqfInt (38 : ℤ) = 38 := by
  exact sqfInt103_thirtyeight_base_38

theorem sqfInt103_thirtyeight_neg_38 : sqfInt (-38 : ℤ) = -38 := by
  rw [show (-38 : ℤ) = -(38 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_thirtyeight_38]

theorem sqfInt103_thirtyeight_76 : sqfInt (76 : ℤ) = 19 := by
  rw [show (76 : ℤ) = (19 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_thirtyeight_base_19]

theorem sqfInt103_thirtyeight_neg_76 : sqfInt (-76 : ℤ) = -19 := by
  rw [show (-76 : ℤ) = -(76 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_thirtyeight_76]

theorem sqfInt103_thirtyeight_19922944 : sqfInt (19922944 : ℤ) = 19 := by
  rw [show (19922944 : ℤ) = (19 : ℤ) * (1024 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_thirtyeight_base_19]

theorem sqfInt103_thirtyeight_neg_19922944 : sqfInt (-19922944 : ℤ) = -19 := by
  rw [show (-19922944 : ℤ) = -(19922944 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_thirtyeight_19922944]

theorem sqfInt103_thirtyeight_1037261684426834491014632701952 : sqfInt (1037261684426834491014632701952 : ℤ) = 38 := by
  rw [show (1037261684426834491014632701952 : ℤ) = (38 : ℤ) * (165216101262848 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_thirtyeight_base_38]

theorem sqfInt103_thirtyeight_neg_1037261684426834491014632701952 : sqfInt (-1037261684426834491014632701952 : ℤ) = -38 := by
  rw [show (-1037261684426834491014632701952 : ℤ) = -(1037261684426834491014632701952 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_thirtyeight_1037261684426834491014632701952]

theorem sqfInt103_thirtyeight_2074523368853668982029265403904 : sqfInt (2074523368853668982029265403904 : ℤ) = 19 := by
  rw [show (2074523368853668982029265403904 : ℤ) = (19 : ℤ) * (330432202525696 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_thirtyeight_base_19]

theorem sqfInt103_thirtyeight_neg_2074523368853668982029265403904 : sqfInt (-2074523368853668982029265403904 : ℤ) = -19 := by
  rw [show (-2074523368853668982029265403904 : ℤ) = -(2074523368853668982029265403904 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_thirtyeight_2074523368853668982029265403904]

theorem disc103_thirtyeight_38 : (quadDisc (sqfInt (38 : ℤ))).natAbs = 152 := by
  rw [sqfInt103_thirtyeight_38]; norm_num [quadDisc]
theorem disc103_thirtyeight_neg_38 : (quadDisc (sqfInt (-38 : ℤ))).natAbs = 152 := by
  rw [sqfInt103_thirtyeight_neg_38]; norm_num [quadDisc]

theorem disc103_thirtyeight_76 : (quadDisc (sqfInt (76 : ℤ))).natAbs = 76 := by
  rw [sqfInt103_thirtyeight_76]; norm_num [quadDisc]
theorem disc103_thirtyeight_neg_76 : (quadDisc (sqfInt (-76 : ℤ))).natAbs = 19 := by
  rw [sqfInt103_thirtyeight_neg_76]; norm_num [quadDisc]

theorem disc103_thirtyeight_19922944 : (quadDisc (sqfInt (19922944 : ℤ))).natAbs = 76 := by
  rw [sqfInt103_thirtyeight_19922944]; norm_num [quadDisc]
theorem disc103_thirtyeight_neg_19922944 : (quadDisc (sqfInt (-19922944 : ℤ))).natAbs = 19 := by
  rw [sqfInt103_thirtyeight_neg_19922944]; norm_num [quadDisc]

theorem disc103_thirtyeight_1037261684426834491014632701952 : (quadDisc (sqfInt (1037261684426834491014632701952 : ℤ))).natAbs = 152 := by
  rw [sqfInt103_thirtyeight_1037261684426834491014632701952]; norm_num [quadDisc]
theorem disc103_thirtyeight_neg_1037261684426834491014632701952 : (quadDisc (sqfInt (-1037261684426834491014632701952 : ℤ))).natAbs = 152 := by
  rw [sqfInt103_thirtyeight_neg_1037261684426834491014632701952]; norm_num [quadDisc]

theorem disc103_thirtyeight_2074523368853668982029265403904 : (quadDisc (sqfInt (2074523368853668982029265403904 : ℤ))).natAbs = 76 := by
  rw [sqfInt103_thirtyeight_2074523368853668982029265403904]; norm_num [quadDisc]
theorem disc103_thirtyeight_neg_2074523368853668982029265403904 : (quadDisc (sqfInt (-2074523368853668982029265403904 : ℤ))).natAbs = 19 := by
  rw [sqfInt103_thirtyeight_neg_2074523368853668982029265403904]; norm_num [quadDisc]

theorem not_quarticArith103_thirtyeight (l : ℕ) : ¬ quarticArith l (38 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_thirtyeight_self] at h <;> norm_num at h

theorem not_quarticArith103_thirtyeight_four (l : ℕ) : ¬ quarticArith l (152 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_thirtyeight_four] at h <;> norm_num at h

theorem factorization103_thirtyeight_19 : (19 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization103_thirtyeight_38 : (38 : ℕ).factorization 2 = 1 := by
  rw [show (38 : ℕ) = 2 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]

theorem factorization103_thirtyeight_76 : (76 : ℕ).factorization 2 = 2 := by
  rw [show (76 : ℕ) = 2 ^ 2 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]

theorem multiplicity103_thirtyeight_38 : multiplicity 2 (38 : ℕ) = 1 := by
  rw [← Nat.factorization_def 38 Nat.prime_two]; exact factorization103_thirtyeight_38

theorem multiplicity103_thirtyeight_76 : multiplicity 2 (76 : ℕ) = 2 := by
  rw [← Nat.factorization_def 76 Nat.prime_two]; exact factorization103_thirtyeight_76

theorem oddPart103_thirtyeight_19 : oddPartN 19 = 19 := by
  unfold oddPartN; rw [factorization103_thirtyeight_19]; norm_num
theorem oddPart103_thirtyeight_38 : oddPartN 38 = 19 := by
  unfold oddPartN; rw [factorization103_thirtyeight_38]; norm_num
theorem totient103_thirtyeight_38 : (38 : ℕ).totient = 18 := by decide
theorem totient103_thirtyeight_76 : (76 : ℕ).totient = 36 := by decide

theorem d2arith_thirtyeight_1_1 : d2arith 1 1 38 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_1_2 : d2arith 1 2 38 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_1_19 : d2arith 1 19 38 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_1_38 : d2arith 1 38 38 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_2_1 : d2arith 2 1 38 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_2_2 : d2arith 2 2 38 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_2_19 : d2arith 2 19 38 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_2_38 : d2arith 2 38 38 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_19_1 : d2arith 19 1 38 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_19_2 : d2arith 19 2 38 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_19_19 : d2arith 19 19 38 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_19_38 : d2arith 19 38 38 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_38_1 : d2arith 38 1 38 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_38_2 : d2arith 38 2 38 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_38_19 : d2arith 38 19 38 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtyeight_38_38 : d2arith 38 38 38 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_thirtyeight_neg_2074523368853668982029265403904, disc103_thirtyeight_neg_1037261684426834491014632701952, disc103_thirtyeight_neg_19922944, disc103_thirtyeight_neg_76, disc103_thirtyeight_neg_38, disc103_thirtyeight_38, disc103_thirtyeight_76, disc103_thirtyeight_19922944, disc103_thirtyeight_1037261684426834491014632701952, disc103_thirtyeight_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_thirtyeight_38, multiplicity103_thirtyeight_76, not_quarticArith103_thirtyeight, not_quarticArith103_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_thirtyeight_1_1 : arithC 38 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_1_2 : arithC 38 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_1_19 : arithC 38 1 19 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_1_19, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_1_38 : arithC 38 1 38 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_1_38, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_2_1 : arithC 38 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_2_2 : arithC 38 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_2_19 : arithC 38 2 19 = 1 / 1368 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_2_19, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_2_38 : arithC 38 2 38 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_2_38, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_19_1 : arithC 38 19 1 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_19_1, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_19_2 : arithC 38 19 2 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_19_2, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_19_19 : arithC 38 19 19 = 1 / 12996 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_19_19, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_19_38 : arithC 38 19 38 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_19_38, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_38_1 : arithC 38 38 1 = 1 / 1368 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_38_1, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_38_2 : arithC 38 38 2 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_38_2, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_38_19 : arithC 38 38 19 = 1 / 25992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_38_19, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

theorem arithC_thirtyeight_38_38 : arithC 38 38 38 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtyeight_38_38, oddPartN_one_val, oddPartN_two_val, oddPart103_thirtyeight_19, oddPart103_thirtyeight_38, totient_two_val, totient_four_val, totient103_thirtyeight_38, totient103_thirtyeight_76]

/-- The base alternating sum over `{2, 19}` at `k = 38`: exact value `16171 / 51984`. -/
theorem deltaSumOver_thirtyeight_two_19 : deltaSumOver 38 {2, 19} = 16171 / 51984 := by
  have hpow : ({2, 19} : Finset ℕ).powerset = {∅, {2}, {19}, {2, 19}} := by decide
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
  norm_num [arithC_thirtyeight_1_1, arithC_thirtyeight_1_2, arithC_thirtyeight_1_19, arithC_thirtyeight_1_38, arithC_thirtyeight_2_1, arithC_thirtyeight_2_2, arithC_thirtyeight_2_19, arithC_thirtyeight_2_38, arithC_thirtyeight_19_1, arithC_thirtyeight_19_2, arithC_thirtyeight_19_19, arithC_thirtyeight_19_38, arithC_thirtyeight_38_1, arithC_thirtyeight_38_2, arithC_thirtyeight_38_19, arithC_thirtyeight_38_38]

theorem primeSetUpTo_thirtyeight_eq : primeSetUpTo 38 = insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))) := by decide

/-- The base sum at `k = 38`, `yB = 38`: exact value `660540716265233587052964674787431 / 3542916399918862614051260989440000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_thirtyeight_primeSetUpTo_38 :
    deltaSumOver 38 (primeSetUpTo 38) = 660540716265233587052964674787431 / 3542916399918862614051260989440000 := by
  have hP103_thirtyeight_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyeight_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))) : Finset ℕ) := by decide
  have hD2103_thirtyeight_37 : D2InvAtPrime (38 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyeight_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyeight_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))) : Finset ℕ) := by decide
  have hD2103_thirtyeight_31 : D2InvAtPrime (38 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyeight_29 : ∀ q' ∈ (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyeight_29 : (29 : ℕ) ∉ (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))) : Finset ℕ) := by decide
  have hD2103_thirtyeight_29 : D2InvAtPrime (38 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyeight_23 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyeight_23 : (23 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))) : Finset ℕ) := by decide
  have hD2103_thirtyeight_23 : D2InvAtPrime (38 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyeight_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyeight_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))) : Finset ℕ) := by decide
  have hD2103_thirtyeight_17 : D2InvAtPrime (38 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyeight_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyeight_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))) : Finset ℕ) := by decide
  have hD2103_thirtyeight_13 : D2InvAtPrime (38 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyeight_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 19}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyeight_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 19}))) : Finset ℕ) := by decide
  have hD2103_thirtyeight_11 : D2InvAtPrime (38 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyeight_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 19})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyeight_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 19})) : Finset ℕ) := by decide
  have hD2103_thirtyeight_7 : D2InvAtPrime (38 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyeight_5 : ∀ q' ∈ (insert 3 ({2, 19}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm103_thirtyeight_5 : (5 : ℕ) ∉ (insert 3 ({2, 19}) : Finset ℕ) := by decide
  have hD2103_thirtyeight_5 : D2InvAtPrime (38 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_thirtyeight_3 : ∀ q' ∈ ({2, 19} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm103_thirtyeight_3 : (3 : ℕ) ∉ ({2, 19} : Finset ℕ) := by decide
  have hD2103_thirtyeight_3 : D2InvAtPrime (38 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_thirtyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm103_thirtyeight_37 hP103_thirtyeight_37 hD2103_thirtyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm103_thirtyeight_31 hP103_thirtyeight_31 hD2103_thirtyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm103_thirtyeight_29 hP103_thirtyeight_29 hD2103_thirtyeight_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm103_thirtyeight_23 hP103_thirtyeight_23 hD2103_thirtyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm103_thirtyeight_17 hP103_thirtyeight_17 hD2103_thirtyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm103_thirtyeight_13 hP103_thirtyeight_13 hD2103_thirtyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm103_thirtyeight_11 hP103_thirtyeight_11 hD2103_thirtyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm103_thirtyeight_7 hP103_thirtyeight_7 hD2103_thirtyeight_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm103_thirtyeight_5 hP103_thirtyeight_5 hD2103_thirtyeight_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm103_thirtyeight_3 hP103_thirtyeight_3 hD2103_thirtyeight_3, deltaSumOver_thirtyeight_two_19]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 38`** (`yB = 38`, value `660540716265233587052964674787431 / 3542916399918862614051260989440000 > 0`). -/
theorem deltaBasePosFour_thirtyeight : DeltaBasePosFour (38 : ℤ) := by
  refine ⟨38, by norm_num, ?_⟩
  rw [deltaSumOver_thirtyeight_primeSetUpTo_38]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 19 (38 : ℚ) = 1`, witness prime `19` for `HrAll`. -/
theorem padicValRat_19_thirtyeight : padicValRat 19 (38 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h2 : padicValRat 19 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 19)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (19 ∣ 2) by norm_num)]
  have hrval : padicValRat 19 (19 : ℚ) = 1 := by
    have h := padicValRat.self (p := 19) (by norm_num : (1 : ℕ) < 19)
    simpa using h
  rw [show (38 : ℚ) = 2 * 19 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 38` discharged** (witness prime `19`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_thirtyeight : HrAll (38 : ℤ) :=
  HrAll_of_val_mem ⟨19, by norm_num, by norm_num, Or.inl padicValRat_19_thirtyeight⟩

/-- **Master-route corollary at `k = 38`: `(A 38).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 38`, `AbcConjecture`, and `HTADFour 38`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_thirtyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (38 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (38 : ℤ)) :
    (A (38 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨19, by norm_num⟩ hrAll_thirtyeight deltaBasePosFour_thirtyeight hU habc hhtad
/-! ## k = 40 (witness prime 5, base primes {2, 5}) -/
theorem squarefree103_forty_nat_10 : Squarefree (10 : ℕ) := by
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

theorem sqfInt103_forty_base_5 : sqfInt (5 : ℤ) = 5 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 5).squarefree)

theorem sqfInt103_forty_base_10 : sqfInt (10 : ℤ) = 10 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree103_forty_nat_10)

theorem sqfInt103_forty_self : sqfInt (40 : ℤ) = 10 := by
  rw [show (40 : ℤ) = (10 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_forty_base_10]

theorem sqfInt103_forty_four : sqfInt (160 : ℤ) = 10 := by
  rw [show (160 : ℤ) = (40 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt103_forty_self]

theorem sqfInt103_forty_40 : sqfInt (40 : ℤ) = 10 := by
  rw [show (40 : ℤ) = (10 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_forty_base_10]

theorem sqfInt103_forty_neg_40 : sqfInt (-40 : ℤ) = -10 := by
  rw [show (-40 : ℤ) = -(40 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_forty_40]

theorem sqfInt103_forty_80 : sqfInt (80 : ℤ) = 5 := by
  rw [show (80 : ℤ) = (5 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_forty_base_5]

theorem sqfInt103_forty_neg_80 : sqfInt (-80 : ℤ) = -5 := by
  rw [show (-80 : ℤ) = -(80 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_forty_80]

theorem sqfInt103_forty_1280 : sqfInt (1280 : ℤ) = 5 := by
  rw [show (1280 : ℤ) = (5 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_forty_base_5]

theorem sqfInt103_forty_neg_1280 : sqfInt (-1280 : ℤ) = -5 := by
  rw [show (-1280 : ℤ) = -(1280 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_forty_1280]

theorem sqfInt103_forty_102400000 : sqfInt (102400000 : ℤ) = 10 := by
  rw [show (102400000 : ℤ) = (10 : ℤ) * (3200 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_forty_base_10]

theorem sqfInt103_forty_neg_102400000 : sqfInt (-102400000 : ℤ) = -10 := by
  rw [show (-102400000 : ℤ) = -(102400000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_forty_102400000]

theorem sqfInt103_forty_204800000 : sqfInt (204800000 : ℤ) = 5 := by
  rw [show (204800000 : ℤ) = (5 : ℤ) * (6400 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt103_forty_base_5]

theorem sqfInt103_forty_neg_204800000 : sqfInt (-204800000 : ℤ) = -5 := by
  rw [show (-204800000 : ℤ) = -(204800000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt103_forty_204800000]

theorem disc103_forty_40 : (quadDisc (sqfInt (40 : ℤ))).natAbs = 40 := by
  rw [sqfInt103_forty_40]; norm_num [quadDisc]
theorem disc103_forty_neg_40 : (quadDisc (sqfInt (-40 : ℤ))).natAbs = 40 := by
  rw [sqfInt103_forty_neg_40]; norm_num [quadDisc]

theorem disc103_forty_80 : (quadDisc (sqfInt (80 : ℤ))).natAbs = 5 := by
  rw [sqfInt103_forty_80]; norm_num [quadDisc]
theorem disc103_forty_neg_80 : (quadDisc (sqfInt (-80 : ℤ))).natAbs = 20 := by
  rw [sqfInt103_forty_neg_80]; norm_num [quadDisc]

theorem disc103_forty_1280 : (quadDisc (sqfInt (1280 : ℤ))).natAbs = 5 := by
  rw [sqfInt103_forty_1280]; norm_num [quadDisc]
theorem disc103_forty_neg_1280 : (quadDisc (sqfInt (-1280 : ℤ))).natAbs = 20 := by
  rw [sqfInt103_forty_neg_1280]; norm_num [quadDisc]

theorem disc103_forty_102400000 : (quadDisc (sqfInt (102400000 : ℤ))).natAbs = 40 := by
  rw [sqfInt103_forty_102400000]; norm_num [quadDisc]
theorem disc103_forty_neg_102400000 : (quadDisc (sqfInt (-102400000 : ℤ))).natAbs = 40 := by
  rw [sqfInt103_forty_neg_102400000]; norm_num [quadDisc]

theorem disc103_forty_204800000 : (quadDisc (sqfInt (204800000 : ℤ))).natAbs = 5 := by
  rw [sqfInt103_forty_204800000]; norm_num [quadDisc]
theorem disc103_forty_neg_204800000 : (quadDisc (sqfInt (-204800000 : ℤ))).natAbs = 20 := by
  rw [sqfInt103_forty_neg_204800000]; norm_num [quadDisc]

theorem not_quarticArith103_forty (l : ℕ) : ¬ quarticArith l (40 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_forty_self] at h <;> norm_num at h

theorem not_quarticArith103_forty_four (l : ℕ) : ¬ quarticArith l (160 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt103_forty_four] at h <;> norm_num at h

theorem factorization103_forty_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization103_forty_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization103_forty_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization103_forty_40 : (40 : ℕ).factorization 2 = 3 := by
  rw [show (40 : ℕ) = 2 ^ 3 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization103_forty_80 : (80 : ℕ).factorization 2 = 4 := by
  rw [show (80 : ℕ) = 2 ^ 4 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem multiplicity103_forty_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization103_forty_10

theorem multiplicity103_forty_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization103_forty_20

theorem multiplicity103_forty_40 : multiplicity 2 (40 : ℕ) = 3 := by
  rw [← Nat.factorization_def 40 Nat.prime_two]; exact factorization103_forty_40

theorem multiplicity103_forty_80 : multiplicity 2 (80 : ℕ) = 4 := by
  rw [← Nat.factorization_def 80 Nat.prime_two]; exact factorization103_forty_80

theorem oddPart103_forty_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization103_forty_5]; norm_num
theorem oddPart103_forty_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization103_forty_10]; norm_num
theorem totient103_forty_10 : (10 : ℕ).totient = 4 := by decide
theorem totient103_forty_20 : (20 : ℕ).totient = 8 := by decide

theorem d2arith_forty_1_1 : d2arith 1 1 40 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_1_2 : d2arith 1 2 40 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_1_5 : d2arith 1 5 40 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_1_10 : d2arith 1 10 40 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_2_1 : d2arith 2 1 40 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_2_2 : d2arith 2 2 40 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_2_5 : d2arith 2 5 40 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_2_10 : d2arith 2 10 40 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_5_1 : d2arith 5 1 40 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_5_2 : d2arith 5 2 40 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_5_5 : d2arith 5 5 40 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_5_10 : d2arith 5 10 40 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_10_1 : d2arith 10 1 40 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_10_2 : d2arith 10 2 40 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_10_5 : d2arith 10 5 40 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_forty_10_10 : d2arith 10 10 40 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc103_forty_neg_204800000, disc103_forty_neg_102400000, disc103_forty_neg_1280, disc103_forty_neg_80, disc103_forty_neg_40, disc103_forty_40, disc103_forty_80, disc103_forty_1280, disc103_forty_102400000, disc103_forty_204800000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity103_forty_10, multiplicity103_forty_20, multiplicity103_forty_40, multiplicity103_forty_80, not_quarticArith103_forty, not_quarticArith103_forty_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_forty_1_1 : arithC 40 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_1_1, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_1_2 : arithC 40 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_1_2, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_1_5 : arithC 40 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_1_5, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_1_10 : arithC 40 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_1_10, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_2_1 : arithC 40 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_2_1, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_2_2 : arithC 40 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_2_2, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_2_5 : arithC 40 2 5 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_2_5, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_2_10 : arithC 40 2 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_2_10, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_5_1 : arithC 40 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_5_1, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_5_2 : arithC 40 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_5_2, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_5_5 : arithC 40 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_5_5, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_5_10 : arithC 40 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_5_10, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_10_1 : arithC 40 10 1 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_10_1, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_10_2 : arithC 40 10 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_10_2, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_10_5 : arithC 40 10 5 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_10_5, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

theorem arithC_forty_10_10 : arithC 40 10 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_forty_10_10, oddPartN_one_val, oddPartN_two_val, oddPart103_forty_5, oddPart103_forty_10, totient_two_val, totient_four_val, totient103_forty_10, totient103_forty_20]

/-- The base alternating sum over `{2, 5}` at `k = 40`: exact value `29 / 100`. -/
theorem deltaSumOver_forty_two_5 : deltaSumOver 40 {2, 5} = 29 / 100 := by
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
  norm_num [arithC_forty_1_1, arithC_forty_1_2, arithC_forty_1_5, arithC_forty_1_10, arithC_forty_2_1, arithC_forty_2_2, arithC_forty_2_5, arithC_forty_2_10, arithC_forty_5_1, arithC_forty_5_2, arithC_forty_5_5, arithC_forty_5_10, arithC_forty_10_1, arithC_forty_10_2, arithC_forty_10_5, arithC_forty_10_10]

theorem primeSetUpTo_forty_eq : primeSetUpTo 40 = insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))) := by decide

/-- The base sum at `k = 40`, `yB = 40`: exact value `2900154032207753675144424705331 / 15271191378960614715738193920000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_forty_primeSetUpTo_40 :
    deltaSumOver 40 (primeSetUpTo 40) = 2900154032207753675144424705331 / 15271191378960614715738193920000 := by
  have hP103_forty_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_forty_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))) : Finset ℕ) := by decide
  have hD2103_forty_37 : D2InvAtPrime (40 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_forty_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_forty_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))) : Finset ℕ) := by decide
  have hD2103_forty_31 : D2InvAtPrime (40 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_forty_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_forty_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))) : Finset ℕ) := by decide
  have hD2103_forty_29 : D2InvAtPrime (40 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_forty_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_forty_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))) : Finset ℕ) := by decide
  have hD2103_forty_23 : D2InvAtPrime (40 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_forty_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_forty_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))) : Finset ℕ) := by decide
  have hD2103_forty_19 : D2InvAtPrime (40 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_forty_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_forty_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))) : Finset ℕ) := by decide
  have hD2103_forty_17 : D2InvAtPrime (40 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_forty_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 3 ({2, 5}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_forty_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 3 ({2, 5}))) : Finset ℕ) := by decide
  have hD2103_forty_13 : D2InvAtPrime (40 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_forty_11 : ∀ q' ∈ (insert 7 (insert 3 ({2, 5})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm103_forty_11 : (11 : ℕ) ∉ (insert 7 (insert 3 ({2, 5})) : Finset ℕ) := by decide
  have hD2103_forty_11 : D2InvAtPrime (40 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_forty_7 : ∀ q' ∈ (insert 3 ({2, 5}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm103_forty_7 : (7 : ℕ) ∉ (insert 3 ({2, 5}) : Finset ℕ) := by decide
  have hD2103_forty_7 : D2InvAtPrime (40 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP103_forty_3 : ∀ q' ∈ ({2, 5} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm103_forty_3 : (3 : ℕ) ∉ ({2, 5} : Finset ℕ) := by decide
  have hD2103_forty_3 : D2InvAtPrime (40 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_forty_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm103_forty_37 hP103_forty_37 hD2103_forty_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm103_forty_31 hP103_forty_31 hD2103_forty_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm103_forty_29 hP103_forty_29 hD2103_forty_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm103_forty_23 hP103_forty_23 hD2103_forty_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm103_forty_19 hP103_forty_19 hD2103_forty_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm103_forty_17 hP103_forty_17 hD2103_forty_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm103_forty_13 hP103_forty_13 hD2103_forty_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm103_forty_11 hP103_forty_11 hD2103_forty_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm103_forty_7 hP103_forty_7 hD2103_forty_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm103_forty_3 hP103_forty_3 hD2103_forty_3, deltaSumOver_forty_two_5]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 40`** (`yB = 40`, value `2900154032207753675144424705331 / 15271191378960614715738193920000 > 0`). -/
theorem deltaBasePosFour_forty : DeltaBasePosFour (40 : ℤ) := by
  refine ⟨40, by norm_num, ?_⟩
  rw [deltaSumOver_forty_primeSetUpTo_40]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 5 (40 : ℚ) = 1`, witness prime `5` for `HrAll`. -/
theorem padicValRat_5_forty : padicValRat 5 (40 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : padicValRat 5 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 2) by norm_num)]
  have hrval : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  rw [show (40 : ℚ) = 2 ^ 3 * 5 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 40` discharged** (witness prime `5`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_forty : HrAll (40 : ℤ) :=
  HrAll_of_val_mem ⟨5, by norm_num, by norm_num, Or.inl padicValRat_5_forty⟩

/-- **Master-route corollary at `k = 40`: `(A 40).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 40`, `AbcConjecture`, and `HTADFour 40`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_forty_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (40 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (40 : ℤ)) :
    (A (40 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨20, by norm_num⟩ hrAll_forty deltaBasePosFour_forty hU habc hhtad
end ProofGen.Erdos479
