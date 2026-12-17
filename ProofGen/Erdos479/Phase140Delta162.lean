module

public import ProofGen.Erdos479.Phase137HrAllClass
public import ProofGen.Erdos479.Phase124WeakMaster
public import ProofGen.Erdos479.Phase134AvgChebotarev

/-!
# Erdős Problem 479: Phase 140 — `DeltaBasePosFour 162` completion and master corollaries at `k = 162`

This file discharges `DeltaBasePosFour (162 : ℤ)` at `yB = 162` by exact
computation following the Phase 111–119 batch template with the `140`
infix.  The odd prime divisor of `162 = 2 · 3 ^ 4` is only `3`, so the
base prime set is `{2, 3}` and the base alternating sum is over the
sixteen pairs in `{1, 2, 3, 6}²`.  Its exact value is `13 / 72`.
Primes `∤ 162` up to `162` (there are 37 primes `≤ 162` in total) are
factored out by Phase 75's `deltaSumOver_insert_prime` with
`d2InvAtPrime_of_not_dvd`, leaving the exact full value recorded in
`deltaSumOver_hundredsixtytwo_primeSetUpTo_162`, which is `> 0`.
`sqfInt 162 = 2 ∉ {±1}` (and `sqfInt (4 · 162) = 2`), so the Phase 72/73
obstruction gives `not_quarticArith140_hundredsixtytwo` and its `_four`
form.  Numeral values were cross-checked against a Python mirror of the
Phase 73/75 definitions, validated against the known bases
`12 → 5 / 18` and `210 → 16627 / 84672`, before generating the Lean numerals.

`HrAll 162` is *not* reproved here: it is Phase 137's `hrAll_162`
(via `valGcd 162 = 4`), reused verbatim in the capstones below.

Capstones, all conditional exactly as stated:

- strong (Phase 100 master): `A_hundredsixtytwo_infinite_of_uniformSplit_abc_HTAD`
  under `UniformSplitPrimeUpperHypFour 162`, `AbcConjecture`, `HTADFour 162`;
- weak (Phase 124 master): `A_hundredsixtytwo_infinite_of_uniformSplitPlusOne_abcPow10_signed`
  under `UniformSplitPlusOneHypFour 162`, `AbcPow10`, `SignedEquidHypFour 162`;
- averaged (Phase 134 master): `A_hundredsixtytwo_infinite_of_averagedChebotarev_abcPow10_signed`
  under `AveragedChebotarevHypFour 162`, `AbcPow10`, `SignedEquidHypFour 162`.

Conditional only; Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## k = 162 (base primes {2, 3}; `HrAll` from Phase 137 `hrAll_162`) -/

theorem squarefree140_hundredsixtytwo_nat_2 : Squarefree (2 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 2 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 2 := by
    by_contra h
    have hb : 2 ≤ x := by omega
    have hbb : 2 * 2 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one

theorem sqfInt140_hundredsixtytwo_base_1 : sqfInt (1 : ℤ) = 1 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) squarefree_one
theorem sqfInt140_hundredsixtytwo_base_2 : sqfInt (2 : ℤ) = 2 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree140_hundredsixtytwo_nat_2)
theorem sqfInt140_hundredsixtytwo_self : sqfInt (162 : ℤ) = 2 := by
  rw [show (162 : ℤ) = (2 : ℤ) * (9 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt140_hundredsixtytwo_base_2]
theorem sqfInt140_hundredsixtytwo_four : sqfInt (648 : ℤ) = 2 := by
  rw [show (648 : ℤ) = (162 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt140_hundredsixtytwo_self]

theorem sqfInt140_hundredsixtytwo_162 : sqfInt (162 : ℤ) = 2 := by
  rw [show (162 : ℤ) = (2 : ℤ) * (9 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt140_hundredsixtytwo_base_2]
theorem sqfInt140_hundredsixtytwo_neg_162 : sqfInt (-162 : ℤ) = -2 := by
  rw [show (-162 : ℤ) = -(162 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt140_hundredsixtytwo_162]
theorem sqfInt140_hundredsixtytwo_324 : sqfInt (324 : ℤ) = 1 := by
  rw [show (324 : ℤ) = (1 : ℤ) * (18 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt140_hundredsixtytwo_base_1]
theorem sqfInt140_hundredsixtytwo_neg_324 : sqfInt (-324 : ℤ) = -1 := by
  rw [show (-324 : ℤ) = -(324 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt140_hundredsixtytwo_324]
theorem sqfInt140_hundredsixtytwo_1296 : sqfInt (1296 : ℤ) = 1 := by
  rw [show (1296 : ℤ) = (1 : ℤ) * (36 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt140_hundredsixtytwo_base_1]
theorem sqfInt140_hundredsixtytwo_neg_1296 : sqfInt (-1296 : ℤ) = -1 := by
  rw [show (-1296 : ℤ) = -(1296 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt140_hundredsixtytwo_1296]
theorem sqfInt140_hundredsixtytwo_4251528 : sqfInt (4251528 : ℤ) = 2 := by
  rw [show (4251528 : ℤ) = (2 : ℤ) * (1458 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt140_hundredsixtytwo_base_2]
theorem sqfInt140_hundredsixtytwo_neg_4251528 : sqfInt (-4251528 : ℤ) = -2 := by
  rw [show (-4251528 : ℤ) = -(4251528 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt140_hundredsixtytwo_4251528]
theorem sqfInt140_hundredsixtytwo_8503056 : sqfInt (8503056 : ℤ) = 1 := by
  rw [show (8503056 : ℤ) = (1 : ℤ) * (2916 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt140_hundredsixtytwo_base_1]
theorem sqfInt140_hundredsixtytwo_neg_8503056 : sqfInt (-8503056 : ℤ) = -1 := by
  rw [show (-8503056 : ℤ) = -(8503056 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt140_hundredsixtytwo_8503056]

theorem disc140_hundredsixtytwo_162 : (quadDisc (sqfInt (162 : ℤ))).natAbs = 8 := by
  rw [sqfInt140_hundredsixtytwo_162]; norm_num [quadDisc]
theorem disc140_hundredsixtytwo_324 : (quadDisc (sqfInt (324 : ℤ))).natAbs = 1 := by
  rw [sqfInt140_hundredsixtytwo_324]; norm_num [quadDisc]
theorem disc140_hundredsixtytwo_1296 : (quadDisc (sqfInt (1296 : ℤ))).natAbs = 1 := by
  rw [sqfInt140_hundredsixtytwo_1296]; norm_num [quadDisc]
theorem disc140_hundredsixtytwo_4251528 : (quadDisc (sqfInt (4251528 : ℤ))).natAbs = 8 := by
  rw [sqfInt140_hundredsixtytwo_4251528]; norm_num [quadDisc]
theorem disc140_hundredsixtytwo_8503056 : (quadDisc (sqfInt (8503056 : ℤ))).natAbs = 1 := by
  rw [sqfInt140_hundredsixtytwo_8503056]; norm_num [quadDisc]
theorem disc140_hundredsixtytwo_neg_162 : (quadDisc (sqfInt (-162 : ℤ))).natAbs = 8 := by
  rw [sqfInt140_hundredsixtytwo_neg_162]; norm_num [quadDisc]
theorem disc140_hundredsixtytwo_neg_324 : (quadDisc (sqfInt (-324 : ℤ))).natAbs = 4 := by
  rw [sqfInt140_hundredsixtytwo_neg_324]; norm_num [quadDisc]
theorem disc140_hundredsixtytwo_neg_1296 : (quadDisc (sqfInt (-1296 : ℤ))).natAbs = 4 := by
  rw [sqfInt140_hundredsixtytwo_neg_1296]; norm_num [quadDisc]
theorem disc140_hundredsixtytwo_neg_4251528 : (quadDisc (sqfInt (-4251528 : ℤ))).natAbs = 8 := by
  rw [sqfInt140_hundredsixtytwo_neg_4251528]; norm_num [quadDisc]
theorem disc140_hundredsixtytwo_neg_8503056 : (quadDisc (sqfInt (-8503056 : ℤ))).natAbs = 4 := by
  rw [sqfInt140_hundredsixtytwo_neg_8503056]; norm_num [quadDisc]

theorem not_quarticArith140_hundredsixtytwo (l : ℕ) : ¬ quarticArith l (162 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt140_hundredsixtytwo_self] at h <;> norm_num at h
theorem not_quarticArith140_hundredsixtytwo_four (l : ℕ) : ¬ quarticArith l (648 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt140_hundredsixtytwo_four] at h <;> norm_num at h

theorem factorization140_hundredsixtytwo_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization140_hundredsixtytwo_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization140_hundredsixtytwo_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem multiplicity140_hundredsixtytwo_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization140_hundredsixtytwo_6
theorem multiplicity140_hundredsixtytwo_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization140_hundredsixtytwo_12

theorem oddPart140_hundredsixtytwo_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization140_hundredsixtytwo_3]; norm_num
theorem oddPart140_hundredsixtytwo_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization140_hundredsixtytwo_6]; norm_num
theorem totient140_hundredsixtytwo_6 : (6 : ℕ).totient = 2 := by decide
theorem totient140_hundredsixtytwo_12 : (12 : ℕ).totient = 4 := by decide

theorem d2arith_hundredsixtytwo_1_1 : d2arith 1 1 (162) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_1_2 : d2arith 1 2 (162) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_1_3 : d2arith 1 3 (162) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_1_6 : d2arith 1 6 (162) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_2_1 : d2arith 2 1 (162) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_2_2 : d2arith 2 2 (162) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_2_3 : d2arith 2 3 (162) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_2_6 : d2arith 2 6 (162) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_3_1 : d2arith 3 1 (162) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_3_2 : d2arith 3 2 (162) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_3_3 : d2arith 3 3 (162) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_3_6 : d2arith 3 6 (162) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_6_1 : d2arith 6 1 (162) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_6_2 : d2arith 6 2 (162) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_6_3 : d2arith 6 3 (162) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtytwo_6_6 : d2arith 6 6 (162) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc140_hundredsixtytwo_162, disc140_hundredsixtytwo_324, disc140_hundredsixtytwo_1296, disc140_hundredsixtytwo_4251528, disc140_hundredsixtytwo_8503056, disc140_hundredsixtytwo_neg_162, disc140_hundredsixtytwo_neg_324, disc140_hundredsixtytwo_neg_1296, disc140_hundredsixtytwo_neg_4251528, disc140_hundredsixtytwo_neg_8503056, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity140_hundredsixtytwo_6, multiplicity140_hundredsixtytwo_12, not_quarticArith140_hundredsixtytwo, not_quarticArith140_hundredsixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredsixtytwo_1_1 : arithC (162) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_1_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_1_2 : arithC (162) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_1_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_1_3 : arithC (162) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_1_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_1_6 : arithC (162) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_1_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_2_1 : arithC (162) 2 1 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_2_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_2_2 : arithC (162) 2 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_2_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_2_3 : arithC (162) 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_2_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_2_6 : arithC (162) 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_2_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_3_1 : arithC (162) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_3_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_3_2 : arithC (162) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_3_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_3_3 : arithC (162) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_3_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_3_6 : arithC (162) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_3_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_6_1 : arithC (162) 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_6_1, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_6_2 : arithC (162) 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_6_2, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_6_3 : arithC (162) 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_6_3, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]
theorem arithC_hundredsixtytwo_6_6 : arithC (162) 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtytwo_6_6, oddPartN_one_val, oddPartN_two_val, oddPart140_hundredsixtytwo_3, oddPart140_hundredsixtytwo_6, totient_two_val, totient_four_val, totient140_hundredsixtytwo_6, totient140_hundredsixtytwo_12]

/-- The base alternating sum over `{2, 3}` at `k = 162`: exact value `13 / 72`. -/
theorem deltaSumOver_hundredsixtytwo_two_three : deltaSumOver (162) {2, 3} = 13 / 72 := by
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
  norm_num [arithC_hundredsixtytwo_1_1, arithC_hundredsixtytwo_1_2, arithC_hundredsixtytwo_1_3, arithC_hundredsixtytwo_1_6, arithC_hundredsixtytwo_2_1, arithC_hundredsixtytwo_2_2, arithC_hundredsixtytwo_2_3, arithC_hundredsixtytwo_2_6, arithC_hundredsixtytwo_3_1, arithC_hundredsixtytwo_3_2, arithC_hundredsixtytwo_3_3, arithC_hundredsixtytwo_3_6, arithC_hundredsixtytwo_6_1, arithC_hundredsixtytwo_6_2, arithC_hundredsixtytwo_6_3, arithC_hundredsixtytwo_6_6]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredsixtytwo_eq : primeSetUpTo 162 = insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))))))))))))) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- The base sum at `k = 162`, `yB = 162`: exact value `67689830836531964055466523928648012619693117194563885867885390975388371499308851241208841410587037363067264140653813299874004728941547797591 / 458443773475750695320126950368974359970134978056062380677298748742846667454924573446557716847333495669484519455045016448718077952000000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredsixtytwo_primeSetUpTo_162 :
    deltaSumOver (162) (primeSetUpTo 162) = 67689830836531964055466523928648012619693117194563885867885390975388371499308851241208841410587037363067264140653813299874004728941547797591 / 458443773475750695320126950368974359970134978056062380677298748742846667454924573446557716847333495669484519455045016448718077952000000000000 := by
  have hP140_hundredsixtytwo_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_5 : D2InvAtPrime (162 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_7 : D2InvAtPrime (162 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_11 : D2InvAtPrime (162 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_13 : D2InvAtPrime (162 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_17 : D2InvAtPrime (162 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_19 : D2InvAtPrime (162 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_23 : D2InvAtPrime (162 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_29 : D2InvAtPrime (162 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_31 : D2InvAtPrime (162 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_37 : D2InvAtPrime (162 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_41 : D2InvAtPrime (162 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_43 : D2InvAtPrime (162 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_47 : D2InvAtPrime (162 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_53 : D2InvAtPrime (162 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_59 : D2InvAtPrime (162 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_61 : D2InvAtPrime (162 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_67 : D2InvAtPrime (162 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_71 : D2InvAtPrime (162 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_73 : D2InvAtPrime (162 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_79 : D2InvAtPrime (162 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_83 : D2InvAtPrime (162 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_89 : D2InvAtPrime (162 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_97 : D2InvAtPrime (162 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_101 : D2InvAtPrime (162 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_103 : D2InvAtPrime (162 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_107 : D2InvAtPrime (162 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_109 : D2InvAtPrime (162 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_113 : D2InvAtPrime (162 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_127 : D2InvAtPrime (162 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3}))))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_131 : D2InvAtPrime (162 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 (insert 157 ({2, 3})))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_137 : D2InvAtPrime (162 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_139 : ∀ q' ∈ (insert 149 (insert 151 (insert 157 ({2, 3}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_139 : (139 : ℕ) ∉ (insert 149 (insert 151 (insert 157 ({2, 3}))) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_139 : D2InvAtPrime (162 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_149 : ∀ q' ∈ (insert 151 (insert 157 ({2, 3})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_149 : (149 : ℕ) ∉ (insert 151 (insert 157 ({2, 3})) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_149 : D2InvAtPrime (162 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_151 : ∀ q' ∈ (insert 157 ({2, 3}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_151 : (151 : ℕ) ∉ (insert 157 ({2, 3}) : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_151 : D2InvAtPrime (162 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP140_hundredsixtytwo_157 : ∀ q' ∈ ({2, 3} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm140_hundredsixtytwo_157 : (157 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hD2140_hundredsixtytwo_157 : D2InvAtPrime (162 : ℤ) 157 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredsixtytwo_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm140_hundredsixtytwo_5 hP140_hundredsixtytwo_5 hD2140_hundredsixtytwo_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm140_hundredsixtytwo_7 hP140_hundredsixtytwo_7 hD2140_hundredsixtytwo_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm140_hundredsixtytwo_11 hP140_hundredsixtytwo_11 hD2140_hundredsixtytwo_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm140_hundredsixtytwo_13 hP140_hundredsixtytwo_13 hD2140_hundredsixtytwo_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm140_hundredsixtytwo_17 hP140_hundredsixtytwo_17 hD2140_hundredsixtytwo_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm140_hundredsixtytwo_19 hP140_hundredsixtytwo_19 hD2140_hundredsixtytwo_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm140_hundredsixtytwo_23 hP140_hundredsixtytwo_23 hD2140_hundredsixtytwo_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm140_hundredsixtytwo_29 hP140_hundredsixtytwo_29 hD2140_hundredsixtytwo_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm140_hundredsixtytwo_31 hP140_hundredsixtytwo_31 hD2140_hundredsixtytwo_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm140_hundredsixtytwo_37 hP140_hundredsixtytwo_37 hD2140_hundredsixtytwo_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm140_hundredsixtytwo_41 hP140_hundredsixtytwo_41 hD2140_hundredsixtytwo_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm140_hundredsixtytwo_43 hP140_hundredsixtytwo_43 hD2140_hundredsixtytwo_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm140_hundredsixtytwo_47 hP140_hundredsixtytwo_47 hD2140_hundredsixtytwo_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm140_hundredsixtytwo_53 hP140_hundredsixtytwo_53 hD2140_hundredsixtytwo_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm140_hundredsixtytwo_59 hP140_hundredsixtytwo_59 hD2140_hundredsixtytwo_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm140_hundredsixtytwo_61 hP140_hundredsixtytwo_61 hD2140_hundredsixtytwo_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm140_hundredsixtytwo_67 hP140_hundredsixtytwo_67 hD2140_hundredsixtytwo_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm140_hundredsixtytwo_71 hP140_hundredsixtytwo_71 hD2140_hundredsixtytwo_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm140_hundredsixtytwo_73 hP140_hundredsixtytwo_73 hD2140_hundredsixtytwo_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm140_hundredsixtytwo_79 hP140_hundredsixtytwo_79 hD2140_hundredsixtytwo_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm140_hundredsixtytwo_83 hP140_hundredsixtytwo_83 hD2140_hundredsixtytwo_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm140_hundredsixtytwo_89 hP140_hundredsixtytwo_89 hD2140_hundredsixtytwo_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm140_hundredsixtytwo_97 hP140_hundredsixtytwo_97 hD2140_hundredsixtytwo_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm140_hundredsixtytwo_101 hP140_hundredsixtytwo_101 hD2140_hundredsixtytwo_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm140_hundredsixtytwo_103 hP140_hundredsixtytwo_103 hD2140_hundredsixtytwo_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm140_hundredsixtytwo_107 hP140_hundredsixtytwo_107 hD2140_hundredsixtytwo_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm140_hundredsixtytwo_109 hP140_hundredsixtytwo_109 hD2140_hundredsixtytwo_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm140_hundredsixtytwo_113 hP140_hundredsixtytwo_113 hD2140_hundredsixtytwo_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm140_hundredsixtytwo_127 hP140_hundredsixtytwo_127 hD2140_hundredsixtytwo_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm140_hundredsixtytwo_131 hP140_hundredsixtytwo_131 hD2140_hundredsixtytwo_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm140_hundredsixtytwo_137 hP140_hundredsixtytwo_137 hD2140_hundredsixtytwo_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm140_hundredsixtytwo_139 hP140_hundredsixtytwo_139 hD2140_hundredsixtytwo_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm140_hundredsixtytwo_149 hP140_hundredsixtytwo_149 hD2140_hundredsixtytwo_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm140_hundredsixtytwo_151 hP140_hundredsixtytwo_151 hD2140_hundredsixtytwo_151, deltaSumOver_insert_prime (by norm_num : Nat.Prime 157) (by norm_num) hnm140_hundredsixtytwo_157 hP140_hundredsixtytwo_157 hD2140_hundredsixtytwo_157, deltaSumOver_hundredsixtytwo_two_three]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 162`** (`yB = 162`, value `67689830836531964055466523928648012619693117194563885867885390975388371499308851241208841410587037363067264140653813299874004728941547797591 / 458443773475750695320126950368974359970134978056062380677298748742846667454924573446557716847333495669484519455045016448718077952000000000000` > 0). -/
theorem deltaBasePosFour_hundredsixtytwo : DeltaBasePosFour (162 : ℤ) := by
  refine ⟨162, by norm_num, ?_⟩
  rw [deltaSumOver_hundredsixtytwo_primeSetUpTo_162]
  norm_num

/-- **Master-route corollary at `k = 162`: `(A 162).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 162`, `AbcConjecture`, and `HTADFour 162`, by the Phase 100 master theorem with `HrAll 162` (`hrAll_162`, Phase 137) and `DeltaBasePosFour 162` discharged above. Conditional only. -/
theorem A_hundredsixtytwo_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (162 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (162 : ℤ)) :
    (A (162 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨81, by norm_num⟩ hrAll_162 deltaBasePosFour_hundredsixtytwo hU habc hhtad

/-- **Weak-form corollary at `k = 162`: `(A 162).Infinite` from the weak hypotheses `UniformSplitPlusOneHypFour 162`, `AbcPow10`, and `SignedEquidHypFour 162`, all open and unproved, with `HrAll 162` (`hrAll_162`, Phase 137) and `DeltaBasePosFour 162` discharged above. Direct application of the Phase 124 weakened master theorem. Conditional only. -/
theorem A_hundredsixtytwo_infinite_of_uniformSplitPlusOne_abcPow10_signed
    (hU : UniformSplitPlusOneHypFour (162 : ℤ))
    (habc : AbcPow10)
    (hsigned : SignedEquidHypFour (162 : ℤ)) :
    (A (162 : ℤ)).Infinite :=
  A_infinite_of_uniformSplitPlusOne_abcPow10_signed (by norm_num) (by norm_num)
    (by norm_num) ⟨81, by norm_num⟩ hrAll_162 deltaBasePosFour_hundredsixtytwo hU habc hsigned

/-- **Averaged-Chebotarev corollary at `k = 162`: `(A 162).Infinite` from the named hypotheses `AveragedChebotarevHypFour 162` (open, GRH-strength averaged input), `AbcPow10`, and `SignedEquidHypFour 162`, all open and unproved, with `HrAll 162` (`hrAll_162`, Phase 137) and `DeltaBasePosFour 162` discharged above. Direct application of the Phase 134 averaged-Chebotarev master theorem. Conditional only. -/
theorem A_hundredsixtytwo_infinite_of_averagedChebotarev_abcPow10_signed
    (hH : AveragedChebotarevHypFour (162 : ℤ))
    (habc : AbcPow10)
    (hsigned : SignedEquidHypFour (162 : ℤ)) :
    (A (162 : ℤ)).Infinite :=
  A_infinite_of_averagedChebotarev_abcPow10_signed (by norm_num) (by norm_num)
    (by norm_num) ⟨81, by norm_num⟩ hrAll_162 deltaBasePosFour_hundredsixtytwo hH habc hsigned

end ProofGen.Erdos479
