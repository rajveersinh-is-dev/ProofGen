module

public import ProofGen.Erdos479.Phase103MoreK3
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 104 — Master corollaries at `k = 42, 44, 46, 48, 50, 52`

This file extends the Phase 103 master corollaries to the six values
`k ∈ {42, 44, 46, 48, 50, 52}` by exact replication of the Phase 102/103
template (Phase 75/82 finite-check machinery, Phase 73 `d2arith`,
Phase 76/82 `sqfInt`/`quadDisc` values).  For each `k` it discharges
unconditionally:

- `HrAll k` via an odd prime witness `r₀` with
  `padicValRat r₀ (k : ℚ) ∈ {1, 2}` (`r₀ = 3, 11, 23, 3, 5, 13`
  respectively for `k = 42, 44, 46, 48, 50, 52`; valuation `2` at
  `k = 50`), using Phase 82's generic criterion `HrAll_of_val_mem`;
- `DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational
  values of `deltaSumOver k (primeSetUpTo yB)` recorded in the
  `deltaSumOver_<k>_primeSetUpTo_<yB>` theorems: primes `∤ k` are
  factored out by Phase 75's `deltaSumOver_insert_prime` (with
  `d2InvAtPrime_of_not_dvd`), leaving the base alternating sum over
  `{2} ∪ {odd p ∣ k}`, whose `arithC` terms are evaluated from the
  `d2arith` values.  Every `quarticArith` condition is false since
  `sqfInt k = sqfInt (4k) ∉ {±1}` for all six values
  (`sqfInt = 42, 11, 46, 3, 2, 13` respectively).

The `d2arith`/`arithC` numeral values below were cross-checked
against a Python mirror of the Phase 73/75 definitions before
generation; the mirror reproduces all ten Phase 102/103 base and
full sums exactly (e.g. `k = 12 → 5/18`, `k = 20 → 41/160`).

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

/-! ## k = 44 (witness prime 11, base primes {2, 11}) -/
theorem squarefree104_fortyfour_nat_22 : Squarefree (22 : ℕ) := by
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

theorem sqfInt104_fortyfour_base_11 : sqfInt (11 : ℤ) = 11 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 11).squarefree)

theorem sqfInt104_fortyfour_base_22 : sqfInt (22 : ℤ) = 22 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree104_fortyfour_nat_22)

theorem sqfInt104_fortyfour_self : sqfInt (44 : ℤ) = 11 := by
  rw [show (44 : ℤ) = (11 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyfour_base_11]

theorem sqfInt104_fortyfour_four : sqfInt (176 : ℤ) = 11 := by
  rw [show (176 : ℤ) = (44 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt104_fortyfour_self]

theorem sqfInt104_fortyfour_44 : sqfInt (44 : ℤ) = 11 := by
  rw [show (44 : ℤ) = (11 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyfour_base_11]

theorem sqfInt104_fortyfour_neg_44 : sqfInt (-44 : ℤ) = -11 := by
  rw [show (-44 : ℤ) = -(44 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortyfour_44]

theorem sqfInt104_fortyfour_88 : sqfInt (88 : ℤ) = 22 := by
  rw [show (88 : ℤ) = (22 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyfour_base_22]

theorem sqfInt104_fortyfour_neg_88 : sqfInt (-88 : ℤ) = -22 := by
  rw [show (-88 : ℤ) = -(88 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortyfour_88]

theorem sqfInt104_fortyfour_90112 : sqfInt (90112 : ℤ) = 22 := by
  rw [show (90112 : ℤ) = (22 : ℤ) * (64 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyfour_base_22]

theorem sqfInt104_fortyfour_neg_90112 : sqfInt (-90112 : ℤ) = -22 := by
  rw [show (-90112 : ℤ) = -(90112 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortyfour_90112]

theorem sqfInt104_fortyfour_1196683881290399744 : sqfInt (1196683881290399744 : ℤ) = 11 := by
  rw [show (1196683881290399744 : ℤ) = (11 : ℤ) * (329832448 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyfour_base_11]

theorem sqfInt104_fortyfour_neg_1196683881290399744 : sqfInt (-1196683881290399744 : ℤ) = -11 := by
  rw [show (-1196683881290399744 : ℤ) = -(1196683881290399744 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortyfour_1196683881290399744]

theorem sqfInt104_fortyfour_2393367762580799488 : sqfInt (2393367762580799488 : ℤ) = 22 := by
  rw [show (2393367762580799488 : ℤ) = (22 : ℤ) * (329832448 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyfour_base_22]

theorem sqfInt104_fortyfour_neg_2393367762580799488 : sqfInt (-2393367762580799488 : ℤ) = -22 := by
  rw [show (-2393367762580799488 : ℤ) = -(2393367762580799488 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortyfour_2393367762580799488]

theorem disc104_fortyfour_44 : (quadDisc (sqfInt (44 : ℤ))).natAbs = 44 := by
  rw [sqfInt104_fortyfour_44]; norm_num [quadDisc]
theorem disc104_fortyfour_neg_44 : (quadDisc (sqfInt (-44 : ℤ))).natAbs = 11 := by
  rw [sqfInt104_fortyfour_neg_44]; norm_num [quadDisc]

theorem disc104_fortyfour_88 : (quadDisc (sqfInt (88 : ℤ))).natAbs = 88 := by
  rw [sqfInt104_fortyfour_88]; norm_num [quadDisc]
theorem disc104_fortyfour_neg_88 : (quadDisc (sqfInt (-88 : ℤ))).natAbs = 88 := by
  rw [sqfInt104_fortyfour_neg_88]; norm_num [quadDisc]

theorem disc104_fortyfour_90112 : (quadDisc (sqfInt (90112 : ℤ))).natAbs = 88 := by
  rw [sqfInt104_fortyfour_90112]; norm_num [quadDisc]
theorem disc104_fortyfour_neg_90112 : (quadDisc (sqfInt (-90112 : ℤ))).natAbs = 88 := by
  rw [sqfInt104_fortyfour_neg_90112]; norm_num [quadDisc]

theorem disc104_fortyfour_1196683881290399744 : (quadDisc (sqfInt (1196683881290399744 : ℤ))).natAbs = 44 := by
  rw [sqfInt104_fortyfour_1196683881290399744]; norm_num [quadDisc]
theorem disc104_fortyfour_neg_1196683881290399744 : (quadDisc (sqfInt (-1196683881290399744 : ℤ))).natAbs = 11 := by
  rw [sqfInt104_fortyfour_neg_1196683881290399744]; norm_num [quadDisc]

theorem disc104_fortyfour_2393367762580799488 : (quadDisc (sqfInt (2393367762580799488 : ℤ))).natAbs = 88 := by
  rw [sqfInt104_fortyfour_2393367762580799488]; norm_num [quadDisc]
theorem disc104_fortyfour_neg_2393367762580799488 : (quadDisc (sqfInt (-2393367762580799488 : ℤ))).natAbs = 88 := by
  rw [sqfInt104_fortyfour_neg_2393367762580799488]; norm_num [quadDisc]

theorem not_quarticArith104_fortyfour (l : ℕ) : ¬ quarticArith l (44 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fortyfour_self] at h <;> norm_num at h

theorem not_quarticArith104_fortyfour_four (l : ℕ) : ¬ quarticArith l (176 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fortyfour_four] at h <;> norm_num at h

theorem factorization104_fortyfour_11 : (11 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization104_fortyfour_22 : (22 : ℕ).factorization 2 = 1 := by
  rw [show (22 : ℕ) = 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem factorization104_fortyfour_44 : (44 : ℕ).factorization 2 = 2 := by
  rw [show (44 : ℕ) = 2 ^ 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem factorization104_fortyfour_88 : (88 : ℕ).factorization 2 = 3 := by
  rw [show (88 : ℕ) = 2 ^ 3 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem multiplicity104_fortyfour_22 : multiplicity 2 (22 : ℕ) = 1 := by
  rw [← Nat.factorization_def 22 Nat.prime_two]; exact factorization104_fortyfour_22

theorem multiplicity104_fortyfour_44 : multiplicity 2 (44 : ℕ) = 2 := by
  rw [← Nat.factorization_def 44 Nat.prime_two]; exact factorization104_fortyfour_44

theorem multiplicity104_fortyfour_88 : multiplicity 2 (88 : ℕ) = 3 := by
  rw [← Nat.factorization_def 88 Nat.prime_two]; exact factorization104_fortyfour_88

theorem oddPart104_fortyfour_11 : oddPartN 11 = 11 := by
  unfold oddPartN; rw [factorization104_fortyfour_11]; norm_num
theorem oddPart104_fortyfour_22 : oddPartN 22 = 11 := by
  unfold oddPartN; rw [factorization104_fortyfour_22]; norm_num
theorem totient104_fortyfour_22 : (22 : ℕ).totient = 10 := by decide
theorem totient104_fortyfour_44 : (44 : ℕ).totient = 20 := by decide

theorem d2arith_fortyfour_1_1 : d2arith 1 1 44 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_1_2 : d2arith 1 2 44 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_1_11 : d2arith 1 11 44 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_1_22 : d2arith 1 22 44 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_2_1 : d2arith 2 1 44 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_2_2 : d2arith 2 2 44 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_2_11 : d2arith 2 11 44 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_2_22 : d2arith 2 22 44 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_11_1 : d2arith 11 1 44 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_11_2 : d2arith 11 2 44 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_11_11 : d2arith 11 11 44 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_11_22 : d2arith 11 22 44 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_22_1 : d2arith 22 1 44 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_22_2 : d2arith 22 2 44 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_22_11 : d2arith 22 11 44 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyfour_22_22 : d2arith 22 22 44 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyfour_neg_2393367762580799488, disc104_fortyfour_neg_1196683881290399744, disc104_fortyfour_neg_90112, disc104_fortyfour_neg_88, disc104_fortyfour_neg_44, disc104_fortyfour_44, disc104_fortyfour_88, disc104_fortyfour_90112, disc104_fortyfour_1196683881290399744, disc104_fortyfour_2393367762580799488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyfour_22, multiplicity104_fortyfour_44, multiplicity104_fortyfour_88, not_quarticArith104_fortyfour, not_quarticArith104_fortyfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_fortyfour_1_1 : arithC 44 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_1_2 : arithC 44 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_1_11 : arithC 44 1 11 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_1_11, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_1_22 : arithC 44 1 22 = 1 / 440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_1_22, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_2_1 : arithC 44 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_2_2 : arithC 44 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_2_11 : arithC 44 2 11 = 1 / 440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_2_11, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_2_22 : arithC 44 2 22 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_2_22, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_11_1 : arithC 44 11 1 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_11_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_11_2 : arithC 44 11 2 = 1 / 440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_11_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_11_11 : arithC 44 11 11 = 1 / 2420 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_11_11, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_11_22 : arithC 44 11 22 = 1 / 4840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_11_22, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_22_1 : arithC 44 22 1 = 1 / 440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_22_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_22_2 : arithC 44 22 2 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_22_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_22_11 : arithC 44 22 11 = 1 / 4840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_22_11, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

theorem arithC_fortyfour_22_22 : arithC 44 22 22 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyfour_22_22, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyfour_11, oddPart104_fortyfour_22, totient_two_val, totient_four_val, totient104_fortyfour_22, totient104_fortyfour_44]

/-- The base alternating sum over `{2, 11}` at `k = 44`: exact value `751 / 2420`. -/
theorem deltaSumOver_fortyfour_two_11 : deltaSumOver 44 {2, 11} = 751 / 2420 := by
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
  norm_num [arithC_fortyfour_1_1, arithC_fortyfour_1_2, arithC_fortyfour_1_11, arithC_fortyfour_1_22, arithC_fortyfour_2_1, arithC_fortyfour_2_2, arithC_fortyfour_2_11, arithC_fortyfour_2_22, arithC_fortyfour_11_1, arithC_fortyfour_11_2, arithC_fortyfour_11_11, arithC_fortyfour_11_22, arithC_fortyfour_22_1, arithC_fortyfour_22_2, arithC_fortyfour_22_11, arithC_fortyfour_22_22]

theorem primeSetUpTo_fortyfour_eq : primeSetUpTo 44 = insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))) := by decide

/-- The base sum at `k = 44`, `yB = 44`: exact value `3597785817249880113337697150751976083648931 / 19160850287445775648520383243818919526400000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_fortyfour_primeSetUpTo_44 :
    deltaSumOver 44 (primeSetUpTo 44) = 3597785817249880113337697150751976083648931 / 19160850287445775648520383243818919526400000 := by
  have hP104_fortyfour_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))) : Finset ℕ) := by decide
  have hD2104_fortyfour_43 : D2InvAtPrime (44 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))) : Finset ℕ) := by decide
  have hD2104_fortyfour_41 : D2InvAtPrime (44 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))) : Finset ℕ) := by decide
  have hD2104_fortyfour_37 : D2InvAtPrime (44 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))) : Finset ℕ) := by decide
  have hD2104_fortyfour_31 : D2InvAtPrime (44 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))) : Finset ℕ) := by decide
  have hD2104_fortyfour_29 : D2InvAtPrime (44 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))) : Finset ℕ) := by decide
  have hD2104_fortyfour_23 : D2InvAtPrime (44 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))) : Finset ℕ) := by decide
  have hD2104_fortyfour_19 : D2InvAtPrime (44 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_17 : ∀ q' ∈ (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_17 : (17 : ℕ) ∉ (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))) : Finset ℕ) := by decide
  have hD2104_fortyfour_17 : D2InvAtPrime (44 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_13 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 11}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_13 : (13 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 11}))) : Finset ℕ) := by decide
  have hD2104_fortyfour_13 : D2InvAtPrime (44 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 11})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 11})) : Finset ℕ) := by decide
  have hD2104_fortyfour_7 : D2InvAtPrime (44 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_5 : ∀ q' ∈ (insert 3 ({2, 11}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm104_fortyfour_5 : (5 : ℕ) ∉ (insert 3 ({2, 11}) : Finset ℕ) := by decide
  have hD2104_fortyfour_5 : D2InvAtPrime (44 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyfour_3 : ∀ q' ∈ ({2, 11} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm104_fortyfour_3 : (3 : ℕ) ∉ ({2, 11} : Finset ℕ) := by decide
  have hD2104_fortyfour_3 : D2InvAtPrime (44 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_fortyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm104_fortyfour_43 hP104_fortyfour_43 hD2104_fortyfour_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm104_fortyfour_41 hP104_fortyfour_41 hD2104_fortyfour_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm104_fortyfour_37 hP104_fortyfour_37 hD2104_fortyfour_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm104_fortyfour_31 hP104_fortyfour_31 hD2104_fortyfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm104_fortyfour_29 hP104_fortyfour_29 hD2104_fortyfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm104_fortyfour_23 hP104_fortyfour_23 hD2104_fortyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm104_fortyfour_19 hP104_fortyfour_19 hD2104_fortyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm104_fortyfour_17 hP104_fortyfour_17 hD2104_fortyfour_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm104_fortyfour_13 hP104_fortyfour_13 hD2104_fortyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm104_fortyfour_7 hP104_fortyfour_7 hD2104_fortyfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm104_fortyfour_5 hP104_fortyfour_5 hD2104_fortyfour_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm104_fortyfour_3 hP104_fortyfour_3 hD2104_fortyfour_3, deltaSumOver_fortyfour_two_11]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 44`** (`yB = 44`, value `3597785817249880113337697150751976083648931 / 19160850287445775648520383243818919526400000 > 0`). -/
theorem deltaBasePosFour_fortyfour : DeltaBasePosFour (44 : ℤ) := by
  refine ⟨44, by norm_num, ?_⟩
  rw [deltaSumOver_fortyfour_primeSetUpTo_44]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 11 (44 : ℚ) = 1`, witness prime `11` for `HrAll`. -/
theorem padicValRat_11_fortyfour : padicValRat 11 (44 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h2 : padicValRat 11 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 11)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (11 ∣ 2) by norm_num)]
  have hrval : padicValRat 11 (11 : ℚ) = 1 := by
    have h := padicValRat.self (p := 11) (by norm_num : (1 : ℕ) < 11)
    simpa using h
  rw [show (44 : ℚ) = 2 ^ 2 * 11 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 44` discharged** (witness prime `11`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_fortyfour : HrAll (44 : ℤ) :=
  HrAll_of_val_mem ⟨11, by norm_num, by norm_num, Or.inl padicValRat_11_fortyfour⟩

/-- **Master-route corollary at `k = 44`: `(A 44).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 44`, `AbcConjecture`, and `HTADFour 44`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_fortyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (44 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (44 : ℤ)) :
    (A (44 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨22, by norm_num⟩ hrAll_fortyfour deltaBasePosFour_fortyfour hU habc hhtad

/-! ## k = 42 (witness prime 3, base primes {2, 3, 7}) -/
theorem squarefree104_fortytwo_nat_21 : Squarefree (21 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 21 := Nat.le_of_dvd (by norm_num) hx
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

theorem squarefree104_fortytwo_nat_42 : Squarefree (42 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 42 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt104_fortytwo_base_21 : sqfInt (21 : ℤ) = 21 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree104_fortytwo_nat_21)

theorem sqfInt104_fortytwo_base_42 : sqfInt (42 : ℤ) = 42 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree104_fortytwo_nat_42)

theorem sqfInt104_fortytwo_self : sqfInt (42 : ℤ) = 42 := by
  exact sqfInt104_fortytwo_base_42

theorem sqfInt104_fortytwo_four : sqfInt (168 : ℤ) = 42 := by
  rw [show (168 : ℤ) = (42 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt104_fortytwo_self]

theorem sqfInt104_fortytwo_42 : sqfInt (42 : ℤ) = 42 := by
  exact sqfInt104_fortytwo_base_42

theorem sqfInt104_fortytwo_neg_42 : sqfInt (-42 : ℤ) = -42 := by
  rw [show (-42 : ℤ) = -(42 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_42]

theorem sqfInt104_fortytwo_84 : sqfInt (84 : ℤ) = 21 := by
  rw [show (84 : ℤ) = (21 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_21]

theorem sqfInt104_fortytwo_neg_84 : sqfInt (-84 : ℤ) = -21 := by
  rw [show (-84 : ℤ) = -(84 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_84]

theorem sqfInt104_fortytwo_336 : sqfInt (336 : ℤ) = 21 := by
  rw [show (336 : ℤ) = (21 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_21]

theorem sqfInt104_fortytwo_neg_336 : sqfInt (-336 : ℤ) = -21 := by
  rw [show (-336 : ℤ) = -(336 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_336]

theorem sqfInt104_fortytwo_5376 : sqfInt (5376 : ℤ) = 21 := by
  rw [show (5376 : ℤ) = (21 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_21]

theorem sqfInt104_fortytwo_neg_5376 : sqfInt (-5376 : ℤ) = -21 := by
  rw [show (-5376 : ℤ) = -(5376 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_5376]

theorem sqfInt104_fortytwo_74088 : sqfInt (74088 : ℤ) = 42 := by
  rw [show (74088 : ℤ) = (42 : ℤ) * (42 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_42]

theorem sqfInt104_fortytwo_neg_74088 : sqfInt (-74088 : ℤ) = -42 := by
  rw [show (-74088 : ℤ) = -(74088 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_74088]

theorem sqfInt104_fortytwo_148176 : sqfInt (148176 : ℤ) = 21 := by
  rw [show (148176 : ℤ) = (21 : ℤ) * (84 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_21]

theorem sqfInt104_fortytwo_neg_148176 : sqfInt (-148176 : ℤ) = -21 := by
  rw [show (-148176 : ℤ) = -(148176 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_148176]

theorem sqfInt104_fortytwo_9483264 : sqfInt (9483264 : ℤ) = 21 := by
  rw [show (9483264 : ℤ) = (21 : ℤ) * (672 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_21]

theorem sqfInt104_fortytwo_neg_9483264 : sqfInt (-9483264 : ℤ) = -21 := by
  rw [show (-9483264 : ℤ) = -(9483264 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_9483264]

theorem sqfInt104_fortytwo_88080384 : sqfInt (88080384 : ℤ) = 21 := by
  rw [show (88080384 : ℤ) = (21 : ℤ) * (2048 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_21]

theorem sqfInt104_fortytwo_neg_88080384 : sqfInt (-88080384 : ℤ) = -21 := by
  rw [show (-88080384 : ℤ) = -(88080384 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_88080384]

theorem sqfInt104_fortytwo_230539333248 : sqfInt (230539333248 : ℤ) = 42 := by
  rw [show (230539333248 : ℤ) = (42 : ℤ) * (74088 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_42]

theorem sqfInt104_fortytwo_neg_230539333248 : sqfInt (-230539333248 : ℤ) = -42 := by
  rw [show (-230539333248 : ℤ) = -(230539333248 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_230539333248]

theorem sqfInt104_fortytwo_461078666496 : sqfInt (461078666496 : ℤ) = 21 := by
  rw [show (461078666496 : ℤ) = (21 : ℤ) * (148176 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_21]

theorem sqfInt104_fortytwo_neg_461078666496 : sqfInt (-461078666496 : ℤ) = -21 := by
  rw [show (-461078666496 : ℤ) = -(461078666496 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_461078666496]

theorem sqfInt104_fortytwo_1844314665984 : sqfInt (1844314665984 : ℤ) = 21 := by
  rw [show (1844314665984 : ℤ) = (21 : ℤ) * (296352 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_21]

theorem sqfInt104_fortytwo_neg_1844314665984 : sqfInt (-1844314665984 : ℤ) = -21 := by
  rw [show (-1844314665984 : ℤ) = -(1844314665984 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_1844314665984]

theorem sqfInt104_fortytwo_12252793050782200016679467841748992 : sqfInt (12252793050782200016679467841748992 : ℤ) = 42 := by
  rw [show (12252793050782200016679467841748992 : ℤ) = (42 : ℤ) * (17080198121677824 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_42]

theorem sqfInt104_fortytwo_neg_12252793050782200016679467841748992 : sqfInt (-12252793050782200016679467841748992 : ℤ) = -42 := by
  rw [show (-12252793050782200016679467841748992 : ℤ) = -(12252793050782200016679467841748992 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_12252793050782200016679467841748992]

theorem sqfInt104_fortytwo_24505586101564400033358935683497984 : sqfInt (24505586101564400033358935683497984 : ℤ) = 21 := by
  rw [show (24505586101564400033358935683497984 : ℤ) = (21 : ℤ) * (34160396243355648 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortytwo_base_21]

theorem sqfInt104_fortytwo_neg_24505586101564400033358935683497984 : sqfInt (-24505586101564400033358935683497984 : ℤ) = -21 := by
  rw [show (-24505586101564400033358935683497984 : ℤ) = -(24505586101564400033358935683497984 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortytwo_24505586101564400033358935683497984]

theorem disc104_fortytwo_42 : (quadDisc (sqfInt (42 : ℤ))).natAbs = 168 := by
  rw [sqfInt104_fortytwo_42]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_42 : (quadDisc (sqfInt (-42 : ℤ))).natAbs = 168 := by
  rw [sqfInt104_fortytwo_neg_42]; norm_num [quadDisc]

theorem disc104_fortytwo_84 : (quadDisc (sqfInt (84 : ℤ))).natAbs = 21 := by
  rw [sqfInt104_fortytwo_84]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_84 : (quadDisc (sqfInt (-84 : ℤ))).natAbs = 84 := by
  rw [sqfInt104_fortytwo_neg_84]; norm_num [quadDisc]

theorem disc104_fortytwo_336 : (quadDisc (sqfInt (336 : ℤ))).natAbs = 21 := by
  rw [sqfInt104_fortytwo_336]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_336 : (quadDisc (sqfInt (-336 : ℤ))).natAbs = 84 := by
  rw [sqfInt104_fortytwo_neg_336]; norm_num [quadDisc]

theorem disc104_fortytwo_5376 : (quadDisc (sqfInt (5376 : ℤ))).natAbs = 21 := by
  rw [sqfInt104_fortytwo_5376]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_5376 : (quadDisc (sqfInt (-5376 : ℤ))).natAbs = 84 := by
  rw [sqfInt104_fortytwo_neg_5376]; norm_num [quadDisc]

theorem disc104_fortytwo_74088 : (quadDisc (sqfInt (74088 : ℤ))).natAbs = 168 := by
  rw [sqfInt104_fortytwo_74088]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_74088 : (quadDisc (sqfInt (-74088 : ℤ))).natAbs = 168 := by
  rw [sqfInt104_fortytwo_neg_74088]; norm_num [quadDisc]

theorem disc104_fortytwo_148176 : (quadDisc (sqfInt (148176 : ℤ))).natAbs = 21 := by
  rw [sqfInt104_fortytwo_148176]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_148176 : (quadDisc (sqfInt (-148176 : ℤ))).natAbs = 84 := by
  rw [sqfInt104_fortytwo_neg_148176]; norm_num [quadDisc]

theorem disc104_fortytwo_9483264 : (quadDisc (sqfInt (9483264 : ℤ))).natAbs = 21 := by
  rw [sqfInt104_fortytwo_9483264]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_9483264 : (quadDisc (sqfInt (-9483264 : ℤ))).natAbs = 84 := by
  rw [sqfInt104_fortytwo_neg_9483264]; norm_num [quadDisc]

theorem disc104_fortytwo_88080384 : (quadDisc (sqfInt (88080384 : ℤ))).natAbs = 21 := by
  rw [sqfInt104_fortytwo_88080384]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_88080384 : (quadDisc (sqfInt (-88080384 : ℤ))).natAbs = 84 := by
  rw [sqfInt104_fortytwo_neg_88080384]; norm_num [quadDisc]

theorem disc104_fortytwo_230539333248 : (quadDisc (sqfInt (230539333248 : ℤ))).natAbs = 168 := by
  rw [sqfInt104_fortytwo_230539333248]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_230539333248 : (quadDisc (sqfInt (-230539333248 : ℤ))).natAbs = 168 := by
  rw [sqfInt104_fortytwo_neg_230539333248]; norm_num [quadDisc]

theorem disc104_fortytwo_461078666496 : (quadDisc (sqfInt (461078666496 : ℤ))).natAbs = 21 := by
  rw [sqfInt104_fortytwo_461078666496]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_461078666496 : (quadDisc (sqfInt (-461078666496 : ℤ))).natAbs = 84 := by
  rw [sqfInt104_fortytwo_neg_461078666496]; norm_num [quadDisc]

theorem disc104_fortytwo_1844314665984 : (quadDisc (sqfInt (1844314665984 : ℤ))).natAbs = 21 := by
  rw [sqfInt104_fortytwo_1844314665984]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_1844314665984 : (quadDisc (sqfInt (-1844314665984 : ℤ))).natAbs = 84 := by
  rw [sqfInt104_fortytwo_neg_1844314665984]; norm_num [quadDisc]

theorem disc104_fortytwo_12252793050782200016679467841748992 : (quadDisc (sqfInt (12252793050782200016679467841748992 : ℤ))).natAbs = 168 := by
  rw [sqfInt104_fortytwo_12252793050782200016679467841748992]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_12252793050782200016679467841748992 : (quadDisc (sqfInt (-12252793050782200016679467841748992 : ℤ))).natAbs = 168 := by
  rw [sqfInt104_fortytwo_neg_12252793050782200016679467841748992]; norm_num [quadDisc]

theorem disc104_fortytwo_24505586101564400033358935683497984 : (quadDisc (sqfInt (24505586101564400033358935683497984 : ℤ))).natAbs = 21 := by
  rw [sqfInt104_fortytwo_24505586101564400033358935683497984]; norm_num [quadDisc]
theorem disc104_fortytwo_neg_24505586101564400033358935683497984 : (quadDisc (sqfInt (-24505586101564400033358935683497984 : ℤ))).natAbs = 84 := by
  rw [sqfInt104_fortytwo_neg_24505586101564400033358935683497984]; norm_num [quadDisc]

theorem not_quarticArith104_fortytwo (l : ℕ) : ¬ quarticArith l (42 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fortytwo_self] at h <;> norm_num at h

theorem not_quarticArith104_fortytwo_four (l : ℕ) : ¬ quarticArith l (168 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fortytwo_four] at h <;> norm_num at h

theorem factorization104_fortytwo_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization104_fortytwo_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization104_fortytwo_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization104_fortytwo_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization104_fortytwo_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization104_fortytwo_21 : (21 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization104_fortytwo_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization104_fortytwo_42 : (42 : ℕ).factorization 2 = 1 := by
  rw [show (42 : ℕ) = 2 * 21 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 21) by norm_num)]

theorem factorization104_fortytwo_84 : (84 : ℕ).factorization 2 = 2 := by
  rw [show (84 : ℕ) = 2 ^ 2 * 21 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 21) by norm_num)]

theorem multiplicity104_fortytwo_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization104_fortytwo_6

theorem multiplicity104_fortytwo_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization104_fortytwo_12

theorem multiplicity104_fortytwo_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization104_fortytwo_14

theorem multiplicity104_fortytwo_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization104_fortytwo_28

theorem multiplicity104_fortytwo_42 : multiplicity 2 (42 : ℕ) = 1 := by
  rw [← Nat.factorization_def 42 Nat.prime_two]; exact factorization104_fortytwo_42

theorem multiplicity104_fortytwo_84 : multiplicity 2 (84 : ℕ) = 2 := by
  rw [← Nat.factorization_def 84 Nat.prime_two]; exact factorization104_fortytwo_84

theorem oddPart104_fortytwo_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization104_fortytwo_3]; norm_num
theorem oddPart104_fortytwo_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization104_fortytwo_6]; norm_num
theorem oddPart104_fortytwo_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization104_fortytwo_7]; norm_num
theorem oddPart104_fortytwo_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization104_fortytwo_14]; norm_num
theorem oddPart104_fortytwo_21 : oddPartN 21 = 21 := by
  unfold oddPartN; rw [factorization104_fortytwo_21]; norm_num
theorem oddPart104_fortytwo_42 : oddPartN 42 = 21 := by
  unfold oddPartN; rw [factorization104_fortytwo_42]; norm_num
theorem totient104_fortytwo_6 : (6 : ℕ).totient = 2 := by decide
theorem totient104_fortytwo_12 : (12 : ℕ).totient = 4 := by decide
theorem totient104_fortytwo_14 : (14 : ℕ).totient = 6 := by decide
theorem totient104_fortytwo_28 : (28 : ℕ).totient = 12 := by decide
theorem totient104_fortytwo_42 : (42 : ℕ).totient = 12 := by decide
theorem totient104_fortytwo_84 : (84 : ℕ).totient = 24 := by decide

theorem d2arith_fortytwo_1_1 : d2arith 1 1 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_1_2 : d2arith 1 2 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_1_3 : d2arith 1 3 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_1_6 : d2arith 1 6 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_1_7 : d2arith 1 7 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_1_14 : d2arith 1 14 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_1_21 : d2arith 1 21 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_1_42 : d2arith 1 42 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_2_1 : d2arith 2 1 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_2_2 : d2arith 2 2 42 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_2_3 : d2arith 2 3 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_2_6 : d2arith 2 6 42 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_2_7 : d2arith 2 7 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_2_14 : d2arith 2 14 42 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_2_21 : d2arith 2 21 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_2_42 : d2arith 2 42 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_3_1 : d2arith 3 1 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_3_2 : d2arith 3 2 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_3_3 : d2arith 3 3 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_3_6 : d2arith 3 6 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_3_7 : d2arith 3 7 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_3_14 : d2arith 3 14 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_3_21 : d2arith 3 21 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_3_42 : d2arith 3 42 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_6_1 : d2arith 6 1 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_6_2 : d2arith 6 2 42 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_6_3 : d2arith 6 3 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_6_6 : d2arith 6 6 42 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_6_7 : d2arith 6 7 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_6_14 : d2arith 6 14 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_6_21 : d2arith 6 21 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_6_42 : d2arith 6 42 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_7_1 : d2arith 7 1 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_7_2 : d2arith 7 2 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_7_3 : d2arith 7 3 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_7_6 : d2arith 7 6 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_7_7 : d2arith 7 7 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_7_14 : d2arith 7 14 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_7_21 : d2arith 7 21 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_7_42 : d2arith 7 42 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_14_1 : d2arith 14 1 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_14_2 : d2arith 14 2 42 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_14_3 : d2arith 14 3 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_14_6 : d2arith 14 6 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_14_7 : d2arith 14 7 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_14_14 : d2arith 14 14 42 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_14_21 : d2arith 14 21 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_14_42 : d2arith 14 42 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_21_1 : d2arith 21 1 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_21_2 : d2arith 21 2 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_21_3 : d2arith 21 3 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_21_6 : d2arith 21 6 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_21_7 : d2arith 21 7 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_21_14 : d2arith 21 14 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_21_21 : d2arith 21 21 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_21_42 : d2arith 21 42 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_42_1 : d2arith 42 1 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_42_2 : d2arith 42 2 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_42_3 : d2arith 42 3 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_42_6 : d2arith 42 6 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_42_7 : d2arith 42 7 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_42_14 : d2arith 42 14 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_42_21 : d2arith 42 21 42 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortytwo_42_42 : d2arith 42 42 42 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortytwo_neg_24505586101564400033358935683497984, disc104_fortytwo_neg_12252793050782200016679467841748992, disc104_fortytwo_neg_1844314665984, disc104_fortytwo_neg_461078666496, disc104_fortytwo_neg_230539333248, disc104_fortytwo_neg_88080384, disc104_fortytwo_neg_9483264, disc104_fortytwo_neg_148176, disc104_fortytwo_neg_74088, disc104_fortytwo_neg_5376, disc104_fortytwo_neg_336, disc104_fortytwo_neg_84, disc104_fortytwo_neg_42, disc104_fortytwo_42, disc104_fortytwo_84, disc104_fortytwo_336, disc104_fortytwo_5376, disc104_fortytwo_74088, disc104_fortytwo_148176, disc104_fortytwo_9483264, disc104_fortytwo_88080384, disc104_fortytwo_230539333248, disc104_fortytwo_461078666496, disc104_fortytwo_1844314665984, disc104_fortytwo_12252793050782200016679467841748992, disc104_fortytwo_24505586101564400033358935683497984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortytwo_6, multiplicity104_fortytwo_12, multiplicity104_fortytwo_14, multiplicity104_fortytwo_28, multiplicity104_fortytwo_42, multiplicity104_fortytwo_84, not_quarticArith104_fortytwo, not_quarticArith104_fortytwo_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_fortytwo_1_1 : arithC 42 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_1_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_1_2 : arithC 42 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_1_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_1_3 : arithC 42 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_1_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_1_6 : arithC 42 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_1_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_1_7 : arithC 42 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_1_7, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_1_14 : arithC 42 1 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_1_14, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_1_21 : arithC 42 1 21 = 1 / 504 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_1_21, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_1_42 : arithC 42 1 42 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_1_42, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_2_1 : arithC 42 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_2_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_2_2 : arithC 42 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_2_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_2_3 : arithC 42 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_2_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_2_6 : arithC 42 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_2_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_2_7 : arithC 42 2 7 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_2_7, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_2_14 : arithC 42 2 14 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_2_14, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_2_21 : arithC 42 2 21 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_2_21, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_2_42 : arithC 42 2 42 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_2_42, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_3_1 : arithC 42 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_3_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_3_2 : arithC 42 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_3_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_3_3 : arithC 42 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_3_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_3_6 : arithC 42 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_3_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_3_7 : arithC 42 3 7 = 1 / 504 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_3_7, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_3_14 : arithC 42 3 14 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_3_14, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_3_21 : arithC 42 3 21 = 1 / 1512 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_3_21, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_3_42 : arithC 42 3 42 = 1 / 6048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_3_42, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_6_1 : arithC 42 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_6_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_6_2 : arithC 42 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_6_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_6_3 : arithC 42 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_6_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_6_6 : arithC 42 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_6_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_6_7 : arithC 42 6 7 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_6_7, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_6_14 : arithC 42 6 14 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_6_14, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_6_21 : arithC 42 6 21 = 1 / 3024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_6_21, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_6_42 : arithC 42 6 42 = 1 / 6048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_6_42, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_7_1 : arithC 42 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_7_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_7_2 : arithC 42 7 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_7_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_7_3 : arithC 42 7 3 = 1 / 504 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_7_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_7_6 : arithC 42 7 6 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_7_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_7_7 : arithC 42 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_7_7, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_7_14 : arithC 42 7 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_7_14, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_7_21 : arithC 42 7 21 = 1 / 3528 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_7_21, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_7_42 : arithC 42 7 42 = 1 / 14112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_7_42, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_14_1 : arithC 42 14 1 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_14_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_14_2 : arithC 42 14 2 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_14_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_14_3 : arithC 42 14 3 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_14_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_14_6 : arithC 42 14 6 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_14_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_14_7 : arithC 42 14 7 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_14_7, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_14_14 : arithC 42 14 14 = 1 / 4704 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_14_14, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_14_21 : arithC 42 14 21 = 1 / 7056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_14_21, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_14_42 : arithC 42 14 42 = 1 / 14112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_14_42, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_21_1 : arithC 42 21 1 = 1 / 504 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_21_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_21_2 : arithC 42 21 2 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_21_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_21_3 : arithC 42 21 3 = 1 / 1512 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_21_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_21_6 : arithC 42 21 6 = 1 / 6048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_21_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_21_7 : arithC 42 21 7 = 1 / 3528 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_21_7, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_21_14 : arithC 42 21 14 = 1 / 14112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_21_14, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_21_21 : arithC 42 21 21 = 1 / 10584 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_21_21, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_21_42 : arithC 42 21 42 = 1 / 42336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_21_42, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_42_1 : arithC 42 42 1 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_42_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_42_2 : arithC 42 42 2 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_42_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_42_3 : arithC 42 42 3 = 1 / 3024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_42_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_42_6 : arithC 42 42 6 = 1 / 6048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_42_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_42_7 : arithC 42 42 7 = 1 / 7056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_42_7, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_42_14 : arithC 42 42 14 = 1 / 14112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_42_14, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_42_21 : arithC 42 42 21 = 1 / 21168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_42_21, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

theorem arithC_fortytwo_42_42 : arithC 42 42 42 = 1 / 42336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortytwo_42_42, oddPartN_one_val, oddPartN_two_val, oddPart104_fortytwo_3, oddPart104_fortytwo_6, oddPart104_fortytwo_7, oddPart104_fortytwo_14, oddPart104_fortytwo_21, oddPart104_fortytwo_42, totient_two_val, totient_four_val, totient104_fortytwo_6, totient104_fortytwo_12, totient104_fortytwo_14, totient104_fortytwo_28, totient104_fortytwo_42, totient104_fortytwo_84]

/-- The base alternating sum over `{2, 3, 7}` at `k = 42`: exact value `325 / 1512`. -/
theorem deltaSumOver_fortytwo_two_3_7 : deltaSumOver 42 {2, 3, 7} = 325 / 1512 := by
  have hpow : ({2, 3, 7} : Finset ℕ).powerset = {∅, {2}, {3}, {7}, {2, 3}, {2, 7}, {3, 7}, {2, 3, 7}} := by decide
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
  norm_num [arithC_fortytwo_1_1, arithC_fortytwo_1_2, arithC_fortytwo_1_3, arithC_fortytwo_1_6, arithC_fortytwo_1_7, arithC_fortytwo_1_14, arithC_fortytwo_1_21, arithC_fortytwo_1_42, arithC_fortytwo_2_1, arithC_fortytwo_2_2, arithC_fortytwo_2_3, arithC_fortytwo_2_6, arithC_fortytwo_2_7, arithC_fortytwo_2_14, arithC_fortytwo_2_21, arithC_fortytwo_2_42, arithC_fortytwo_3_1, arithC_fortytwo_3_2, arithC_fortytwo_3_3, arithC_fortytwo_3_6, arithC_fortytwo_3_7, arithC_fortytwo_3_14, arithC_fortytwo_3_21, arithC_fortytwo_3_42, arithC_fortytwo_6_1, arithC_fortytwo_6_2, arithC_fortytwo_6_3, arithC_fortytwo_6_6, arithC_fortytwo_6_7, arithC_fortytwo_6_14, arithC_fortytwo_6_21, arithC_fortytwo_6_42, arithC_fortytwo_7_1, arithC_fortytwo_7_2, arithC_fortytwo_7_3, arithC_fortytwo_7_6, arithC_fortytwo_7_7, arithC_fortytwo_7_14, arithC_fortytwo_7_21, arithC_fortytwo_7_42, arithC_fortytwo_14_1, arithC_fortytwo_14_2, arithC_fortytwo_14_3, arithC_fortytwo_14_6, arithC_fortytwo_14_7, arithC_fortytwo_14_14, arithC_fortytwo_14_21, arithC_fortytwo_14_42, arithC_fortytwo_21_1, arithC_fortytwo_21_2, arithC_fortytwo_21_3, arithC_fortytwo_21_6, arithC_fortytwo_21_7, arithC_fortytwo_21_14, arithC_fortytwo_21_21, arithC_fortytwo_21_42, arithC_fortytwo_42_1, arithC_fortytwo_42_2, arithC_fortytwo_42_3, arithC_fortytwo_42_6, arithC_fortytwo_42_7, arithC_fortytwo_42_14, arithC_fortytwo_42_21, arithC_fortytwo_42_42]

theorem primeSetUpTo_fortytwo_eq : primeSetUpTo 42 = insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))) := by decide

/-- The base sum at `k = 42`, `yB = 42`: exact value `219775087269987577284725062425937 / 1185792427727945854498789392384000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_fortytwo_primeSetUpTo_42 :
    deltaSumOver 42 (primeSetUpTo 42) = 219775087269987577284725062425937 / 1185792427727945854498789392384000 := by
  have hP104_fortytwo_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortytwo_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))) : Finset ℕ) := by decide
  have hD2104_fortytwo_41 : D2InvAtPrime (42 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortytwo_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortytwo_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))) : Finset ℕ) := by decide
  have hD2104_fortytwo_37 : D2InvAtPrime (42 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortytwo_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortytwo_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))) : Finset ℕ) := by decide
  have hD2104_fortytwo_31 : D2InvAtPrime (42 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortytwo_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortytwo_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))) : Finset ℕ) := by decide
  have hD2104_fortytwo_29 : D2InvAtPrime (42 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortytwo_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortytwo_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))) : Finset ℕ) := by decide
  have hD2104_fortytwo_23 : D2InvAtPrime (42 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortytwo_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortytwo_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))) : Finset ℕ) := by decide
  have hD2104_fortytwo_19 : D2InvAtPrime (42 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortytwo_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 5 ({2, 3, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortytwo_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 5 ({2, 3, 7}))) : Finset ℕ) := by decide
  have hD2104_fortytwo_17 : D2InvAtPrime (42 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortytwo_13 : ∀ q' ∈ (insert 11 (insert 5 ({2, 3, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortytwo_13 : (13 : ℕ) ∉ (insert 11 (insert 5 ({2, 3, 7})) : Finset ℕ) := by decide
  have hD2104_fortytwo_13 : D2InvAtPrime (42 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortytwo_11 : ∀ q' ∈ (insert 5 ({2, 3, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortytwo_11 : (11 : ℕ) ∉ (insert 5 ({2, 3, 7}) : Finset ℕ) := by decide
  have hD2104_fortytwo_11 : D2InvAtPrime (42 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortytwo_5 : ∀ q' ∈ ({2, 3, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm104_fortytwo_5 : (5 : ℕ) ∉ ({2, 3, 7} : Finset ℕ) := by decide
  have hD2104_fortytwo_5 : D2InvAtPrime (42 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_fortytwo_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm104_fortytwo_41 hP104_fortytwo_41 hD2104_fortytwo_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm104_fortytwo_37 hP104_fortytwo_37 hD2104_fortytwo_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm104_fortytwo_31 hP104_fortytwo_31 hD2104_fortytwo_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm104_fortytwo_29 hP104_fortytwo_29 hD2104_fortytwo_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm104_fortytwo_23 hP104_fortytwo_23 hD2104_fortytwo_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm104_fortytwo_19 hP104_fortytwo_19 hD2104_fortytwo_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm104_fortytwo_17 hP104_fortytwo_17 hD2104_fortytwo_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm104_fortytwo_13 hP104_fortytwo_13 hD2104_fortytwo_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm104_fortytwo_11 hP104_fortytwo_11 hD2104_fortytwo_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm104_fortytwo_5 hP104_fortytwo_5 hD2104_fortytwo_5, deltaSumOver_fortytwo_two_3_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 42`** (`yB = 42`, value `219775087269987577284725062425937 / 1185792427727945854498789392384000 > 0`). -/
theorem deltaBasePosFour_fortytwo : DeltaBasePosFour (42 : ℤ) := by
  refine ⟨42, by norm_num, ?_⟩
  rw [deltaSumOver_fortytwo_primeSetUpTo_42]
  norm_num

/-- `padicValRat 3 (42 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_fortytwo : padicValRat 3 (42 : ℚ) = 1 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have h7 : padicValRat 3 (7 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 7) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (42 : ℚ) = 2 * 3 * 7 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), h2, hrval, h7]
  norm_num

/-- **`HrAll 42` discharged** (witness prime `3`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_fortytwo : HrAll (42 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_fortytwo⟩

/-- **Master-route corollary at `k = 42`: `(A 42).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 42`, `AbcConjecture`, and `HTADFour 42`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_fortytwo_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (42 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (42 : ℤ)) :
    (A (42 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨21, by norm_num⟩ hrAll_fortytwo deltaBasePosFour_fortytwo hU habc hhtad

/-! ## k = 46 (witness prime 23, base primes {2, 23}) -/
theorem squarefree104_fortysix_nat_46 : Squarefree (46 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 46 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt104_fortysix_base_23 : sqfInt (23 : ℤ) = 23 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 23).squarefree)

theorem sqfInt104_fortysix_base_46 : sqfInt (46 : ℤ) = 46 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree104_fortysix_nat_46)

theorem sqfInt104_fortysix_self : sqfInt (46 : ℤ) = 46 := by
  exact sqfInt104_fortysix_base_46

theorem sqfInt104_fortysix_four : sqfInt (184 : ℤ) = 46 := by
  rw [show (184 : ℤ) = (46 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt104_fortysix_self]

theorem sqfInt104_fortysix_46 : sqfInt (46 : ℤ) = 46 := by
  exact sqfInt104_fortysix_base_46

theorem sqfInt104_fortysix_neg_46 : sqfInt (-46 : ℤ) = -46 := by
  rw [show (-46 : ℤ) = -(46 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortysix_46]

theorem sqfInt104_fortysix_92 : sqfInt (92 : ℤ) = 23 := by
  rw [show (92 : ℤ) = (23 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortysix_base_23]

theorem sqfInt104_fortysix_neg_92 : sqfInt (-92 : ℤ) = -23 := by
  rw [show (-92 : ℤ) = -(92 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortysix_92]

theorem sqfInt104_fortysix_385875968 : sqfInt (385875968 : ℤ) = 23 := by
  rw [show (385875968 : ℤ) = (23 : ℤ) * (4096 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortysix_base_23]

theorem sqfInt104_fortysix_neg_385875968 : sqfInt (-385875968 : ℤ) = -23 := by
  rw [show (-385875968 : ℤ) = -(385875968 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortysix_385875968]

theorem sqfInt104_fortysix_175158060907268193674686903913845620736 : sqfInt (175158060907268193674686903913845620736 : ℤ) = 46 := by
  rw [show (175158060907268193674686903913845620736 : ℤ) = (46 : ℤ) * (1951354384207722496 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortysix_base_46]

theorem sqfInt104_fortysix_neg_175158060907268193674686903913845620736 : sqfInt (-175158060907268193674686903913845620736 : ℤ) = -46 := by
  rw [show (-175158060907268193674686903913845620736 : ℤ) = -(175158060907268193674686903913845620736 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortysix_175158060907268193674686903913845620736]

theorem sqfInt104_fortysix_350316121814536387349373807827691241472 : sqfInt (350316121814536387349373807827691241472 : ℤ) = 23 := by
  rw [show (350316121814536387349373807827691241472 : ℤ) = (23 : ℤ) * (3902708768415444992 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortysix_base_23]

theorem sqfInt104_fortysix_neg_350316121814536387349373807827691241472 : sqfInt (-350316121814536387349373807827691241472 : ℤ) = -23 := by
  rw [show (-350316121814536387349373807827691241472 : ℤ) = -(350316121814536387349373807827691241472 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortysix_350316121814536387349373807827691241472]

theorem disc104_fortysix_46 : (quadDisc (sqfInt (46 : ℤ))).natAbs = 184 := by
  rw [sqfInt104_fortysix_46]; norm_num [quadDisc]
theorem disc104_fortysix_neg_46 : (quadDisc (sqfInt (-46 : ℤ))).natAbs = 184 := by
  rw [sqfInt104_fortysix_neg_46]; norm_num [quadDisc]

theorem disc104_fortysix_92 : (quadDisc (sqfInt (92 : ℤ))).natAbs = 92 := by
  rw [sqfInt104_fortysix_92]; norm_num [quadDisc]
theorem disc104_fortysix_neg_92 : (quadDisc (sqfInt (-92 : ℤ))).natAbs = 23 := by
  rw [sqfInt104_fortysix_neg_92]; norm_num [quadDisc]

theorem disc104_fortysix_385875968 : (quadDisc (sqfInt (385875968 : ℤ))).natAbs = 92 := by
  rw [sqfInt104_fortysix_385875968]; norm_num [quadDisc]
theorem disc104_fortysix_neg_385875968 : (quadDisc (sqfInt (-385875968 : ℤ))).natAbs = 23 := by
  rw [sqfInt104_fortysix_neg_385875968]; norm_num [quadDisc]

theorem disc104_fortysix_175158060907268193674686903913845620736 : (quadDisc (sqfInt (175158060907268193674686903913845620736 : ℤ))).natAbs = 184 := by
  rw [sqfInt104_fortysix_175158060907268193674686903913845620736]; norm_num [quadDisc]
theorem disc104_fortysix_neg_175158060907268193674686903913845620736 : (quadDisc (sqfInt (-175158060907268193674686903913845620736 : ℤ))).natAbs = 184 := by
  rw [sqfInt104_fortysix_neg_175158060907268193674686903913845620736]; norm_num [quadDisc]

theorem disc104_fortysix_350316121814536387349373807827691241472 : (quadDisc (sqfInt (350316121814536387349373807827691241472 : ℤ))).natAbs = 92 := by
  rw [sqfInt104_fortysix_350316121814536387349373807827691241472]; norm_num [quadDisc]
theorem disc104_fortysix_neg_350316121814536387349373807827691241472 : (quadDisc (sqfInt (-350316121814536387349373807827691241472 : ℤ))).natAbs = 23 := by
  rw [sqfInt104_fortysix_neg_350316121814536387349373807827691241472]; norm_num [quadDisc]

theorem not_quarticArith104_fortysix (l : ℕ) : ¬ quarticArith l (46 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fortysix_self] at h <;> norm_num at h

theorem not_quarticArith104_fortysix_four (l : ℕ) : ¬ quarticArith l (184 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fortysix_four] at h <;> norm_num at h

theorem factorization104_fortysix_23 : (23 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization104_fortysix_46 : (46 : ℕ).factorization 2 = 1 := by
  rw [show (46 : ℕ) = 2 * 23 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 23) by norm_num)]

theorem factorization104_fortysix_92 : (92 : ℕ).factorization 2 = 2 := by
  rw [show (92 : ℕ) = 2 ^ 2 * 23 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 23) by norm_num)]

theorem multiplicity104_fortysix_46 : multiplicity 2 (46 : ℕ) = 1 := by
  rw [← Nat.factorization_def 46 Nat.prime_two]; exact factorization104_fortysix_46

theorem multiplicity104_fortysix_92 : multiplicity 2 (92 : ℕ) = 2 := by
  rw [← Nat.factorization_def 92 Nat.prime_two]; exact factorization104_fortysix_92

theorem oddPart104_fortysix_23 : oddPartN 23 = 23 := by
  unfold oddPartN; rw [factorization104_fortysix_23]; norm_num
theorem oddPart104_fortysix_46 : oddPartN 46 = 23 := by
  unfold oddPartN; rw [factorization104_fortysix_46]; norm_num
theorem totient104_fortysix_46 : (46 : ℕ).totient = 22 := by decide
theorem totient104_fortysix_92 : (92 : ℕ).totient = 44 := by decide

theorem d2arith_fortysix_1_1 : d2arith 1 1 46 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_1_2 : d2arith 1 2 46 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_1_23 : d2arith 1 23 46 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_1_46 : d2arith 1 46 46 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_2_1 : d2arith 2 1 46 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_2_2 : d2arith 2 2 46 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_2_23 : d2arith 2 23 46 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_2_46 : d2arith 2 46 46 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_23_1 : d2arith 23 1 46 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_23_2 : d2arith 23 2 46 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_23_23 : d2arith 23 23 46 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_23_46 : d2arith 23 46 46 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_46_1 : d2arith 46 1 46 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_46_2 : d2arith 46 2 46 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_46_23 : d2arith 46 23 46 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortysix_46_46 : d2arith 46 46 46 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortysix_neg_350316121814536387349373807827691241472, disc104_fortysix_neg_175158060907268193674686903913845620736, disc104_fortysix_neg_385875968, disc104_fortysix_neg_92, disc104_fortysix_neg_46, disc104_fortysix_46, disc104_fortysix_92, disc104_fortysix_385875968, disc104_fortysix_175158060907268193674686903913845620736, disc104_fortysix_350316121814536387349373807827691241472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortysix_46, multiplicity104_fortysix_92, not_quarticArith104_fortysix, not_quarticArith104_fortysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_fortysix_1_1 : arithC 46 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_1_2 : arithC 46 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_1_23 : arithC 46 1 23 = 1 / 1012 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_1_23, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_1_46 : arithC 46 1 46 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_1_46, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_2_1 : arithC 46 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_2_2 : arithC 46 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_2_23 : arithC 46 2 23 = 1 / 2024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_2_23, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_2_46 : arithC 46 2 46 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_2_46, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_23_1 : arithC 46 23 1 = 1 / 1012 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_23_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_23_2 : arithC 46 23 2 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_23_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_23_23 : arithC 46 23 23 = 1 / 23276 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_23_23, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_23_46 : arithC 46 23 46 = 1 / 93104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_23_46, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_46_1 : arithC 46 46 1 = 1 / 2024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_46_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_46_2 : arithC 46 46 2 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_46_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_46_23 : arithC 46 46 23 = 1 / 46552 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_46_23, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

theorem arithC_fortysix_46_46 : arithC 46 46 46 = 1 / 93104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortysix_46_46, oddPartN_one_val, oddPartN_two_val, oddPart104_fortysix_23, oddPart104_fortysix_46, totient_two_val, totient_four_val, totient104_fortysix_46, totient104_fortysix_92]

/-- The base alternating sum over `{2, 23}` at `k = 46`: exact value `29005 / 93104`. -/
theorem deltaSumOver_fortysix_two_23 : deltaSumOver 46 {2, 23} = 29005 / 93104 := by
  have hpow : ({2, 23} : Finset ℕ).powerset = {∅, {2}, {23}, {2, 23}} := by decide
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
  norm_num [arithC_fortysix_1_1, arithC_fortysix_1_2, arithC_fortysix_1_23, arithC_fortysix_1_46, arithC_fortysix_2_1, arithC_fortysix_2_2, arithC_fortysix_2_23, arithC_fortysix_2_46, arithC_fortysix_23_1, arithC_fortysix_23_2, arithC_fortysix_23_23, arithC_fortysix_23_46, arithC_fortysix_46_1, arithC_fortysix_46_2, arithC_fortysix_46_23, arithC_fortysix_46_46]

theorem primeSetUpTo_fortysix_eq : primeSetUpTo 46 = insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))) := by decide

/-- The base sum at `k = 46`, `yB = 46`: exact value `2397189672617602423597597885990962366317 / 12892077569349554683613378128725934080000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_fortysix_primeSetUpTo_46 :
    deltaSumOver 46 (primeSetUpTo 46) = 2397189672617602423597597885990962366317 / 12892077569349554683613378128725934080000 := by
  have hP104_fortysix_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))) : Finset ℕ) := by decide
  have hD2104_fortysix_43 : D2InvAtPrime (46 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))) : Finset ℕ) := by decide
  have hD2104_fortysix_41 : D2InvAtPrime (46 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))) : Finset ℕ) := by decide
  have hD2104_fortysix_37 : D2InvAtPrime (46 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_31 : ∀ q' ∈ (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_31 : (31 : ℕ) ∉ (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))) : Finset ℕ) := by decide
  have hD2104_fortysix_31 : D2InvAtPrime (46 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_29 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_29 : (29 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))) : Finset ℕ) := by decide
  have hD2104_fortysix_29 : D2InvAtPrime (46 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))) : Finset ℕ) := by decide
  have hD2104_fortysix_19 : D2InvAtPrime (46 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))) : Finset ℕ) := by decide
  have hD2104_fortysix_17 : D2InvAtPrime (46 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))) : Finset ℕ) := by decide
  have hD2104_fortysix_13 : D2InvAtPrime (46 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 23}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 23}))) : Finset ℕ) := by decide
  have hD2104_fortysix_11 : D2InvAtPrime (46 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 23})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 23})) : Finset ℕ) := by decide
  have hD2104_fortysix_7 : D2InvAtPrime (46 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_5 : ∀ q' ∈ (insert 3 ({2, 23}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm104_fortysix_5 : (5 : ℕ) ∉ (insert 3 ({2, 23}) : Finset ℕ) := by decide
  have hD2104_fortysix_5 : D2InvAtPrime (46 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortysix_3 : ∀ q' ∈ ({2, 23} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm104_fortysix_3 : (3 : ℕ) ∉ ({2, 23} : Finset ℕ) := by decide
  have hD2104_fortysix_3 : D2InvAtPrime (46 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_fortysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm104_fortysix_43 hP104_fortysix_43 hD2104_fortysix_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm104_fortysix_41 hP104_fortysix_41 hD2104_fortysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm104_fortysix_37 hP104_fortysix_37 hD2104_fortysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm104_fortysix_31 hP104_fortysix_31 hD2104_fortysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm104_fortysix_29 hP104_fortysix_29 hD2104_fortysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm104_fortysix_19 hP104_fortysix_19 hD2104_fortysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm104_fortysix_17 hP104_fortysix_17 hD2104_fortysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm104_fortysix_13 hP104_fortysix_13 hD2104_fortysix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm104_fortysix_11 hP104_fortysix_11 hD2104_fortysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm104_fortysix_7 hP104_fortysix_7 hD2104_fortysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm104_fortysix_5 hP104_fortysix_5 hD2104_fortysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm104_fortysix_3 hP104_fortysix_3 hD2104_fortysix_3, deltaSumOver_fortysix_two_23]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 46`** (`yB = 46`, value `2397189672617602423597597885990962366317 / 12892077569349554683613378128725934080000 > 0`). -/
theorem deltaBasePosFour_fortysix : DeltaBasePosFour (46 : ℤ) := by
  refine ⟨46, by norm_num, ?_⟩
  rw [deltaSumOver_fortysix_primeSetUpTo_46]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 23 (46 : ℚ) = 1`, witness prime `23` for `HrAll`. -/
theorem padicValRat_23_fortysix : padicValRat 23 (46 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have h2 : padicValRat 23 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 23)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (23 ∣ 2) by norm_num)]
  have hrval : padicValRat 23 (23 : ℚ) = 1 := by
    have h := padicValRat.self (p := 23) (by norm_num : (1 : ℕ) < 23)
    simpa using h
  rw [show (46 : ℚ) = 2 * 23 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 46` discharged** (witness prime `23`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_fortysix : HrAll (46 : ℤ) :=
  HrAll_of_val_mem ⟨23, by norm_num, by norm_num, Or.inl padicValRat_23_fortysix⟩

/-- **Master-route corollary at `k = 46`: `(A 46).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 46`, `AbcConjecture`, and `HTADFour 46`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_fortysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (46 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (46 : ℤ)) :
    (A (46 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨23, by norm_num⟩ hrAll_fortysix deltaBasePosFour_fortysix hU habc hhtad

/-! ## k = 48 (witness prime 3, base primes {2, 3}) -/
theorem squarefree104_fortyeight_nat_6 : Squarefree (6 : ℕ) := by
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

theorem sqfInt104_fortyeight_base_3 : sqfInt (3 : ℤ) = 3 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 3).squarefree)

theorem sqfInt104_fortyeight_base_6 : sqfInt (6 : ℤ) = 6 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree104_fortyeight_nat_6)

theorem sqfInt104_fortyeight_self : sqfInt (48 : ℤ) = 3 := by
  rw [show (48 : ℤ) = (3 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyeight_base_3]

theorem sqfInt104_fortyeight_four : sqfInt (192 : ℤ) = 3 := by
  rw [show (192 : ℤ) = (48 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt104_fortyeight_self]

theorem sqfInt104_fortyeight_48 : sqfInt (48 : ℤ) = 3 := by
  rw [show (48 : ℤ) = (3 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyeight_base_3]

theorem sqfInt104_fortyeight_neg_48 : sqfInt (-48 : ℤ) = -3 := by
  rw [show (-48 : ℤ) = -(48 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortyeight_48]

theorem sqfInt104_fortyeight_96 : sqfInt (96 : ℤ) = 6 := by
  rw [show (96 : ℤ) = (6 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyeight_base_6]

theorem sqfInt104_fortyeight_neg_96 : sqfInt (-96 : ℤ) = -6 := by
  rw [show (-96 : ℤ) = -(96 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortyeight_96]

theorem sqfInt104_fortyeight_384 : sqfInt (384 : ℤ) = 6 := by
  rw [show (384 : ℤ) = (6 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyeight_base_6]

theorem sqfInt104_fortyeight_neg_384 : sqfInt (-384 : ℤ) = -6 := by
  rw [show (-384 : ℤ) = -(384 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortyeight_384]

theorem sqfInt104_fortyeight_110592 : sqfInt (110592 : ℤ) = 3 := by
  rw [show (110592 : ℤ) = (3 : ℤ) * (192 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyeight_base_3]

theorem sqfInt104_fortyeight_neg_110592 : sqfInt (-110592 : ℤ) = -3 := by
  rw [show (-110592 : ℤ) = -(110592 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortyeight_110592]

theorem sqfInt104_fortyeight_221184 : sqfInt (221184 : ℤ) = 6 := by
  rw [show (221184 : ℤ) = (6 : ℤ) * (192 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fortyeight_base_6]

theorem sqfInt104_fortyeight_neg_221184 : sqfInt (-221184 : ℤ) = -6 := by
  rw [show (-221184 : ℤ) = -(221184 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fortyeight_221184]

theorem disc104_fortyeight_48 : (quadDisc (sqfInt (48 : ℤ))).natAbs = 12 := by
  rw [sqfInt104_fortyeight_48]; norm_num [quadDisc]
theorem disc104_fortyeight_neg_48 : (quadDisc (sqfInt (-48 : ℤ))).natAbs = 3 := by
  rw [sqfInt104_fortyeight_neg_48]; norm_num [quadDisc]

theorem disc104_fortyeight_96 : (quadDisc (sqfInt (96 : ℤ))).natAbs = 24 := by
  rw [sqfInt104_fortyeight_96]; norm_num [quadDisc]
theorem disc104_fortyeight_neg_96 : (quadDisc (sqfInt (-96 : ℤ))).natAbs = 24 := by
  rw [sqfInt104_fortyeight_neg_96]; norm_num [quadDisc]

theorem disc104_fortyeight_384 : (quadDisc (sqfInt (384 : ℤ))).natAbs = 24 := by
  rw [sqfInt104_fortyeight_384]; norm_num [quadDisc]
theorem disc104_fortyeight_neg_384 : (quadDisc (sqfInt (-384 : ℤ))).natAbs = 24 := by
  rw [sqfInt104_fortyeight_neg_384]; norm_num [quadDisc]

theorem disc104_fortyeight_110592 : (quadDisc (sqfInt (110592 : ℤ))).natAbs = 12 := by
  rw [sqfInt104_fortyeight_110592]; norm_num [quadDisc]
theorem disc104_fortyeight_neg_110592 : (quadDisc (sqfInt (-110592 : ℤ))).natAbs = 3 := by
  rw [sqfInt104_fortyeight_neg_110592]; norm_num [quadDisc]

theorem disc104_fortyeight_221184 : (quadDisc (sqfInt (221184 : ℤ))).natAbs = 24 := by
  rw [sqfInt104_fortyeight_221184]; norm_num [quadDisc]
theorem disc104_fortyeight_neg_221184 : (quadDisc (sqfInt (-221184 : ℤ))).natAbs = 24 := by
  rw [sqfInt104_fortyeight_neg_221184]; norm_num [quadDisc]

theorem not_quarticArith104_fortyeight (l : ℕ) : ¬ quarticArith l (48 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fortyeight_self] at h <;> norm_num at h

theorem not_quarticArith104_fortyeight_four (l : ℕ) : ¬ quarticArith l (192 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fortyeight_four] at h <;> norm_num at h

theorem factorization104_fortyeight_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization104_fortyeight_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization104_fortyeight_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization104_fortyeight_48 : (48 : ℕ).factorization 2 = 4 := by
  rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization104_fortyeight_96 : (96 : ℕ).factorization 2 = 5 := by
  rw [show (96 : ℕ) = 2 ^ 5 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem multiplicity104_fortyeight_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization104_fortyeight_6

theorem multiplicity104_fortyeight_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization104_fortyeight_12

theorem multiplicity104_fortyeight_48 : multiplicity 2 (48 : ℕ) = 4 := by
  rw [← Nat.factorization_def 48 Nat.prime_two]; exact factorization104_fortyeight_48

theorem multiplicity104_fortyeight_96 : multiplicity 2 (96 : ℕ) = 5 := by
  rw [← Nat.factorization_def 96 Nat.prime_two]; exact factorization104_fortyeight_96

theorem oddPart104_fortyeight_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization104_fortyeight_3]; norm_num
theorem oddPart104_fortyeight_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization104_fortyeight_6]; norm_num
theorem totient104_fortyeight_6 : (6 : ℕ).totient = 2 := by decide
theorem totient104_fortyeight_12 : (12 : ℕ).totient = 4 := by decide

theorem d2arith_fortyeight_1_1 : d2arith 1 1 48 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_1_2 : d2arith 1 2 48 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_1_3 : d2arith 1 3 48 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_1_6 : d2arith 1 6 48 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_2_1 : d2arith 2 1 48 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_2_2 : d2arith 2 2 48 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_2_3 : d2arith 2 3 48 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_2_6 : d2arith 2 6 48 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_3_1 : d2arith 3 1 48 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_3_2 : d2arith 3 2 48 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_3_3 : d2arith 3 3 48 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_3_6 : d2arith 3 6 48 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_6_1 : d2arith 6 1 48 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_6_2 : d2arith 6 2 48 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_6_3 : d2arith 6 3 48 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fortyeight_6_6 : d2arith 6 6 48 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fortyeight_neg_221184, disc104_fortyeight_neg_110592, disc104_fortyeight_neg_384, disc104_fortyeight_neg_96, disc104_fortyeight_neg_48, disc104_fortyeight_48, disc104_fortyeight_96, disc104_fortyeight_384, disc104_fortyeight_110592, disc104_fortyeight_221184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fortyeight_6, multiplicity104_fortyeight_12, multiplicity104_fortyeight_48, multiplicity104_fortyeight_96, not_quarticArith104_fortyeight, not_quarticArith104_fortyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_fortyeight_1_1 : arithC 48 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_1_2 : arithC 48 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_1_3 : arithC 48 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_1_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_1_6 : arithC 48 1 6 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_1_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_2_1 : arithC 48 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_2_2 : arithC 48 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_2_3 : arithC 48 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_2_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_2_6 : arithC 48 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_2_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_3_1 : arithC 48 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_3_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_3_2 : arithC 48 3 2 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_3_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_3_3 : arithC 48 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_3_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_3_6 : arithC 48 3 6 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_3_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_6_1 : arithC 48 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_6_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_6_2 : arithC 48 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_6_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_6_3 : arithC 48 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_6_3, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

theorem arithC_fortyeight_6_6 : arithC 48 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fortyeight_6_6, oddPartN_one_val, oddPartN_two_val, oddPart104_fortyeight_3, oddPart104_fortyeight_6, totient_two_val, totient_four_val, totient104_fortyeight_6, totient104_fortyeight_12]

/-- The base alternating sum over `{2, 3}` at `k = 48`: exact value `5 / 18`. -/
theorem deltaSumOver_fortyeight_two_3 : deltaSumOver 48 {2, 3} = 5 / 18 := by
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
  norm_num [arithC_fortyeight_1_1, arithC_fortyeight_1_2, arithC_fortyeight_1_3, arithC_fortyeight_1_6, arithC_fortyeight_2_1, arithC_fortyeight_2_2, arithC_fortyeight_2_3, arithC_fortyeight_2_6, arithC_fortyeight_3_1, arithC_fortyeight_3_2, arithC_fortyeight_3_3, arithC_fortyeight_3_6, arithC_fortyeight_6_1, arithC_fortyeight_6_2, arithC_fortyeight_6_3, arithC_fortyeight_6_6]

theorem primeSetUpTo_fortyeight_eq : primeSetUpTo 48 = insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))) := by decide

/-- The base sum at `k = 48`, `yB = 48`: exact value `5344534232057258146444394323195319998070311 / 23393135180926529457512317949506376171520000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_fortyeight_primeSetUpTo_48 :
    deltaSumOver 48 (primeSetUpTo 48) = 5344534232057258146444394323195319998070311 / 23393135180926529457512317949506376171520000 := by
  have hP104_fortyeight_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))) : Finset ℕ) := by decide
  have hD2104_fortyeight_47 : D2InvAtPrime (48 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))) : Finset ℕ) := by decide
  have hD2104_fortyeight_43 : D2InvAtPrime (48 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))) : Finset ℕ) := by decide
  have hD2104_fortyeight_41 : D2InvAtPrime (48 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))) : Finset ℕ) := by decide
  have hD2104_fortyeight_37 : D2InvAtPrime (48 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))) : Finset ℕ) := by decide
  have hD2104_fortyeight_31 : D2InvAtPrime (48 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))) : Finset ℕ) := by decide
  have hD2104_fortyeight_29 : D2InvAtPrime (48 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))) : Finset ℕ) := by decide
  have hD2104_fortyeight_23 : D2InvAtPrime (48 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) : Finset ℕ) := by decide
  have hD2104_fortyeight_19 : D2InvAtPrime (48 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ) := by decide
  have hD2104_fortyeight_17 : D2InvAtPrime (48 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ) := by decide
  have hD2104_fortyeight_13 : D2InvAtPrime (48 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_11 : ∀ q' ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3})) : Finset ℕ) := by decide
  have hD2104_fortyeight_11 : D2InvAtPrime (48 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_7 : ∀ q' ∈ (insert 5 ({2, 3}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm104_fortyeight_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hD2104_fortyeight_7 : D2InvAtPrime (48 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fortyeight_5 : ∀ q' ∈ ({2, 3} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm104_fortyeight_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hD2104_fortyeight_5 : D2InvAtPrime (48 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_fortyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm104_fortyeight_47 hP104_fortyeight_47 hD2104_fortyeight_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm104_fortyeight_43 hP104_fortyeight_43 hD2104_fortyeight_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm104_fortyeight_41 hP104_fortyeight_41 hD2104_fortyeight_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm104_fortyeight_37 hP104_fortyeight_37 hD2104_fortyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm104_fortyeight_31 hP104_fortyeight_31 hD2104_fortyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm104_fortyeight_29 hP104_fortyeight_29 hD2104_fortyeight_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm104_fortyeight_23 hP104_fortyeight_23 hD2104_fortyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm104_fortyeight_19 hP104_fortyeight_19 hD2104_fortyeight_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm104_fortyeight_17 hP104_fortyeight_17 hD2104_fortyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm104_fortyeight_13 hP104_fortyeight_13 hD2104_fortyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm104_fortyeight_11 hP104_fortyeight_11 hD2104_fortyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm104_fortyeight_7 hP104_fortyeight_7 hD2104_fortyeight_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm104_fortyeight_5 hP104_fortyeight_5 hD2104_fortyeight_5, deltaSumOver_fortyeight_two_3]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 48`** (`yB = 48`, value `5344534232057258146444394323195319998070311 / 23393135180926529457512317949506376171520000 > 0`). -/
theorem deltaBasePosFour_fortyeight : DeltaBasePosFour (48 : ℤ) := by
  refine ⟨48, by norm_num, ?_⟩
  rw [deltaSumOver_fortyeight_primeSetUpTo_48]
  norm_num

/-- `padicValRat 3 (48 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_fortyeight : padicValRat 3 (48 : ℚ) = 1 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (48 : ℚ) = 2 ^ 4 * 3 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 48` discharged** (witness prime `3`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_fortyeight : HrAll (48 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_fortyeight⟩

/-- **Master-route corollary at `k = 48`: `(A 48).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 48`, `AbcConjecture`, and `HTADFour 48`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_fortyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (48 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (48 : ℤ)) :
    (A (48 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨24, by norm_num⟩ hrAll_fortyeight deltaBasePosFour_fortyeight hU habc hhtad

/-! ## k = 50 (witness prime 5, base primes {2, 5}) -/
theorem sqfInt104_fifty_base_1 : sqfInt (1 : ℤ) = 1 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simp)

theorem sqfInt104_fifty_base_2 : sqfInt (2 : ℤ) = 2 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 2).squarefree)

theorem sqfInt104_fifty_self : sqfInt (50 : ℤ) = 2 := by
  rw [show (50 : ℤ) = (2 : ℤ) * (5 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fifty_base_2]

theorem sqfInt104_fifty_four : sqfInt (200 : ℤ) = 2 := by
  rw [show (200 : ℤ) = (50 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt104_fifty_self]

theorem sqfInt104_fifty_50 : sqfInt (50 : ℤ) = 2 := by
  rw [show (50 : ℤ) = (2 : ℤ) * (5 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fifty_base_2]

theorem sqfInt104_fifty_neg_50 : sqfInt (-50 : ℤ) = -2 := by
  rw [show (-50 : ℤ) = -(50 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fifty_50]

theorem sqfInt104_fifty_100 : sqfInt (100 : ℤ) = 1 := by
  rw [show (100 : ℤ) = (1 : ℤ) * (10 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fifty_base_1]

theorem sqfInt104_fifty_neg_100 : sqfInt (-100 : ℤ) = -1 := by
  rw [show (-100 : ℤ) = -(100 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fifty_100]

theorem sqfInt104_fifty_1600 : sqfInt (1600 : ℤ) = 1 := by
  rw [show (1600 : ℤ) = (1 : ℤ) * (40 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fifty_base_1]

theorem sqfInt104_fifty_neg_1600 : sqfInt (-1600 : ℤ) = -1 := by
  rw [show (-1600 : ℤ) = -(1600 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fifty_1600]

theorem sqfInt104_fifty_312500000 : sqfInt (312500000 : ℤ) = 2 := by
  rw [show (312500000 : ℤ) = (2 : ℤ) * (12500 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fifty_base_2]

theorem sqfInt104_fifty_neg_312500000 : sqfInt (-312500000 : ℤ) = -2 := by
  rw [show (-312500000 : ℤ) = -(312500000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fifty_312500000]

theorem sqfInt104_fifty_625000000 : sqfInt (625000000 : ℤ) = 1 := by
  rw [show (625000000 : ℤ) = (1 : ℤ) * (25000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fifty_base_1]

theorem sqfInt104_fifty_neg_625000000 : sqfInt (-625000000 : ℤ) = -1 := by
  rw [show (-625000000 : ℤ) = -(625000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fifty_625000000]

theorem disc104_fifty_50 : (quadDisc (sqfInt (50 : ℤ))).natAbs = 8 := by
  rw [sqfInt104_fifty_50]; norm_num [quadDisc]
theorem disc104_fifty_neg_50 : (quadDisc (sqfInt (-50 : ℤ))).natAbs = 8 := by
  rw [sqfInt104_fifty_neg_50]; norm_num [quadDisc]

theorem disc104_fifty_100 : (quadDisc (sqfInt (100 : ℤ))).natAbs = 1 := by
  rw [sqfInt104_fifty_100]; norm_num [quadDisc]
theorem disc104_fifty_neg_100 : (quadDisc (sqfInt (-100 : ℤ))).natAbs = 4 := by
  rw [sqfInt104_fifty_neg_100]; norm_num [quadDisc]

theorem disc104_fifty_1600 : (quadDisc (sqfInt (1600 : ℤ))).natAbs = 1 := by
  rw [sqfInt104_fifty_1600]; norm_num [quadDisc]
theorem disc104_fifty_neg_1600 : (quadDisc (sqfInt (-1600 : ℤ))).natAbs = 4 := by
  rw [sqfInt104_fifty_neg_1600]; norm_num [quadDisc]

theorem disc104_fifty_312500000 : (quadDisc (sqfInt (312500000 : ℤ))).natAbs = 8 := by
  rw [sqfInt104_fifty_312500000]; norm_num [quadDisc]
theorem disc104_fifty_neg_312500000 : (quadDisc (sqfInt (-312500000 : ℤ))).natAbs = 8 := by
  rw [sqfInt104_fifty_neg_312500000]; norm_num [quadDisc]

theorem disc104_fifty_625000000 : (quadDisc (sqfInt (625000000 : ℤ))).natAbs = 1 := by
  rw [sqfInt104_fifty_625000000]; norm_num [quadDisc]
theorem disc104_fifty_neg_625000000 : (quadDisc (sqfInt (-625000000 : ℤ))).natAbs = 4 := by
  rw [sqfInt104_fifty_neg_625000000]; norm_num [quadDisc]

theorem not_quarticArith104_fifty (l : ℕ) : ¬ quarticArith l (50 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fifty_self] at h <;> norm_num at h

theorem not_quarticArith104_fifty_four (l : ℕ) : ¬ quarticArith l (200 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fifty_four] at h <;> norm_num at h

theorem factorization104_fifty_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization104_fifty_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization104_fifty_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization104_fifty_50 : (50 : ℕ).factorization 2 = 1 := by
  rw [show (50 : ℕ) = 2 * 25 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 25) by norm_num)]

theorem factorization104_fifty_100 : (100 : ℕ).factorization 2 = 2 := by
  rw [show (100 : ℕ) = 2 ^ 2 * 25 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 25) by norm_num)]

theorem multiplicity104_fifty_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization104_fifty_10

theorem multiplicity104_fifty_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization104_fifty_20

theorem multiplicity104_fifty_50 : multiplicity 2 (50 : ℕ) = 1 := by
  rw [← Nat.factorization_def 50 Nat.prime_two]; exact factorization104_fifty_50

theorem multiplicity104_fifty_100 : multiplicity 2 (100 : ℕ) = 2 := by
  rw [← Nat.factorization_def 100 Nat.prime_two]; exact factorization104_fifty_100

theorem oddPart104_fifty_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization104_fifty_5]; norm_num
theorem oddPart104_fifty_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization104_fifty_10]; norm_num
theorem totient104_fifty_10 : (10 : ℕ).totient = 4 := by decide
theorem totient104_fifty_20 : (20 : ℕ).totient = 8 := by decide

theorem d2arith_fifty_1_1 : d2arith 1 1 50 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_1_2 : d2arith 1 2 50 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_1_5 : d2arith 1 5 50 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_1_10 : d2arith 1 10 50 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_2_1 : d2arith 2 1 50 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_2_2 : d2arith 2 2 50 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_2_5 : d2arith 2 5 50 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_2_10 : d2arith 2 10 50 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_5_1 : d2arith 5 1 50 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_5_2 : d2arith 5 2 50 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_5_5 : d2arith 5 5 50 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_5_10 : d2arith 5 10 50 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_10_1 : d2arith 10 1 50 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_10_2 : d2arith 10 2 50 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_10_5 : d2arith 10 5 50 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fifty_10_10 : d2arith 10 10 50 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fifty_neg_625000000, disc104_fifty_neg_312500000, disc104_fifty_neg_1600, disc104_fifty_neg_100, disc104_fifty_neg_50, disc104_fifty_50, disc104_fifty_100, disc104_fifty_1600, disc104_fifty_312500000, disc104_fifty_625000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fifty_10, multiplicity104_fifty_20, multiplicity104_fifty_50, multiplicity104_fifty_100, not_quarticArith104_fifty, not_quarticArith104_fifty_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_fifty_1_1 : arithC 50 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_1_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_1_2 : arithC 50 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_1_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_1_5 : arithC 50 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_1_5, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_1_10 : arithC 50 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_1_10, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_2_1 : arithC 50 2 1 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_2_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_2_2 : arithC 50 2 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_2_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_2_5 : arithC 50 2 5 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_2_5, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_2_10 : arithC 50 2 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_2_10, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_5_1 : arithC 50 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_5_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_5_2 : arithC 50 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_5_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_5_5 : arithC 50 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_5_5, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_5_10 : arithC 50 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_5_10, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_10_1 : arithC 50 10 1 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_10_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_10_2 : arithC 50 10 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_10_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_10_5 : arithC 50 10 5 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_10_5, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

theorem arithC_fifty_10_10 : arithC 50 10 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fifty_10_10, oddPartN_one_val, oddPartN_two_val, oddPart104_fifty_5, oddPart104_fifty_10, totient_two_val, totient_four_val, totient104_fifty_10, totient104_fifty_20]

/-- The base alternating sum over `{2, 5}` at `k = 50`: exact value `91 / 400`. -/
theorem deltaSumOver_fifty_two_5 : deltaSumOver 50 {2, 5} = 91 / 400 := by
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
  norm_num [arithC_fifty_1_1, arithC_fifty_1_2, arithC_fifty_1_5, arithC_fifty_1_10, arithC_fifty_2_1, arithC_fifty_2_2, arithC_fifty_2_5, arithC_fifty_2_10, arithC_fifty_5_1, arithC_fifty_5_2, arithC_fifty_5_5, arithC_fifty_5_10, arithC_fifty_10_1, arithC_fifty_10_2, arithC_fifty_10_5, arithC_fifty_10_10]

theorem primeSetUpTo_fifty_eq : primeSetUpTo 50 = insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))) := by decide

/-- The base sum at `k = 50`, `yB = 50`: exact value `69478945016744355903777126201539159974914043 / 467862703618530589150246358990127523430400000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_fifty_primeSetUpTo_50 :
    deltaSumOver 50 (primeSetUpTo 50) = 69478945016744355903777126201539159974914043 / 467862703618530589150246358990127523430400000 := by
  have hP104_fifty_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))) : Finset ℕ) := by decide
  have hD2104_fifty_47 : D2InvAtPrime (50 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))) : Finset ℕ) := by decide
  have hD2104_fifty_43 : D2InvAtPrime (50 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))) : Finset ℕ) := by decide
  have hD2104_fifty_41 : D2InvAtPrime (50 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))) : Finset ℕ) := by decide
  have hD2104_fifty_37 : D2InvAtPrime (50 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))) : Finset ℕ) := by decide
  have hD2104_fifty_31 : D2InvAtPrime (50 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))) : Finset ℕ) := by decide
  have hD2104_fifty_29 : D2InvAtPrime (50 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))) : Finset ℕ) := by decide
  have hD2104_fifty_23 : D2InvAtPrime (50 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))) : Finset ℕ) := by decide
  have hD2104_fifty_19 : D2InvAtPrime (50 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))) : Finset ℕ) := by decide
  have hD2104_fifty_17 : D2InvAtPrime (50 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 3 ({2, 5}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 3 ({2, 5}))) : Finset ℕ) := by decide
  have hD2104_fifty_13 : D2InvAtPrime (50 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_11 : ∀ q' ∈ (insert 7 (insert 3 ({2, 5})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_11 : (11 : ℕ) ∉ (insert 7 (insert 3 ({2, 5})) : Finset ℕ) := by decide
  have hD2104_fifty_11 : D2InvAtPrime (50 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_7 : ∀ q' ∈ (insert 3 ({2, 5}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm104_fifty_7 : (7 : ℕ) ∉ (insert 3 ({2, 5}) : Finset ℕ) := by decide
  have hD2104_fifty_7 : D2InvAtPrime (50 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fifty_3 : ∀ q' ∈ ({2, 5} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm104_fifty_3 : (3 : ℕ) ∉ ({2, 5} : Finset ℕ) := by decide
  have hD2104_fifty_3 : D2InvAtPrime (50 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_fifty_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm104_fifty_47 hP104_fifty_47 hD2104_fifty_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm104_fifty_43 hP104_fifty_43 hD2104_fifty_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm104_fifty_41 hP104_fifty_41 hD2104_fifty_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm104_fifty_37 hP104_fifty_37 hD2104_fifty_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm104_fifty_31 hP104_fifty_31 hD2104_fifty_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm104_fifty_29 hP104_fifty_29 hD2104_fifty_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm104_fifty_23 hP104_fifty_23 hD2104_fifty_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm104_fifty_19 hP104_fifty_19 hD2104_fifty_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm104_fifty_17 hP104_fifty_17 hD2104_fifty_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm104_fifty_13 hP104_fifty_13 hD2104_fifty_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm104_fifty_11 hP104_fifty_11 hD2104_fifty_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm104_fifty_7 hP104_fifty_7 hD2104_fifty_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm104_fifty_3 hP104_fifty_3 hD2104_fifty_3, deltaSumOver_fifty_two_5]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 50`** (`yB = 50`, value `69478945016744355903777126201539159974914043 / 467862703618530589150246358990127523430400000 > 0`). -/
theorem deltaBasePosFour_fifty : DeltaBasePosFour (50 : ℤ) := by
  refine ⟨50, by norm_num, ?_⟩
  rw [deltaSumOver_fifty_primeSetUpTo_50]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 5 (50 : ℚ) = 2`, witness prime `5` for `HrAll`. -/
theorem padicValRat_5_fifty : padicValRat 5 (50 : ℚ) = 2 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : padicValRat 5 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 2) by norm_num)]
  have hrval : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  rw [show (50 : ℚ) = 2 * 5 ^ 2 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 50` discharged** (witness prime `5`, valuation `2`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_fifty : HrAll (50 : ℤ) :=
  HrAll_of_val_mem ⟨5, by norm_num, by norm_num, Or.inr padicValRat_5_fifty⟩

/-- **Master-route corollary at `k = 50`: `(A 50).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 50`, `AbcConjecture`, and `HTADFour 50`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_fifty_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (50 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (50 : ℤ)) :
    (A (50 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨25, by norm_num⟩ hrAll_fifty deltaBasePosFour_fifty hU habc hhtad

/-! ## k = 52 (witness prime 13, base primes {2, 13}) -/
theorem squarefree104_fiftytwo_nat_26 : Squarefree (26 : ℕ) := by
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

theorem sqfInt104_fiftytwo_base_13 : sqfInt (13 : ℤ) = 13 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 13).squarefree)

theorem sqfInt104_fiftytwo_base_26 : sqfInt (26 : ℤ) = 26 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree104_fiftytwo_nat_26)

theorem sqfInt104_fiftytwo_self : sqfInt (52 : ℤ) = 13 := by
  rw [show (52 : ℤ) = (13 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fiftytwo_base_13]

theorem sqfInt104_fiftytwo_four : sqfInt (208 : ℤ) = 13 := by
  rw [show (208 : ℤ) = (52 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt104_fiftytwo_self]

theorem sqfInt104_fiftytwo_52 : sqfInt (52 : ℤ) = 13 := by
  rw [show (52 : ℤ) = (13 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fiftytwo_base_13]

theorem sqfInt104_fiftytwo_neg_52 : sqfInt (-52 : ℤ) = -13 := by
  rw [show (-52 : ℤ) = -(52 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fiftytwo_52]

theorem sqfInt104_fiftytwo_104 : sqfInt (104 : ℤ) = 26 := by
  rw [show (104 : ℤ) = (26 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fiftytwo_base_26]

theorem sqfInt104_fiftytwo_neg_104 : sqfInt (-104 : ℤ) = -26 := by
  rw [show (-104 : ℤ) = -(104 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fiftytwo_104]

theorem sqfInt104_fiftytwo_425984 : sqfInt (425984 : ℤ) = 26 := by
  rw [show (425984 : ℤ) = (26 : ℤ) * (128 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fiftytwo_base_26]

theorem sqfInt104_fiftytwo_neg_425984 : sqfInt (-425984 : ℤ) = -26 := by
  rw [show (-425984 : ℤ) = -(425984 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fiftytwo_425984]

theorem sqfInt104_fiftytwo_20325604337285010030592 : sqfInt (20325604337285010030592 : ℤ) = 13 := by
  rw [show (20325604337285010030592 : ℤ) = (13 : ℤ) * (39541219328 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fiftytwo_base_13]

theorem sqfInt104_fiftytwo_neg_20325604337285010030592 : sqfInt (-20325604337285010030592 : ℤ) = -13 := by
  rw [show (-20325604337285010030592 : ℤ) = -(20325604337285010030592 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fiftytwo_20325604337285010030592]

theorem sqfInt104_fiftytwo_40651208674570020061184 : sqfInt (40651208674570020061184 : ℤ) = 26 := by
  rw [show (40651208674570020061184 : ℤ) = (26 : ℤ) * (39541219328 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt104_fiftytwo_base_26]

theorem sqfInt104_fiftytwo_neg_40651208674570020061184 : sqfInt (-40651208674570020061184 : ℤ) = -26 := by
  rw [show (-40651208674570020061184 : ℤ) = -(40651208674570020061184 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt104_fiftytwo_40651208674570020061184]

theorem disc104_fiftytwo_52 : (quadDisc (sqfInt (52 : ℤ))).natAbs = 13 := by
  rw [sqfInt104_fiftytwo_52]; norm_num [quadDisc]
theorem disc104_fiftytwo_neg_52 : (quadDisc (sqfInt (-52 : ℤ))).natAbs = 52 := by
  rw [sqfInt104_fiftytwo_neg_52]; norm_num [quadDisc]

theorem disc104_fiftytwo_104 : (quadDisc (sqfInt (104 : ℤ))).natAbs = 104 := by
  rw [sqfInt104_fiftytwo_104]; norm_num [quadDisc]
theorem disc104_fiftytwo_neg_104 : (quadDisc (sqfInt (-104 : ℤ))).natAbs = 104 := by
  rw [sqfInt104_fiftytwo_neg_104]; norm_num [quadDisc]

theorem disc104_fiftytwo_425984 : (quadDisc (sqfInt (425984 : ℤ))).natAbs = 104 := by
  rw [sqfInt104_fiftytwo_425984]; norm_num [quadDisc]
theorem disc104_fiftytwo_neg_425984 : (quadDisc (sqfInt (-425984 : ℤ))).natAbs = 104 := by
  rw [sqfInt104_fiftytwo_neg_425984]; norm_num [quadDisc]

theorem disc104_fiftytwo_20325604337285010030592 : (quadDisc (sqfInt (20325604337285010030592 : ℤ))).natAbs = 13 := by
  rw [sqfInt104_fiftytwo_20325604337285010030592]; norm_num [quadDisc]
theorem disc104_fiftytwo_neg_20325604337285010030592 : (quadDisc (sqfInt (-20325604337285010030592 : ℤ))).natAbs = 52 := by
  rw [sqfInt104_fiftytwo_neg_20325604337285010030592]; norm_num [quadDisc]

theorem disc104_fiftytwo_40651208674570020061184 : (quadDisc (sqfInt (40651208674570020061184 : ℤ))).natAbs = 104 := by
  rw [sqfInt104_fiftytwo_40651208674570020061184]; norm_num [quadDisc]
theorem disc104_fiftytwo_neg_40651208674570020061184 : (quadDisc (sqfInt (-40651208674570020061184 : ℤ))).natAbs = 104 := by
  rw [sqfInt104_fiftytwo_neg_40651208674570020061184]; norm_num [quadDisc]

theorem not_quarticArith104_fiftytwo (l : ℕ) : ¬ quarticArith l (52 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fiftytwo_self] at h <;> norm_num at h

theorem not_quarticArith104_fiftytwo_four (l : ℕ) : ¬ quarticArith l (208 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt104_fiftytwo_four] at h <;> norm_num at h

theorem factorization104_fiftytwo_13 : (13 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization104_fiftytwo_26 : (26 : ℕ).factorization 2 = 1 := by
  rw [show (26 : ℕ) = 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]

theorem factorization104_fiftytwo_52 : (52 : ℕ).factorization 2 = 2 := by
  rw [show (52 : ℕ) = 2 ^ 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]

theorem factorization104_fiftytwo_104 : (104 : ℕ).factorization 2 = 3 := by
  rw [show (104 : ℕ) = 2 ^ 3 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]

theorem multiplicity104_fiftytwo_26 : multiplicity 2 (26 : ℕ) = 1 := by
  rw [← Nat.factorization_def 26 Nat.prime_two]; exact factorization104_fiftytwo_26

theorem multiplicity104_fiftytwo_52 : multiplicity 2 (52 : ℕ) = 2 := by
  rw [← Nat.factorization_def 52 Nat.prime_two]; exact factorization104_fiftytwo_52

theorem multiplicity104_fiftytwo_104 : multiplicity 2 (104 : ℕ) = 3 := by
  rw [← Nat.factorization_def 104 Nat.prime_two]; exact factorization104_fiftytwo_104

theorem oddPart104_fiftytwo_13 : oddPartN 13 = 13 := by
  unfold oddPartN; rw [factorization104_fiftytwo_13]; norm_num
theorem oddPart104_fiftytwo_26 : oddPartN 26 = 13 := by
  unfold oddPartN; rw [factorization104_fiftytwo_26]; norm_num
theorem totient104_fiftytwo_26 : (26 : ℕ).totient = 12 := by decide
theorem totient104_fiftytwo_52 : (52 : ℕ).totient = 24 := by decide

theorem d2arith_fiftytwo_1_1 : d2arith 1 1 52 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_1_2 : d2arith 1 2 52 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_1_13 : d2arith 1 13 52 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_1_26 : d2arith 1 26 52 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_2_1 : d2arith 2 1 52 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_2_2 : d2arith 2 2 52 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_2_13 : d2arith 2 13 52 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_2_26 : d2arith 2 26 52 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_13_1 : d2arith 13 1 52 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_13_2 : d2arith 13 2 52 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_13_13 : d2arith 13 13 52 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_13_26 : d2arith 13 26 52 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_26_1 : d2arith 26 1 52 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_26_2 : d2arith 26 2 52 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_26_13 : d2arith 26 13 52 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftytwo_26_26 : d2arith 26 26 52 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc104_fiftytwo_neg_40651208674570020061184, disc104_fiftytwo_neg_20325604337285010030592, disc104_fiftytwo_neg_425984, disc104_fiftytwo_neg_104, disc104_fiftytwo_neg_52, disc104_fiftytwo_52, disc104_fiftytwo_104, disc104_fiftytwo_425984, disc104_fiftytwo_20325604337285010030592, disc104_fiftytwo_40651208674570020061184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity104_fiftytwo_26, multiplicity104_fiftytwo_52, multiplicity104_fiftytwo_104, not_quarticArith104_fiftytwo, not_quarticArith104_fiftytwo_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_fiftytwo_1_1 : arithC 52 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_1_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_1_2 : arithC 52 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_1_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_1_13 : arithC 52 1 13 = 1 / 156 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_1_13, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_1_26 : arithC 52 1 26 = 1 / 624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_1_26, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_2_1 : arithC 52 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_2_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_2_2 : arithC 52 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_2_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_2_13 : arithC 52 2 13 = 1 / 624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_2_13, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_2_26 : arithC 52 2 26 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_2_26, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_13_1 : arithC 52 13 1 = 1 / 156 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_13_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_13_2 : arithC 52 13 2 = 1 / 624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_13_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_13_13 : arithC 52 13 13 = 1 / 2028 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_13_13, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_13_26 : arithC 52 13 26 = 1 / 8112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_13_26, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_26_1 : arithC 52 26 1 = 1 / 624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_26_1, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_26_2 : arithC 52 26 2 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_26_2, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_26_13 : arithC 52 26 13 = 1 / 8112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_26_13, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

theorem arithC_fiftytwo_26_26 : arithC 52 26 26 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftytwo_26_26, oddPartN_one_val, oddPartN_two_val, oddPart104_fiftytwo_13, oddPart104_fiftytwo_26, totient_two_val, totient_four_val, totient104_fiftytwo_26, totient104_fiftytwo_52]

/-- The base alternating sum over `{2, 13}` at `k = 52`: exact value `4945 / 16224`. -/
theorem deltaSumOver_fiftytwo_two_13 : deltaSumOver 52 {2, 13} = 4945 / 16224 := by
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
  norm_num [arithC_fiftytwo_1_1, arithC_fiftytwo_1_2, arithC_fiftytwo_1_13, arithC_fiftytwo_1_26, arithC_fiftytwo_2_1, arithC_fiftytwo_2_2, arithC_fiftytwo_2_13, arithC_fiftytwo_2_26, arithC_fiftytwo_13_1, arithC_fiftytwo_13_2, arithC_fiftytwo_13_13, arithC_fiftytwo_13_26, arithC_fiftytwo_26_1, arithC_fiftytwo_26_2, arithC_fiftytwo_26_13, arithC_fiftytwo_26_26]

theorem primeSetUpTo_fiftytwo_eq : primeSetUpTo 52 = insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))) := by decide

/-- The base sum at `k = 52`, `yB = 52`: exact value `34687441346352648978420931703214757850681 / 189226573758758580040544533464156733440000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_fiftytwo_primeSetUpTo_52 :
    deltaSumOver 52 (primeSetUpTo 52) = 34687441346352648978420931703214757850681 / 189226573758758580040544533464156733440000 := by
  have hP104_fiftytwo_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))) : Finset ℕ) := by decide
  have hD2104_fiftytwo_47 : D2InvAtPrime (52 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))) : Finset ℕ) := by decide
  have hD2104_fiftytwo_43 : D2InvAtPrime (52 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))) : Finset ℕ) := by decide
  have hD2104_fiftytwo_41 : D2InvAtPrime (52 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))) : Finset ℕ) := by decide
  have hD2104_fiftytwo_37 : D2InvAtPrime (52 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))) : Finset ℕ) := by decide
  have hD2104_fiftytwo_31 : D2InvAtPrime (52 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))) : Finset ℕ) := by decide
  have hD2104_fiftytwo_29 : D2InvAtPrime (52 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))) : Finset ℕ) := by decide
  have hD2104_fiftytwo_23 : D2InvAtPrime (52 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_19 : ∀ q' ∈ (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_19 : (19 : ℕ) ∉ (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))) : Finset ℕ) := by decide
  have hD2104_fiftytwo_19 : D2InvAtPrime (52 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_17 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_17 : (17 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))) : Finset ℕ) := by decide
  have hD2104_fiftytwo_17 : D2InvAtPrime (52 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 13}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 13}))) : Finset ℕ) := by decide
  have hD2104_fiftytwo_11 : D2InvAtPrime (52 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 13})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 13})) : Finset ℕ) := by decide
  have hD2104_fiftytwo_7 : D2InvAtPrime (52 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_5 : ∀ q' ∈ (insert 3 ({2, 13}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm104_fiftytwo_5 : (5 : ℕ) ∉ (insert 3 ({2, 13}) : Finset ℕ) := by decide
  have hD2104_fiftytwo_5 : D2InvAtPrime (52 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP104_fiftytwo_3 : ∀ q' ∈ ({2, 13} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm104_fiftytwo_3 : (3 : ℕ) ∉ ({2, 13} : Finset ℕ) := by decide
  have hD2104_fiftytwo_3 : D2InvAtPrime (52 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_fiftytwo_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm104_fiftytwo_47 hP104_fiftytwo_47 hD2104_fiftytwo_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm104_fiftytwo_43 hP104_fiftytwo_43 hD2104_fiftytwo_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm104_fiftytwo_41 hP104_fiftytwo_41 hD2104_fiftytwo_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm104_fiftytwo_37 hP104_fiftytwo_37 hD2104_fiftytwo_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm104_fiftytwo_31 hP104_fiftytwo_31 hD2104_fiftytwo_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm104_fiftytwo_29 hP104_fiftytwo_29 hD2104_fiftytwo_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm104_fiftytwo_23 hP104_fiftytwo_23 hD2104_fiftytwo_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm104_fiftytwo_19 hP104_fiftytwo_19 hD2104_fiftytwo_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm104_fiftytwo_17 hP104_fiftytwo_17 hD2104_fiftytwo_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm104_fiftytwo_11 hP104_fiftytwo_11 hD2104_fiftytwo_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm104_fiftytwo_7 hP104_fiftytwo_7 hD2104_fiftytwo_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm104_fiftytwo_5 hP104_fiftytwo_5 hD2104_fiftytwo_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm104_fiftytwo_3 hP104_fiftytwo_3 hD2104_fiftytwo_3, deltaSumOver_fiftytwo_two_13]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 52`** (`yB = 52`, value `34687441346352648978420931703214757850681 / 189226573758758580040544533464156733440000 > 0`). -/
theorem deltaBasePosFour_fiftytwo : DeltaBasePosFour (52 : ℤ) := by
  refine ⟨52, by norm_num, ?_⟩
  rw [deltaSumOver_fiftytwo_primeSetUpTo_52]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 13 (52 : ℚ) = 1`, witness prime `13` for `HrAll`. -/
theorem padicValRat_13_fiftytwo : padicValRat 13 (52 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h2 : padicValRat 13 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 13)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (13 ∣ 2) by norm_num)]
  have hrval : padicValRat 13 (13 : ℚ) = 1 := by
    have h := padicValRat.self (p := 13) (by norm_num : (1 : ℕ) < 13)
    simpa using h
  rw [show (52 : ℚ) = 2 ^ 2 * 13 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 52` discharged** (witness prime `13`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_fiftytwo : HrAll (52 : ℤ) :=
  HrAll_of_val_mem ⟨13, by norm_num, by norm_num, Or.inl padicValRat_13_fiftytwo⟩

/-- **Master-route corollary at `k = 52`: `(A 52).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 52`, `AbcConjecture`, and `HTADFour 52`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_fiftytwo_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (52 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (52 : ℤ)) :
    (A (52 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨26, by norm_num⟩ hrAll_fiftytwo deltaBasePosFour_fiftytwo hU habc hhtad

end ProofGen.Erdos479
