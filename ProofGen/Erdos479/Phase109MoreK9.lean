module

public import ProofGen.Erdos479.Phase108MoreK8
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 109 — Master corollaries at `k = 104, 106, -34, 102, 110`

This file extends the Phase 108 master corollaries to the five values
`k ∈ {104, 106, -34, 102, 110}` by exact replication of the
Phase 102-108 template (Phase 75/82 finite-check machinery,
Phase 73 `d2arith`, Phase 76/82 `sqfInt`/`quadDisc` values).  For each
`k` it discharges unconditionally:

- `HrAll k` via an odd prime witness `r₀` with
  `padicValRat r₀ (k : ℚ) = 1` (`r₀ = 13, 53, 17, 3, 5`
  respectively for `k = 104, 106, -34, 102, 110`), using Phase 82's
  generic criterion `HrAll_of_val_mem`;
- `DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational
  values of `deltaSumOver k (primeSetUpTo yB)` recorded in the
  `deltaSumOver_<k>_primeSetUpTo_<yB>` theorems: primes `∤ k` are
  factored out by Phase 75's `deltaSumOver_insert_prime` (with
  `d2InvAtPrime_of_not_dvd`), leaving the base alternating sum over
  `{2} ∪ {odd p ∣ k}`, whose `arithC` terms are evaluated from the
  `d2arith` values.  Every `quarticArith` condition is false:
  `sqfInt k = sqfInt (4k) ∉ {±1}` (`sqfInt = 26, 106, -34, 102, 110`
  respectively).

`k = 108` is absent: `HrAll 108` is *false* (108 = 2²·3³, so
`padicValRat 3 108 = 3` and every other odd prime has valuation `0`;
the odd prime `q = 3` divides both `3` and `0`, so no witness prime
satisfies Phase 75's `HrAll` at `q = 3`).

The `d2arith`/`arithC` numeral values below were cross-checked
against a Python mirror of the Phase 73/75 definitions before
generation; the mirror reproduces the known base sums exactly
(`k = 12 → 5/18`, `k = 60 → 289/1440` over `{2, 3, 5}`,
`k = 90 → 377/1800` over `{2, 3, 5}`, `k = -30 → 587/2880` over
`{2, 3, 5}`, and the Phase 108 full `primeSetUpTo` sums at
`k = 92, 96, -30`), and the `padicValRat` valuations and `sqfInt`
values were verified by direct factorization (`104 = 2^3·13`,
`106 = 2·53`, `-34 = -2·17`, `102 = 2·3·17`, `110 = 2·5·11`).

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

/-! ## k = 104 (witness prime 13, base primes {2, 13}) -/
theorem squarefree109_hundredfour_nat_26 : Squarefree (26 : ℕ) := by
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

theorem sqfInt109_hundredfour_base_13 : sqfInt (13 : ℤ) = 13 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 13).squarefree)
theorem sqfInt109_hundredfour_base_26 : sqfInt (26 : ℤ) = 26 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree109_hundredfour_nat_26)
theorem sqfInt109_hundredfour_self : sqfInt (104 : ℤ) = 26 := by
  rw [show (104 : ℤ) = (26 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredfour_base_26]
theorem sqfInt109_hundredfour_four : sqfInt (416 : ℤ) = 26 := by
  rw [show (416 : ℤ) = (104 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt109_hundredfour_self]
theorem sqfInt109_hundredfour_104 : sqfInt (104 : ℤ) = 26 := by
  rw [show (104 : ℤ) = (26 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredfour_base_26]
theorem sqfInt109_hundredfour_neg_104 : sqfInt (-104 : ℤ) = -26 := by
  rw [show (-104 : ℤ) = -(104 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredfour_104]
theorem sqfInt109_hundredfour_208 : sqfInt (208 : ℤ) = 13 := by
  rw [show (208 : ℤ) = (13 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredfour_base_13]
theorem sqfInt109_hundredfour_neg_208 : sqfInt (-208 : ℤ) = -13 := by
  rw [show (-208 : ℤ) = -(208 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredfour_208]
theorem sqfInt109_hundredfour_851968 : sqfInt (851968 : ℤ) = 13 := by
  rw [show (851968 : ℤ) = (13 : ℤ) * (256 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredfour_base_13]
theorem sqfInt109_hundredfour_neg_851968 : sqfInt (-851968 : ℤ) = -13 := by
  rw [show (-851968 : ℤ) = -(851968 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredfour_851968]
theorem sqfInt109_hundredfour_166507350731038802170609664 : sqfInt (166507350731038802170609664 : ℤ) = 26 := by
  rw [show (166507350731038802170609664 : ℤ) = (26 : ℤ) * (2530638036992 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredfour_base_26]
theorem sqfInt109_hundredfour_neg_166507350731038802170609664 : sqfInt (-166507350731038802170609664 : ℤ) = -26 := by
  rw [show (-166507350731038802170609664 : ℤ) = -(166507350731038802170609664 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredfour_166507350731038802170609664]
theorem sqfInt109_hundredfour_333014701462077604341219328 : sqfInt (333014701462077604341219328 : ℤ) = 13 := by
  rw [show (333014701462077604341219328 : ℤ) = (13 : ℤ) * (5061276073984 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredfour_base_13]
theorem sqfInt109_hundredfour_neg_333014701462077604341219328 : sqfInt (-333014701462077604341219328 : ℤ) = -13 := by
  rw [show (-333014701462077604341219328 : ℤ) = -(333014701462077604341219328 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredfour_333014701462077604341219328]

theorem disc109_hundredfour_104 : (quadDisc (sqfInt (104 : ℤ))).natAbs = 104 := by
  rw [sqfInt109_hundredfour_104]; norm_num [quadDisc]
theorem disc109_hundredfour_208 : (quadDisc (sqfInt (208 : ℤ))).natAbs = 13 := by
  rw [sqfInt109_hundredfour_208]; norm_num [quadDisc]
theorem disc109_hundredfour_851968 : (quadDisc (sqfInt (851968 : ℤ))).natAbs = 13 := by
  rw [sqfInt109_hundredfour_851968]; norm_num [quadDisc]
theorem disc109_hundredfour_166507350731038802170609664 : (quadDisc (sqfInt (166507350731038802170609664 : ℤ))).natAbs = 104 := by
  rw [sqfInt109_hundredfour_166507350731038802170609664]; norm_num [quadDisc]
theorem disc109_hundredfour_333014701462077604341219328 : (quadDisc (sqfInt (333014701462077604341219328 : ℤ))).natAbs = 13 := by
  rw [sqfInt109_hundredfour_333014701462077604341219328]; norm_num [quadDisc]
theorem disc109_hundredfour_neg_104 : (quadDisc (sqfInt (-104 : ℤ))).natAbs = 104 := by
  rw [sqfInt109_hundredfour_neg_104]; norm_num [quadDisc]
theorem disc109_hundredfour_neg_208 : (quadDisc (sqfInt (-208 : ℤ))).natAbs = 52 := by
  rw [sqfInt109_hundredfour_neg_208]; norm_num [quadDisc]
theorem disc109_hundredfour_neg_851968 : (quadDisc (sqfInt (-851968 : ℤ))).natAbs = 52 := by
  rw [sqfInt109_hundredfour_neg_851968]; norm_num [quadDisc]
theorem disc109_hundredfour_neg_166507350731038802170609664 : (quadDisc (sqfInt (-166507350731038802170609664 : ℤ))).natAbs = 104 := by
  rw [sqfInt109_hundredfour_neg_166507350731038802170609664]; norm_num [quadDisc]
theorem disc109_hundredfour_neg_333014701462077604341219328 : (quadDisc (sqfInt (-333014701462077604341219328 : ℤ))).natAbs = 52 := by
  rw [sqfInt109_hundredfour_neg_333014701462077604341219328]; norm_num [quadDisc]

theorem not_quarticArith109_hundredfour (l : ℕ) : ¬ quarticArith l (104 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt109_hundredfour_self] at h <;> norm_num at h

theorem not_quarticArith109_hundredfour_four (l : ℕ) : ¬ quarticArith l (416 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt109_hundredfour_four] at h <;> norm_num at h

theorem factorization109_hundredfour_13 : (13 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization109_hundredfour_26 : (26 : ℕ).factorization 2 = 1 := by
  rw [show (26 : ℕ) = 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]
theorem factorization109_hundredfour_52 : (52 : ℕ).factorization 2 = 2 := by
  rw [show (52 : ℕ) = 2 ^ 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]
theorem factorization109_hundredfour_104 : (104 : ℕ).factorization 2 = 3 := by
  rw [show (104 : ℕ) = 2 ^ 3 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]
theorem factorization109_hundredfour_208 : (208 : ℕ).factorization 2 = 4 := by
  rw [show (208 : ℕ) = 2 ^ 4 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]

theorem multiplicity109_hundredfour_26 : multiplicity 2 (26 : ℕ) = 1 := by
  rw [← Nat.factorization_def 26 Nat.prime_two]; exact factorization109_hundredfour_26
theorem multiplicity109_hundredfour_52 : multiplicity 2 (52 : ℕ) = 2 := by
  rw [← Nat.factorization_def 52 Nat.prime_two]; exact factorization109_hundredfour_52
theorem multiplicity109_hundredfour_104 : multiplicity 2 (104 : ℕ) = 3 := by
  rw [← Nat.factorization_def 104 Nat.prime_two]; exact factorization109_hundredfour_104
theorem multiplicity109_hundredfour_208 : multiplicity 2 (208 : ℕ) = 4 := by
  rw [← Nat.factorization_def 208 Nat.prime_two]; exact factorization109_hundredfour_208
theorem oddPart109_hundredfour_13 : oddPartN 13 = 13 := by
  unfold oddPartN; rw [factorization109_hundredfour_13]; norm_num
theorem oddPart109_hundredfour_26 : oddPartN 26 = 13 := by
  unfold oddPartN; rw [factorization109_hundredfour_26]; norm_num
theorem totient109_hundredfour_26 : (26 : ℕ).totient = 12 := by decide
theorem totient109_hundredfour_52 : (52 : ℕ).totient = 24 := by decide

theorem d2arith_hundredfour_1_1 : d2arith 1 1 (104) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_1_2 : d2arith 1 2 (104) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_1_13 : d2arith 1 13 (104) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_1_26 : d2arith 1 26 (104) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_2_1 : d2arith 2 1 (104) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_2_2 : d2arith 2 2 (104) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_2_13 : d2arith 2 13 (104) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_2_26 : d2arith 2 26 (104) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_13_1 : d2arith 13 1 (104) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_13_2 : d2arith 13 2 (104) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_13_13 : d2arith 13 13 (104) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_13_26 : d2arith 13 26 (104) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_26_1 : d2arith 26 1 (104) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_26_2 : d2arith 26 2 (104) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_26_13 : d2arith 26 13 (104) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfour_26_26 : d2arith 26 26 (104) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredfour_104, disc109_hundredfour_208, disc109_hundredfour_851968, disc109_hundredfour_166507350731038802170609664, disc109_hundredfour_333014701462077604341219328, disc109_hundredfour_neg_104, disc109_hundredfour_neg_208, disc109_hundredfour_neg_851968, disc109_hundredfour_neg_166507350731038802170609664, disc109_hundredfour_neg_333014701462077604341219328, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredfour_26, multiplicity109_hundredfour_52, multiplicity109_hundredfour_104, multiplicity109_hundredfour_208, not_quarticArith109_hundredfour, not_quarticArith109_hundredfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredfour_1_1 : arithC (104) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_1_2 : arithC (104) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_1_13 : arithC (104) 1 13 = 1 / 312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_1_13, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_1_26 : arithC (104) 1 26 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_1_26, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_2_1 : arithC (104) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_2_2 : arithC (104) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_2_13 : arithC (104) 2 13 = 1 / 624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_2_13, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_2_26 : arithC (104) 2 26 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_2_26, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_13_1 : arithC (104) 13 1 = 1 / 312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_13_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_13_2 : arithC (104) 13 2 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_13_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_13_13 : arithC (104) 13 13 = 1 / 4056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_13_13, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_13_26 : arithC (104) 13 26 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_13_26, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_26_1 : arithC (104) 26 1 = 1 / 624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_26_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_26_2 : arithC (104) 26 2 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_26_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_26_13 : arithC (104) 26 13 = 1 / 8112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_26_13, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]
theorem arithC_hundredfour_26_26 : arithC (104) 26 26 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfour_26_26, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredfour_13, oddPart109_hundredfour_26, totient_two_val, totient_four_val, totient109_hundredfour_26, totient109_hundredfour_52]

/-- The base alternating sum over `{2, 13}` at `k = 104`: exact value `1255 / 4056`. -/
theorem deltaSumOver_hundredfour_2_13 : deltaSumOver (104) {2, 13} = 1255 / 4056 := by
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
  norm_num [arithC_hundredfour_1_1, arithC_hundredfour_1_2, arithC_hundredfour_1_13, arithC_hundredfour_1_26, arithC_hundredfour_2_1, arithC_hundredfour_2_2, arithC_hundredfour_2_13, arithC_hundredfour_2_26, arithC_hundredfour_13_1, arithC_hundredfour_13_2, arithC_hundredfour_13_13, arithC_hundredfour_13_26, arithC_hundredfour_26_1, arithC_hundredfour_26_2, arithC_hundredfour_26_13, arithC_hundredfour_26_26]

theorem primeSetUpTo_hundredfour_eq : primeSetUpTo 104 = insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 104`, `yB = 104`: exact value `704024419445674876040331609229841832840811593653109147268060905130683810562606639088461888003601 / 3800408664509992473309070651192658568096946265301007209228894575783155562061008243943014400000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredfour_primeSetUpTo_104 :
    deltaSumOver (104) (primeSetUpTo 104) = 704024419445674876040331609229841832840811593653109147268060905130683810562606639088461888003601 / 3800408664509992473309070651192658568096946265301007209228894575783155562061008243943014400000000 := by
  have hP109_hundredfour_103 : ∀ q' ∈ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_103 : (103 : ℕ) ∉ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_103 : D2InvAtPrime (104 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_101 : ∀ q' ∈ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_101 : (101 : ℕ) ∉ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_101 : D2InvAtPrime (104 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_97 : D2InvAtPrime (104 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_89 : D2InvAtPrime (104 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_83 : D2InvAtPrime (104 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_79 : D2InvAtPrime (104 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_73 : D2InvAtPrime (104 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_71 : D2InvAtPrime (104 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_67 : D2InvAtPrime (104 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_61 : D2InvAtPrime (104 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_59 : D2InvAtPrime (104 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_53 : D2InvAtPrime (104 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_47 : D2InvAtPrime (104 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_43 : D2InvAtPrime (104 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_41 : D2InvAtPrime (104 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_37 : D2InvAtPrime (104 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_31 : D2InvAtPrime (104 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_29 : D2InvAtPrime (104 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_23 : D2InvAtPrime (104 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_19 : ∀ q' ∈ (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_19 : (19 : ℕ) ∉ (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))) : Finset ℕ) := by decide
  have hD2109_hundredfour_19 : D2InvAtPrime (104 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_17 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_17 : (17 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))) : Finset ℕ) := by decide
  have hD2109_hundredfour_17 : D2InvAtPrime (104 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 13}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 13}))) : Finset ℕ) := by decide
  have hD2109_hundredfour_11 : D2InvAtPrime (104 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 13})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 13})) : Finset ℕ) := by decide
  have hD2109_hundredfour_7 : D2InvAtPrime (104 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_5 : ∀ q' ∈ (insert 3 ({2, 13}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm109_hundredfour_5 : (5 : ℕ) ∉ (insert 3 ({2, 13}) : Finset ℕ) := by decide
  have hD2109_hundredfour_5 : D2InvAtPrime (104 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredfour_3 : ∀ q' ∈ ({2, 13} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm109_hundredfour_3 : (3 : ℕ) ∉ ({2, 13} : Finset ℕ) := by decide
  have hD2109_hundredfour_3 : D2InvAtPrime (104 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm109_hundredfour_103 hP109_hundredfour_103 hD2109_hundredfour_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm109_hundredfour_101 hP109_hundredfour_101 hD2109_hundredfour_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm109_hundredfour_97 hP109_hundredfour_97 hD2109_hundredfour_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm109_hundredfour_89 hP109_hundredfour_89 hD2109_hundredfour_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm109_hundredfour_83 hP109_hundredfour_83 hD2109_hundredfour_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm109_hundredfour_79 hP109_hundredfour_79 hD2109_hundredfour_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm109_hundredfour_73 hP109_hundredfour_73 hD2109_hundredfour_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm109_hundredfour_71 hP109_hundredfour_71 hD2109_hundredfour_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm109_hundredfour_67 hP109_hundredfour_67 hD2109_hundredfour_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm109_hundredfour_61 hP109_hundredfour_61 hD2109_hundredfour_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm109_hundredfour_59 hP109_hundredfour_59 hD2109_hundredfour_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm109_hundredfour_53 hP109_hundredfour_53 hD2109_hundredfour_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm109_hundredfour_47 hP109_hundredfour_47 hD2109_hundredfour_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm109_hundredfour_43 hP109_hundredfour_43 hD2109_hundredfour_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm109_hundredfour_41 hP109_hundredfour_41 hD2109_hundredfour_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm109_hundredfour_37 hP109_hundredfour_37 hD2109_hundredfour_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm109_hundredfour_31 hP109_hundredfour_31 hD2109_hundredfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm109_hundredfour_29 hP109_hundredfour_29 hD2109_hundredfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm109_hundredfour_23 hP109_hundredfour_23 hD2109_hundredfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm109_hundredfour_19 hP109_hundredfour_19 hD2109_hundredfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm109_hundredfour_17 hP109_hundredfour_17 hD2109_hundredfour_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm109_hundredfour_11 hP109_hundredfour_11 hD2109_hundredfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm109_hundredfour_7 hP109_hundredfour_7 hD2109_hundredfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm109_hundredfour_5 hP109_hundredfour_5 hD2109_hundredfour_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm109_hundredfour_3 hP109_hundredfour_3 hD2109_hundredfour_3, deltaSumOver_hundredfour_2_13]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 104`** (`yB = 104`, value `704024419445674876040331609229841832840811593653109147268060905130683810562606639088461888003601 / 3800408664509992473309070651192658568096946265301007209228894575783155562061008243943014400000000 > 0`). -/
theorem deltaBasePosFour_hundredfour : DeltaBasePosFour (104 : ℤ) := by
  refine ⟨104, by norm_num, ?_⟩
  rw [deltaSumOver_hundredfour_primeSetUpTo_104]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 13 (104 : ℚ) = 1`, witness prime `13` for `HrAll`. -/
theorem padicValRat_13_hundredfour : padicValRat 13 (104 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h2 : padicValRat 13 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 13)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (13 ∣ 2) by norm_num)]
  have hrval : padicValRat 13 (13 : ℚ) = 1 := by
    have h := padicValRat.self (p := 13) (by norm_num : (1 : ℕ) < 13)
    simpa using h
  rw [show (104 : ℚ) = (2 ^ 3) * 13 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 104` discharged** (witness prime 13, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredfour : HrAll (104 : ℤ) :=
  HrAll_of_val_mem ⟨13, by norm_num, by norm_num, Or.inl padicValRat_13_hundredfour⟩

/-- **Master-route corollary at `k = 104`: `(A 104).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 104`, `AbcConjecture`, and `HTADFour 104`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (104 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (104 : ℤ)) :
    (A (104 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨52, by norm_num⟩ hrAll_hundredfour deltaBasePosFour_hundredfour hU habc hhtad

/-! ## k = 106 (witness prime 53, base primes {2, 53}) -/
theorem squarefree109_hundredsix_nat_106 : Squarefree (106 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 106 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 11 := by
    by_contra h
    have hb : 11 ≤ x := by omega
    have hbb : 11 * 11 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt109_hundredsix_base_53 : sqfInt (53 : ℤ) = 53 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 53).squarefree)
theorem sqfInt109_hundredsix_base_106 : sqfInt (106 : ℤ) = 106 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree109_hundredsix_nat_106)
theorem sqfInt109_hundredsix_self : sqfInt (106 : ℤ) = 106 := sqfInt109_hundredsix_base_106
theorem sqfInt109_hundredsix_four : sqfInt (424 : ℤ) = 106 := by
  rw [show (424 : ℤ) = (106 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt109_hundredsix_self]
theorem sqfInt109_hundredsix_106 : sqfInt (106 : ℤ) = 106 := sqfInt109_hundredsix_base_106
theorem sqfInt109_hundredsix_neg_106 : sqfInt (-106 : ℤ) = -106 := by
  rw [show (-106 : ℤ) = -(106 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredsix_106]
theorem sqfInt109_hundredsix_212 : sqfInt (212 : ℤ) = 53 := by
  rw [show (212 : ℤ) = (53 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredsix_base_53]
theorem sqfInt109_hundredsix_neg_212 : sqfInt (-212 : ℤ) = -53 := by
  rw [show (-212 : ℤ) = -(212 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredsix_212]
theorem sqfInt109_hundredsix_954763121002545152 : sqfInt (954763121002545152 : ℤ) = 53 := by
  rw [show (954763121002545152 : ℤ) = (53 : ℤ) * (134217728 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredsix_base_53]
theorem sqfInt109_hundredsix_neg_954763121002545152 : sqfInt (-954763121002545152 : ℤ) = -53 := by
  rw [show (-954763121002545152 : ℤ) = -(954763121002545152 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredsix_954763121002545152]
theorem sqfInt109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : sqfInt (219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : ℤ) = 106 := by
  rw [show (219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : ℤ) = (106 : ℤ) * (45493829629280918649510295477477883207043693313785856 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredsix_base_106]
theorem sqfInt109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : sqfInt (-219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : ℤ) = -106 := by
  rw [show (-219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : ℤ) = -(219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016]
theorem sqfInt109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : sqfInt (438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : ℤ) = 53 := by
  rw [show (438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : ℤ) = (53 : ℤ) * (90987659258561837299020590954955766414087386627571712 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredsix_base_53]
theorem sqfInt109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : sqfInt (-438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : ℤ) = -53 := by
  rw [show (-438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : ℤ) = -(438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032]

theorem disc109_hundredsix_106 : (quadDisc (sqfInt (106 : ℤ))).natAbs = 424 := by
  rw [sqfInt109_hundredsix_106]; norm_num [quadDisc]
theorem disc109_hundredsix_212 : (quadDisc (sqfInt (212 : ℤ))).natAbs = 53 := by
  rw [sqfInt109_hundredsix_212]; norm_num [quadDisc]
theorem disc109_hundredsix_954763121002545152 : (quadDisc (sqfInt (954763121002545152 : ℤ))).natAbs = 53 := by
  rw [sqfInt109_hundredsix_954763121002545152]; norm_num [quadDisc]
theorem disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : (quadDisc (sqfInt (219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : ℤ))).natAbs = 424 := by
  rw [sqfInt109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016]; norm_num [quadDisc]
theorem disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : (quadDisc (sqfInt (438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : ℤ))).natAbs = 53 := by
  rw [sqfInt109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032]; norm_num [quadDisc]
theorem disc109_hundredsix_neg_106 : (quadDisc (sqfInt (-106 : ℤ))).natAbs = 424 := by
  rw [sqfInt109_hundredsix_neg_106]; norm_num [quadDisc]
theorem disc109_hundredsix_neg_212 : (quadDisc (sqfInt (-212 : ℤ))).natAbs = 212 := by
  rw [sqfInt109_hundredsix_neg_212]; norm_num [quadDisc]
theorem disc109_hundredsix_neg_954763121002545152 : (quadDisc (sqfInt (-954763121002545152 : ℤ))).natAbs = 212 := by
  rw [sqfInt109_hundredsix_neg_954763121002545152]; norm_num [quadDisc]
theorem disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : (quadDisc (sqfInt (-219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016 : ℤ))).natAbs = 424 := by
  rw [sqfInt109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016]; norm_num [quadDisc]
theorem disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : (quadDisc (sqfInt (-438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032 : ℤ))).natAbs = 212 := by
  rw [sqfInt109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032]; norm_num [quadDisc]

theorem not_quarticArith109_hundredsix (l : ℕ) : ¬ quarticArith l (106 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt109_hundredsix_self] at h <;> norm_num at h

theorem not_quarticArith109_hundredsix_four (l : ℕ) : ¬ quarticArith l (424 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt109_hundredsix_four] at h <;> norm_num at h

theorem factorization109_hundredsix_53 : (53 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization109_hundredsix_106 : (106 : ℕ).factorization 2 = 1 := by
  rw [show (106 : ℕ) = 2 * 53 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 53) by norm_num)]
theorem factorization109_hundredsix_212 : (212 : ℕ).factorization 2 = 2 := by
  rw [show (212 : ℕ) = 2 ^ 2 * 53 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 53) by norm_num)]

theorem multiplicity109_hundredsix_106 : multiplicity 2 (106 : ℕ) = 1 := by
  rw [← Nat.factorization_def 106 Nat.prime_two]; exact factorization109_hundredsix_106
theorem multiplicity109_hundredsix_212 : multiplicity 2 (212 : ℕ) = 2 := by
  rw [← Nat.factorization_def 212 Nat.prime_two]; exact factorization109_hundredsix_212
theorem oddPart109_hundredsix_53 : oddPartN 53 = 53 := by
  unfold oddPartN; rw [factorization109_hundredsix_53]; norm_num
theorem oddPart109_hundredsix_106 : oddPartN 106 = 53 := by
  unfold oddPartN; rw [factorization109_hundredsix_106]; norm_num
theorem totient109_hundredsix_106 : (106 : ℕ).totient = 52 := by decide
theorem totient109_hundredsix_212 : (212 : ℕ).totient = 104 := by decide

theorem d2arith_hundredsix_1_1 : d2arith 1 1 (106) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_1_2 : d2arith 1 2 (106) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_1_53 : d2arith 1 53 (106) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_1_106 : d2arith 1 106 (106) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_2_1 : d2arith 2 1 (106) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_2_2 : d2arith 2 2 (106) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_2_53 : d2arith 2 53 (106) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_2_106 : d2arith 2 106 (106) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_53_1 : d2arith 53 1 (106) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_53_2 : d2arith 53 2 (106) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_53_53 : d2arith 53 53 (106) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_53_106 : d2arith 53 106 (106) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_106_1 : d2arith 106 1 (106) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_106_2 : d2arith 106 2 (106) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_106_53 : d2arith 106 53 (106) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsix_106_106 : d2arith 106 106 (106) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredsix_106, disc109_hundredsix_212, disc109_hundredsix_954763121002545152, disc109_hundredsix_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, disc109_hundredsix_neg_106, disc109_hundredsix_neg_212, disc109_hundredsix_neg_954763121002545152, disc109_hundredsix_neg_219386984639832071248205556128061666302954722966170410715869575238347347647223630250623257167041819119190016, disc109_hundredsix_neg_438773969279664142496411112256123332605909445932340821431739150476694695294447260501246514334083638238380032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredsix_106, multiplicity109_hundredsix_212, not_quarticArith109_hundredsix, not_quarticArith109_hundredsix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredsix_1_1 : arithC (106) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_1_2 : arithC (106) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_1_53 : arithC (106) 1 53 = 1 / 5512 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_1_53, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_1_106 : arithC (106) 1 106 = 1 / 22048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_1_106, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_2_1 : arithC (106) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_2_2 : arithC (106) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_2_53 : arithC (106) 2 53 = 1 / 11024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_2_53, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_2_106 : arithC (106) 2 106 = 1 / 22048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_2_106, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_53_1 : arithC (106) 53 1 = 1 / 5512 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_53_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_53_2 : arithC (106) 53 2 = 1 / 22048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_53_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_53_53 : arithC (106) 53 53 = 1 / 292136 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_53_53, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_53_106 : arithC (106) 53 106 = 1 / 1168544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_53_106, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_106_1 : arithC (106) 106 1 = 1 / 11024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_106_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_106_2 : arithC (106) 106 2 = 1 / 22048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_106_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_106_53 : arithC (106) 106 53 = 1 / 584272 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_106_53, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]
theorem arithC_hundredsix_106_106 : arithC (106) 106 106 = 1 / 1168544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsix_106_106, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredsix_53, oddPart109_hundredsix_106, totient_two_val, totient_four_val, totient109_hundredsix_106, totient109_hundredsix_212]

/-- The base alternating sum over `{2, 53}` at `k = 106`: exact value `11405 / 36517`. -/
theorem deltaSumOver_hundredsix_2_53 : deltaSumOver (106) {2, 53} = 11405 / 36517 := by
  have hpow : ({2, 53} : Finset ℕ).powerset = {∅, {2}, {53}, {2, 53}} := by decide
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
  norm_num [arithC_hundredsix_1_1, arithC_hundredsix_1_2, arithC_hundredsix_1_53, arithC_hundredsix_1_106, arithC_hundredsix_2_1, arithC_hundredsix_2_2, arithC_hundredsix_2_53, arithC_hundredsix_2_106, arithC_hundredsix_53_1, arithC_hundredsix_53_2, arithC_hundredsix_53_53, arithC_hundredsix_53_106, arithC_hundredsix_106_1, arithC_hundredsix_106_2, arithC_hundredsix_106_53, arithC_hundredsix_106_106]

theorem primeSetUpTo_hundredsix_eq : primeSetUpTo 106 = insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 106`, `yB = 106`: exact value `87796550979162228272845786970804347242666452200033669934626755134391800189670165136071172044611 / 475051083063749059163633831399082321012118283162625901153611821972894445257626030492876800000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredsix_primeSetUpTo_106 :
    deltaSumOver (106) (primeSetUpTo 106) = 87796550979162228272845786970804347242666452200033669934626755134391800189670165136071172044611 / 475051083063749059163633831399082321012118283162625901153611821972894445257626030492876800000000 := by
  have hP109_hundredsix_103 : ∀ q' ∈ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_103 : (103 : ℕ) ∉ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_103 : D2InvAtPrime (106 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_101 : ∀ q' ∈ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_101 : (101 : ℕ) ∉ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_101 : D2InvAtPrime (106 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_97 : D2InvAtPrime (106 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_89 : D2InvAtPrime (106 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_83 : D2InvAtPrime (106 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_79 : D2InvAtPrime (106 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_73 : D2InvAtPrime (106 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_71 : D2InvAtPrime (106 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_67 : D2InvAtPrime (106 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_61 : ∀ q' ∈ (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_61 : (61 : ℕ) ∉ (insert 59 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_61 : D2InvAtPrime (106 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_59 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_59 : (59 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_59 : D2InvAtPrime (106 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_47 : D2InvAtPrime (106 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_43 : D2InvAtPrime (106 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_41 : D2InvAtPrime (106 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_37 : D2InvAtPrime (106 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_31 : D2InvAtPrime (106 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_29 : D2InvAtPrime (106 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_23 : D2InvAtPrime (106 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_19 : D2InvAtPrime (106 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53}))))) : Finset ℕ) := by decide
  have hD2109_hundredsix_17 : D2InvAtPrime (106 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 53})))) : Finset ℕ) := by decide
  have hD2109_hundredsix_13 : D2InvAtPrime (106 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 53}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 53}))) : Finset ℕ) := by decide
  have hD2109_hundredsix_11 : D2InvAtPrime (106 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 53})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 53})) : Finset ℕ) := by decide
  have hD2109_hundredsix_7 : D2InvAtPrime (106 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_5 : ∀ q' ∈ (insert 3 ({2, 53}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm109_hundredsix_5 : (5 : ℕ) ∉ (insert 3 ({2, 53}) : Finset ℕ) := by decide
  have hD2109_hundredsix_5 : D2InvAtPrime (106 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredsix_3 : ∀ q' ∈ ({2, 53} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm109_hundredsix_3 : (3 : ℕ) ∉ ({2, 53} : Finset ℕ) := by decide
  have hD2109_hundredsix_3 : D2InvAtPrime (106 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredsix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm109_hundredsix_103 hP109_hundredsix_103 hD2109_hundredsix_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm109_hundredsix_101 hP109_hundredsix_101 hD2109_hundredsix_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm109_hundredsix_97 hP109_hundredsix_97 hD2109_hundredsix_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm109_hundredsix_89 hP109_hundredsix_89 hD2109_hundredsix_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm109_hundredsix_83 hP109_hundredsix_83 hD2109_hundredsix_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm109_hundredsix_79 hP109_hundredsix_79 hD2109_hundredsix_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm109_hundredsix_73 hP109_hundredsix_73 hD2109_hundredsix_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm109_hundredsix_71 hP109_hundredsix_71 hD2109_hundredsix_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm109_hundredsix_67 hP109_hundredsix_67 hD2109_hundredsix_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm109_hundredsix_61 hP109_hundredsix_61 hD2109_hundredsix_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm109_hundredsix_59 hP109_hundredsix_59 hD2109_hundredsix_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm109_hundredsix_47 hP109_hundredsix_47 hD2109_hundredsix_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm109_hundredsix_43 hP109_hundredsix_43 hD2109_hundredsix_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm109_hundredsix_41 hP109_hundredsix_41 hD2109_hundredsix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm109_hundredsix_37 hP109_hundredsix_37 hD2109_hundredsix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm109_hundredsix_31 hP109_hundredsix_31 hD2109_hundredsix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm109_hundredsix_29 hP109_hundredsix_29 hD2109_hundredsix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm109_hundredsix_23 hP109_hundredsix_23 hD2109_hundredsix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm109_hundredsix_19 hP109_hundredsix_19 hD2109_hundredsix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm109_hundredsix_17 hP109_hundredsix_17 hD2109_hundredsix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm109_hundredsix_13 hP109_hundredsix_13 hD2109_hundredsix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm109_hundredsix_11 hP109_hundredsix_11 hD2109_hundredsix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm109_hundredsix_7 hP109_hundredsix_7 hD2109_hundredsix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm109_hundredsix_5 hP109_hundredsix_5 hD2109_hundredsix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm109_hundredsix_3 hP109_hundredsix_3 hD2109_hundredsix_3, deltaSumOver_hundredsix_2_53]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 106`** (`yB = 106`, value `87796550979162228272845786970804347242666452200033669934626755134391800189670165136071172044611 / 475051083063749059163633831399082321012118283162625901153611821972894445257626030492876800000000 > 0`). -/
theorem deltaBasePosFour_hundredsix : DeltaBasePosFour (106 : ℤ) := by
  refine ⟨106, by norm_num, ?_⟩
  rw [deltaSumOver_hundredsix_primeSetUpTo_106]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 53 (106 : ℚ) = 1`, witness prime `53` for `HrAll`. -/
theorem padicValRat_53_hundredsix : padicValRat 53 (106 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  have h2 : padicValRat 53 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 53)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (53 ∣ 2) by norm_num)]
  have hrval : padicValRat 53 (53 : ℚ) = 1 := by
    have h := padicValRat.self (p := 53) (by norm_num : (1 : ℕ) < 53)
    simpa using h
  rw [show (106 : ℚ) = 2 * 53 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 106` discharged** (witness prime 53, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredsix : HrAll (106 : ℤ) :=
  HrAll_of_val_mem ⟨53, by norm_num, by norm_num, Or.inl padicValRat_53_hundredsix⟩

/-- **Master-route corollary at `k = 106`: `(A 106).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 106`, `AbcConjecture`, and `HTADFour 106`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredsix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (106 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (106 : ℤ)) :
    (A (106 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨53, by norm_num⟩ hrAll_hundredsix deltaBasePosFour_hundredsix hU habc hhtad

/-! ## k = -34 (witness prime 17, base primes {2, 17}) -/
theorem squarefree109_neg_thirtyfour_nat_34 : Squarefree (34 : ℕ) := by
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

theorem sqfInt109_neg_thirtyfour_base_17 : sqfInt (17 : ℤ) = 17 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 17).squarefree)
theorem sqfInt109_neg_thirtyfour_base_34 : sqfInt (34 : ℤ) = 34 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree109_neg_thirtyfour_nat_34)
theorem sqfInt109_neg_thirtyfour_self : sqfInt (-34 : ℤ) = -34 := by
  rw [show (-34 : ℤ) = -(34 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_neg_thirtyfour_base_34]
theorem sqfInt109_neg_thirtyfour_four : sqfInt (-136 : ℤ) = -34 := by
  rw [show (-136 : ℤ) = (-34 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt109_neg_thirtyfour_self]
theorem sqfInt109_neg_thirtyfour_34 : sqfInt (34 : ℤ) = 34 := sqfInt109_neg_thirtyfour_base_34
theorem sqfInt109_neg_thirtyfour_neg_34 : sqfInt (-34 : ℤ) = -34 := by
  rw [show (-34 : ℤ) = -(34 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_neg_thirtyfour_34]
theorem sqfInt109_neg_thirtyfour_68 : sqfInt (68 : ℤ) = 17 := by
  rw [show (68 : ℤ) = (17 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_neg_thirtyfour_base_17]
theorem sqfInt109_neg_thirtyfour_neg_68 : sqfInt (-68 : ℤ) = -17 := by
  rw [show (-68 : ℤ) = -(68 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_neg_thirtyfour_68]
theorem sqfInt109_neg_thirtyfour_4456448 : sqfInt (4456448 : ℤ) = 17 := by
  rw [show (4456448 : ℤ) = (17 : ℤ) * (512 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_neg_thirtyfour_base_17]
theorem sqfInt109_neg_thirtyfour_neg_4456448 : sqfInt (-4456448 : ℤ) = -17 := by
  rw [show (-4456448 : ℤ) = -(4456448 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_neg_thirtyfour_4456448]
theorem sqfInt109_neg_thirtyfour_108428035605965932354207744 : sqfInt (108428035605965932354207744 : ℤ) = 34 := by
  rw [show (108428035605965932354207744 : ℤ) = (34 : ℤ) * (1785793904896 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_neg_thirtyfour_base_34]
theorem sqfInt109_neg_thirtyfour_neg_108428035605965932354207744 : sqfInt (-108428035605965932354207744 : ℤ) = -34 := by
  rw [show (-108428035605965932354207744 : ℤ) = -(108428035605965932354207744 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_neg_thirtyfour_108428035605965932354207744]
theorem sqfInt109_neg_thirtyfour_216856071211931864708415488 : sqfInt (216856071211931864708415488 : ℤ) = 17 := by
  rw [show (216856071211931864708415488 : ℤ) = (17 : ℤ) * (3571587809792 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_neg_thirtyfour_base_17]
theorem sqfInt109_neg_thirtyfour_neg_216856071211931864708415488 : sqfInt (-216856071211931864708415488 : ℤ) = -17 := by
  rw [show (-216856071211931864708415488 : ℤ) = -(216856071211931864708415488 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_neg_thirtyfour_216856071211931864708415488]

theorem disc109_neg_thirtyfour_34 : (quadDisc (sqfInt (34 : ℤ))).natAbs = 136 := by
  rw [sqfInt109_neg_thirtyfour_34]; norm_num [quadDisc]
theorem disc109_neg_thirtyfour_68 : (quadDisc (sqfInt (68 : ℤ))).natAbs = 17 := by
  rw [sqfInt109_neg_thirtyfour_68]; norm_num [quadDisc]
theorem disc109_neg_thirtyfour_4456448 : (quadDisc (sqfInt (4456448 : ℤ))).natAbs = 17 := by
  rw [sqfInt109_neg_thirtyfour_4456448]; norm_num [quadDisc]
theorem disc109_neg_thirtyfour_108428035605965932354207744 : (quadDisc (sqfInt (108428035605965932354207744 : ℤ))).natAbs = 136 := by
  rw [sqfInt109_neg_thirtyfour_108428035605965932354207744]; norm_num [quadDisc]
theorem disc109_neg_thirtyfour_216856071211931864708415488 : (quadDisc (sqfInt (216856071211931864708415488 : ℤ))).natAbs = 17 := by
  rw [sqfInt109_neg_thirtyfour_216856071211931864708415488]; norm_num [quadDisc]
theorem disc109_neg_thirtyfour_neg_34 : (quadDisc (sqfInt (-34 : ℤ))).natAbs = 136 := by
  rw [sqfInt109_neg_thirtyfour_neg_34]; norm_num [quadDisc]
theorem disc109_neg_thirtyfour_neg_68 : (quadDisc (sqfInt (-68 : ℤ))).natAbs = 68 := by
  rw [sqfInt109_neg_thirtyfour_neg_68]; norm_num [quadDisc]
theorem disc109_neg_thirtyfour_neg_4456448 : (quadDisc (sqfInt (-4456448 : ℤ))).natAbs = 68 := by
  rw [sqfInt109_neg_thirtyfour_neg_4456448]; norm_num [quadDisc]
theorem disc109_neg_thirtyfour_neg_108428035605965932354207744 : (quadDisc (sqfInt (-108428035605965932354207744 : ℤ))).natAbs = 136 := by
  rw [sqfInt109_neg_thirtyfour_neg_108428035605965932354207744]; norm_num [quadDisc]
theorem disc109_neg_thirtyfour_neg_216856071211931864708415488 : (quadDisc (sqfInt (-216856071211931864708415488 : ℤ))).natAbs = 68 := by
  rw [sqfInt109_neg_thirtyfour_neg_216856071211931864708415488]; norm_num [quadDisc]

theorem not_quarticArith109_neg_thirtyfour (l : ℕ) : ¬ quarticArith l (-34 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt109_neg_thirtyfour_self] at h <;> norm_num at h

theorem not_quarticArith109_neg_thirtyfour_four (l : ℕ) : ¬ quarticArith l (-136 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt109_neg_thirtyfour_four] at h <;> norm_num at h

theorem factorization109_neg_thirtyfour_17 : (17 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization109_neg_thirtyfour_34 : (34 : ℕ).factorization 2 = 1 := by
  rw [show (34 : ℕ) = 2 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]
theorem factorization109_neg_thirtyfour_68 : (68 : ℕ).factorization 2 = 2 := by
  rw [show (68 : ℕ) = 2 ^ 2 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]

theorem multiplicity109_neg_thirtyfour_34 : multiplicity 2 (34 : ℕ) = 1 := by
  rw [← Nat.factorization_def 34 Nat.prime_two]; exact factorization109_neg_thirtyfour_34
theorem multiplicity109_neg_thirtyfour_68 : multiplicity 2 (68 : ℕ) = 2 := by
  rw [← Nat.factorization_def 68 Nat.prime_two]; exact factorization109_neg_thirtyfour_68
theorem oddPart109_neg_thirtyfour_17 : oddPartN 17 = 17 := by
  unfold oddPartN; rw [factorization109_neg_thirtyfour_17]; norm_num
theorem oddPart109_neg_thirtyfour_34 : oddPartN 34 = 17 := by
  unfold oddPartN; rw [factorization109_neg_thirtyfour_34]; norm_num
theorem totient109_neg_thirtyfour_34 : (34 : ℕ).totient = 16 := by decide
theorem totient109_neg_thirtyfour_68 : (68 : ℕ).totient = 32 := by decide

theorem d2arith_neg_thirtyfour_1_1 : d2arith 1 1 (-34) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_1_2 : d2arith 1 2 (-34) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_1_17 : d2arith 1 17 (-34) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_1_34 : d2arith 1 34 (-34) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_2_1 : d2arith 2 1 (-34) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_2_2 : d2arith 2 2 (-34) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_2_17 : d2arith 2 17 (-34) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_2_34 : d2arith 2 34 (-34) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_17_1 : d2arith 17 1 (-34) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_17_2 : d2arith 17 2 (-34) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_17_17 : d2arith 17 17 (-34) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_17_34 : d2arith 17 34 (-34) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_34_1 : d2arith 34 1 (-34) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_34_2 : d2arith 34 2 (-34) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_34_17 : d2arith 34 17 (-34) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyfour_34_34 : d2arith 34 34 (-34) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_neg_thirtyfour_34, disc109_neg_thirtyfour_68, disc109_neg_thirtyfour_4456448, disc109_neg_thirtyfour_108428035605965932354207744, disc109_neg_thirtyfour_216856071211931864708415488, disc109_neg_thirtyfour_neg_34, disc109_neg_thirtyfour_neg_68, disc109_neg_thirtyfour_neg_4456448, disc109_neg_thirtyfour_neg_108428035605965932354207744, disc109_neg_thirtyfour_neg_216856071211931864708415488, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_neg_thirtyfour_34, multiplicity109_neg_thirtyfour_68, not_quarticArith109_neg_thirtyfour, not_quarticArith109_neg_thirtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_thirtyfour_1_1 : arithC (-34) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_1_2 : arithC (-34) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_1_17 : arithC (-34) 1 17 = 1 / 544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_1_17, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_1_34 : arithC (-34) 1 34 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_1_34, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_2_1 : arithC (-34) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_2_2 : arithC (-34) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_2_17 : arithC (-34) 2 17 = 1 / 1088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_2_17, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_2_34 : arithC (-34) 2 34 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_2_34, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_17_1 : arithC (-34) 17 1 = 1 / 544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_17_1, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_17_2 : arithC (-34) 17 2 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_17_2, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_17_17 : arithC (-34) 17 17 = 1 / 9248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_17_17, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_17_34 : arithC (-34) 17 34 = 1 / 36992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_17_34, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_34_1 : arithC (-34) 34 1 = 1 / 1088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_34_1, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_34_2 : arithC (-34) 34 2 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_34_2, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_34_17 : arithC (-34) 34 17 = 1 / 18496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_34_17, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]
theorem arithC_neg_thirtyfour_34_34 : arithC (-34) 34 34 = 1 / 36992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyfour_34_34, oddPartN_one_val, oddPartN_two_val, oddPart109_neg_thirtyfour_17, oddPart109_neg_thirtyfour_34, totient_two_val, totient_four_val, totient109_neg_thirtyfour_34, totient109_neg_thirtyfour_68]

/-- The base alternating sum over `{2, 17}` at `k = -34`: exact value `5747 / 18496`. -/
theorem deltaSumOver_neg_thirtyfour_2_17 : deltaSumOver (-34) {2, 17} = 5747 / 18496 := by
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
  norm_num [arithC_neg_thirtyfour_1_1, arithC_neg_thirtyfour_1_2, arithC_neg_thirtyfour_1_17, arithC_neg_thirtyfour_1_34, arithC_neg_thirtyfour_2_1, arithC_neg_thirtyfour_2_2, arithC_neg_thirtyfour_2_17, arithC_neg_thirtyfour_2_34, arithC_neg_thirtyfour_17_1, arithC_neg_thirtyfour_17_2, arithC_neg_thirtyfour_17_17, arithC_neg_thirtyfour_17_34, arithC_neg_thirtyfour_34_1, arithC_neg_thirtyfour_34_2, arithC_neg_thirtyfour_34_17, arithC_neg_thirtyfour_34_34]

theorem primeSetUpTo_neg_thirtyfour_eq : primeSetUpTo 34 = insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))) := by decide

/-- The base sum at `k = -34`, `yB = 34`: exact value `137005528090392753453532663 / 733548578898575067217920000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_thirtyfour_primeSetUpTo_34 :
    deltaSumOver (-34) (primeSetUpTo 34) = 137005528090392753453532663 / 733548578898575067217920000 := by
  have hP109_neg_thirtyfour_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_neg_thirtyfour_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))) : Finset ℕ) := by decide
  have hD2109_neg_thirtyfour_31 : D2InvAtPrime (-34 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_neg_thirtyfour_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_neg_thirtyfour_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))) : Finset ℕ) := by decide
  have hD2109_neg_thirtyfour_29 : D2InvAtPrime (-34 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_neg_thirtyfour_23 : ∀ q' ∈ (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_neg_thirtyfour_23 : (23 : ℕ) ∉ (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))) : Finset ℕ) := by decide
  have hD2109_neg_thirtyfour_23 : D2InvAtPrime (-34 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_neg_thirtyfour_19 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_neg_thirtyfour_19 : (19 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))) : Finset ℕ) := by decide
  have hD2109_neg_thirtyfour_19 : D2InvAtPrime (-34 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_neg_thirtyfour_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_neg_thirtyfour_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))) : Finset ℕ) := by decide
  have hD2109_neg_thirtyfour_13 : D2InvAtPrime (-34 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_neg_thirtyfour_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 17}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_neg_thirtyfour_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 17}))) : Finset ℕ) := by decide
  have hD2109_neg_thirtyfour_11 : D2InvAtPrime (-34 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_neg_thirtyfour_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 17})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_neg_thirtyfour_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 17})) : Finset ℕ) := by decide
  have hD2109_neg_thirtyfour_7 : D2InvAtPrime (-34 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_neg_thirtyfour_5 : ∀ q' ∈ (insert 3 ({2, 17}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm109_neg_thirtyfour_5 : (5 : ℕ) ∉ (insert 3 ({2, 17}) : Finset ℕ) := by decide
  have hD2109_neg_thirtyfour_5 : D2InvAtPrime (-34 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_neg_thirtyfour_3 : ∀ q' ∈ ({2, 17} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm109_neg_thirtyfour_3 : (3 : ℕ) ∉ ({2, 17} : Finset ℕ) := by decide
  have hD2109_neg_thirtyfour_3 : D2InvAtPrime (-34 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_thirtyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm109_neg_thirtyfour_31 hP109_neg_thirtyfour_31 hD2109_neg_thirtyfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm109_neg_thirtyfour_29 hP109_neg_thirtyfour_29 hD2109_neg_thirtyfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm109_neg_thirtyfour_23 hP109_neg_thirtyfour_23 hD2109_neg_thirtyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm109_neg_thirtyfour_19 hP109_neg_thirtyfour_19 hD2109_neg_thirtyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm109_neg_thirtyfour_13 hP109_neg_thirtyfour_13 hD2109_neg_thirtyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm109_neg_thirtyfour_11 hP109_neg_thirtyfour_11 hD2109_neg_thirtyfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm109_neg_thirtyfour_7 hP109_neg_thirtyfour_7 hD2109_neg_thirtyfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm109_neg_thirtyfour_5 hP109_neg_thirtyfour_5 hD2109_neg_thirtyfour_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm109_neg_thirtyfour_3 hP109_neg_thirtyfour_3 hD2109_neg_thirtyfour_3, deltaSumOver_neg_thirtyfour_2_17]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -34`** (`yB = 34`, value `137005528090392753453532663 / 733548578898575067217920000 > 0`). -/
theorem deltaBasePosFour_neg_thirtyfour : DeltaBasePosFour (-34 : ℤ) := by
  refine ⟨34, by norm_num, ?_⟩
  rw [deltaSumOver_neg_thirtyfour_primeSetUpTo_34]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 17 (-34 : ℚ) = 1`, witness prime `17` for `HrAll`. -/
theorem padicValRat_17_neg_thirtyfour : padicValRat 17 (-34 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h2 : padicValRat 17 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 17)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (17 ∣ 2) by norm_num)]
  have hrval : padicValRat 17 (17 : ℚ) = 1 := by
    have h := padicValRat.self (p := 17) (by norm_num : (1 : ℕ) < 17)
    simpa using h
  have hneg : padicValRat 17 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 17)]
    simp
  rw [show (-34 : ℚ) = ((-1) * 2) * 17 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), hneg, h2, hrval]
  norm_num

/-- **`HrAll -34` discharged** (witness prime 17, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_thirtyfour : HrAll (-34 : ℤ) :=
  HrAll_of_val_mem ⟨17, by norm_num, by norm_num, Or.inl padicValRat_17_neg_thirtyfour⟩

/-- **Master-route corollary at `k = -34`: `(A -34).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -34`, `AbcConjecture`, and `HTADFour -34`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_thirtyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-34 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-34 : ℤ)) :
    (A (-34 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-17, by norm_num⟩ hrAll_neg_thirtyfour deltaBasePosFour_neg_thirtyfour hU habc hhtad

/-! ## k = 102 (witness prime 3, base primes {2, 3, 17}) -/
theorem squarefree109_hundredtwo_nat_51 : Squarefree (51 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 51 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 8 := by
    by_contra h
    have hb : 8 ≤ x := by omega
    have hbb : 8 * 8 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem squarefree109_hundredtwo_nat_102 : Squarefree (102 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 102 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 11 := by
    by_contra h
    have hb : 11 ≤ x := by omega
    have hbb : 11 * 11 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt109_hundredtwo_base_51 : sqfInt (51 : ℤ) = 51 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree109_hundredtwo_nat_51)
theorem sqfInt109_hundredtwo_base_102 : sqfInt (102 : ℤ) = 102 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree109_hundredtwo_nat_102)
theorem sqfInt109_hundredtwo_self : sqfInt (102 : ℤ) = 102 := sqfInt109_hundredtwo_base_102
theorem sqfInt109_hundredtwo_four : sqfInt (408 : ℤ) = 102 := by
  rw [show (408 : ℤ) = (102 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt109_hundredtwo_self]
theorem sqfInt109_hundredtwo_102 : sqfInt (102 : ℤ) = 102 := sqfInt109_hundredtwo_base_102
theorem sqfInt109_hundredtwo_neg_102 : sqfInt (-102 : ℤ) = -102 := by
  rw [show (-102 : ℤ) = -(102 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_102]
theorem sqfInt109_hundredtwo_204 : sqfInt (204 : ℤ) = 51 := by
  rw [show (204 : ℤ) = (51 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_51]
theorem sqfInt109_hundredtwo_neg_204 : sqfInt (-204 : ℤ) = -51 := by
  rw [show (-204 : ℤ) = -(204 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_204]
theorem sqfInt109_hundredtwo_816 : sqfInt (816 : ℤ) = 51 := by
  rw [show (816 : ℤ) = (51 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_51]
theorem sqfInt109_hundredtwo_neg_816 : sqfInt (-816 : ℤ) = -51 := by
  rw [show (-816 : ℤ) = -(816 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_816]
theorem sqfInt109_hundredtwo_1061208 : sqfInt (1061208 : ℤ) = 102 := by
  rw [show (1061208 : ℤ) = (102 : ℤ) * (102 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_102]
theorem sqfInt109_hundredtwo_neg_1061208 : sqfInt (-1061208 : ℤ) = -102 := by
  rw [show (-1061208 : ℤ) = -(1061208 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_1061208]
theorem sqfInt109_hundredtwo_2122416 : sqfInt (2122416 : ℤ) = 51 := by
  rw [show (2122416 : ℤ) = (51 : ℤ) * (204 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_51]
theorem sqfInt109_hundredtwo_neg_2122416 : sqfInt (-2122416 : ℤ) = -51 := by
  rw [show (-2122416 : ℤ) = -(2122416 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_2122416]
theorem sqfInt109_hundredtwo_13369344 : sqfInt (13369344 : ℤ) = 51 := by
  rw [show (13369344 : ℤ) = (51 : ℤ) * (512 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_51]
theorem sqfInt109_hundredtwo_neg_13369344 : sqfInt (-13369344 : ℤ) = -51 := by
  rw [show (-13369344 : ℤ) = -(13369344 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_13369344]
theorem sqfInt109_hundredtwo_139094654976 : sqfInt (139094654976 : ℤ) = 51 := by
  rw [show (139094654976 : ℤ) = (51 : ℤ) * (52224 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_51]
theorem sqfInt109_hundredtwo_neg_139094654976 : sqfInt (-139094654976 : ℤ) = -51 := by
  rw [show (-139094654976 : ℤ) = -(139094654976 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_139094654976]
theorem sqfInt109_hundredtwo_229683580995895296 : sqfInt (229683580995895296 : ℤ) = 51 := by
  rw [show (229683580995895296 : ℤ) = (51 : ℤ) * (67108864 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_51]
theorem sqfInt109_hundredtwo_neg_229683580995895296 : sqfInt (-229683580995895296 : ℤ) = -51 := by
  rw [show (-229683580995895296 : ℤ) = -(229683580995895296 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_229683580995895296]
theorem sqfInt109_hundredtwo_14002414191924244276669361796022272 : sqfInt (14002414191924244276669361796022272 : ℤ) = 102 := by
  rw [show (14002414191924244276669361796022272 : ℤ) = (102 : ℤ) * (11716593810022656 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_102]
theorem sqfInt109_hundredtwo_neg_14002414191924244276669361796022272 : sqfInt (-14002414191924244276669361796022272 : ℤ) = -102 := by
  rw [show (-14002414191924244276669361796022272 : ℤ) = -(14002414191924244276669361796022272 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_14002414191924244276669361796022272]
theorem sqfInt109_hundredtwo_28004828383848488553338723592044544 : sqfInt (28004828383848488553338723592044544 : ℤ) = 51 := by
  rw [show (28004828383848488553338723592044544 : ℤ) = (51 : ℤ) * (23433187620045312 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_51]
theorem sqfInt109_hundredtwo_neg_28004828383848488553338723592044544 : sqfInt (-28004828383848488553338723592044544 : ℤ) = -51 := by
  rw [show (-28004828383848488553338723592044544 : ℤ) = -(28004828383848488553338723592044544 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_28004828383848488553338723592044544]
theorem sqfInt109_hundredtwo_112019313535393954213354894368178176 : sqfInt (112019313535393954213354894368178176 : ℤ) = 51 := by
  rw [show (112019313535393954213354894368178176 : ℤ) = (51 : ℤ) * (46866375240090624 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_51]
theorem sqfInt109_hundredtwo_neg_112019313535393954213354894368178176 : sqfInt (-112019313535393954213354894368178176 : ℤ) = -51 := by
  rw [show (-112019313535393954213354894368178176 : ℤ) = -(112019313535393954213354894368178176 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_112019313535393954213354894368178176]
theorem sqfInt109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : sqfInt (2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : ℤ) = 102 := by
  rw [show (2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : ℤ) = (102 : ℤ) * (164060599446472991176884407514257255798187000594432 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_102]
theorem sqfInt109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : sqfInt (-2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : ℤ) = -102 := by
  rw [show (-2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : ℤ) = -(2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648]
theorem sqfInt109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : sqfInt (5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : ℤ) = 51 := by
  rw [show (5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : ℤ) = (51 : ℤ) * (328121198892945982353768815028514511596374001188864 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredtwo_base_51]
theorem sqfInt109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : sqfInt (-5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : ℤ) = -51 := by
  rw [show (-5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : ℤ) = -(5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296]

theorem disc109_hundredtwo_102 : (quadDisc (sqfInt (102 : ℤ))).natAbs = 408 := by
  rw [sqfInt109_hundredtwo_102]; norm_num [quadDisc]
theorem disc109_hundredtwo_204 : (quadDisc (sqfInt (204 : ℤ))).natAbs = 204 := by
  rw [sqfInt109_hundredtwo_204]; norm_num [quadDisc]
theorem disc109_hundredtwo_816 : (quadDisc (sqfInt (816 : ℤ))).natAbs = 204 := by
  rw [sqfInt109_hundredtwo_816]; norm_num [quadDisc]
theorem disc109_hundredtwo_1061208 : (quadDisc (sqfInt (1061208 : ℤ))).natAbs = 408 := by
  rw [sqfInt109_hundredtwo_1061208]; norm_num [quadDisc]
theorem disc109_hundredtwo_2122416 : (quadDisc (sqfInt (2122416 : ℤ))).natAbs = 204 := by
  rw [sqfInt109_hundredtwo_2122416]; norm_num [quadDisc]
theorem disc109_hundredtwo_13369344 : (quadDisc (sqfInt (13369344 : ℤ))).natAbs = 204 := by
  rw [sqfInt109_hundredtwo_13369344]; norm_num [quadDisc]
theorem disc109_hundredtwo_139094654976 : (quadDisc (sqfInt (139094654976 : ℤ))).natAbs = 204 := by
  rw [sqfInt109_hundredtwo_139094654976]; norm_num [quadDisc]
theorem disc109_hundredtwo_229683580995895296 : (quadDisc (sqfInt (229683580995895296 : ℤ))).natAbs = 204 := by
  rw [sqfInt109_hundredtwo_229683580995895296]; norm_num [quadDisc]
theorem disc109_hundredtwo_14002414191924244276669361796022272 : (quadDisc (sqfInt (14002414191924244276669361796022272 : ℤ))).natAbs = 408 := by
  rw [sqfInt109_hundredtwo_14002414191924244276669361796022272]; norm_num [quadDisc]
theorem disc109_hundredtwo_28004828383848488553338723592044544 : (quadDisc (sqfInt (28004828383848488553338723592044544 : ℤ))).natAbs = 204 := by
  rw [sqfInt109_hundredtwo_28004828383848488553338723592044544]; norm_num [quadDisc]
theorem disc109_hundredtwo_112019313535393954213354894368178176 : (quadDisc (sqfInt (112019313535393954213354894368178176 : ℤ))).natAbs = 204 := by
  rw [sqfInt109_hundredtwo_112019313535393954213354894368178176]; norm_num [quadDisc]
theorem disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : (quadDisc (sqfInt (2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : ℤ))).natAbs = 408 := by
  rw [sqfInt109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648]; norm_num [quadDisc]
theorem disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : (quadDisc (sqfInt (5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : ℤ))).natAbs = 204 := by
  rw [sqfInt109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_102 : (quadDisc (sqfInt (-102 : ℤ))).natAbs = 408 := by
  rw [sqfInt109_hundredtwo_neg_102]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_204 : (quadDisc (sqfInt (-204 : ℤ))).natAbs = 51 := by
  rw [sqfInt109_hundredtwo_neg_204]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_816 : (quadDisc (sqfInt (-816 : ℤ))).natAbs = 51 := by
  rw [sqfInt109_hundredtwo_neg_816]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_1061208 : (quadDisc (sqfInt (-1061208 : ℤ))).natAbs = 408 := by
  rw [sqfInt109_hundredtwo_neg_1061208]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_2122416 : (quadDisc (sqfInt (-2122416 : ℤ))).natAbs = 51 := by
  rw [sqfInt109_hundredtwo_neg_2122416]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_13369344 : (quadDisc (sqfInt (-13369344 : ℤ))).natAbs = 51 := by
  rw [sqfInt109_hundredtwo_neg_13369344]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_139094654976 : (quadDisc (sqfInt (-139094654976 : ℤ))).natAbs = 51 := by
  rw [sqfInt109_hundredtwo_neg_139094654976]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_229683580995895296 : (quadDisc (sqfInt (-229683580995895296 : ℤ))).natAbs = 51 := by
  rw [sqfInt109_hundredtwo_neg_229683580995895296]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_14002414191924244276669361796022272 : (quadDisc (sqfInt (-14002414191924244276669361796022272 : ℤ))).natAbs = 408 := by
  rw [sqfInt109_hundredtwo_neg_14002414191924244276669361796022272]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_28004828383848488553338723592044544 : (quadDisc (sqfInt (-28004828383848488553338723592044544 : ℤ))).natAbs = 51 := by
  rw [sqfInt109_hundredtwo_neg_28004828383848488553338723592044544]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_112019313535393954213354894368178176 : (quadDisc (sqfInt (-112019313535393954213354894368178176 : ℤ))).natAbs = 51 := by
  rw [sqfInt109_hundredtwo_neg_112019313535393954213354894368178176]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : (quadDisc (sqfInt (-2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648 : ℤ))).natAbs = 408 := by
  rw [sqfInt109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648]; norm_num [quadDisc]
theorem disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : (quadDisc (sqfInt (-5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296 : ℤ))).natAbs = 51 := by
  rw [sqfInt109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296]; norm_num [quadDisc]

theorem not_quarticArith109_hundredtwo (l : ℕ) : ¬ quarticArith l (102 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt109_hundredtwo_self] at h <;> norm_num at h

theorem not_quarticArith109_hundredtwo_four (l : ℕ) : ¬ quarticArith l (408 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt109_hundredtwo_four] at h <;> norm_num at h

theorem factorization109_hundredtwo_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization109_hundredtwo_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization109_hundredtwo_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization109_hundredtwo_17 : (17 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization109_hundredtwo_34 : (34 : ℕ).factorization 2 = 1 := by
  rw [show (34 : ℕ) = 2 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]
theorem factorization109_hundredtwo_51 : (51 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization109_hundredtwo_68 : (68 : ℕ).factorization 2 = 2 := by
  rw [show (68 : ℕ) = 2 ^ 2 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]
theorem factorization109_hundredtwo_102 : (102 : ℕ).factorization 2 = 1 := by
  rw [show (102 : ℕ) = 2 * 51 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 51) by norm_num)]
theorem factorization109_hundredtwo_204 : (204 : ℕ).factorization 2 = 2 := by
  rw [show (204 : ℕ) = 2 ^ 2 * 51 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 51) by norm_num)]

theorem multiplicity109_hundredtwo_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization109_hundredtwo_6
theorem multiplicity109_hundredtwo_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization109_hundredtwo_12
theorem multiplicity109_hundredtwo_34 : multiplicity 2 (34 : ℕ) = 1 := by
  rw [← Nat.factorization_def 34 Nat.prime_two]; exact factorization109_hundredtwo_34
theorem multiplicity109_hundredtwo_68 : multiplicity 2 (68 : ℕ) = 2 := by
  rw [← Nat.factorization_def 68 Nat.prime_two]; exact factorization109_hundredtwo_68
theorem multiplicity109_hundredtwo_102 : multiplicity 2 (102 : ℕ) = 1 := by
  rw [← Nat.factorization_def 102 Nat.prime_two]; exact factorization109_hundredtwo_102
theorem multiplicity109_hundredtwo_204 : multiplicity 2 (204 : ℕ) = 2 := by
  rw [← Nat.factorization_def 204 Nat.prime_two]; exact factorization109_hundredtwo_204
theorem oddPart109_hundredtwo_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization109_hundredtwo_3]; norm_num
theorem oddPart109_hundredtwo_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization109_hundredtwo_6]; norm_num
theorem oddPart109_hundredtwo_17 : oddPartN 17 = 17 := by
  unfold oddPartN; rw [factorization109_hundredtwo_17]; norm_num
theorem oddPart109_hundredtwo_34 : oddPartN 34 = 17 := by
  unfold oddPartN; rw [factorization109_hundredtwo_34]; norm_num
theorem oddPart109_hundredtwo_51 : oddPartN 51 = 51 := by
  unfold oddPartN; rw [factorization109_hundredtwo_51]; norm_num
theorem oddPart109_hundredtwo_102 : oddPartN 102 = 51 := by
  unfold oddPartN; rw [factorization109_hundredtwo_102]; norm_num
theorem totient109_hundredtwo_6 : (6 : ℕ).totient = 2 := by decide
theorem totient109_hundredtwo_12 : (12 : ℕ).totient = 4 := by decide
theorem totient109_hundredtwo_34 : (34 : ℕ).totient = 16 := by decide
theorem totient109_hundredtwo_68 : (68 : ℕ).totient = 32 := by decide
theorem totient109_hundredtwo_102 : (102 : ℕ).totient = 32 := by decide
theorem totient109_hundredtwo_204 : (204 : ℕ).totient = 64 := by decide

theorem d2arith_hundredtwo_1_1 : d2arith 1 1 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_1_2 : d2arith 1 2 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_1_3 : d2arith 1 3 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_1_6 : d2arith 1 6 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_1_17 : d2arith 1 17 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_1_34 : d2arith 1 34 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_1_51 : d2arith 1 51 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_1_102 : d2arith 1 102 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_2_1 : d2arith 2 1 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_2_2 : d2arith 2 2 (102) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_2_3 : d2arith 2 3 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_2_6 : d2arith 2 6 (102) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_2_17 : d2arith 2 17 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_2_34 : d2arith 2 34 (102) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_2_51 : d2arith 2 51 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_2_102 : d2arith 2 102 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_3_1 : d2arith 3 1 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_3_2 : d2arith 3 2 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_3_3 : d2arith 3 3 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_3_6 : d2arith 3 6 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_3_17 : d2arith 3 17 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_3_34 : d2arith 3 34 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_3_51 : d2arith 3 51 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_3_102 : d2arith 3 102 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_6_1 : d2arith 6 1 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_6_2 : d2arith 6 2 (102) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_6_3 : d2arith 6 3 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_6_6 : d2arith 6 6 (102) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_6_17 : d2arith 6 17 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_6_34 : d2arith 6 34 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_6_51 : d2arith 6 51 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_6_102 : d2arith 6 102 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_17_1 : d2arith 17 1 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_17_2 : d2arith 17 2 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_17_3 : d2arith 17 3 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_17_6 : d2arith 17 6 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_17_17 : d2arith 17 17 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_17_34 : d2arith 17 34 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_17_51 : d2arith 17 51 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_17_102 : d2arith 17 102 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_34_1 : d2arith 34 1 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_34_2 : d2arith 34 2 (102) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_34_3 : d2arith 34 3 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_34_6 : d2arith 34 6 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_34_17 : d2arith 34 17 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_34_34 : d2arith 34 34 (102) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_34_51 : d2arith 34 51 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_34_102 : d2arith 34 102 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_51_1 : d2arith 51 1 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_51_2 : d2arith 51 2 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_51_3 : d2arith 51 3 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_51_6 : d2arith 51 6 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_51_17 : d2arith 51 17 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_51_34 : d2arith 51 34 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_51_51 : d2arith 51 51 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_51_102 : d2arith 51 102 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_102_1 : d2arith 102 1 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_102_2 : d2arith 102 2 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_102_3 : d2arith 102 3 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_102_6 : d2arith 102 6 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_102_17 : d2arith 102 17 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_102_34 : d2arith 102 34 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_102_51 : d2arith 102 51 (102) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwo_102_102 : d2arith 102 102 (102) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredtwo_102, disc109_hundredtwo_204, disc109_hundredtwo_816, disc109_hundredtwo_1061208, disc109_hundredtwo_2122416, disc109_hundredtwo_13369344, disc109_hundredtwo_139094654976, disc109_hundredtwo_229683580995895296, disc109_hundredtwo_14002414191924244276669361796022272, disc109_hundredtwo_28004828383848488553338723592044544, disc109_hundredtwo_112019313535393954213354894368178176, disc109_hundredtwo_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, disc109_hundredtwo_neg_102, disc109_hundredtwo_neg_204, disc109_hundredtwo_neg_816, disc109_hundredtwo_neg_1061208, disc109_hundredtwo_neg_2122416, disc109_hundredtwo_neg_13369344, disc109_hundredtwo_neg_139094654976, disc109_hundredtwo_neg_229683580995895296, disc109_hundredtwo_neg_14002414191924244276669361796022272, disc109_hundredtwo_neg_28004828383848488553338723592044544, disc109_hundredtwo_neg_112019313535393954213354894368178176, disc109_hundredtwo_neg_2745419789655077501771969102256324674933404841936043084952633825709174990721247362878090571977639067648, disc109_hundredtwo_neg_5490839579310155003543938204512649349866809683872086169905267651418349981442494725756181143955278135296, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredtwo_6, multiplicity109_hundredtwo_12, multiplicity109_hundredtwo_34, multiplicity109_hundredtwo_68, multiplicity109_hundredtwo_102, multiplicity109_hundredtwo_204, not_quarticArith109_hundredtwo, not_quarticArith109_hundredtwo_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredtwo_1_1 : arithC (102) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_1_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_1_2 : arithC (102) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_1_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_1_3 : arithC (102) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_1_3, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_1_6 : arithC (102) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_1_6, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_1_17 : arithC (102) 1 17 = 1 / 544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_1_17, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_1_34 : arithC (102) 1 34 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_1_34, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_1_51 : arithC (102) 1 51 = 1 / 3264 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_1_51, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_1_102 : arithC (102) 1 102 = 1 / 13056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_1_102, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_2_1 : arithC (102) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_2_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_2_2 : arithC (102) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_2_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_2_3 : arithC (102) 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_2_3, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_2_6 : arithC (102) 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_2_6, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_2_17 : arithC (102) 2 17 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_2_17, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_2_34 : arithC (102) 2 34 = 1 / 4352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_2_34, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_2_51 : arithC (102) 2 51 = 1 / 6528 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_2_51, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_2_102 : arithC (102) 2 102 = 1 / 13056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_2_102, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_3_1 : arithC (102) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_3_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_3_2 : arithC (102) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_3_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_3_3 : arithC (102) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_3_3, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_3_6 : arithC (102) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_3_6, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_3_17 : arithC (102) 3 17 = 1 / 3264 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_3_17, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_3_34 : arithC (102) 3 34 = 1 / 13056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_3_34, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_3_51 : arithC (102) 3 51 = 1 / 9792 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_3_51, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_3_102 : arithC (102) 3 102 = 1 / 39168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_3_102, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_6_1 : arithC (102) 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_6_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_6_2 : arithC (102) 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_6_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_6_3 : arithC (102) 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_6_3, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_6_6 : arithC (102) 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_6_6, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_6_17 : arithC (102) 6 17 = 1 / 6528 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_6_17, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_6_34 : arithC (102) 6 34 = 1 / 13056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_6_34, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_6_51 : arithC (102) 6 51 = 1 / 19584 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_6_51, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_6_102 : arithC (102) 6 102 = 1 / 39168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_6_102, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_17_1 : arithC (102) 17 1 = 1 / 544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_17_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_17_2 : arithC (102) 17 2 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_17_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_17_3 : arithC (102) 17 3 = 1 / 3264 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_17_3, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_17_6 : arithC (102) 17 6 = 1 / 13056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_17_6, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_17_17 : arithC (102) 17 17 = 1 / 9248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_17_17, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_17_34 : arithC (102) 17 34 = 1 / 36992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_17_34, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_17_51 : arithC (102) 17 51 = 1 / 55488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_17_51, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_17_102 : arithC (102) 17 102 = 1 / 221952 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_17_102, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_34_1 : arithC (102) 34 1 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_34_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_34_2 : arithC (102) 34 2 = 1 / 4352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_34_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_34_3 : arithC (102) 34 3 = 1 / 6528 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_34_3, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_34_6 : arithC (102) 34 6 = 1 / 13056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_34_6, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_34_17 : arithC (102) 34 17 = 1 / 36992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_34_17, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_34_34 : arithC (102) 34 34 = 1 / 73984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_34_34, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_34_51 : arithC (102) 34 51 = 1 / 110976 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_34_51, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_34_102 : arithC (102) 34 102 = 1 / 221952 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_34_102, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_51_1 : arithC (102) 51 1 = 1 / 3264 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_51_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_51_2 : arithC (102) 51 2 = 1 / 13056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_51_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_51_3 : arithC (102) 51 3 = 1 / 9792 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_51_3, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_51_6 : arithC (102) 51 6 = 1 / 39168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_51_6, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_51_17 : arithC (102) 51 17 = 1 / 55488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_51_17, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_51_34 : arithC (102) 51 34 = 1 / 221952 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_51_34, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_51_51 : arithC (102) 51 51 = 1 / 166464 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_51_51, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_51_102 : arithC (102) 51 102 = 1 / 665856 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_51_102, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_102_1 : arithC (102) 102 1 = 1 / 6528 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_102_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_102_2 : arithC (102) 102 2 = 1 / 13056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_102_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_102_3 : arithC (102) 102 3 = 1 / 19584 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_102_3, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_102_6 : arithC (102) 102 6 = 1 / 39168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_102_6, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_102_17 : arithC (102) 102 17 = 1 / 110976 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_102_17, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_102_34 : arithC (102) 102 34 = 1 / 221952 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_102_34, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_102_51 : arithC (102) 102 51 = 1 / 332928 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_102_51, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]
theorem arithC_hundredtwo_102_102 : arithC (102) 102 102 = 1 / 665856 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwo_102_102, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredtwo_3, oddPart109_hundredtwo_6, oddPart109_hundredtwo_17, oddPart109_hundredtwo_34, oddPart109_hundredtwo_51, oddPart109_hundredtwo_102, totient_two_val, totient_four_val, totient109_hundredtwo_6, totient109_hundredtwo_12, totient109_hundredtwo_34, totient109_hundredtwo_68, totient109_hundredtwo_102, totient109_hundredtwo_204]

/-- The base alternating sum over `{2, 3, 17}` at `k = 102`: exact value `149125 / 665856`. -/
theorem deltaSumOver_hundredtwo_2_3_17 : deltaSumOver (102) {2, 3, 17} = 149125 / 665856 := by
  have hpow : ({2, 3, 17} : Finset ℕ).powerset = {∅, {2}, {3}, {17}, {2, 3}, {2, 17}, {3, 17}, {2, 3, 17}} := by decide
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
  norm_num [arithC_hundredtwo_1_1, arithC_hundredtwo_1_2, arithC_hundredtwo_1_3, arithC_hundredtwo_1_6, arithC_hundredtwo_1_17, arithC_hundredtwo_1_34, arithC_hundredtwo_1_51, arithC_hundredtwo_1_102, arithC_hundredtwo_2_1, arithC_hundredtwo_2_2, arithC_hundredtwo_2_3, arithC_hundredtwo_2_6, arithC_hundredtwo_2_17, arithC_hundredtwo_2_34, arithC_hundredtwo_2_51, arithC_hundredtwo_2_102, arithC_hundredtwo_3_1, arithC_hundredtwo_3_2, arithC_hundredtwo_3_3, arithC_hundredtwo_3_6, arithC_hundredtwo_3_17, arithC_hundredtwo_3_34, arithC_hundredtwo_3_51, arithC_hundredtwo_3_102, arithC_hundredtwo_6_1, arithC_hundredtwo_6_2, arithC_hundredtwo_6_3, arithC_hundredtwo_6_6, arithC_hundredtwo_6_17, arithC_hundredtwo_6_34, arithC_hundredtwo_6_51, arithC_hundredtwo_6_102, arithC_hundredtwo_17_1, arithC_hundredtwo_17_2, arithC_hundredtwo_17_3, arithC_hundredtwo_17_6, arithC_hundredtwo_17_17, arithC_hundredtwo_17_34, arithC_hundredtwo_17_51, arithC_hundredtwo_17_102, arithC_hundredtwo_34_1, arithC_hundredtwo_34_2, arithC_hundredtwo_34_3, arithC_hundredtwo_34_6, arithC_hundredtwo_34_17, arithC_hundredtwo_34_34, arithC_hundredtwo_34_51, arithC_hundredtwo_34_102, arithC_hundredtwo_51_1, arithC_hundredtwo_51_2, arithC_hundredtwo_51_3, arithC_hundredtwo_51_6, arithC_hundredtwo_51_17, arithC_hundredtwo_51_34, arithC_hundredtwo_51_51, arithC_hundredtwo_51_102, arithC_hundredtwo_102_1, arithC_hundredtwo_102_2, arithC_hundredtwo_102_3, arithC_hundredtwo_102_6, arithC_hundredtwo_102_17, arithC_hundredtwo_102_34, arithC_hundredtwo_102_51, arithC_hundredtwo_102_102]

theorem primeSetUpTo_hundredtwo_eq : primeSetUpTo 102 = insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))))))))))))) := by decide

/-- The base sum at `k = 102`, `yB = 102`: exact value `103798818546957185353379747923732137502470071981867390431865082937786825935125279756634851 / 561921515326053901450166529150079169642785169868869340937516178573228511058647318528000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredtwo_primeSetUpTo_102 :
    deltaSumOver (102) (primeSetUpTo 102) = 103798818546957185353379747923732137502470071981867390431865082937786825935125279756634851 / 561921515326053901450166529150079169642785169868869340937516178573228511058647318528000000 := by
  have hP109_hundredtwo_101 : ∀ q' ∈ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_101 : (101 : ℕ) ∉ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_101 : D2InvAtPrime (102 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_97 : D2InvAtPrime (102 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_89 : D2InvAtPrime (102 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_83 : D2InvAtPrime (102 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_79 : D2InvAtPrime (102 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_73 : D2InvAtPrime (102 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_71 : D2InvAtPrime (102 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_67 : D2InvAtPrime (102 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_61 : D2InvAtPrime (102 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_59 : D2InvAtPrime (102 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_53 : D2InvAtPrime (102 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_47 : D2InvAtPrime (102 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_43 : D2InvAtPrime (102 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_41 : D2InvAtPrime (102 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_37 : D2InvAtPrime (102 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_31 : D2InvAtPrime (102 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_29 : D2InvAtPrime (102 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_23 : ∀ q' ∈ (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_23 : (23 : ℕ) ∉ (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17}))))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_23 : D2InvAtPrime (102 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_19 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_19 : (19 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 17})))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_19 : D2InvAtPrime (102 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 ({2, 3, 17}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 ({2, 3, 17}))) : Finset ℕ) := by decide
  have hD2109_hundredtwo_13 : D2InvAtPrime (102 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_11 : ∀ q' ∈ (insert 7 (insert 5 ({2, 3, 17})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3, 17})) : Finset ℕ) := by decide
  have hD2109_hundredtwo_11 : D2InvAtPrime (102 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_7 : ∀ q' ∈ (insert 5 ({2, 3, 17}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_7 : (7 : ℕ) ∉ (insert 5 ({2, 3, 17}) : Finset ℕ) := by decide
  have hD2109_hundredtwo_7 : D2InvAtPrime (102 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredtwo_5 : ∀ q' ∈ ({2, 3, 17} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm109_hundredtwo_5 : (5 : ℕ) ∉ ({2, 3, 17} : Finset ℕ) := by decide
  have hD2109_hundredtwo_5 : D2InvAtPrime (102 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredtwo_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm109_hundredtwo_101 hP109_hundredtwo_101 hD2109_hundredtwo_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm109_hundredtwo_97 hP109_hundredtwo_97 hD2109_hundredtwo_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm109_hundredtwo_89 hP109_hundredtwo_89 hD2109_hundredtwo_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm109_hundredtwo_83 hP109_hundredtwo_83 hD2109_hundredtwo_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm109_hundredtwo_79 hP109_hundredtwo_79 hD2109_hundredtwo_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm109_hundredtwo_73 hP109_hundredtwo_73 hD2109_hundredtwo_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm109_hundredtwo_71 hP109_hundredtwo_71 hD2109_hundredtwo_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm109_hundredtwo_67 hP109_hundredtwo_67 hD2109_hundredtwo_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm109_hundredtwo_61 hP109_hundredtwo_61 hD2109_hundredtwo_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm109_hundredtwo_59 hP109_hundredtwo_59 hD2109_hundredtwo_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm109_hundredtwo_53 hP109_hundredtwo_53 hD2109_hundredtwo_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm109_hundredtwo_47 hP109_hundredtwo_47 hD2109_hundredtwo_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm109_hundredtwo_43 hP109_hundredtwo_43 hD2109_hundredtwo_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm109_hundredtwo_41 hP109_hundredtwo_41 hD2109_hundredtwo_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm109_hundredtwo_37 hP109_hundredtwo_37 hD2109_hundredtwo_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm109_hundredtwo_31 hP109_hundredtwo_31 hD2109_hundredtwo_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm109_hundredtwo_29 hP109_hundredtwo_29 hD2109_hundredtwo_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm109_hundredtwo_23 hP109_hundredtwo_23 hD2109_hundredtwo_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm109_hundredtwo_19 hP109_hundredtwo_19 hD2109_hundredtwo_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm109_hundredtwo_13 hP109_hundredtwo_13 hD2109_hundredtwo_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm109_hundredtwo_11 hP109_hundredtwo_11 hD2109_hundredtwo_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm109_hundredtwo_7 hP109_hundredtwo_7 hD2109_hundredtwo_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm109_hundredtwo_5 hP109_hundredtwo_5 hD2109_hundredtwo_5, deltaSumOver_hundredtwo_2_3_17]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 102`** (`yB = 102`, value `103798818546957185353379747923732137502470071981867390431865082937786825935125279756634851 / 561921515326053901450166529150079169642785169868869340937516178573228511058647318528000000 > 0`). -/
theorem deltaBasePosFour_hundredtwo : DeltaBasePosFour (102 : ℤ) := by
  refine ⟨102, by norm_num, ?_⟩
  rw [deltaSumOver_hundredtwo_primeSetUpTo_102]
  norm_num

/-- `padicValRat 3 (102 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_hundredtwo : padicValRat 3 (102 : ℚ) = 1 := by
  have h17 : padicValRat 3 (17 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 17) by norm_num)]
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (102 : ℚ) = 2 * (3 * 17) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), h2, hrval, h17]
  norm_num

/-- **`HrAll 102` discharged** (witness prime 3, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredtwo : HrAll (102 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_hundredtwo⟩

/-- **Master-route corollary at `k = 102`: `(A 102).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 102`, `AbcConjecture`, and `HTADFour 102`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredtwo_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (102 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (102 : ℤ)) :
    (A (102 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨51, by norm_num⟩ hrAll_hundredtwo deltaBasePosFour_hundredtwo hU habc hhtad

/-! ## k = 110 (witness prime 5, base primes {2, 5, 11}) -/
theorem squarefree109_hundredten_nat_55 : Squarefree (55 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 55 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 8 := by
    by_contra h
    have hb : 8 ≤ x := by omega
    have hbb : 8 * 8 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem squarefree109_hundredten_nat_110 : Squarefree (110 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 110 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 11 := by
    by_contra h
    have hb : 11 ≤ x := by omega
    have hbb : 11 * 11 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt109_hundredten_base_55 : sqfInt (55 : ℤ) = 55 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree109_hundredten_nat_55)
theorem sqfInt109_hundredten_base_110 : sqfInt (110 : ℤ) = 110 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree109_hundredten_nat_110)
theorem sqfInt109_hundredten_self : sqfInt (110 : ℤ) = 110 := sqfInt109_hundredten_base_110
theorem sqfInt109_hundredten_four : sqfInt (440 : ℤ) = 110 := by
  rw [show (440 : ℤ) = (110 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt109_hundredten_self]
theorem sqfInt109_hundredten_110 : sqfInt (110 : ℤ) = 110 := sqfInt109_hundredten_base_110
theorem sqfInt109_hundredten_neg_110 : sqfInt (-110 : ℤ) = -110 := by
  rw [show (-110 : ℤ) = -(110 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_110]
theorem sqfInt109_hundredten_220 : sqfInt (220 : ℤ) = 55 := by
  rw [show (220 : ℤ) = (55 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_55]
theorem sqfInt109_hundredten_neg_220 : sqfInt (-220 : ℤ) = -55 := by
  rw [show (-220 : ℤ) = -(220 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_220]
theorem sqfInt109_hundredten_3520 : sqfInt (3520 : ℤ) = 55 := by
  rw [show (3520 : ℤ) = (55 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_55]
theorem sqfInt109_hundredten_neg_3520 : sqfInt (-3520 : ℤ) = -55 := by
  rw [show (-3520 : ℤ) = -(3520 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_3520]
theorem sqfInt109_hundredten_225280 : sqfInt (225280 : ℤ) = 55 := by
  rw [show (225280 : ℤ) = (55 : ℤ) * (64 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_55]
theorem sqfInt109_hundredten_neg_225280 : sqfInt (-225280 : ℤ) = -55 := by
  rw [show (-225280 : ℤ) = -(225280 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_225280]
theorem sqfInt109_hundredten_16105100000 : sqfInt (16105100000 : ℤ) = 110 := by
  rw [show (16105100000 : ℤ) = (110 : ℤ) * (12100 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_110]
theorem sqfInt109_hundredten_neg_16105100000 : sqfInt (-16105100000 : ℤ) = -110 := by
  rw [show (-16105100000 : ℤ) = -(16105100000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_16105100000]
theorem sqfInt109_hundredten_32210200000 : sqfInt (32210200000 : ℤ) = 55 := by
  rw [show (32210200000 : ℤ) = (55 : ℤ) * (24200 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_55]
theorem sqfInt109_hundredten_neg_32210200000 : sqfInt (-32210200000 : ℤ) = -55 := by
  rw [show (-32210200000 : ℤ) = -(32210200000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_32210200000]
theorem sqfInt109_hundredten_32983244800000 : sqfInt (32983244800000 : ℤ) = 55 := by
  rw [show (32983244800000 : ℤ) = (55 : ℤ) * (774400 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_55]
theorem sqfInt109_hundredten_neg_32983244800000 : sqfInt (-32983244800000 : ℤ) = -55 := by
  rw [show (-32983244800000 : ℤ) = -(32983244800000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_32983244800000]
theorem sqfInt109_hundredten_3963167672086036480 : sqfInt (3963167672086036480 : ℤ) = 55 := by
  rw [show (3963167672086036480 : ℤ) = (55 : ℤ) * (268435456 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_55]
theorem sqfInt109_hundredten_neg_3963167672086036480 : sqfInt (-3963167672086036480 : ℤ) = -55 := by
  rw [show (-3963167672086036480 : ℤ) = -(3963167672086036480 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_3963167672086036480]
theorem sqfInt109_hundredten_28531167061100000000000 : sqfInt (28531167061100000000000 : ℤ) = 110 := by
  rw [show (28531167061100000000000 : ℤ) = (110 : ℤ) * (16105100000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_110]
theorem sqfInt109_hundredten_neg_28531167061100000000000 : sqfInt (-28531167061100000000000 : ℤ) = -110 := by
  rw [show (-28531167061100000000000 : ℤ) = -(28531167061100000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_28531167061100000000000]
theorem sqfInt109_hundredten_57062334122200000000000 : sqfInt (57062334122200000000000 : ℤ) = 55 := by
  rw [show (57062334122200000000000 : ℤ) = (55 : ℤ) * (32210200000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_55]
theorem sqfInt109_hundredten_neg_57062334122200000000000 : sqfInt (-57062334122200000000000 : ℤ) = -55 := by
  rw [show (-57062334122200000000000 : ℤ) = -(57062334122200000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_57062334122200000000000]
theorem sqfInt109_hundredten_912997345955200000000000 : sqfInt (912997345955200000000000 : ℤ) = 55 := by
  rw [show (912997345955200000000000 : ℤ) = (55 : ℤ) * (128840800000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_55]
theorem sqfInt109_hundredten_neg_912997345955200000000000 : sqfInt (-912997345955200000000000 : ℤ) = -55 := by
  rw [show (-912997345955200000000000 : ℤ) = -(912997345955200000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_912997345955200000000000]
theorem sqfInt109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : sqfInt (18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : ℤ) = 110 := by
  rw [show (18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : ℤ) = (110 : ℤ) * (13109994191499930367061460371000000000000000000000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_110]
theorem sqfInt109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : sqfInt (-18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : ℤ) = -110 := by
  rw [show (-18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : ℤ) = -(18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000]
theorem sqfInt109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : sqfInt (37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : ℤ) = 55 := by
  rw [show (37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : ℤ) = (55 : ℤ) * (26219988382999860734122920742000000000000000000000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt109_hundredten_base_55]
theorem sqfInt109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : sqfInt (-37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : ℤ) = -55 := by
  rw [show (-37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : ℤ) = -(37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000]

theorem disc109_hundredten_110 : (quadDisc (sqfInt (110 : ℤ))).natAbs = 440 := by
  rw [sqfInt109_hundredten_110]; norm_num [quadDisc]
theorem disc109_hundredten_220 : (quadDisc (sqfInt (220 : ℤ))).natAbs = 220 := by
  rw [sqfInt109_hundredten_220]; norm_num [quadDisc]
theorem disc109_hundredten_3520 : (quadDisc (sqfInt (3520 : ℤ))).natAbs = 220 := by
  rw [sqfInt109_hundredten_3520]; norm_num [quadDisc]
theorem disc109_hundredten_225280 : (quadDisc (sqfInt (225280 : ℤ))).natAbs = 220 := by
  rw [sqfInt109_hundredten_225280]; norm_num [quadDisc]
theorem disc109_hundredten_16105100000 : (quadDisc (sqfInt (16105100000 : ℤ))).natAbs = 440 := by
  rw [sqfInt109_hundredten_16105100000]; norm_num [quadDisc]
theorem disc109_hundredten_32210200000 : (quadDisc (sqfInt (32210200000 : ℤ))).natAbs = 220 := by
  rw [sqfInt109_hundredten_32210200000]; norm_num [quadDisc]
theorem disc109_hundredten_32983244800000 : (quadDisc (sqfInt (32983244800000 : ℤ))).natAbs = 220 := by
  rw [sqfInt109_hundredten_32983244800000]; norm_num [quadDisc]
theorem disc109_hundredten_3963167672086036480 : (quadDisc (sqfInt (3963167672086036480 : ℤ))).natAbs = 220 := by
  rw [sqfInt109_hundredten_3963167672086036480]; norm_num [quadDisc]
theorem disc109_hundredten_28531167061100000000000 : (quadDisc (sqfInt (28531167061100000000000 : ℤ))).natAbs = 440 := by
  rw [sqfInt109_hundredten_28531167061100000000000]; norm_num [quadDisc]
theorem disc109_hundredten_57062334122200000000000 : (quadDisc (sqfInt (57062334122200000000000 : ℤ))).natAbs = 220 := by
  rw [sqfInt109_hundredten_57062334122200000000000]; norm_num [quadDisc]
theorem disc109_hundredten_912997345955200000000000 : (quadDisc (sqfInt (912997345955200000000000 : ℤ))).natAbs = 220 := by
  rw [sqfInt109_hundredten_912997345955200000000000]; norm_num [quadDisc]
theorem disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : (quadDisc (sqfInt (18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : ℤ))).natAbs = 440 := by
  rw [sqfInt109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : (quadDisc (sqfInt (37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : ℤ))).natAbs = 220 := by
  rw [sqfInt109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc109_hundredten_neg_110 : (quadDisc (sqfInt (-110 : ℤ))).natAbs = 440 := by
  rw [sqfInt109_hundredten_neg_110]; norm_num [quadDisc]
theorem disc109_hundredten_neg_220 : (quadDisc (sqfInt (-220 : ℤ))).natAbs = 55 := by
  rw [sqfInt109_hundredten_neg_220]; norm_num [quadDisc]
theorem disc109_hundredten_neg_3520 : (quadDisc (sqfInt (-3520 : ℤ))).natAbs = 55 := by
  rw [sqfInt109_hundredten_neg_3520]; norm_num [quadDisc]
theorem disc109_hundredten_neg_225280 : (quadDisc (sqfInt (-225280 : ℤ))).natAbs = 55 := by
  rw [sqfInt109_hundredten_neg_225280]; norm_num [quadDisc]
theorem disc109_hundredten_neg_16105100000 : (quadDisc (sqfInt (-16105100000 : ℤ))).natAbs = 440 := by
  rw [sqfInt109_hundredten_neg_16105100000]; norm_num [quadDisc]
theorem disc109_hundredten_neg_32210200000 : (quadDisc (sqfInt (-32210200000 : ℤ))).natAbs = 55 := by
  rw [sqfInt109_hundredten_neg_32210200000]; norm_num [quadDisc]
theorem disc109_hundredten_neg_32983244800000 : (quadDisc (sqfInt (-32983244800000 : ℤ))).natAbs = 55 := by
  rw [sqfInt109_hundredten_neg_32983244800000]; norm_num [quadDisc]
theorem disc109_hundredten_neg_3963167672086036480 : (quadDisc (sqfInt (-3963167672086036480 : ℤ))).natAbs = 55 := by
  rw [sqfInt109_hundredten_neg_3963167672086036480]; norm_num [quadDisc]
theorem disc109_hundredten_neg_28531167061100000000000 : (quadDisc (sqfInt (-28531167061100000000000 : ℤ))).natAbs = 440 := by
  rw [sqfInt109_hundredten_neg_28531167061100000000000]; norm_num [quadDisc]
theorem disc109_hundredten_neg_57062334122200000000000 : (quadDisc (sqfInt (-57062334122200000000000 : ℤ))).natAbs = 55 := by
  rw [sqfInt109_hundredten_neg_57062334122200000000000]; norm_num [quadDisc]
theorem disc109_hundredten_neg_912997345955200000000000 : (quadDisc (sqfInt (-912997345955200000000000 : ℤ))).natAbs = 55 := by
  rw [sqfInt109_hundredten_neg_912997345955200000000000]; norm_num [quadDisc]
theorem disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : (quadDisc (sqfInt (-18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000 : ℤ))).natAbs = 440 := by
  rw [sqfInt109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : (quadDisc (sqfInt (-37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000 : ℤ))).natAbs = 55 := by
  rw [sqfInt109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000]; norm_num [quadDisc]

theorem not_quarticArith109_hundredten (l : ℕ) : ¬ quarticArith l (110 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt109_hundredten_self] at h <;> norm_num at h

theorem not_quarticArith109_hundredten_four (l : ℕ) : ¬ quarticArith l (440 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt109_hundredten_four] at h <;> norm_num at h

theorem factorization109_hundredten_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization109_hundredten_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization109_hundredten_11 : (11 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization109_hundredten_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization109_hundredten_22 : (22 : ℕ).factorization 2 = 1 := by
  rw [show (22 : ℕ) = 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]
theorem factorization109_hundredten_44 : (44 : ℕ).factorization 2 = 2 := by
  rw [show (44 : ℕ) = 2 ^ 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]
theorem factorization109_hundredten_55 : (55 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization109_hundredten_110 : (110 : ℕ).factorization 2 = 1 := by
  rw [show (110 : ℕ) = 2 * 55 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 55) by norm_num)]
theorem factorization109_hundredten_220 : (220 : ℕ).factorization 2 = 2 := by
  rw [show (220 : ℕ) = 2 ^ 2 * 55 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 55) by norm_num)]

theorem multiplicity109_hundredten_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization109_hundredten_10
theorem multiplicity109_hundredten_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization109_hundredten_20
theorem multiplicity109_hundredten_22 : multiplicity 2 (22 : ℕ) = 1 := by
  rw [← Nat.factorization_def 22 Nat.prime_two]; exact factorization109_hundredten_22
theorem multiplicity109_hundredten_44 : multiplicity 2 (44 : ℕ) = 2 := by
  rw [← Nat.factorization_def 44 Nat.prime_two]; exact factorization109_hundredten_44
theorem multiplicity109_hundredten_110 : multiplicity 2 (110 : ℕ) = 1 := by
  rw [← Nat.factorization_def 110 Nat.prime_two]; exact factorization109_hundredten_110
theorem multiplicity109_hundredten_220 : multiplicity 2 (220 : ℕ) = 2 := by
  rw [← Nat.factorization_def 220 Nat.prime_two]; exact factorization109_hundredten_220
theorem oddPart109_hundredten_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization109_hundredten_5]; norm_num
theorem oddPart109_hundredten_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization109_hundredten_10]; norm_num
theorem oddPart109_hundredten_11 : oddPartN 11 = 11 := by
  unfold oddPartN; rw [factorization109_hundredten_11]; norm_num
theorem oddPart109_hundredten_22 : oddPartN 22 = 11 := by
  unfold oddPartN; rw [factorization109_hundredten_22]; norm_num
theorem oddPart109_hundredten_55 : oddPartN 55 = 55 := by
  unfold oddPartN; rw [factorization109_hundredten_55]; norm_num
theorem oddPart109_hundredten_110 : oddPartN 110 = 55 := by
  unfold oddPartN; rw [factorization109_hundredten_110]; norm_num
theorem totient109_hundredten_10 : (10 : ℕ).totient = 4 := by decide
theorem totient109_hundredten_20 : (20 : ℕ).totient = 8 := by decide
theorem totient109_hundredten_22 : (22 : ℕ).totient = 10 := by decide
theorem totient109_hundredten_44 : (44 : ℕ).totient = 20 := by decide
theorem totient109_hundredten_110 : (110 : ℕ).totient = 40 := by decide
theorem totient109_hundredten_220 : (220 : ℕ).totient = 80 := by decide

theorem d2arith_hundredten_1_1 : d2arith 1 1 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_1_2 : d2arith 1 2 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_1_5 : d2arith 1 5 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_1_10 : d2arith 1 10 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_1_11 : d2arith 1 11 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_1_22 : d2arith 1 22 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_1_55 : d2arith 1 55 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_1_110 : d2arith 1 110 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_2_1 : d2arith 2 1 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_2_2 : d2arith 2 2 (110) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_2_5 : d2arith 2 5 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_2_10 : d2arith 2 10 (110) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_2_11 : d2arith 2 11 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_2_22 : d2arith 2 22 (110) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_2_55 : d2arith 2 55 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_2_110 : d2arith 2 110 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_5_1 : d2arith 5 1 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_5_2 : d2arith 5 2 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_5_5 : d2arith 5 5 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_5_10 : d2arith 5 10 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_5_11 : d2arith 5 11 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_5_22 : d2arith 5 22 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_5_55 : d2arith 5 55 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_5_110 : d2arith 5 110 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_10_1 : d2arith 10 1 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_10_2 : d2arith 10 2 (110) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_10_5 : d2arith 10 5 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_10_10 : d2arith 10 10 (110) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_10_11 : d2arith 10 11 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_10_22 : d2arith 10 22 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_10_55 : d2arith 10 55 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_10_110 : d2arith 10 110 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_11_1 : d2arith 11 1 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_11_2 : d2arith 11 2 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_11_5 : d2arith 11 5 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_11_10 : d2arith 11 10 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_11_11 : d2arith 11 11 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_11_22 : d2arith 11 22 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_11_55 : d2arith 11 55 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_11_110 : d2arith 11 110 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_22_1 : d2arith 22 1 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_22_2 : d2arith 22 2 (110) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_22_5 : d2arith 22 5 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_22_10 : d2arith 22 10 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_22_11 : d2arith 22 11 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_22_22 : d2arith 22 22 (110) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_22_55 : d2arith 22 55 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_22_110 : d2arith 22 110 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_55_1 : d2arith 55 1 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_55_2 : d2arith 55 2 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_55_5 : d2arith 55 5 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_55_10 : d2arith 55 10 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_55_11 : d2arith 55 11 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_55_22 : d2arith 55 22 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_55_55 : d2arith 55 55 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_55_110 : d2arith 55 110 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_110_1 : d2arith 110 1 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_110_2 : d2arith 110 2 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_110_5 : d2arith 110 5 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_110_10 : d2arith 110 10 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_110_11 : d2arith 110 11 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_110_22 : d2arith 110 22 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_110_55 : d2arith 110 55 (110) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredten_110_110 : d2arith 110 110 (110) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc109_hundredten_110, disc109_hundredten_220, disc109_hundredten_3520, disc109_hundredten_225280, disc109_hundredten_16105100000, disc109_hundredten_32210200000, disc109_hundredten_32983244800000, disc109_hundredten_3963167672086036480, disc109_hundredten_28531167061100000000000, disc109_hundredten_57062334122200000000000, disc109_hundredten_912997345955200000000000, disc109_hundredten_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_110, disc109_hundredten_neg_220, disc109_hundredten_neg_3520, disc109_hundredten_neg_225280, disc109_hundredten_neg_16105100000, disc109_hundredten_neg_32210200000, disc109_hundredten_neg_32983244800000, disc109_hundredten_neg_3963167672086036480, disc109_hundredten_neg_28531167061100000000000, disc109_hundredten_neg_57062334122200000000000, disc109_hundredten_neg_912997345955200000000000, disc109_hundredten_neg_18905914247127810418715145845743197784493012466032380340510000000000000000000000000000000000000000000000000000000, disc109_hundredten_neg_37811828494255620837430291691486395568986024932064760681020000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity109_hundredten_10, multiplicity109_hundredten_20, multiplicity109_hundredten_22, multiplicity109_hundredten_44, multiplicity109_hundredten_110, multiplicity109_hundredten_220, not_quarticArith109_hundredten, not_quarticArith109_hundredten_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredten_1_1 : arithC (110) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_1_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_1_2 : arithC (110) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_1_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_1_5 : arithC (110) 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_1_5, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_1_10 : arithC (110) 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_1_10, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_1_11 : arithC (110) 1 11 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_1_11, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_1_22 : arithC (110) 1 22 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_1_22, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_1_55 : arithC (110) 1 55 = 1 / 4400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_1_55, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_1_110 : arithC (110) 1 110 = 1 / 17600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_1_110, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_2_1 : arithC (110) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_2_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_2_2 : arithC (110) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_2_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_2_5 : arithC (110) 2 5 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_2_5, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_2_10 : arithC (110) 2 10 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_2_10, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_2_11 : arithC (110) 2 11 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_2_11, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_2_22 : arithC (110) 2 22 = 1 / 1760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_2_22, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_2_55 : arithC (110) 2 55 = 1 / 8800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_2_55, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_2_110 : arithC (110) 2 110 = 1 / 17600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_2_110, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_5_1 : arithC (110) 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_5_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_5_2 : arithC (110) 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_5_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_5_5 : arithC (110) 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_5_5, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_5_10 : arithC (110) 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_5_10, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_5_11 : arithC (110) 5 11 = 1 / 4400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_5_11, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_5_22 : arithC (110) 5 22 = 1 / 17600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_5_22, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_5_55 : arithC (110) 5 55 = 1 / 22000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_5_55, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_5_110 : arithC (110) 5 110 = 1 / 88000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_5_110, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_10_1 : arithC (110) 10 1 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_10_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_10_2 : arithC (110) 10 2 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_10_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_10_5 : arithC (110) 10 5 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_10_5, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_10_10 : arithC (110) 10 10 = 1 / 1600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_10_10, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_10_11 : arithC (110) 10 11 = 1 / 8800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_10_11, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_10_22 : arithC (110) 10 22 = 1 / 17600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_10_22, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_10_55 : arithC (110) 10 55 = 1 / 44000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_10_55, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_10_110 : arithC (110) 10 110 = 1 / 88000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_10_110, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_11_1 : arithC (110) 11 1 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_11_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_11_2 : arithC (110) 11 2 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_11_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_11_5 : arithC (110) 11 5 = 1 / 4400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_11_5, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_11_10 : arithC (110) 11 10 = 1 / 17600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_11_10, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_11_11 : arithC (110) 11 11 = 1 / 2420 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_11_11, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_11_22 : arithC (110) 11 22 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_11_22, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_11_55 : arithC (110) 11 55 = 1 / 48400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_11_55, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_11_110 : arithC (110) 11 110 = 1 / 193600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_11_110, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_22_1 : arithC (110) 22 1 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_22_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_22_2 : arithC (110) 22 2 = 1 / 1760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_22_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_22_5 : arithC (110) 22 5 = 1 / 8800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_22_5, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_22_10 : arithC (110) 22 10 = 1 / 17600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_22_10, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_22_11 : arithC (110) 22 11 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_22_11, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_22_22 : arithC (110) 22 22 = 1 / 19360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_22_22, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_22_55 : arithC (110) 22 55 = 1 / 96800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_22_55, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_22_110 : arithC (110) 22 110 = 1 / 193600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_22_110, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_55_1 : arithC (110) 55 1 = 1 / 4400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_55_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_55_2 : arithC (110) 55 2 = 1 / 17600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_55_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_55_5 : arithC (110) 55 5 = 1 / 22000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_55_5, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_55_10 : arithC (110) 55 10 = 1 / 88000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_55_10, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_55_11 : arithC (110) 55 11 = 1 / 48400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_55_11, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_55_22 : arithC (110) 55 22 = 1 / 193600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_55_22, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_55_55 : arithC (110) 55 55 = 1 / 242000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_55_55, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_55_110 : arithC (110) 55 110 = 1 / 968000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_55_110, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_110_1 : arithC (110) 110 1 = 1 / 8800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_110_1, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_110_2 : arithC (110) 110 2 = 1 / 17600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_110_2, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_110_5 : arithC (110) 110 5 = 1 / 44000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_110_5, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_110_10 : arithC (110) 110 10 = 1 / 88000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_110_10, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_110_11 : arithC (110) 110 11 = 1 / 96800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_110_11, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_110_22 : arithC (110) 110 22 = 1 / 193600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_110_22, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_110_55 : arithC (110) 110 55 = 1 / 484000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_110_55, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]
theorem arithC_hundredten_110_110 : arithC (110) 110 110 = 1 / 968000 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredten_110_110, oddPartN_one_val, oddPartN_two_val, oddPart109_hundredten_5, oddPart109_hundredten_10, oddPart109_hundredten_11, oddPart109_hundredten_22, oddPart109_hundredten_55, oddPart109_hundredten_110, totient_two_val, totient_four_val, totient109_hundredten_10, totient109_hundredten_20, totient109_hundredten_22, totient109_hundredten_44, totient109_hundredten_110, totient109_hundredten_220]

/-- The base alternating sum over `{2, 5, 11}` at `k = 110`: exact value `270403 / 968000`. -/
theorem deltaSumOver_hundredten_2_5_11 : deltaSumOver (110) {2, 5, 11} = 270403 / 968000 := by
  have hpow : ({2, 5, 11} : Finset ℕ).powerset = {∅, {2}, {5}, {11}, {2, 5}, {2, 11}, {5, 11}, {2, 5, 11}} := by decide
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
  norm_num [arithC_hundredten_1_1, arithC_hundredten_1_2, arithC_hundredten_1_5, arithC_hundredten_1_10, arithC_hundredten_1_11, arithC_hundredten_1_22, arithC_hundredten_1_55, arithC_hundredten_1_110, arithC_hundredten_2_1, arithC_hundredten_2_2, arithC_hundredten_2_5, arithC_hundredten_2_10, arithC_hundredten_2_11, arithC_hundredten_2_22, arithC_hundredten_2_55, arithC_hundredten_2_110, arithC_hundredten_5_1, arithC_hundredten_5_2, arithC_hundredten_5_5, arithC_hundredten_5_10, arithC_hundredten_5_11, arithC_hundredten_5_22, arithC_hundredten_5_55, arithC_hundredten_5_110, arithC_hundredten_10_1, arithC_hundredten_10_2, arithC_hundredten_10_5, arithC_hundredten_10_10, arithC_hundredten_10_11, arithC_hundredten_10_22, arithC_hundredten_10_55, arithC_hundredten_10_110, arithC_hundredten_11_1, arithC_hundredten_11_2, arithC_hundredten_11_5, arithC_hundredten_11_10, arithC_hundredten_11_11, arithC_hundredten_11_22, arithC_hundredten_11_55, arithC_hundredten_11_110, arithC_hundredten_22_1, arithC_hundredten_22_2, arithC_hundredten_22_5, arithC_hundredten_22_10, arithC_hundredten_22_11, arithC_hundredten_22_22, arithC_hundredten_22_55, arithC_hundredten_22_110, arithC_hundredten_55_1, arithC_hundredten_55_2, arithC_hundredten_55_5, arithC_hundredten_55_10, arithC_hundredten_55_11, arithC_hundredten_55_22, arithC_hundredten_55_55, arithC_hundredten_55_110, arithC_hundredten_110_1, arithC_hundredten_110_2, arithC_hundredten_110_5, arithC_hundredten_110_10, arithC_hundredten_110_11, arithC_hundredten_110_22, arithC_hundredten_110_55, arithC_hundredten_110_110]

theorem primeSetUpTo_hundredten_eq : primeSetUpTo 110 = insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 110`, `yB = 110`: exact value `263333193945161086768474816100547588463364484262248364763248201438752182970295989432524423215531398548666897 / 1426042191254361681191348820355536990280768754332322072271826015980633708640192019212399598509228032000000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredten_primeSetUpTo_110 :
    deltaSumOver (110) (primeSetUpTo 110) = 263333193945161086768474816100547588463364484262248364763248201438752182970295989432524423215531398548666897 / 1426042191254361681191348820355536990280768754332322072271826015980633708640192019212399598509228032000000000 := by
  have hP109_hundredten_109 : ∀ q' ∈ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_109 : (109 : ℕ) ∉ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_109 : D2InvAtPrime (110 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_107 : ∀ q' ∈ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_107 : (107 : ℕ) ∉ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_107 : D2InvAtPrime (110 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_103 : ∀ q' ∈ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_103 : (103 : ℕ) ∉ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_103 : D2InvAtPrime (110 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_101 : ∀ q' ∈ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_101 : (101 : ℕ) ∉ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_101 : D2InvAtPrime (110 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_97 : D2InvAtPrime (110 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_89 : D2InvAtPrime (110 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_83 : D2InvAtPrime (110 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_79 : D2InvAtPrime (110 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_73 : D2InvAtPrime (110 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_71 : D2InvAtPrime (110 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_67 : D2InvAtPrime (110 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_61 : D2InvAtPrime (110 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_59 : D2InvAtPrime (110 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_53 : D2InvAtPrime (110 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_47 : D2InvAtPrime (110 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_43 : D2InvAtPrime (110 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_41 : D2InvAtPrime (110 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_37 : D2InvAtPrime (110 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))))) : Finset ℕ) := by decide
  have hD2109_hundredten_31 : D2InvAtPrime (110 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))))) : Finset ℕ) := by decide
  have hD2109_hundredten_29 : D2InvAtPrime (110 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11}))))) : Finset ℕ) := by decide
  have hD2109_hundredten_23 : D2InvAtPrime (110 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 7 (insert 3 ({2, 5, 11})))) : Finset ℕ) := by decide
  have hD2109_hundredten_19 : D2InvAtPrime (110 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_17 : ∀ q' ∈ (insert 13 (insert 7 (insert 3 ({2, 5, 11}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_17 : (17 : ℕ) ∉ (insert 13 (insert 7 (insert 3 ({2, 5, 11}))) : Finset ℕ) := by decide
  have hD2109_hundredten_17 : D2InvAtPrime (110 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_13 : ∀ q' ∈ (insert 7 (insert 3 ({2, 5, 11})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_13 : (13 : ℕ) ∉ (insert 7 (insert 3 ({2, 5, 11})) : Finset ℕ) := by decide
  have hD2109_hundredten_13 : D2InvAtPrime (110 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_7 : ∀ q' ∈ (insert 3 ({2, 5, 11}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_7 : (7 : ℕ) ∉ (insert 3 ({2, 5, 11}) : Finset ℕ) := by decide
  have hD2109_hundredten_7 : D2InvAtPrime (110 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP109_hundredten_3 : ∀ q' ∈ ({2, 5, 11} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm109_hundredten_3 : (3 : ℕ) ∉ ({2, 5, 11} : Finset ℕ) := by decide
  have hD2109_hundredten_3 : D2InvAtPrime (110 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredten_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm109_hundredten_109 hP109_hundredten_109 hD2109_hundredten_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm109_hundredten_107 hP109_hundredten_107 hD2109_hundredten_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm109_hundredten_103 hP109_hundredten_103 hD2109_hundredten_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm109_hundredten_101 hP109_hundredten_101 hD2109_hundredten_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm109_hundredten_97 hP109_hundredten_97 hD2109_hundredten_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm109_hundredten_89 hP109_hundredten_89 hD2109_hundredten_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm109_hundredten_83 hP109_hundredten_83 hD2109_hundredten_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm109_hundredten_79 hP109_hundredten_79 hD2109_hundredten_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm109_hundredten_73 hP109_hundredten_73 hD2109_hundredten_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm109_hundredten_71 hP109_hundredten_71 hD2109_hundredten_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm109_hundredten_67 hP109_hundredten_67 hD2109_hundredten_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm109_hundredten_61 hP109_hundredten_61 hD2109_hundredten_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm109_hundredten_59 hP109_hundredten_59 hD2109_hundredten_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm109_hundredten_53 hP109_hundredten_53 hD2109_hundredten_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm109_hundredten_47 hP109_hundredten_47 hD2109_hundredten_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm109_hundredten_43 hP109_hundredten_43 hD2109_hundredten_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm109_hundredten_41 hP109_hundredten_41 hD2109_hundredten_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm109_hundredten_37 hP109_hundredten_37 hD2109_hundredten_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm109_hundredten_31 hP109_hundredten_31 hD2109_hundredten_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm109_hundredten_29 hP109_hundredten_29 hD2109_hundredten_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm109_hundredten_23 hP109_hundredten_23 hD2109_hundredten_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm109_hundredten_19 hP109_hundredten_19 hD2109_hundredten_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm109_hundredten_17 hP109_hundredten_17 hD2109_hundredten_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm109_hundredten_13 hP109_hundredten_13 hD2109_hundredten_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm109_hundredten_7 hP109_hundredten_7 hD2109_hundredten_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm109_hundredten_3 hP109_hundredten_3 hD2109_hundredten_3, deltaSumOver_hundredten_2_5_11]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 110`** (`yB = 110`, value `263333193945161086768474816100547588463364484262248364763248201438752182970295989432524423215531398548666897 / 1426042191254361681191348820355536990280768754332322072271826015980633708640192019212399598509228032000000000 > 0`). -/
theorem deltaBasePosFour_hundredten : DeltaBasePosFour (110 : ℤ) := by
  refine ⟨110, by norm_num, ?_⟩
  rw [deltaSumOver_hundredten_primeSetUpTo_110]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 5 (110 : ℚ) = 1`, witness prime `5` for `HrAll`. -/
theorem padicValRat_5_hundredten : padicValRat 5 (110 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : padicValRat 5 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 2) by norm_num)]
  have hrval : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  have h11 : padicValRat 5 (11 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 11) by norm_num)]
  rw [show (110 : ℚ) = 2 * (5 * 11) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), h2, hrval, h11]
  norm_num

/-- **`HrAll 110` discharged** (witness prime 5, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredten : HrAll (110 : ℤ) :=
  HrAll_of_val_mem ⟨5, by norm_num, by norm_num, Or.inl padicValRat_5_hundredten⟩

/-- **Master-route corollary at `k = 110`: `(A 110).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 110`, `AbcConjecture`, and `HTADFour 110`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredten_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (110 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (110 : ℤ)) :
    (A (110 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨55, by norm_num⟩ hrAll_hundredten deltaBasePosFour_hundredten hU habc hhtad

end ProofGen.Erdos479
