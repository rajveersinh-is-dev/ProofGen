module

public import ProofGen.Erdos479.Phase104MoreK4
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 105 — Master corollaries at `k = 56, 58, 60, -12, -18, -22`

This file extends the Phase 104 master corollaries to the six values
`k ∈ {56, 58, 60, -12, -18, -22}` by exact replication of the
Phase 102/103/104 template (Phase 75/82 finite-check machinery,
Phase 73 `d2arith`, Phase 76/82 `sqfInt`/`quadDisc` values).  For each
`k` it discharges unconditionally:

- `HrAll k` via an odd prime witness `r₀` with
  `padicValRat r₀ (k : ℚ) ∈ {1, 2}` (`r₀ = 7, 29, 3, 3, 3, 11`
  respectively for `k = 56, 58, 60, -12, -18, -22`; valuation `2` at
  `k = -18`), using Phase 82's generic criterion `HrAll_of_val_mem`;
- `DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational
  values of `deltaSumOver k (primeSetUpTo yB)` recorded in the
  `deltaSumOver_<k>_primeSetUpTo_<yB>` theorems: primes `∤ k` are
  factored out by Phase 75's `deltaSumOver_insert_prime` (with
  `d2InvAtPrime_of_not_dvd`), leaving the base alternating sum over
  `{2} ∪ {odd p ∣ k}`, whose `arithC` terms are evaluated from the
  `d2arith` values.  Every `quarticArith` condition is false since
  `sqfInt k = sqfInt (4k) ∉ {±1}` for all six values
  (`sqfInt = 14, 58, 15, -3, -2, -22` respectively).

The `d2arith`/`arithC` numeral values below were cross-checked
against a Python mirror of the Phase 73/75 definitions before
generation; the mirror reproduces the known base sums exactly
(`k = 12 → 5/18`, `k = 20 → 41/160`, `k = 42 → 325/1512` over
`{2, 3, 7}`, and `k = 44 → 751/2420` over `{2, 11}` including its
full `primeSetUpTo 44` sum).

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

/-! ## k = 56 (witness prime 7, base primes {2, 7}) -/
theorem squarefree105_fiftysix_nat_14 : Squarefree (14 : ℕ) := by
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

theorem sqfInt105_fiftysix_base_7 : sqfInt (7 : ℤ) = 7 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 7).squarefree)

theorem sqfInt105_fiftysix_base_14 : sqfInt (14 : ℤ) = 14 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree105_fiftysix_nat_14)

theorem sqfInt105_fiftysix_self : sqfInt (56 : ℤ) = 14 := by
  rw [show (56 : ℤ) = (14 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_fiftysix_base_14]

theorem sqfInt105_fiftysix_four : sqfInt (224 : ℤ) = 14 := by
  rw [show (224 : ℤ) = (56 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt105_fiftysix_self]

theorem sqfInt105_fiftysix_56 : sqfInt (56 : ℤ) = 14 := by
  rw [show (56 : ℤ) = (14 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_fiftysix_base_14]
theorem sqfInt105_fiftysix_neg_56 : sqfInt (-56 : ℤ) = -14 := by
  rw [show (-56 : ℤ) = -(56 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_fiftysix_56]

theorem sqfInt105_fiftysix_112 : sqfInt (112 : ℤ) = 7 := by
  rw [show (112 : ℤ) = (7 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_fiftysix_base_7]
theorem sqfInt105_fiftysix_neg_112 : sqfInt (-112 : ℤ) = -7 := by
  rw [show (-112 : ℤ) = -(112 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_fiftysix_112]

theorem sqfInt105_fiftysix_7168 : sqfInt (7168 : ℤ) = 7 := by
  rw [show (7168 : ℤ) = (7 : ℤ) * (32 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_fiftysix_base_7]
theorem sqfInt105_fiftysix_neg_7168 : sqfInt (-7168 : ℤ) = -7 := by
  rw [show (-7168 : ℤ) = -(7168 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_fiftysix_7168]

theorem sqfInt105_fiftysix_1727094849536 : sqfInt (1727094849536 : ℤ) = 14 := by
  rw [show (1727094849536 : ℤ) = (14 : ℤ) * (351232 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_fiftysix_base_14]
theorem sqfInt105_fiftysix_neg_1727094849536 : sqfInt (-1727094849536 : ℤ) = -14 := by
  rw [show (-1727094849536 : ℤ) = -(1727094849536 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_fiftysix_1727094849536]

theorem sqfInt105_fiftysix_3454189699072 : sqfInt (3454189699072 : ℤ) = 7 := by
  rw [show (3454189699072 : ℤ) = (7 : ℤ) * (702464 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_fiftysix_base_7]
theorem sqfInt105_fiftysix_neg_3454189699072 : sqfInt (-3454189699072 : ℤ) = -7 := by
  rw [show (-3454189699072 : ℤ) = -(3454189699072 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_fiftysix_3454189699072]

theorem disc105_fiftysix_56 : (quadDisc (sqfInt (56 : ℤ))).natAbs = 56 := by
  rw [sqfInt105_fiftysix_56]; norm_num [quadDisc]
theorem disc105_fiftysix_neg_56 : (quadDisc (sqfInt (-56 : ℤ))).natAbs = 56 := by
  rw [sqfInt105_fiftysix_neg_56]; norm_num [quadDisc]

theorem disc105_fiftysix_112 : (quadDisc (sqfInt (112 : ℤ))).natAbs = 28 := by
  rw [sqfInt105_fiftysix_112]; norm_num [quadDisc]
theorem disc105_fiftysix_neg_112 : (quadDisc (sqfInt (-112 : ℤ))).natAbs = 7 := by
  rw [sqfInt105_fiftysix_neg_112]; norm_num [quadDisc]

theorem disc105_fiftysix_7168 : (quadDisc (sqfInt (7168 : ℤ))).natAbs = 28 := by
  rw [sqfInt105_fiftysix_7168]; norm_num [quadDisc]
theorem disc105_fiftysix_neg_7168 : (quadDisc (sqfInt (-7168 : ℤ))).natAbs = 7 := by
  rw [sqfInt105_fiftysix_neg_7168]; norm_num [quadDisc]

theorem disc105_fiftysix_1727094849536 : (quadDisc (sqfInt (1727094849536 : ℤ))).natAbs = 56 := by
  rw [sqfInt105_fiftysix_1727094849536]; norm_num [quadDisc]
theorem disc105_fiftysix_neg_1727094849536 : (quadDisc (sqfInt (-1727094849536 : ℤ))).natAbs = 56 := by
  rw [sqfInt105_fiftysix_neg_1727094849536]; norm_num [quadDisc]

theorem disc105_fiftysix_3454189699072 : (quadDisc (sqfInt (3454189699072 : ℤ))).natAbs = 28 := by
  rw [sqfInt105_fiftysix_3454189699072]; norm_num [quadDisc]
theorem disc105_fiftysix_neg_3454189699072 : (quadDisc (sqfInt (-3454189699072 : ℤ))).natAbs = 7 := by
  rw [sqfInt105_fiftysix_neg_3454189699072]; norm_num [quadDisc]

theorem not_quarticArith105_fiftysix (l : ℕ) : ¬ quarticArith l (56 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_fiftysix_self] at h <;> norm_num at h

theorem not_quarticArith105_fiftysix_four (l : ℕ) : ¬ quarticArith l (224 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_fiftysix_four] at h <;> norm_num at h

theorem factorization105_fiftysix_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization105_fiftysix_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization105_fiftysix_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization105_fiftysix_56 : (56 : ℕ).factorization 2 = 3 := by
  rw [show (56 : ℕ) = 2 ^ 3 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization105_fiftysix_112 : (112 : ℕ).factorization 2 = 4 := by
  rw [show (112 : ℕ) = 2 ^ 4 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem multiplicity105_fiftysix_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization105_fiftysix_14

theorem multiplicity105_fiftysix_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization105_fiftysix_28

theorem multiplicity105_fiftysix_56 : multiplicity 2 (56 : ℕ) = 3 := by
  rw [← Nat.factorization_def 56 Nat.prime_two]; exact factorization105_fiftysix_56

theorem multiplicity105_fiftysix_112 : multiplicity 2 (112 : ℕ) = 4 := by
  rw [← Nat.factorization_def 112 Nat.prime_two]; exact factorization105_fiftysix_112

theorem oddPart105_fiftysix_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization105_fiftysix_7]; norm_num
theorem oddPart105_fiftysix_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization105_fiftysix_14]; norm_num
theorem totient105_fiftysix_14 : (14 : ℕ).totient = 6 := by decide
theorem totient105_fiftysix_28 : (28 : ℕ).totient = 12 := by decide

theorem d2arith_fiftysix_1_1 : d2arith 1 1 56 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_1_2 : d2arith 1 2 56 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_1_7 : d2arith 1 7 56 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_1_14 : d2arith 1 14 56 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_2_1 : d2arith 2 1 56 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_2_2 : d2arith 2 2 56 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_2_7 : d2arith 2 7 56 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_2_14 : d2arith 2 14 56 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_7_1 : d2arith 7 1 56 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_7_2 : d2arith 7 2 56 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_7_7 : d2arith 7 7 56 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_7_14 : d2arith 7 14 56 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_14_1 : d2arith 14 1 56 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_14_2 : d2arith 14 2 56 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_14_7 : d2arith 14 7 56 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftysix_14_14 : d2arith 14 14 56 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftysix_neg_3454189699072, disc105_fiftysix_neg_1727094849536, disc105_fiftysix_neg_7168, disc105_fiftysix_neg_112, disc105_fiftysix_neg_56, disc105_fiftysix_56, disc105_fiftysix_112, disc105_fiftysix_7168, disc105_fiftysix_1727094849536, disc105_fiftysix_3454189699072, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftysix_14, multiplicity105_fiftysix_28, multiplicity105_fiftysix_56, multiplicity105_fiftysix_112, not_quarticArith105_fiftysix, not_quarticArith105_fiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_fiftysix_1_1 : arithC 56 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_1_2 : arithC 56 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_1_7 : arithC 56 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_1_7, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_1_14 : arithC 56 1 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_1_14, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_2_1 : arithC 56 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_2_2 : arithC 56 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_2_7 : arithC 56 2 7 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_2_7, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_2_14 : arithC 56 2 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_2_14, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_7_1 : arithC 56 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_7_1, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_7_2 : arithC 56 7 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_7_2, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_7_7 : arithC 56 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_7_7, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_7_14 : arithC 56 7 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_7_14, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_14_1 : arithC 56 14 1 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_14_1, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_14_2 : arithC 56 14 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_14_2, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_14_7 : arithC 56 14 7 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_14_7, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

theorem arithC_fiftysix_14_14 : arithC 56 14 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftysix_14_14, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftysix_7, oddPart105_fiftysix_14, totient_two_val, totient_four_val, totient105_fiftysix_14, totient105_fiftysix_28]

/-- The base alternating sum over `{2, 7}` at `k = 56`: exact value `709 / 2352`. -/
theorem deltaSumOver_fiftysix_two_7 : deltaSumOver 56 {2, 7} = 709 / 2352 := by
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
  norm_num [arithC_fiftysix_1_1, arithC_fiftysix_1_2, arithC_fiftysix_1_7, arithC_fiftysix_1_14, arithC_fiftysix_2_1, arithC_fiftysix_2_2, arithC_fiftysix_2_7, arithC_fiftysix_2_14, arithC_fiftysix_7_1, arithC_fiftysix_7_2, arithC_fiftysix_7_7, arithC_fiftysix_7_14, arithC_fiftysix_14_1, arithC_fiftysix_14_2, arithC_fiftysix_14_7, arithC_fiftysix_14_14]

theorem primeSetUpTo_fiftysix_eq : primeSetUpTo 56 = insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))) := by decide

/-- The base sum at `k = 56`, `yB = 56`: exact value `1968305741390268547039463908095942958899433431977 / 10513810675715619399384336179226145706527948800000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_fiftysix_primeSetUpTo_56 :
    deltaSumOver 56 (primeSetUpTo 56) = 1968305741390268547039463908095942958899433431977 / 10513810675715619399384336179226145706527948800000 := by
  have hP105_fiftysix_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))) : Finset ℕ) := by decide
  have hD2105_fiftysix_53 : D2InvAtPrime (56 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))) : Finset ℕ) := by decide
  have hD2105_fiftysix_47 : D2InvAtPrime (56 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))) : Finset ℕ) := by decide
  have hD2105_fiftysix_43 : D2InvAtPrime (56 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))) : Finset ℕ) := by decide
  have hD2105_fiftysix_41 : D2InvAtPrime (56 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))) : Finset ℕ) := by decide
  have hD2105_fiftysix_37 : D2InvAtPrime (56 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))) : Finset ℕ) := by decide
  have hD2105_fiftysix_31 : D2InvAtPrime (56 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))) : Finset ℕ) := by decide
  have hD2105_fiftysix_29 : D2InvAtPrime (56 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))) : Finset ℕ) := by decide
  have hD2105_fiftysix_23 : D2InvAtPrime (56 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))) : Finset ℕ) := by decide
  have hD2105_fiftysix_19 : D2InvAtPrime (56 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))) : Finset ℕ) := by decide
  have hD2105_fiftysix_17 : D2InvAtPrime (56 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_13 : ∀ q' ∈ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_13 : (13 : ℕ) ∉ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ) := by decide
  have hD2105_fiftysix_13 : D2InvAtPrime (56 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_11 : ∀ q' ∈ (insert 5 (insert 3 ({2, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_11 : (11 : ℕ) ∉ (insert 5 (insert 3 ({2, 7})) : Finset ℕ) := by decide
  have hD2105_fiftysix_11 : D2InvAtPrime (56 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_5 : ∀ q' ∈ (insert 3 ({2, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm105_fiftysix_5 : (5 : ℕ) ∉ (insert 3 ({2, 7}) : Finset ℕ) := by decide
  have hD2105_fiftysix_5 : D2InvAtPrime (56 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftysix_3 : ∀ q' ∈ ({2, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm105_fiftysix_3 : (3 : ℕ) ∉ ({2, 7} : Finset ℕ) := by decide
  have hD2105_fiftysix_3 : D2InvAtPrime (56 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_fiftysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm105_fiftysix_53 hP105_fiftysix_53 hD2105_fiftysix_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm105_fiftysix_47 hP105_fiftysix_47 hD2105_fiftysix_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm105_fiftysix_43 hP105_fiftysix_43 hD2105_fiftysix_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm105_fiftysix_41 hP105_fiftysix_41 hD2105_fiftysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm105_fiftysix_37 hP105_fiftysix_37 hD2105_fiftysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm105_fiftysix_31 hP105_fiftysix_31 hD2105_fiftysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm105_fiftysix_29 hP105_fiftysix_29 hD2105_fiftysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm105_fiftysix_23 hP105_fiftysix_23 hD2105_fiftysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm105_fiftysix_19 hP105_fiftysix_19 hD2105_fiftysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm105_fiftysix_17 hP105_fiftysix_17 hD2105_fiftysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm105_fiftysix_13 hP105_fiftysix_13 hD2105_fiftysix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm105_fiftysix_11 hP105_fiftysix_11 hD2105_fiftysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm105_fiftysix_5 hP105_fiftysix_5 hD2105_fiftysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm105_fiftysix_3 hP105_fiftysix_3 hD2105_fiftysix_3, deltaSumOver_fiftysix_two_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 56`** (`yB = 56`, value `1968305741390268547039463908095942958899433431977 / 10513810675715619399384336179226145706527948800000 > 0`). -/
theorem deltaBasePosFour_fiftysix : DeltaBasePosFour (56 : ℤ) := by
  refine ⟨56, by norm_num, ?_⟩
  rw [deltaSumOver_fiftysix_primeSetUpTo_56]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 7 (56 : ℚ) = 1`, witness prime `7` for `HrAll`. -/
theorem padicValRat_7_fiftysix : padicValRat 7 (56 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h2 : padicValRat 7 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 7)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (7 ∣ 2) by norm_num)]
  have hrval : padicValRat 7 (7 : ℚ) = 1 := by
    have h := padicValRat.self (p := 7) (by norm_num : (1 : ℕ) < 7)
    simpa using h
  rw [show (56 : ℚ) = 2 ^ 3 * 7 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 56` discharged** (witness prime `7`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_fiftysix : HrAll (56 : ℤ) :=
  HrAll_of_val_mem ⟨7, by norm_num, by norm_num, Or.inl padicValRat_7_fiftysix⟩

/-- **Master-route corollary at `k = 56`: `(A 56).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 56`, `AbcConjecture`, and `HTADFour 56`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_fiftysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (56 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (56 : ℤ)) :
    (A (56 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨28, by norm_num⟩ hrAll_fiftysix deltaBasePosFour_fiftysix hU habc hhtad
/-! ## k = 58 (witness prime 29, base primes {2, 29}) -/
theorem squarefree105_fiftyeight_nat_58 : Squarefree (58 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 58 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt105_fiftyeight_base_29 : sqfInt (29 : ℤ) = 29 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 29).squarefree)

theorem sqfInt105_fiftyeight_base_58 : sqfInt (58 : ℤ) = 58 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree105_fiftyeight_nat_58)

theorem sqfInt105_fiftyeight_self : sqfInt (58 : ℤ) = 58 := by
  exact sqfInt105_fiftyeight_base_58

theorem sqfInt105_fiftyeight_four : sqfInt (232 : ℤ) = 58 := by
  rw [show (232 : ℤ) = (58 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt105_fiftyeight_self]

theorem sqfInt105_fiftyeight_58 : sqfInt (58 : ℤ) = 58 := by
  exact sqfInt105_fiftyeight_base_58
theorem sqfInt105_fiftyeight_neg_58 : sqfInt (-58 : ℤ) = -58 := by
  rw [show (-58 : ℤ) = -(58 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_fiftyeight_58]

theorem sqfInt105_fiftyeight_116 : sqfInt (116 : ℤ) = 29 := by
  rw [show (116 : ℤ) = (29 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_fiftyeight_base_29]
theorem sqfInt105_fiftyeight_neg_116 : sqfInt (-116 : ℤ) = -29 := by
  rw [show (-116 : ℤ) = -(116 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_fiftyeight_116]

theorem sqfInt105_fiftyeight_31138512896 : sqfInt (31138512896 : ℤ) = 29 := by
  rw [show (31138512896 : ℤ) = (29 : ℤ) * (32768 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_fiftyeight_base_29]
theorem sqfInt105_fiftyeight_neg_31138512896 : sqfInt (-31138512896 : ℤ) = -29 := by
  rw [show (-31138512896 : ℤ) = -(31138512896 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_fiftyeight_31138512896]

theorem sqfInt105_fiftyeight_1378516006777431104836763434029972462511887354953728 : sqfInt (1378516006777431104836763434029972462511887354953728 : ℤ) = 58 := by
  rw [show (1378516006777431104836763434029972462511887354953728 : ℤ) = (58 : ℤ) * (4875194084160298409672704 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_fiftyeight_base_58]
theorem sqfInt105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728 : sqfInt (-1378516006777431104836763434029972462511887354953728 : ℤ) = -58 := by
  rw [show (-1378516006777431104836763434029972462511887354953728 : ℤ) = -(1378516006777431104836763434029972462511887354953728 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_fiftyeight_1378516006777431104836763434029972462511887354953728]

theorem sqfInt105_fiftyeight_2757032013554862209673526868059944925023774709907456 : sqfInt (2757032013554862209673526868059944925023774709907456 : ℤ) = 29 := by
  rw [show (2757032013554862209673526868059944925023774709907456 : ℤ) = (29 : ℤ) * (9750388168320596819345408 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_fiftyeight_base_29]
theorem sqfInt105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456 : sqfInt (-2757032013554862209673526868059944925023774709907456 : ℤ) = -29 := by
  rw [show (-2757032013554862209673526868059944925023774709907456 : ℤ) = -(2757032013554862209673526868059944925023774709907456 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_fiftyeight_2757032013554862209673526868059944925023774709907456]

theorem disc105_fiftyeight_58 : (quadDisc (sqfInt (58 : ℤ))).natAbs = 232 := by
  rw [sqfInt105_fiftyeight_58]; norm_num [quadDisc]
theorem disc105_fiftyeight_neg_58 : (quadDisc (sqfInt (-58 : ℤ))).natAbs = 232 := by
  rw [sqfInt105_fiftyeight_neg_58]; norm_num [quadDisc]

theorem disc105_fiftyeight_116 : (quadDisc (sqfInt (116 : ℤ))).natAbs = 29 := by
  rw [sqfInt105_fiftyeight_116]; norm_num [quadDisc]
theorem disc105_fiftyeight_neg_116 : (quadDisc (sqfInt (-116 : ℤ))).natAbs = 116 := by
  rw [sqfInt105_fiftyeight_neg_116]; norm_num [quadDisc]

theorem disc105_fiftyeight_31138512896 : (quadDisc (sqfInt (31138512896 : ℤ))).natAbs = 29 := by
  rw [sqfInt105_fiftyeight_31138512896]; norm_num [quadDisc]
theorem disc105_fiftyeight_neg_31138512896 : (quadDisc (sqfInt (-31138512896 : ℤ))).natAbs = 116 := by
  rw [sqfInt105_fiftyeight_neg_31138512896]; norm_num [quadDisc]

theorem disc105_fiftyeight_1378516006777431104836763434029972462511887354953728 : (quadDisc (sqfInt (1378516006777431104836763434029972462511887354953728 : ℤ))).natAbs = 232 := by
  rw [sqfInt105_fiftyeight_1378516006777431104836763434029972462511887354953728]; norm_num [quadDisc]
theorem disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728 : (quadDisc (sqfInt (-1378516006777431104836763434029972462511887354953728 : ℤ))).natAbs = 232 := by
  rw [sqfInt105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728]; norm_num [quadDisc]

theorem disc105_fiftyeight_2757032013554862209673526868059944925023774709907456 : (quadDisc (sqfInt (2757032013554862209673526868059944925023774709907456 : ℤ))).natAbs = 29 := by
  rw [sqfInt105_fiftyeight_2757032013554862209673526868059944925023774709907456]; norm_num [quadDisc]
theorem disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456 : (quadDisc (sqfInt (-2757032013554862209673526868059944925023774709907456 : ℤ))).natAbs = 116 := by
  rw [sqfInt105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456]; norm_num [quadDisc]

theorem not_quarticArith105_fiftyeight (l : ℕ) : ¬ quarticArith l (58 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_fiftyeight_self] at h <;> norm_num at h

theorem not_quarticArith105_fiftyeight_four (l : ℕ) : ¬ quarticArith l (232 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_fiftyeight_four] at h <;> norm_num at h

theorem factorization105_fiftyeight_29 : (29 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization105_fiftyeight_58 : (58 : ℕ).factorization 2 = 1 := by
  rw [show (58 : ℕ) = 2 * 29 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 29) by norm_num)]

theorem factorization105_fiftyeight_116 : (116 : ℕ).factorization 2 = 2 := by
  rw [show (116 : ℕ) = 2 ^ 2 * 29 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 29) by norm_num)]

theorem multiplicity105_fiftyeight_58 : multiplicity 2 (58 : ℕ) = 1 := by
  rw [← Nat.factorization_def 58 Nat.prime_two]; exact factorization105_fiftyeight_58

theorem multiplicity105_fiftyeight_116 : multiplicity 2 (116 : ℕ) = 2 := by
  rw [← Nat.factorization_def 116 Nat.prime_two]; exact factorization105_fiftyeight_116

theorem oddPart105_fiftyeight_29 : oddPartN 29 = 29 := by
  unfold oddPartN; rw [factorization105_fiftyeight_29]; norm_num
theorem oddPart105_fiftyeight_58 : oddPartN 58 = 29 := by
  unfold oddPartN; rw [factorization105_fiftyeight_58]; norm_num
theorem totient105_fiftyeight_58 : (58 : ℕ).totient = 28 := by decide
theorem totient105_fiftyeight_116 : (116 : ℕ).totient = 56 := by decide

theorem d2arith_fiftyeight_1_1 : d2arith 1 1 58 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_1_2 : d2arith 1 2 58 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_1_29 : d2arith 1 29 58 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_1_58 : d2arith 1 58 58 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_2_1 : d2arith 2 1 58 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_2_2 : d2arith 2 2 58 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_2_29 : d2arith 2 29 58 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_2_58 : d2arith 2 58 58 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_29_1 : d2arith 29 1 58 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_29_2 : d2arith 29 2 58 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_29_29 : d2arith 29 29 58 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_29_58 : d2arith 29 58 58 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_58_1 : d2arith 58 1 58 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_58_2 : d2arith 58 2 58 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_58_29 : d2arith 58 29 58 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_fiftyeight_58_58 : d2arith 58 58 58 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, disc105_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_neg_31138512896, disc105_fiftyeight_neg_116, disc105_fiftyeight_neg_58, disc105_fiftyeight_58, disc105_fiftyeight_116, disc105_fiftyeight_31138512896, disc105_fiftyeight_1378516006777431104836763434029972462511887354953728, disc105_fiftyeight_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_fiftyeight_58, multiplicity105_fiftyeight_116, not_quarticArith105_fiftyeight, not_quarticArith105_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_fiftyeight_1_1 : arithC 58 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_1_2 : arithC 58 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_1_29 : arithC 58 1 29 = 1 / 1624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_1_29, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_1_58 : arithC 58 1 58 = 1 / 6496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_1_58, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_2_1 : arithC 58 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_2_2 : arithC 58 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_2_29 : arithC 58 2 29 = 1 / 3248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_2_29, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_2_58 : arithC 58 2 58 = 1 / 6496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_2_58, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_29_1 : arithC 58 29 1 = 1 / 1624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_29_1, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_29_2 : arithC 58 29 2 = 1 / 6496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_29_2, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_29_29 : arithC 58 29 29 = 1 / 47096 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_29_29, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_29_58 : arithC 58 29 58 = 1 / 188384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_29_58, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_58_1 : arithC 58 58 1 = 1 / 3248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_58_1, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_58_2 : arithC 58 58 2 = 1 / 6496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_58_2, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_58_29 : arithC 58 58 29 = 1 / 94192 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_58_29, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

theorem arithC_fiftyeight_58_58 : arithC 58 58 58 = 1 / 188384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_fiftyeight_58_58, oddPartN_one_val, oddPartN_two_val, oddPart105_fiftyeight_29, oddPart105_fiftyeight_58, totient_two_val, totient_four_val, totient105_fiftyeight_58, totient105_fiftyeight_116]

/-- The base alternating sum over `{2, 29}` at `k = 58`: exact value `14689 / 47096`. -/
theorem deltaSumOver_fiftyeight_two_29 : deltaSumOver 58 {2, 29} = 14689 / 47096 := by
  have hpow : ({2, 29} : Finset ℕ).powerset = {∅, {2}, {29}, {2, 29}} := by decide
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
  norm_num [arithC_fiftyeight_1_1, arithC_fiftyeight_1_2, arithC_fiftyeight_1_29, arithC_fiftyeight_1_58, arithC_fiftyeight_2_1, arithC_fiftyeight_2_2, arithC_fiftyeight_2_29, arithC_fiftyeight_2_58, arithC_fiftyeight_29_1, arithC_fiftyeight_29_2, arithC_fiftyeight_29_29, arithC_fiftyeight_29_58, arithC_fiftyeight_58_1, arithC_fiftyeight_58_2, arithC_fiftyeight_58_29, arithC_fiftyeight_58_58]

theorem primeSetUpTo_fiftyeight_eq : primeSetUpTo 58 = insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))) := by decide

/-- The base sum at `k = 58`, `yB = 58`: exact value `13183831565074628905508359033367405460504010531 / 71039261322402833779623893102879362881945600000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_fiftyeight_primeSetUpTo_58 :
    deltaSumOver 58 (primeSetUpTo 58) = 13183831565074628905508359033367405460504010531 / 71039261322402833779623893102879362881945600000 := by
  have hP105_fiftyeight_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_53 : D2InvAtPrime (58 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_47 : D2InvAtPrime (58 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_43 : D2InvAtPrime (58 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_41 : D2InvAtPrime (58 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_37 : ∀ q' ∈ (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_37 : (37 : ℕ) ∉ (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_37 : D2InvAtPrime (58 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_31 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_31 : (31 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_31 : D2InvAtPrime (58 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_23 : D2InvAtPrime (58 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_19 : D2InvAtPrime (58 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_17 : D2InvAtPrime (58 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_13 : D2InvAtPrime (58 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 29}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 29}))) : Finset ℕ) := by decide
  have hD2105_fiftyeight_11 : D2InvAtPrime (58 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 29})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 29})) : Finset ℕ) := by decide
  have hD2105_fiftyeight_7 : D2InvAtPrime (58 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_5 : ∀ q' ∈ (insert 3 ({2, 29}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm105_fiftyeight_5 : (5 : ℕ) ∉ (insert 3 ({2, 29}) : Finset ℕ) := by decide
  have hD2105_fiftyeight_5 : D2InvAtPrime (58 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_fiftyeight_3 : ∀ q' ∈ ({2, 29} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm105_fiftyeight_3 : (3 : ℕ) ∉ ({2, 29} : Finset ℕ) := by decide
  have hD2105_fiftyeight_3 : D2InvAtPrime (58 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_fiftyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm105_fiftyeight_53 hP105_fiftyeight_53 hD2105_fiftyeight_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm105_fiftyeight_47 hP105_fiftyeight_47 hD2105_fiftyeight_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm105_fiftyeight_43 hP105_fiftyeight_43 hD2105_fiftyeight_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm105_fiftyeight_41 hP105_fiftyeight_41 hD2105_fiftyeight_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm105_fiftyeight_37 hP105_fiftyeight_37 hD2105_fiftyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm105_fiftyeight_31 hP105_fiftyeight_31 hD2105_fiftyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm105_fiftyeight_23 hP105_fiftyeight_23 hD2105_fiftyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm105_fiftyeight_19 hP105_fiftyeight_19 hD2105_fiftyeight_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm105_fiftyeight_17 hP105_fiftyeight_17 hD2105_fiftyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm105_fiftyeight_13 hP105_fiftyeight_13 hD2105_fiftyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm105_fiftyeight_11 hP105_fiftyeight_11 hD2105_fiftyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm105_fiftyeight_7 hP105_fiftyeight_7 hD2105_fiftyeight_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm105_fiftyeight_5 hP105_fiftyeight_5 hD2105_fiftyeight_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm105_fiftyeight_3 hP105_fiftyeight_3 hD2105_fiftyeight_3, deltaSumOver_fiftyeight_two_29]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 58`** (`yB = 58`, value `13183831565074628905508359033367405460504010531 / 71039261322402833779623893102879362881945600000 > 0`). -/
theorem deltaBasePosFour_fiftyeight : DeltaBasePosFour (58 : ℤ) := by
  refine ⟨58, by norm_num, ?_⟩
  rw [deltaSumOver_fiftyeight_primeSetUpTo_58]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 29 (58 : ℚ) = 1`, witness prime `29` for `HrAll`. -/
theorem padicValRat_29_fiftyeight : padicValRat 29 (58 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have h2 : padicValRat 29 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 29)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (29 ∣ 2) by norm_num)]
  have hrval : padicValRat 29 (29 : ℚ) = 1 := by
    have h := padicValRat.self (p := 29) (by norm_num : (1 : ℕ) < 29)
    simpa using h
  rw [show (58 : ℚ) = 2 * 29 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 58` discharged** (witness prime `29`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_fiftyeight : HrAll (58 : ℤ) :=
  HrAll_of_val_mem ⟨29, by norm_num, by norm_num, Or.inl padicValRat_29_fiftyeight⟩

/-- **Master-route corollary at `k = 58`: `(A 58).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 58`, `AbcConjecture`, and `HTADFour 58`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_fiftyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (58 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (58 : ℤ)) :
    (A (58 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨29, by norm_num⟩ hrAll_fiftyeight deltaBasePosFour_fiftyeight hU habc hhtad
/-! ## k = 60 (witness prime 3, base primes {2, 3, 5}) -/
theorem squarefree105_sixty_nat_15 : Squarefree (15 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 15 := Nat.le_of_dvd (by norm_num) hx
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

theorem squarefree105_sixty_nat_30 : Squarefree (30 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 30 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt105_sixty_base_15 : sqfInt (15 : ℤ) = 15 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree105_sixty_nat_15)

theorem sqfInt105_sixty_base_30 : sqfInt (30 : ℤ) = 30 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree105_sixty_nat_30)

theorem sqfInt105_sixty_self : sqfInt (60 : ℤ) = 15 := by
  rw [show (60 : ℤ) = (15 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_15]

theorem sqfInt105_sixty_four : sqfInt (240 : ℤ) = 15 := by
  rw [show (240 : ℤ) = (60 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt105_sixty_self]

theorem sqfInt105_sixty_60 : sqfInt (60 : ℤ) = 15 := by
  rw [show (60 : ℤ) = (15 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_15]
theorem sqfInt105_sixty_neg_60 : sqfInt (-60 : ℤ) = -15 := by
  rw [show (-60 : ℤ) = -(60 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_60]

theorem sqfInt105_sixty_120 : sqfInt (120 : ℤ) = 30 := by
  rw [show (120 : ℤ) = (30 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_30]
theorem sqfInt105_sixty_neg_120 : sqfInt (-120 : ℤ) = -30 := by
  rw [show (-120 : ℤ) = -(120 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_120]

theorem sqfInt105_sixty_480 : sqfInt (480 : ℤ) = 30 := by
  rw [show (480 : ℤ) = (30 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_30]
theorem sqfInt105_sixty_neg_480 : sqfInt (-480 : ℤ) = -30 := by
  rw [show (-480 : ℤ) = -(480 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_480]

theorem sqfInt105_sixty_1920 : sqfInt (1920 : ℤ) = 30 := by
  rw [show (1920 : ℤ) = (30 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_30]
theorem sqfInt105_sixty_neg_1920 : sqfInt (-1920 : ℤ) = -30 := by
  rw [show (-1920 : ℤ) = -(1920 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_1920]

theorem sqfInt105_sixty_216000 : sqfInt (216000 : ℤ) = 15 := by
  rw [show (216000 : ℤ) = (15 : ℤ) * (120 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_15]
theorem sqfInt105_sixty_neg_216000 : sqfInt (-216000 : ℤ) = -15 := by
  rw [show (-216000 : ℤ) = -(216000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_216000]

theorem sqfInt105_sixty_432000 : sqfInt (432000 : ℤ) = 30 := by
  rw [show (432000 : ℤ) = (30 : ℤ) * (120 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_30]
theorem sqfInt105_sixty_neg_432000 : sqfInt (-432000 : ℤ) = -30 := by
  rw [show (-432000 : ℤ) = -(432000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_432000]

theorem sqfInt105_sixty_1966080 : sqfInt (1966080 : ℤ) = 30 := by
  rw [show (1966080 : ℤ) = (30 : ℤ) * (256 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_30]
theorem sqfInt105_sixty_neg_1966080 : sqfInt (-1966080 : ℤ) = -30 := by
  rw [show (-1966080 : ℤ) = -(1966080 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_1966080]

theorem sqfInt105_sixty_6912000 : sqfInt (6912000 : ℤ) = 30 := by
  rw [show (6912000 : ℤ) = (30 : ℤ) * (480 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_30]
theorem sqfInt105_sixty_neg_6912000 : sqfInt (-6912000 : ℤ) = -30 := by
  rw [show (-6912000 : ℤ) = -(6912000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_6912000]

theorem sqfInt105_sixty_777600000 : sqfInt (777600000 : ℤ) = 15 := by
  rw [show (777600000 : ℤ) = (15 : ℤ) * (7200 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_15]
theorem sqfInt105_sixty_neg_777600000 : sqfInt (-777600000 : ℤ) = -15 := by
  rw [show (-777600000 : ℤ) = -(777600000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_777600000]

theorem sqfInt105_sixty_1555200000 : sqfInt (1555200000 : ℤ) = 30 := by
  rw [show (1555200000 : ℤ) = (30 : ℤ) * (7200 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_30]
theorem sqfInt105_sixty_neg_1555200000 : sqfInt (-1555200000 : ℤ) = -30 := by
  rw [show (-1555200000 : ℤ) = -(1555200000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_1555200000]

theorem sqfInt105_sixty_6220800000 : sqfInt (6220800000 : ℤ) = 30 := by
  rw [show (6220800000 : ℤ) = (30 : ℤ) * (14400 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_30]
theorem sqfInt105_sixty_neg_6220800000 : sqfInt (-6220800000 : ℤ) = -30 := by
  rw [show (-6220800000 : ℤ) = -(6220800000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_6220800000]

theorem sqfInt105_sixty_470184984576000000000000000 : sqfInt (470184984576000000000000000 : ℤ) = 15 := by
  rw [show (470184984576000000000000000 : ℤ) = (15 : ℤ) * (5598720000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_15]
theorem sqfInt105_sixty_neg_470184984576000000000000000 : sqfInt (-470184984576000000000000000 : ℤ) = -15 := by
  rw [show (-470184984576000000000000000 : ℤ) = -(470184984576000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_470184984576000000000000000]

theorem sqfInt105_sixty_940369969152000000000000000 : sqfInt (940369969152000000000000000 : ℤ) = 30 := by
  rw [show (940369969152000000000000000 : ℤ) = (30 : ℤ) * (5598720000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_sixty_base_30]
theorem sqfInt105_sixty_neg_940369969152000000000000000 : sqfInt (-940369969152000000000000000 : ℤ) = -30 := by
  rw [show (-940369969152000000000000000 : ℤ) = -(940369969152000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_sixty_940369969152000000000000000]

theorem disc105_sixty_60 : (quadDisc (sqfInt (60 : ℤ))).natAbs = 60 := by
  rw [sqfInt105_sixty_60]; norm_num [quadDisc]
theorem disc105_sixty_neg_60 : (quadDisc (sqfInt (-60 : ℤ))).natAbs = 15 := by
  rw [sqfInt105_sixty_neg_60]; norm_num [quadDisc]

theorem disc105_sixty_120 : (quadDisc (sqfInt (120 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_120]; norm_num [quadDisc]
theorem disc105_sixty_neg_120 : (quadDisc (sqfInt (-120 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_neg_120]; norm_num [quadDisc]

theorem disc105_sixty_480 : (quadDisc (sqfInt (480 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_480]; norm_num [quadDisc]
theorem disc105_sixty_neg_480 : (quadDisc (sqfInt (-480 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_neg_480]; norm_num [quadDisc]

theorem disc105_sixty_1920 : (quadDisc (sqfInt (1920 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_1920]; norm_num [quadDisc]
theorem disc105_sixty_neg_1920 : (quadDisc (sqfInt (-1920 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_neg_1920]; norm_num [quadDisc]

theorem disc105_sixty_216000 : (quadDisc (sqfInt (216000 : ℤ))).natAbs = 60 := by
  rw [sqfInt105_sixty_216000]; norm_num [quadDisc]
theorem disc105_sixty_neg_216000 : (quadDisc (sqfInt (-216000 : ℤ))).natAbs = 15 := by
  rw [sqfInt105_sixty_neg_216000]; norm_num [quadDisc]

theorem disc105_sixty_432000 : (quadDisc (sqfInt (432000 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_432000]; norm_num [quadDisc]
theorem disc105_sixty_neg_432000 : (quadDisc (sqfInt (-432000 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_neg_432000]; norm_num [quadDisc]

theorem disc105_sixty_1966080 : (quadDisc (sqfInt (1966080 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_1966080]; norm_num [quadDisc]
theorem disc105_sixty_neg_1966080 : (quadDisc (sqfInt (-1966080 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_neg_1966080]; norm_num [quadDisc]

theorem disc105_sixty_6912000 : (quadDisc (sqfInt (6912000 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_6912000]; norm_num [quadDisc]
theorem disc105_sixty_neg_6912000 : (quadDisc (sqfInt (-6912000 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_neg_6912000]; norm_num [quadDisc]

theorem disc105_sixty_777600000 : (quadDisc (sqfInt (777600000 : ℤ))).natAbs = 60 := by
  rw [sqfInt105_sixty_777600000]; norm_num [quadDisc]
theorem disc105_sixty_neg_777600000 : (quadDisc (sqfInt (-777600000 : ℤ))).natAbs = 15 := by
  rw [sqfInt105_sixty_neg_777600000]; norm_num [quadDisc]

theorem disc105_sixty_1555200000 : (quadDisc (sqfInt (1555200000 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_1555200000]; norm_num [quadDisc]
theorem disc105_sixty_neg_1555200000 : (quadDisc (sqfInt (-1555200000 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_neg_1555200000]; norm_num [quadDisc]

theorem disc105_sixty_6220800000 : (quadDisc (sqfInt (6220800000 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_6220800000]; norm_num [quadDisc]
theorem disc105_sixty_neg_6220800000 : (quadDisc (sqfInt (-6220800000 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_neg_6220800000]; norm_num [quadDisc]

theorem disc105_sixty_470184984576000000000000000 : (quadDisc (sqfInt (470184984576000000000000000 : ℤ))).natAbs = 60 := by
  rw [sqfInt105_sixty_470184984576000000000000000]; norm_num [quadDisc]
theorem disc105_sixty_neg_470184984576000000000000000 : (quadDisc (sqfInt (-470184984576000000000000000 : ℤ))).natAbs = 15 := by
  rw [sqfInt105_sixty_neg_470184984576000000000000000]; norm_num [quadDisc]

theorem disc105_sixty_940369969152000000000000000 : (quadDisc (sqfInt (940369969152000000000000000 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_940369969152000000000000000]; norm_num [quadDisc]
theorem disc105_sixty_neg_940369969152000000000000000 : (quadDisc (sqfInt (-940369969152000000000000000 : ℤ))).natAbs = 120 := by
  rw [sqfInt105_sixty_neg_940369969152000000000000000]; norm_num [quadDisc]

theorem not_quarticArith105_sixty (l : ℕ) : ¬ quarticArith l (60 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_sixty_self] at h <;> norm_num at h

theorem not_quarticArith105_sixty_four (l : ℕ) : ¬ quarticArith l (240 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_sixty_four] at h <;> norm_num at h

theorem factorization105_sixty_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization105_sixty_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization105_sixty_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization105_sixty_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization105_sixty_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization105_sixty_15 : (15 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization105_sixty_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization105_sixty_30 : (30 : ℕ).factorization 2 = 1 := by
  rw [show (30 : ℕ) = 2 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]

theorem factorization105_sixty_60 : (60 : ℕ).factorization 2 = 2 := by
  rw [show (60 : ℕ) = 2 ^ 2 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]

theorem factorization105_sixty_120 : (120 : ℕ).factorization 2 = 3 := by
  rw [show (120 : ℕ) = 2 ^ 3 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]

theorem multiplicity105_sixty_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization105_sixty_6

theorem multiplicity105_sixty_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization105_sixty_10

theorem multiplicity105_sixty_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization105_sixty_12

theorem multiplicity105_sixty_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization105_sixty_20

theorem multiplicity105_sixty_30 : multiplicity 2 (30 : ℕ) = 1 := by
  rw [← Nat.factorization_def 30 Nat.prime_two]; exact factorization105_sixty_30

theorem multiplicity105_sixty_60 : multiplicity 2 (60 : ℕ) = 2 := by
  rw [← Nat.factorization_def 60 Nat.prime_two]; exact factorization105_sixty_60

theorem multiplicity105_sixty_120 : multiplicity 2 (120 : ℕ) = 3 := by
  rw [← Nat.factorization_def 120 Nat.prime_two]; exact factorization105_sixty_120

theorem oddPart105_sixty_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization105_sixty_3]; norm_num
theorem oddPart105_sixty_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization105_sixty_5]; norm_num
theorem oddPart105_sixty_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization105_sixty_6]; norm_num
theorem oddPart105_sixty_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization105_sixty_10]; norm_num
theorem oddPart105_sixty_15 : oddPartN 15 = 15 := by
  unfold oddPartN; rw [factorization105_sixty_15]; norm_num
theorem oddPart105_sixty_30 : oddPartN 30 = 15 := by
  unfold oddPartN; rw [factorization105_sixty_30]; norm_num
theorem totient105_sixty_6 : (6 : ℕ).totient = 2 := by decide
theorem totient105_sixty_10 : (10 : ℕ).totient = 4 := by decide
theorem totient105_sixty_12 : (12 : ℕ).totient = 4 := by decide
theorem totient105_sixty_20 : (20 : ℕ).totient = 8 := by decide
theorem totient105_sixty_30 : (30 : ℕ).totient = 8 := by decide
theorem totient105_sixty_60 : (60 : ℕ).totient = 16 := by decide

theorem d2arith_sixty_1_1 : d2arith 1 1 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_1_2 : d2arith 1 2 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_1_3 : d2arith 1 3 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_1_5 : d2arith 1 5 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_1_6 : d2arith 1 6 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_1_10 : d2arith 1 10 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_1_15 : d2arith 1 15 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_1_30 : d2arith 1 30 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_2_1 : d2arith 2 1 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_2_2 : d2arith 2 2 60 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_2_3 : d2arith 2 3 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_2_5 : d2arith 2 5 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_2_6 : d2arith 2 6 60 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_2_10 : d2arith 2 10 60 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_2_15 : d2arith 2 15 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_2_30 : d2arith 2 30 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_3_1 : d2arith 3 1 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_3_2 : d2arith 3 2 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_3_3 : d2arith 3 3 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_3_5 : d2arith 3 5 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_3_6 : d2arith 3 6 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_3_10 : d2arith 3 10 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_3_15 : d2arith 3 15 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_3_30 : d2arith 3 30 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_5_1 : d2arith 5 1 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_5_2 : d2arith 5 2 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_5_3 : d2arith 5 3 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_5_5 : d2arith 5 5 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_5_6 : d2arith 5 6 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_5_10 : d2arith 5 10 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_5_15 : d2arith 5 15 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_5_30 : d2arith 5 30 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_6_1 : d2arith 6 1 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_6_2 : d2arith 6 2 60 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_6_3 : d2arith 6 3 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_6_5 : d2arith 6 5 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_6_6 : d2arith 6 6 60 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_6_10 : d2arith 6 10 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_6_15 : d2arith 6 15 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_6_30 : d2arith 6 30 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_10_1 : d2arith 10 1 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_10_2 : d2arith 10 2 60 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_10_3 : d2arith 10 3 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_10_5 : d2arith 10 5 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_10_6 : d2arith 10 6 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_10_10 : d2arith 10 10 60 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_10_15 : d2arith 10 15 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_10_30 : d2arith 10 30 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_15_1 : d2arith 15 1 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_15_2 : d2arith 15 2 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_15_3 : d2arith 15 3 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_15_5 : d2arith 15 5 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_15_6 : d2arith 15 6 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_15_10 : d2arith 15 10 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_15_15 : d2arith 15 15 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_15_30 : d2arith 15 30 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_30_1 : d2arith 30 1 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_30_2 : d2arith 30 2 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_30_3 : d2arith 30 3 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_30_5 : d2arith 30 5 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_30_6 : d2arith 30 6 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_30_10 : d2arith 30 10 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_30_15 : d2arith 30 15 60 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixty_30_30 : d2arith 30 30 60 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_sixty_neg_940369969152000000000000000, disc105_sixty_neg_470184984576000000000000000, disc105_sixty_neg_6220800000, disc105_sixty_neg_1555200000, disc105_sixty_neg_777600000, disc105_sixty_neg_6912000, disc105_sixty_neg_1966080, disc105_sixty_neg_432000, disc105_sixty_neg_216000, disc105_sixty_neg_1920, disc105_sixty_neg_480, disc105_sixty_neg_120, disc105_sixty_neg_60, disc105_sixty_60, disc105_sixty_120, disc105_sixty_480, disc105_sixty_1920, disc105_sixty_216000, disc105_sixty_432000, disc105_sixty_1966080, disc105_sixty_6912000, disc105_sixty_777600000, disc105_sixty_1555200000, disc105_sixty_6220800000, disc105_sixty_470184984576000000000000000, disc105_sixty_940369969152000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_sixty_6, multiplicity105_sixty_10, multiplicity105_sixty_12, multiplicity105_sixty_20, multiplicity105_sixty_30, multiplicity105_sixty_60, multiplicity105_sixty_120, not_quarticArith105_sixty, not_quarticArith105_sixty_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_sixty_1_1 : arithC 60 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_1_1, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_1_2 : arithC 60 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_1_2, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_1_3 : arithC 60 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_1_3, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_1_5 : arithC 60 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_1_5, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_1_6 : arithC 60 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_1_6, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_1_10 : arithC 60 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_1_10, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_1_15 : arithC 60 1 15 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_1_15, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_1_30 : arithC 60 1 30 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_1_30, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_2_1 : arithC 60 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_2_1, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_2_2 : arithC 60 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_2_2, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_2_3 : arithC 60 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_2_3, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_2_5 : arithC 60 2 5 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_2_5, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_2_6 : arithC 60 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_2_6, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_2_10 : arithC 60 2 10 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_2_10, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_2_15 : arithC 60 2 15 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_2_15, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_2_30 : arithC 60 2 30 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_2_30, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_3_1 : arithC 60 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_3_1, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_3_2 : arithC 60 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_3_2, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_3_3 : arithC 60 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_3_3, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_3_5 : arithC 60 3 5 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_3_5, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_3_6 : arithC 60 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_3_6, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_3_10 : arithC 60 3 10 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_3_10, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_3_15 : arithC 60 3 15 = 1 / 720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_3_15, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_3_30 : arithC 60 3 30 = 1 / 1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_3_30, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_5_1 : arithC 60 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_5_1, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_5_2 : arithC 60 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_5_2, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_5_3 : arithC 60 5 3 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_5_3, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_5_5 : arithC 60 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_5_5, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_5_6 : arithC 60 5 6 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_5_6, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_5_10 : arithC 60 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_5_10, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_5_15 : arithC 60 5 15 = 1 / 1200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_5_15, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_5_30 : arithC 60 5 30 = 1 / 2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_5_30, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_6_1 : arithC 60 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_6_1, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_6_2 : arithC 60 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_6_2, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_6_3 : arithC 60 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_6_3, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_6_5 : arithC 60 6 5 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_6_5, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_6_6 : arithC 60 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_6_6, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_6_10 : arithC 60 6 10 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_6_10, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_6_15 : arithC 60 6 15 = 1 / 1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_6_15, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_6_30 : arithC 60 6 30 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_6_30, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_10_1 : arithC 60 10 1 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_10_1, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_10_2 : arithC 60 10 2 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_10_2, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_10_3 : arithC 60 10 3 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_10_3, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_10_5 : arithC 60 10 5 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_10_5, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_10_6 : arithC 60 10 6 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_10_6, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_10_10 : arithC 60 10 10 = 1 / 1600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_10_10, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_10_15 : arithC 60 10 15 = 1 / 2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_10_15, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_10_30 : arithC 60 10 30 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_10_30, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_15_1 : arithC 60 15 1 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_15_1, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_15_2 : arithC 60 15 2 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_15_2, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_15_3 : arithC 60 15 3 = 1 / 720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_15_3, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_15_5 : arithC 60 15 5 = 1 / 1200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_15_5, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_15_6 : arithC 60 15 6 = 1 / 1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_15_6, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_15_10 : arithC 60 15 10 = 1 / 2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_15_10, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_15_15 : arithC 60 15 15 = 1 / 3600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_15_15, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_15_30 : arithC 60 15 30 = 1 / 7200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_15_30, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_30_1 : arithC 60 30 1 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_30_1, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_30_2 : arithC 60 30 2 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_30_2, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_30_3 : arithC 60 30 3 = 1 / 1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_30_3, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_30_5 : arithC 60 30 5 = 1 / 2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_30_5, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_30_6 : arithC 60 30 6 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_30_6, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_30_10 : arithC 60 30 10 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_30_10, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_30_15 : arithC 60 30 15 = 1 / 7200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_30_15, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

theorem arithC_sixty_30_30 : arithC 60 30 30 = 1 / 14400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixty_30_30, oddPartN_one_val, oddPartN_two_val, oddPart105_sixty_3, oddPart105_sixty_5, oddPart105_sixty_6, oddPart105_sixty_10, oddPart105_sixty_15, oddPart105_sixty_30, totient_two_val, totient_four_val, totient105_sixty_6, totient105_sixty_10, totient105_sixty_12, totient105_sixty_20, totient105_sixty_30, totient105_sixty_60]

/-- The base alternating sum over `{2, 3, 5}` at `k = 60`: exact value `289 / 1440`. -/
theorem deltaSumOver_sixty_two_3_5 : deltaSumOver 60 {2, 3, 5} = 289 / 1440 := by
  have hpow : ({2, 3, 5} : Finset ℕ).powerset = {∅, {2}, {3}, {5}, {2, 3}, {2, 5}, {3, 5}, {2, 3, 5}} := by decide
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
  norm_num [arithC_sixty_1_1, arithC_sixty_1_2, arithC_sixty_1_3, arithC_sixty_1_5, arithC_sixty_1_6, arithC_sixty_1_10, arithC_sixty_1_15, arithC_sixty_1_30, arithC_sixty_2_1, arithC_sixty_2_2, arithC_sixty_2_3, arithC_sixty_2_5, arithC_sixty_2_6, arithC_sixty_2_10, arithC_sixty_2_15, arithC_sixty_2_30, arithC_sixty_3_1, arithC_sixty_3_2, arithC_sixty_3_3, arithC_sixty_3_5, arithC_sixty_3_6, arithC_sixty_3_10, arithC_sixty_3_15, arithC_sixty_3_30, arithC_sixty_5_1, arithC_sixty_5_2, arithC_sixty_5_3, arithC_sixty_5_5, arithC_sixty_5_6, arithC_sixty_5_10, arithC_sixty_5_15, arithC_sixty_5_30, arithC_sixty_6_1, arithC_sixty_6_2, arithC_sixty_6_3, arithC_sixty_6_5, arithC_sixty_6_6, arithC_sixty_6_10, arithC_sixty_6_15, arithC_sixty_6_30, arithC_sixty_10_1, arithC_sixty_10_2, arithC_sixty_10_3, arithC_sixty_10_5, arithC_sixty_10_6, arithC_sixty_10_10, arithC_sixty_10_15, arithC_sixty_10_30, arithC_sixty_15_1, arithC_sixty_15_2, arithC_sixty_15_3, arithC_sixty_15_5, arithC_sixty_15_6, arithC_sixty_15_10, arithC_sixty_15_15, arithC_sixty_15_30, arithC_sixty_30_1, arithC_sixty_30_2, arithC_sixty_30_3, arithC_sixty_30_5, arithC_sixty_30_6, arithC_sixty_30_10, arithC_sixty_30_15, arithC_sixty_30_30]

theorem primeSetUpTo_sixty_eq : primeSetUpTo 60 = insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))) := by decide

/-- The base sum at `k = 60`, `yB = 60`: exact value `931421394628445827784259760658829403854933010339657 / 5141529908179731791861000325741800194116283269120000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_sixty_primeSetUpTo_60 :
    deltaSumOver 60 (primeSetUpTo 60) = 931421394628445827784259760658829403854933010339657 / 5141529908179731791861000325741800194116283269120000 := by
  have hP105_sixty_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))) : Finset ℕ) := by decide
  have hD2105_sixty_59 : D2InvAtPrime (60 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))) : Finset ℕ) := by decide
  have hD2105_sixty_53 : D2InvAtPrime (60 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))) : Finset ℕ) := by decide
  have hD2105_sixty_47 : D2InvAtPrime (60 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))) : Finset ℕ) := by decide
  have hD2105_sixty_43 : D2InvAtPrime (60 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))) : Finset ℕ) := by decide
  have hD2105_sixty_41 : D2InvAtPrime (60 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))) : Finset ℕ) := by decide
  have hD2105_sixty_37 : D2InvAtPrime (60 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))) : Finset ℕ) := by decide
  have hD2105_sixty_31 : D2InvAtPrime (60 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))) : Finset ℕ) := by decide
  have hD2105_sixty_29 : D2InvAtPrime (60 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))) : Finset ℕ) := by decide
  have hD2105_sixty_23 : D2InvAtPrime (60 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))) : Finset ℕ) := by decide
  have hD2105_sixty_19 : D2InvAtPrime (60 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 ({2, 3, 5}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 ({2, 3, 5}))) : Finset ℕ) := by decide
  have hD2105_sixty_17 : D2InvAtPrime (60 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_13 : ∀ q' ∈ (insert 11 (insert 7 ({2, 3, 5})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_13 : (13 : ℕ) ∉ (insert 11 (insert 7 ({2, 3, 5})) : Finset ℕ) := by decide
  have hD2105_sixty_13 : D2InvAtPrime (60 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_11 : ∀ q' ∈ (insert 7 ({2, 3, 5}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_11 : (11 : ℕ) ∉ (insert 7 ({2, 3, 5}) : Finset ℕ) := by decide
  have hD2105_sixty_11 : D2InvAtPrime (60 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_sixty_7 : ∀ q' ∈ ({2, 3, 5} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm105_sixty_7 : (7 : ℕ) ∉ ({2, 3, 5} : Finset ℕ) := by decide
  have hD2105_sixty_7 : D2InvAtPrime (60 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_sixty_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm105_sixty_59 hP105_sixty_59 hD2105_sixty_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm105_sixty_53 hP105_sixty_53 hD2105_sixty_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm105_sixty_47 hP105_sixty_47 hD2105_sixty_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm105_sixty_43 hP105_sixty_43 hD2105_sixty_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm105_sixty_41 hP105_sixty_41 hD2105_sixty_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm105_sixty_37 hP105_sixty_37 hD2105_sixty_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm105_sixty_31 hP105_sixty_31 hD2105_sixty_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm105_sixty_29 hP105_sixty_29 hD2105_sixty_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm105_sixty_23 hP105_sixty_23 hD2105_sixty_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm105_sixty_19 hP105_sixty_19 hD2105_sixty_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm105_sixty_17 hP105_sixty_17 hD2105_sixty_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm105_sixty_13 hP105_sixty_13 hD2105_sixty_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm105_sixty_11 hP105_sixty_11 hD2105_sixty_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm105_sixty_7 hP105_sixty_7 hD2105_sixty_7, deltaSumOver_sixty_two_3_5]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 60`** (`yB = 60`, value `931421394628445827784259760658829403854933010339657 / 5141529908179731791861000325741800194116283269120000 > 0`). -/
theorem deltaBasePosFour_sixty : DeltaBasePosFour (60 : ℤ) := by
  refine ⟨60, by norm_num, ?_⟩
  rw [deltaSumOver_sixty_primeSetUpTo_60]
  norm_num

/-- `padicValRat 3 (60 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_sixty : padicValRat 3 (60 : ℚ) = 1 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have h5 : padicValRat 3 (5 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 5) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (60 : ℚ) = 2 ^ 2 * (3 * 5) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval, h5]
  norm_num

/-- **`HrAll 60` discharged** (witness prime `3`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_sixty : HrAll (60 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_sixty⟩

/-- **Master-route corollary at `k = 60`: `(A 60).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 60`, `AbcConjecture`, and `HTADFour 60`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_sixty_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (60 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (60 : ℤ)) :
    (A (60 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨30, by norm_num⟩ hrAll_sixty deltaBasePosFour_sixty hU habc hhtad
/-! ## k = -12 (witness prime 3, base primes {2, 3}) -/
theorem squarefree105_neg_twelve_nat_6 : Squarefree (6 : ℕ) := by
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

theorem sqfInt105_neg_twelve_base_3 : sqfInt (3 : ℤ) = 3 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 3).squarefree)

theorem sqfInt105_neg_twelve_base_6 : sqfInt (6 : ℤ) = 6 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree105_neg_twelve_nat_6)

theorem sqfInt105_neg_twelve_self : sqfInt (-12 : ℤ) = -3 := by
  rw [show (-12 : ℤ) = -(12 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    show (12 : ℤ) = (3 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_twelve_base_3]

theorem sqfInt105_neg_twelve_four : sqfInt (-48 : ℤ) = -3 := by
  rw [show (-48 : ℤ) = (-12 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt105_neg_twelve_self]

theorem sqfInt105_neg_twelve_12 : sqfInt (12 : ℤ) = 3 := by
  rw [show (12 : ℤ) = (3 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_twelve_base_3]
theorem sqfInt105_neg_twelve_neg_12 : sqfInt (-12 : ℤ) = -3 := by
  rw [show (-12 : ℤ) = -(12 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twelve_12]

theorem sqfInt105_neg_twelve_24 : sqfInt (24 : ℤ) = 6 := by
  rw [show (24 : ℤ) = (6 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_twelve_base_6]
theorem sqfInt105_neg_twelve_neg_24 : sqfInt (-24 : ℤ) = -6 := by
  rw [show (-24 : ℤ) = -(24 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twelve_24]

theorem sqfInt105_neg_twelve_96 : sqfInt (96 : ℤ) = 6 := by
  rw [show (96 : ℤ) = (6 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_twelve_base_6]
theorem sqfInt105_neg_twelve_neg_96 : sqfInt (-96 : ℤ) = -6 := by
  rw [show (-96 : ℤ) = -(96 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twelve_96]

theorem sqfInt105_neg_twelve_1728 : sqfInt (1728 : ℤ) = 3 := by
  rw [show (1728 : ℤ) = (3 : ℤ) * (24 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_twelve_base_3]
theorem sqfInt105_neg_twelve_neg_1728 : sqfInt (-1728 : ℤ) = -3 := by
  rw [show (-1728 : ℤ) = -(1728 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twelve_1728]

theorem sqfInt105_neg_twelve_3456 : sqfInt (3456 : ℤ) = 6 := by
  rw [show (3456 : ℤ) = (6 : ℤ) * (24 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_twelve_base_6]
theorem sqfInt105_neg_twelve_neg_3456 : sqfInt (-3456 : ℤ) = -6 := by
  rw [show (-3456 : ℤ) = -(3456 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twelve_3456]

theorem disc105_neg_twelve_12 : (quadDisc (sqfInt (12 : ℤ))).natAbs = 12 := by
  rw [sqfInt105_neg_twelve_12]; norm_num [quadDisc]
theorem disc105_neg_twelve_neg_12 : (quadDisc (sqfInt (-12 : ℤ))).natAbs = 3 := by
  rw [sqfInt105_neg_twelve_neg_12]; norm_num [quadDisc]

theorem disc105_neg_twelve_24 : (quadDisc (sqfInt (24 : ℤ))).natAbs = 24 := by
  rw [sqfInt105_neg_twelve_24]; norm_num [quadDisc]
theorem disc105_neg_twelve_neg_24 : (quadDisc (sqfInt (-24 : ℤ))).natAbs = 24 := by
  rw [sqfInt105_neg_twelve_neg_24]; norm_num [quadDisc]

theorem disc105_neg_twelve_96 : (quadDisc (sqfInt (96 : ℤ))).natAbs = 24 := by
  rw [sqfInt105_neg_twelve_96]; norm_num [quadDisc]
theorem disc105_neg_twelve_neg_96 : (quadDisc (sqfInt (-96 : ℤ))).natAbs = 24 := by
  rw [sqfInt105_neg_twelve_neg_96]; norm_num [quadDisc]

theorem disc105_neg_twelve_1728 : (quadDisc (sqfInt (1728 : ℤ))).natAbs = 12 := by
  rw [sqfInt105_neg_twelve_1728]; norm_num [quadDisc]
theorem disc105_neg_twelve_neg_1728 : (quadDisc (sqfInt (-1728 : ℤ))).natAbs = 3 := by
  rw [sqfInt105_neg_twelve_neg_1728]; norm_num [quadDisc]

theorem disc105_neg_twelve_3456 : (quadDisc (sqfInt (3456 : ℤ))).natAbs = 24 := by
  rw [sqfInt105_neg_twelve_3456]; norm_num [quadDisc]
theorem disc105_neg_twelve_neg_3456 : (quadDisc (sqfInt (-3456 : ℤ))).natAbs = 24 := by
  rw [sqfInt105_neg_twelve_neg_3456]; norm_num [quadDisc]

theorem not_quarticArith105_neg_twelve (l : ℕ) : ¬ quarticArith l (-12 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_neg_twelve_self] at h <;> norm_num at h

theorem not_quarticArith105_neg_twelve_four (l : ℕ) : ¬ quarticArith l (-48 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_neg_twelve_four] at h <;> norm_num at h

theorem factorization105_neg_twelve_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization105_neg_twelve_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization105_neg_twelve_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization105_neg_twelve_24 : (24 : ℕ).factorization 2 = 3 := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem multiplicity105_neg_twelve_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization105_neg_twelve_6

theorem multiplicity105_neg_twelve_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization105_neg_twelve_12

theorem multiplicity105_neg_twelve_24 : multiplicity 2 (24 : ℕ) = 3 := by
  rw [← Nat.factorization_def 24 Nat.prime_two]; exact factorization105_neg_twelve_24

theorem oddPart105_neg_twelve_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization105_neg_twelve_3]; norm_num
theorem oddPart105_neg_twelve_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization105_neg_twelve_6]; norm_num
theorem totient105_neg_twelve_6 : (6 : ℕ).totient = 2 := by decide
theorem totient105_neg_twelve_12 : (12 : ℕ).totient = 4 := by decide

theorem d2arith_neg_twelve_1_1 : d2arith 1 1 (-12) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_1_2 : d2arith 1 2 (-12) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_1_3 : d2arith 1 3 (-12) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_1_6 : d2arith 1 6 (-12) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_2_1 : d2arith 2 1 (-12) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_2_2 : d2arith 2 2 (-12) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_2_3 : d2arith 2 3 (-12) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_2_6 : d2arith 2 6 (-12) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_3_1 : d2arith 3 1 (-12) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_3_2 : d2arith 3 2 (-12) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_3_3 : d2arith 3 3 (-12) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_3_6 : d2arith 3 6 (-12) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_6_1 : d2arith 6 1 (-12) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_6_2 : d2arith 6 2 (-12) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_6_3 : d2arith 6 3 (-12) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twelve_6_6 : d2arith 6 6 (-12) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twelve_neg_3456, disc105_neg_twelve_neg_1728, disc105_neg_twelve_neg_96, disc105_neg_twelve_neg_24, disc105_neg_twelve_neg_12, disc105_neg_twelve_12, disc105_neg_twelve_24, disc105_neg_twelve_96, disc105_neg_twelve_1728, disc105_neg_twelve_3456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twelve_6, multiplicity105_neg_twelve_12, multiplicity105_neg_twelve_24, not_quarticArith105_neg_twelve, not_quarticArith105_neg_twelve_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_twelve_1_1 : arithC (-12) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_1_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_1_2 : arithC (-12) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_1_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_1_3 : arithC (-12) 1 3 = 1 / 6 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_1_3, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_1_6 : arithC (-12) 1 6 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_1_6, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_2_1 : arithC (-12) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_2_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_2_2 : arithC (-12) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_2_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_2_3 : arithC (-12) 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_2_3, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_2_6 : arithC (-12) 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_2_6, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_3_1 : arithC (-12) 3 1 = 1 / 6 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_3_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_3_2 : arithC (-12) 3 2 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_3_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_3_3 : arithC (-12) 3 3 = 1 / 18 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_3_3, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_3_6 : arithC (-12) 3 6 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_3_6, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_6_1 : arithC (-12) 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_6_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_6_2 : arithC (-12) 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_6_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_6_3 : arithC (-12) 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_6_3, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

theorem arithC_neg_twelve_6_6 : arithC (-12) 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twelve_6_6, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twelve_3, oddPart105_neg_twelve_6, totient_two_val, totient_four_val, totient105_neg_twelve_6, totient105_neg_twelve_12]

/-- The base alternating sum over `{2, 3}` at `k = -12`: exact value `5 / 36`. -/
theorem deltaSumOver_neg_twelve_two_3 : deltaSumOver (-12) {2, 3} = 5 / 36 := by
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
  norm_num [arithC_neg_twelve_1_1, arithC_neg_twelve_1_2, arithC_neg_twelve_1_3, arithC_neg_twelve_1_6, arithC_neg_twelve_2_1, arithC_neg_twelve_2_2, arithC_neg_twelve_2_3, arithC_neg_twelve_2_6, arithC_neg_twelve_3_1, arithC_neg_twelve_3_2, arithC_neg_twelve_3_3, arithC_neg_twelve_3_6, arithC_neg_twelve_6_1, arithC_neg_twelve_6_2, arithC_neg_twelve_6_3, arithC_neg_twelve_6_6]

theorem primeSetUpTo_neg_twelve_eq : primeSetUpTo 12 = insert 11 (insert 7 (insert 5 ({2, 3}))) := by decide

/-- The base sum at `k = -12`, `yB = 12`: exact value `4343417 / 36590400 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_twelve_primeSetUpTo_12 :
    deltaSumOver (-12) (primeSetUpTo 12) = 4343417 / 36590400 := by
  have hP105_neg_twelve_11 : ∀ q' ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_neg_twelve_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3})) : Finset ℕ) := by decide
  have hD2105_neg_twelve_11 : D2InvAtPrime (-12 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_twelve_7 : ∀ q' ∈ (insert 5 ({2, 3}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm105_neg_twelve_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hD2105_neg_twelve_7 : D2InvAtPrime (-12 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_twelve_5 : ∀ q' ∈ ({2, 3} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm105_neg_twelve_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hD2105_neg_twelve_5 : D2InvAtPrime (-12 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_twelve_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm105_neg_twelve_11 hP105_neg_twelve_11 hD2105_neg_twelve_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm105_neg_twelve_7 hP105_neg_twelve_7 hD2105_neg_twelve_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm105_neg_twelve_5 hP105_neg_twelve_5 hD2105_neg_twelve_5, deltaSumOver_neg_twelve_two_3]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -12`** (`yB = 12`, value `4343417 / 36590400 > 0`). -/
theorem deltaBasePosFour_neg_twelve : DeltaBasePosFour (-12 : ℤ) := by
  refine ⟨12, by norm_num, ?_⟩
  rw [deltaSumOver_neg_twelve_primeSetUpTo_12]
  norm_num

/-- `padicValRat 3 (-12 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_neg_twelve : padicValRat 3 (-12 : ℚ) = 1 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  have hneg : padicValRat 3 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp
  rw [show (-12 : ℚ) = ((-1) * 2 ^ 2) * 3 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, hneg, h2, hrval]
  norm_num

/-- **`HrAll -12` discharged** (witness prime `3`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_twelve : HrAll (-12 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_neg_twelve⟩

/-- **Master-route corollary at `k = -12`: `(A -12).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -12`, `AbcConjecture`, and `HTADFour -12`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_twelve_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-12 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-12 : ℤ)) :
    (A (-12 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-6, by norm_num⟩ hrAll_neg_twelve deltaBasePosFour_neg_twelve hU habc hhtad
/-! ## k = -18 (witness prime 3, base primes {2, 3}) -/
theorem sqfInt105_neg_eighteen_base_1 : sqfInt (1 : ℤ) = 1 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simp)

theorem sqfInt105_neg_eighteen_base_2 : sqfInt (2 : ℤ) = 2 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 2).squarefree)

theorem sqfInt105_neg_eighteen_self : sqfInt (-18 : ℤ) = -2 := by
  rw [show (-18 : ℤ) = -(18 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    show (18 : ℤ) = (2 : ℤ) * (3 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_eighteen_base_2]

theorem sqfInt105_neg_eighteen_four : sqfInt (-72 : ℤ) = -2 := by
  rw [show (-72 : ℤ) = (-18 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt105_neg_eighteen_self]

theorem sqfInt105_neg_eighteen_18 : sqfInt (18 : ℤ) = 2 := by
  rw [show (18 : ℤ) = (2 : ℤ) * (3 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_eighteen_base_2]
theorem sqfInt105_neg_eighteen_neg_18 : sqfInt (-18 : ℤ) = -2 := by
  rw [show (-18 : ℤ) = -(18 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_eighteen_18]

theorem sqfInt105_neg_eighteen_36 : sqfInt (36 : ℤ) = 1 := by
  rw [show (36 : ℤ) = (1 : ℤ) * (6 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_eighteen_base_1]
theorem sqfInt105_neg_eighteen_neg_36 : sqfInt (-36 : ℤ) = -1 := by
  rw [show (-36 : ℤ) = -(36 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_eighteen_36]

theorem sqfInt105_neg_eighteen_144 : sqfInt (144 : ℤ) = 1 := by
  rw [show (144 : ℤ) = (1 : ℤ) * (12 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_eighteen_base_1]
theorem sqfInt105_neg_eighteen_neg_144 : sqfInt (-144 : ℤ) = -1 := by
  rw [show (-144 : ℤ) = -(144 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_eighteen_144]

theorem sqfInt105_neg_eighteen_5832 : sqfInt (5832 : ℤ) = 2 := by
  rw [show (5832 : ℤ) = (2 : ℤ) * (54 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_eighteen_base_2]
theorem sqfInt105_neg_eighteen_neg_5832 : sqfInt (-5832 : ℤ) = -2 := by
  rw [show (-5832 : ℤ) = -(5832 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_eighteen_5832]

theorem sqfInt105_neg_eighteen_11664 : sqfInt (11664 : ℤ) = 1 := by
  rw [show (11664 : ℤ) = (1 : ℤ) * (108 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_eighteen_base_1]
theorem sqfInt105_neg_eighteen_neg_11664 : sqfInt (-11664 : ℤ) = -1 := by
  rw [show (-11664 : ℤ) = -(11664 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_eighteen_11664]

theorem disc105_neg_eighteen_18 : (quadDisc (sqfInt (18 : ℤ))).natAbs = 8 := by
  rw [sqfInt105_neg_eighteen_18]; norm_num [quadDisc]
theorem disc105_neg_eighteen_neg_18 : (quadDisc (sqfInt (-18 : ℤ))).natAbs = 8 := by
  rw [sqfInt105_neg_eighteen_neg_18]; norm_num [quadDisc]

theorem disc105_neg_eighteen_36 : (quadDisc (sqfInt (36 : ℤ))).natAbs = 1 := by
  rw [sqfInt105_neg_eighteen_36]; norm_num [quadDisc]
theorem disc105_neg_eighteen_neg_36 : (quadDisc (sqfInt (-36 : ℤ))).natAbs = 4 := by
  rw [sqfInt105_neg_eighteen_neg_36]; norm_num [quadDisc]

theorem disc105_neg_eighteen_144 : (quadDisc (sqfInt (144 : ℤ))).natAbs = 1 := by
  rw [sqfInt105_neg_eighteen_144]; norm_num [quadDisc]
theorem disc105_neg_eighteen_neg_144 : (quadDisc (sqfInt (-144 : ℤ))).natAbs = 4 := by
  rw [sqfInt105_neg_eighteen_neg_144]; norm_num [quadDisc]

theorem disc105_neg_eighteen_5832 : (quadDisc (sqfInt (5832 : ℤ))).natAbs = 8 := by
  rw [sqfInt105_neg_eighteen_5832]; norm_num [quadDisc]
theorem disc105_neg_eighteen_neg_5832 : (quadDisc (sqfInt (-5832 : ℤ))).natAbs = 8 := by
  rw [sqfInt105_neg_eighteen_neg_5832]; norm_num [quadDisc]

theorem disc105_neg_eighteen_11664 : (quadDisc (sqfInt (11664 : ℤ))).natAbs = 1 := by
  rw [sqfInt105_neg_eighteen_11664]; norm_num [quadDisc]
theorem disc105_neg_eighteen_neg_11664 : (quadDisc (sqfInt (-11664 : ℤ))).natAbs = 4 := by
  rw [sqfInt105_neg_eighteen_neg_11664]; norm_num [quadDisc]

theorem not_quarticArith105_neg_eighteen (l : ℕ) : ¬ quarticArith l (-18 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_neg_eighteen_self] at h <;> norm_num at h

theorem not_quarticArith105_neg_eighteen_four (l : ℕ) : ¬ quarticArith l (-72 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_neg_eighteen_four] at h <;> norm_num at h

theorem factorization105_neg_eighteen_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization105_neg_eighteen_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization105_neg_eighteen_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization105_neg_eighteen_18 : (18 : ℕ).factorization 2 = 1 := by
  rw [show (18 : ℕ) = 2 * 9 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 9) by norm_num)]

theorem factorization105_neg_eighteen_36 : (36 : ℕ).factorization 2 = 2 := by
  rw [show (36 : ℕ) = 2 ^ 2 * 9 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 9) by norm_num)]

theorem multiplicity105_neg_eighteen_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization105_neg_eighteen_6

theorem multiplicity105_neg_eighteen_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization105_neg_eighteen_12

theorem multiplicity105_neg_eighteen_18 : multiplicity 2 (18 : ℕ) = 1 := by
  rw [← Nat.factorization_def 18 Nat.prime_two]; exact factorization105_neg_eighteen_18

theorem multiplicity105_neg_eighteen_36 : multiplicity 2 (36 : ℕ) = 2 := by
  rw [← Nat.factorization_def 36 Nat.prime_two]; exact factorization105_neg_eighteen_36

theorem oddPart105_neg_eighteen_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization105_neg_eighteen_3]; norm_num
theorem oddPart105_neg_eighteen_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization105_neg_eighteen_6]; norm_num
theorem totient105_neg_eighteen_6 : (6 : ℕ).totient = 2 := by decide
theorem totient105_neg_eighteen_12 : (12 : ℕ).totient = 4 := by decide

theorem d2arith_neg_eighteen_1_1 : d2arith 1 1 (-18) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_1_2 : d2arith 1 2 (-18) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_1_3 : d2arith 1 3 (-18) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_1_6 : d2arith 1 6 (-18) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_2_1 : d2arith 2 1 (-18) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_2_2 : d2arith 2 2 (-18) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_2_3 : d2arith 2 3 (-18) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_2_6 : d2arith 2 6 (-18) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_3_1 : d2arith 3 1 (-18) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_3_2 : d2arith 3 2 (-18) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_3_3 : d2arith 3 3 (-18) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_3_6 : d2arith 3 6 (-18) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_6_1 : d2arith 6 1 (-18) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_6_2 : d2arith 6 2 (-18) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_6_3 : d2arith 6 3 (-18) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_eighteen_6_6 : d2arith 6 6 (-18) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_eighteen_neg_11664, disc105_neg_eighteen_neg_5832, disc105_neg_eighteen_neg_144, disc105_neg_eighteen_neg_36, disc105_neg_eighteen_neg_18, disc105_neg_eighteen_18, disc105_neg_eighteen_36, disc105_neg_eighteen_144, disc105_neg_eighteen_5832, disc105_neg_eighteen_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_eighteen_6, multiplicity105_neg_eighteen_12, multiplicity105_neg_eighteen_18, multiplicity105_neg_eighteen_36, not_quarticArith105_neg_eighteen, not_quarticArith105_neg_eighteen_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_eighteen_1_1 : arithC (-18) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_1_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_1_2 : arithC (-18) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_1_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_1_3 : arithC (-18) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_1_3, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_1_6 : arithC (-18) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_1_6, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_2_1 : arithC (-18) 2 1 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_2_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_2_2 : arithC (-18) 2 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_2_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_2_3 : arithC (-18) 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_2_3, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_2_6 : arithC (-18) 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_2_6, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_3_1 : arithC (-18) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_3_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_3_2 : arithC (-18) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_3_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_3_3 : arithC (-18) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_3_3, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_3_6 : arithC (-18) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_3_6, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_6_1 : arithC (-18) 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_6_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_6_2 : arithC (-18) 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_6_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_6_3 : arithC (-18) 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_6_3, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

theorem arithC_neg_eighteen_6_6 : arithC (-18) 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_eighteen_6_6, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_eighteen_3, oddPart105_neg_eighteen_6, totient_two_val, totient_four_val, totient105_neg_eighteen_6, totient105_neg_eighteen_12]

/-- The base alternating sum over `{2, 3}` at `k = -18`: exact value `13 / 72`. -/
theorem deltaSumOver_neg_eighteen_two_3 : deltaSumOver (-18) {2, 3} = 13 / 72 := by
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
  norm_num [arithC_neg_eighteen_1_1, arithC_neg_eighteen_1_2, arithC_neg_eighteen_1_3, arithC_neg_eighteen_1_6, arithC_neg_eighteen_2_1, arithC_neg_eighteen_2_2, arithC_neg_eighteen_2_3, arithC_neg_eighteen_2_6, arithC_neg_eighteen_3_1, arithC_neg_eighteen_3_2, arithC_neg_eighteen_3_3, arithC_neg_eighteen_3_6, arithC_neg_eighteen_6_1, arithC_neg_eighteen_6_2, arithC_neg_eighteen_6_3, arithC_neg_eighteen_6_6]

theorem primeSetUpTo_neg_eighteen_eq : primeSetUpTo 18 = insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) := by decide

/-- The base sum at `k = -18`, `yB = 18`: exact value `3072390521257 / 20303281152000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_eighteen_primeSetUpTo_18 :
    deltaSumOver (-18) (primeSetUpTo 18) = 3072390521257 / 20303281152000 := by
  have hP105_neg_eighteen_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_neg_eighteen_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ) := by decide
  have hD2105_neg_eighteen_17 : D2InvAtPrime (-18 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_eighteen_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_neg_eighteen_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ) := by decide
  have hD2105_neg_eighteen_13 : D2InvAtPrime (-18 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_eighteen_11 : ∀ q' ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_neg_eighteen_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3})) : Finset ℕ) := by decide
  have hD2105_neg_eighteen_11 : D2InvAtPrime (-18 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_eighteen_7 : ∀ q' ∈ (insert 5 ({2, 3}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm105_neg_eighteen_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hD2105_neg_eighteen_7 : D2InvAtPrime (-18 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_eighteen_5 : ∀ q' ∈ ({2, 3} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm105_neg_eighteen_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hD2105_neg_eighteen_5 : D2InvAtPrime (-18 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_eighteen_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm105_neg_eighteen_17 hP105_neg_eighteen_17 hD2105_neg_eighteen_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm105_neg_eighteen_13 hP105_neg_eighteen_13 hD2105_neg_eighteen_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm105_neg_eighteen_11 hP105_neg_eighteen_11 hD2105_neg_eighteen_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm105_neg_eighteen_7 hP105_neg_eighteen_7 hD2105_neg_eighteen_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm105_neg_eighteen_5 hP105_neg_eighteen_5 hD2105_neg_eighteen_5, deltaSumOver_neg_eighteen_two_3]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -18`** (`yB = 18`, value `3072390521257 / 20303281152000 > 0`). -/
theorem deltaBasePosFour_neg_eighteen : DeltaBasePosFour (-18 : ℤ) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [deltaSumOver_neg_eighteen_primeSetUpTo_18]
  norm_num

/-- `padicValRat 3 (-18 : ℚ) = 2`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_neg_eighteen : padicValRat 3 (-18 : ℚ) = 2 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  have hneg : padicValRat 3 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp
  rw [show (-18 : ℚ) = ((-1) * 2) * 3 ^ 2 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, hneg, h2, hrval]
  norm_num

/-- **`HrAll -18` discharged** (witness prime `3`, valuation `2`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_eighteen : HrAll (-18 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inr padicValRat_3_neg_eighteen⟩

/-- **Master-route corollary at `k = -18`: `(A -18).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -18`, `AbcConjecture`, and `HTADFour -18`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_eighteen_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-18 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-18 : ℤ)) :
    (A (-18 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-9, by norm_num⟩ hrAll_neg_eighteen deltaBasePosFour_neg_eighteen hU habc hhtad
/-! ## k = -22 (witness prime 11, base primes {2, 11}) -/
theorem squarefree105_neg_twentytwo_nat_22 : Squarefree (22 : ℕ) := by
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

theorem sqfInt105_neg_twentytwo_base_11 : sqfInt (11 : ℤ) = 11 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 11).squarefree)

theorem sqfInt105_neg_twentytwo_base_22 : sqfInt (22 : ℤ) = 22 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree105_neg_twentytwo_nat_22)

theorem sqfInt105_neg_twentytwo_self : sqfInt (-22 : ℤ) = -22 := by
  rw [show (-22 : ℤ) = -(22 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twentytwo_base_22]

theorem sqfInt105_neg_twentytwo_four : sqfInt (-88 : ℤ) = -22 := by
  rw [show (-88 : ℤ) = (-22 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt105_neg_twentytwo_self]

theorem sqfInt105_neg_twentytwo_22 : sqfInt (22 : ℤ) = 22 := by
  exact sqfInt105_neg_twentytwo_base_22
theorem sqfInt105_neg_twentytwo_neg_22 : sqfInt (-22 : ℤ) = -22 := by
  rw [show (-22 : ℤ) = -(22 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twentytwo_22]

theorem sqfInt105_neg_twentytwo_44 : sqfInt (44 : ℤ) = 11 := by
  rw [show (44 : ℤ) = (11 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_twentytwo_base_11]
theorem sqfInt105_neg_twentytwo_neg_44 : sqfInt (-44 : ℤ) = -11 := by
  rw [show (-44 : ℤ) = -(44 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twentytwo_44]

theorem sqfInt105_neg_twentytwo_45056 : sqfInt (45056 : ℤ) = 11 := by
  rw [show (45056 : ℤ) = (11 : ℤ) * (64 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_twentytwo_base_11]
theorem sqfInt105_neg_twentytwo_neg_45056 : sqfInt (-45056 : ℤ) = -11 := by
  rw [show (-45056 : ℤ) = -(45056 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twentytwo_45056]

theorem sqfInt105_neg_twentytwo_584318301411328 : sqfInt (584318301411328 : ℤ) = 22 := by
  rw [show (584318301411328 : ℤ) = (22 : ℤ) * (5153632 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_twentytwo_base_22]
theorem sqfInt105_neg_twentytwo_neg_584318301411328 : sqfInt (-584318301411328 : ℤ) = -22 := by
  rw [show (-584318301411328 : ℤ) = -(584318301411328 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twentytwo_584318301411328]

theorem sqfInt105_neg_twentytwo_1168636602822656 : sqfInt (1168636602822656 : ℤ) = 11 := by
  rw [show (1168636602822656 : ℤ) = (11 : ℤ) * (10307264 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt105_neg_twentytwo_base_11]
theorem sqfInt105_neg_twentytwo_neg_1168636602822656 : sqfInt (-1168636602822656 : ℤ) = -11 := by
  rw [show (-1168636602822656 : ℤ) = -(1168636602822656 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt105_neg_twentytwo_1168636602822656]

theorem disc105_neg_twentytwo_22 : (quadDisc (sqfInt (22 : ℤ))).natAbs = 88 := by
  rw [sqfInt105_neg_twentytwo_22]; norm_num [quadDisc]
theorem disc105_neg_twentytwo_neg_22 : (quadDisc (sqfInt (-22 : ℤ))).natAbs = 88 := by
  rw [sqfInt105_neg_twentytwo_neg_22]; norm_num [quadDisc]

theorem disc105_neg_twentytwo_44 : (quadDisc (sqfInt (44 : ℤ))).natAbs = 44 := by
  rw [sqfInt105_neg_twentytwo_44]; norm_num [quadDisc]
theorem disc105_neg_twentytwo_neg_44 : (quadDisc (sqfInt (-44 : ℤ))).natAbs = 11 := by
  rw [sqfInt105_neg_twentytwo_neg_44]; norm_num [quadDisc]

theorem disc105_neg_twentytwo_45056 : (quadDisc (sqfInt (45056 : ℤ))).natAbs = 44 := by
  rw [sqfInt105_neg_twentytwo_45056]; norm_num [quadDisc]
theorem disc105_neg_twentytwo_neg_45056 : (quadDisc (sqfInt (-45056 : ℤ))).natAbs = 11 := by
  rw [sqfInt105_neg_twentytwo_neg_45056]; norm_num [quadDisc]

theorem disc105_neg_twentytwo_584318301411328 : (quadDisc (sqfInt (584318301411328 : ℤ))).natAbs = 88 := by
  rw [sqfInt105_neg_twentytwo_584318301411328]; norm_num [quadDisc]
theorem disc105_neg_twentytwo_neg_584318301411328 : (quadDisc (sqfInt (-584318301411328 : ℤ))).natAbs = 88 := by
  rw [sqfInt105_neg_twentytwo_neg_584318301411328]; norm_num [quadDisc]

theorem disc105_neg_twentytwo_1168636602822656 : (quadDisc (sqfInt (1168636602822656 : ℤ))).natAbs = 44 := by
  rw [sqfInt105_neg_twentytwo_1168636602822656]; norm_num [quadDisc]
theorem disc105_neg_twentytwo_neg_1168636602822656 : (quadDisc (sqfInt (-1168636602822656 : ℤ))).natAbs = 11 := by
  rw [sqfInt105_neg_twentytwo_neg_1168636602822656]; norm_num [quadDisc]

theorem not_quarticArith105_neg_twentytwo (l : ℕ) : ¬ quarticArith l (-22 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_neg_twentytwo_self] at h <;> norm_num at h

theorem not_quarticArith105_neg_twentytwo_four (l : ℕ) : ¬ quarticArith l (-88 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt105_neg_twentytwo_four] at h <;> norm_num at h

theorem factorization105_neg_twentytwo_11 : (11 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization105_neg_twentytwo_22 : (22 : ℕ).factorization 2 = 1 := by
  rw [show (22 : ℕ) = 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem factorization105_neg_twentytwo_44 : (44 : ℕ).factorization 2 = 2 := by
  rw [show (44 : ℕ) = 2 ^ 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem multiplicity105_neg_twentytwo_22 : multiplicity 2 (22 : ℕ) = 1 := by
  rw [← Nat.factorization_def 22 Nat.prime_two]; exact factorization105_neg_twentytwo_22

theorem multiplicity105_neg_twentytwo_44 : multiplicity 2 (44 : ℕ) = 2 := by
  rw [← Nat.factorization_def 44 Nat.prime_two]; exact factorization105_neg_twentytwo_44

theorem oddPart105_neg_twentytwo_11 : oddPartN 11 = 11 := by
  unfold oddPartN; rw [factorization105_neg_twentytwo_11]; norm_num
theorem oddPart105_neg_twentytwo_22 : oddPartN 22 = 11 := by
  unfold oddPartN; rw [factorization105_neg_twentytwo_22]; norm_num
theorem totient105_neg_twentytwo_22 : (22 : ℕ).totient = 10 := by decide
theorem totient105_neg_twentytwo_44 : (44 : ℕ).totient = 20 := by decide

theorem d2arith_neg_twentytwo_1_1 : d2arith 1 1 (-22) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_1_2 : d2arith 1 2 (-22) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_1_11 : d2arith 1 11 (-22) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_1_22 : d2arith 1 22 (-22) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_2_1 : d2arith 2 1 (-22) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_2_2 : d2arith 2 2 (-22) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_2_11 : d2arith 2 11 (-22) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_2_22 : d2arith 2 22 (-22) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_11_1 : d2arith 11 1 (-22) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_11_2 : d2arith 11 2 (-22) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_11_11 : d2arith 11 11 (-22) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_11_22 : d2arith 11 22 (-22) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_22_1 : d2arith 22 1 (-22) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_22_2 : d2arith 22 2 (-22) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_22_11 : d2arith 22 11 (-22) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentytwo_22_22 : d2arith 22 22 (-22) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc105_neg_twentytwo_neg_1168636602822656, disc105_neg_twentytwo_neg_584318301411328, disc105_neg_twentytwo_neg_45056, disc105_neg_twentytwo_neg_44, disc105_neg_twentytwo_neg_22, disc105_neg_twentytwo_22, disc105_neg_twentytwo_44, disc105_neg_twentytwo_45056, disc105_neg_twentytwo_584318301411328, disc105_neg_twentytwo_1168636602822656, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity105_neg_twentytwo_22, multiplicity105_neg_twentytwo_44, not_quarticArith105_neg_twentytwo, not_quarticArith105_neg_twentytwo_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_twentytwo_1_1 : arithC (-22) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_1_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_1_2 : arithC (-22) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_1_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_1_11 : arithC (-22) 1 11 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_1_11, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_1_22 : arithC (-22) 1 22 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_1_22, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_2_1 : arithC (-22) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_2_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_2_2 : arithC (-22) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_2_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_2_11 : arithC (-22) 2 11 = 1 / 440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_2_11, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_2_22 : arithC (-22) 2 22 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_2_22, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_11_1 : arithC (-22) 11 1 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_11_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_11_2 : arithC (-22) 11 2 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_11_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_11_11 : arithC (-22) 11 11 = 1 / 2420 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_11_11, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_11_22 : arithC (-22) 11 22 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_11_22, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_22_1 : arithC (-22) 22 1 = 1 / 440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_22_1, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_22_2 : arithC (-22) 22 2 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_22_2, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_22_11 : arithC (-22) 22 11 = 1 / 4840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_22_11, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

theorem arithC_neg_twentytwo_22_22 : arithC (-22) 22 22 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentytwo_22_22, oddPartN_one_val, oddPartN_two_val, oddPart105_neg_twentytwo_11, oddPart105_neg_twentytwo_22, totient_two_val, totient_four_val, totient105_neg_twentytwo_22, totient105_neg_twentytwo_44]

/-- The base alternating sum over `{2, 11}` at `k = -22`: exact value `2983 / 9680`. -/
theorem deltaSumOver_neg_twentytwo_two_11 : deltaSumOver (-22) {2, 11} = 2983 / 9680 := by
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
  norm_num [arithC_neg_twentytwo_1_1, arithC_neg_twentytwo_1_2, arithC_neg_twentytwo_1_11, arithC_neg_twentytwo_1_22, arithC_neg_twentytwo_2_1, arithC_neg_twentytwo_2_2, arithC_neg_twentytwo_2_11, arithC_neg_twentytwo_2_22, arithC_neg_twentytwo_11_1, arithC_neg_twentytwo_11_2, arithC_neg_twentytwo_11_11, arithC_neg_twentytwo_11_22, arithC_neg_twentytwo_22_1, arithC_neg_twentytwo_22_2, arithC_neg_twentytwo_22_11, arithC_neg_twentytwo_22_22]

theorem primeSetUpTo_neg_twentytwo_eq : primeSetUpTo 22 = insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))) := by decide

/-- The base sum at `k = -22`, `yB = 22`: exact value `374451793798043 / 1983920615424000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_twentytwo_primeSetUpTo_22 :
    deltaSumOver (-22) (primeSetUpTo 22) = 374451793798043 / 1983920615424000 := by
  have hP105_neg_twentytwo_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_neg_twentytwo_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))) : Finset ℕ) := by decide
  have hD2105_neg_twentytwo_19 : D2InvAtPrime (-22 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_twentytwo_17 : ∀ q' ∈ (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_neg_twentytwo_17 : (17 : ℕ) ∉ (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))) : Finset ℕ) := by decide
  have hD2105_neg_twentytwo_17 : D2InvAtPrime (-22 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_twentytwo_13 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 11}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_neg_twentytwo_13 : (13 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 11}))) : Finset ℕ) := by decide
  have hD2105_neg_twentytwo_13 : D2InvAtPrime (-22 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_twentytwo_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 11})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm105_neg_twentytwo_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 11})) : Finset ℕ) := by decide
  have hD2105_neg_twentytwo_7 : D2InvAtPrime (-22 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_twentytwo_5 : ∀ q' ∈ (insert 3 ({2, 11}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm105_neg_twentytwo_5 : (5 : ℕ) ∉ (insert 3 ({2, 11}) : Finset ℕ) := by decide
  have hD2105_neg_twentytwo_5 : D2InvAtPrime (-22 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP105_neg_twentytwo_3 : ∀ q' ∈ ({2, 11} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm105_neg_twentytwo_3 : (3 : ℕ) ∉ ({2, 11} : Finset ℕ) := by decide
  have hD2105_neg_twentytwo_3 : D2InvAtPrime (-22 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_twentytwo_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm105_neg_twentytwo_19 hP105_neg_twentytwo_19 hD2105_neg_twentytwo_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm105_neg_twentytwo_17 hP105_neg_twentytwo_17 hD2105_neg_twentytwo_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm105_neg_twentytwo_13 hP105_neg_twentytwo_13 hD2105_neg_twentytwo_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm105_neg_twentytwo_7 hP105_neg_twentytwo_7 hD2105_neg_twentytwo_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm105_neg_twentytwo_5 hP105_neg_twentytwo_5 hD2105_neg_twentytwo_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm105_neg_twentytwo_3 hP105_neg_twentytwo_3 hD2105_neg_twentytwo_3, deltaSumOver_neg_twentytwo_two_11]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -22`** (`yB = 22`, value `374451793798043 / 1983920615424000 > 0`). -/
theorem deltaBasePosFour_neg_twentytwo : DeltaBasePosFour (-22 : ℤ) := by
  refine ⟨22, by norm_num, ?_⟩
  rw [deltaSumOver_neg_twentytwo_primeSetUpTo_22]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 11 (-22 : ℚ) = 1`, witness prime `11` for `HrAll`. -/
theorem padicValRat_11_neg_twentytwo : padicValRat 11 (-22 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h2 : padicValRat 11 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 11)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (11 ∣ 2) by norm_num)]
  have hrval : padicValRat 11 (11 : ℚ) = 1 := by
    have h := padicValRat.self (p := 11) (by norm_num : (1 : ℕ) < 11)
    simpa using h
  have hneg : padicValRat 11 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 11)]
    simp
  rw [show (-22 : ℚ) = ((-1) * 2) * 11 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), hneg, h2, hrval]
  norm_num

/-- **`HrAll -22` discharged** (witness prime `11`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_twentytwo : HrAll (-22 : ℤ) :=
  HrAll_of_val_mem ⟨11, by norm_num, by norm_num, Or.inl padicValRat_11_neg_twentytwo⟩

/-- **Master-route corollary at `k = -22`: `(A -22).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -22`, `AbcConjecture`, and `HTADFour -22`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_twentytwo_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-22 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-22 : ℤ)) :
    (A (-22 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-11, by norm_num⟩ hrAll_neg_twentytwo deltaBasePosFour_neg_twentytwo hU habc hhtad
end ProofGen.Erdos479
