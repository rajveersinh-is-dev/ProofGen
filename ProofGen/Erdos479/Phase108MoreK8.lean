module

public import ProofGen.Erdos479.Phase107MoreK7
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 108 — Master corollaries at `k = 96, 92, 94, 98, 100, -30`

This file extends the Phase 107 master corollaries to the six values
`k ∈ {96, 92, 94, 98, 100, -30}` by exact replication of the
Phase 102-107 template (Phase 75/82 finite-check machinery,
Phase 73 `d2arith`, Phase 76/82 `sqfInt`/`quadDisc` values).  For each
`k` it discharges unconditionally:

- `HrAll k` via an odd prime witness `r₀` with
  `padicValRat r₀ (k : ℚ) ∈ {1, 2}` (`r₀ = 3, 23, 47, 7, 5, 3`
  respectively for `k = 96, 92, 94, 98, 100, -30`; the valuation is
  `2` at `k = 98, 100` and `1` otherwise), using Phase 82's
  generic criterion `HrAll_of_val_mem`;
- `DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational
  values of `deltaSumOver k (primeSetUpTo yB)` recorded in the
  `deltaSumOver_<k>_primeSetUpTo_<yB>` theorems: primes `∤ k` are
  factored out by Phase 75's `deltaSumOver_insert_prime` (with
  `d2InvAtPrime_of_not_dvd`), leaving the base alternating sum over
  `{2} ∪ {odd p ∣ k}`, whose `arithC` terms are evaluated from the
  `d2arith` values.  Every `quarticArith` condition is false except
  at `k = 100`, where `sqfInt 100 = 1` (the Phase 82 `k = 36`
  taken-branch pattern: `quarticArith l 400` holds exactly at
  `l = 5, 10` among the base lcms, and `quarticArith l 100` fails
  at every base lcm); for the other five values
  `sqfInt k = sqfInt (4k) ∉ {±1}` (`sqfInt = 6, 23, 94, 2, -30`
  respectively).

The `d2arith`/`arithC` numeral values below were cross-checked
against a Python mirror of the Phase 73/75 definitions before
generation; the mirror reproduces the known base sums exactly
(`k = 12 → 5/18`, `k = 36 → 5/12`, `k = 60 → 289/1440` over
`{2, 3, 5}`, `k = 70 → 63869/235200` over `{2, 5, 7}`,
`k = 82 → 83969/268960` over `{2, 41}` including the full
`primeSetUpTo 82` sum, and `k = 90 → 377/1800` over `{2, 3, 5}`),
and the `padicValRat` valuations and `sqfInt` values were verified
by direct factorization (`96 = 2^5·3`, `92 = 2^2·23`,
`94 = 2·47`, `98 = 2·7^2`, `100 = 2^2·5^2`, `-30 = -2·3·5`).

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

/-! ## k = 96 (witness prime 3, base primes {2, 3}) -/
theorem squarefree108_ninetysix_nat_6 : Squarefree (6 : ℕ) := by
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

theorem sqfInt108_ninetysix_base_3 : sqfInt (3 : ℤ) = 3 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 3).squarefree)

theorem sqfInt108_ninetysix_base_6 : sqfInt (6 : ℤ) = 6 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree108_ninetysix_nat_6)

theorem sqfInt108_ninetysix_self : sqfInt (96 : ℤ) = 6 := by
  rw [show (96 : ℤ) = (6 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetysix_base_6]

theorem sqfInt108_ninetysix_four : sqfInt (384 : ℤ) = 6 := by
  rw [show (384 : ℤ) = (96 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt108_ninetysix_self]

theorem sqfInt108_ninetysix_96 : sqfInt (96 : ℤ) = 6 := by
  rw [show (96 : ℤ) = (6 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetysix_base_6]
theorem sqfInt108_ninetysix_neg_96 : sqfInt (-96 : ℤ) = -6 := by
  rw [show (-96 : ℤ) = -(96 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetysix_96]

theorem sqfInt108_ninetysix_192 : sqfInt (192 : ℤ) = 3 := by
  rw [show (192 : ℤ) = (3 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetysix_base_3]
theorem sqfInt108_ninetysix_neg_192 : sqfInt (-192 : ℤ) = -3 := by
  rw [show (-192 : ℤ) = -(192 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetysix_192]

theorem sqfInt108_ninetysix_768 : sqfInt (768 : ℤ) = 3 := by
  rw [show (768 : ℤ) = (3 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetysix_base_3]
theorem sqfInt108_ninetysix_neg_768 : sqfInt (-768 : ℤ) = -3 := by
  rw [show (-768 : ℤ) = -(768 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetysix_768]

theorem sqfInt108_ninetysix_884736 : sqfInt (884736 : ℤ) = 6 := by
  rw [show (884736 : ℤ) = (6 : ℤ) * (384 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetysix_base_6]
theorem sqfInt108_ninetysix_neg_884736 : sqfInt (-884736 : ℤ) = -6 := by
  rw [show (-884736 : ℤ) = -(884736 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetysix_884736]

theorem sqfInt108_ninetysix_1769472 : sqfInt (1769472 : ℤ) = 3 := by
  rw [show (1769472 : ℤ) = (3 : ℤ) * (768 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetysix_base_3]
theorem sqfInt108_ninetysix_neg_1769472 : sqfInt (-1769472 : ℤ) = -3 := by
  rw [show (-1769472 : ℤ) = -(1769472 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetysix_1769472]

theorem disc108_ninetysix_96 : (quadDisc (sqfInt (96 : ℤ))).natAbs = 24 := by
  rw [sqfInt108_ninetysix_96]; norm_num [quadDisc]
theorem disc108_ninetysix_neg_96 : (quadDisc (sqfInt (-96 : ℤ))).natAbs = 24 := by
  rw [sqfInt108_ninetysix_neg_96]; norm_num [quadDisc]

theorem disc108_ninetysix_192 : (quadDisc (sqfInt (192 : ℤ))).natAbs = 12 := by
  rw [sqfInt108_ninetysix_192]; norm_num [quadDisc]
theorem disc108_ninetysix_neg_192 : (quadDisc (sqfInt (-192 : ℤ))).natAbs = 3 := by
  rw [sqfInt108_ninetysix_neg_192]; norm_num [quadDisc]

theorem disc108_ninetysix_768 : (quadDisc (sqfInt (768 : ℤ))).natAbs = 12 := by
  rw [sqfInt108_ninetysix_768]; norm_num [quadDisc]
theorem disc108_ninetysix_neg_768 : (quadDisc (sqfInt (-768 : ℤ))).natAbs = 3 := by
  rw [sqfInt108_ninetysix_neg_768]; norm_num [quadDisc]

theorem disc108_ninetysix_884736 : (quadDisc (sqfInt (884736 : ℤ))).natAbs = 24 := by
  rw [sqfInt108_ninetysix_884736]; norm_num [quadDisc]
theorem disc108_ninetysix_neg_884736 : (quadDisc (sqfInt (-884736 : ℤ))).natAbs = 24 := by
  rw [sqfInt108_ninetysix_neg_884736]; norm_num [quadDisc]

theorem disc108_ninetysix_1769472 : (quadDisc (sqfInt (1769472 : ℤ))).natAbs = 12 := by
  rw [sqfInt108_ninetysix_1769472]; norm_num [quadDisc]
theorem disc108_ninetysix_neg_1769472 : (quadDisc (sqfInt (-1769472 : ℤ))).natAbs = 3 := by
  rw [sqfInt108_ninetysix_neg_1769472]; norm_num [quadDisc]

theorem not_quarticArith108_ninetysix (l : ℕ) : ¬ quarticArith l (96 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt108_ninetysix_self] at h <;> norm_num at h

theorem not_quarticArith108_ninetysix_four (l : ℕ) : ¬ quarticArith l (384 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt108_ninetysix_four] at h <;> norm_num at h

theorem factorization108_ninetysix_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization108_ninetysix_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization108_ninetysix_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization108_ninetysix_96 : (96 : ℕ).factorization 2 = 5 := by
  rw [show (96 : ℕ) = 2 ^ 5 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization108_ninetysix_192 : (192 : ℕ).factorization 2 = 6 := by
  rw [show (192 : ℕ) = 2 ^ 6 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem multiplicity108_ninetysix_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization108_ninetysix_6

theorem multiplicity108_ninetysix_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization108_ninetysix_12

theorem multiplicity108_ninetysix_96 : multiplicity 2 (96 : ℕ) = 5 := by
  rw [← Nat.factorization_def 96 Nat.prime_two]; exact factorization108_ninetysix_96

theorem multiplicity108_ninetysix_192 : multiplicity 2 (192 : ℕ) = 6 := by
  rw [← Nat.factorization_def 192 Nat.prime_two]; exact factorization108_ninetysix_192

theorem oddPart108_ninetysix_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization108_ninetysix_3]; norm_num
theorem oddPart108_ninetysix_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization108_ninetysix_6]; norm_num
theorem totient108_ninetysix_6 : (6 : ℕ).totient = 2 := by decide
theorem totient108_ninetysix_12 : (12 : ℕ).totient = 4 := by decide

theorem d2arith_ninetysix_1_1 : d2arith 1 1 96 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_1_2 : d2arith 1 2 96 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_1_3 : d2arith 1 3 96 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_1_6 : d2arith 1 6 96 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_2_1 : d2arith 2 1 96 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_2_2 : d2arith 2 2 96 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_2_3 : d2arith 2 3 96 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_2_6 : d2arith 2 6 96 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_3_1 : d2arith 3 1 96 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_3_2 : d2arith 3 2 96 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_3_3 : d2arith 3 3 96 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_3_6 : d2arith 3 6 96 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_6_1 : d2arith 6 1 96 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_6_2 : d2arith 6 2 96 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_6_3 : d2arith 6 3 96 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetysix_6_6 : d2arith 6 6 96 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetysix_96, disc108_ninetysix_192, disc108_ninetysix_768, disc108_ninetysix_884736, disc108_ninetysix_1769472, disc108_ninetysix_neg_96, disc108_ninetysix_neg_192, disc108_ninetysix_neg_768, disc108_ninetysix_neg_884736, disc108_ninetysix_neg_1769472, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetysix_6, multiplicity108_ninetysix_12, multiplicity108_ninetysix_96, multiplicity108_ninetysix_192, not_quarticArith108_ninetysix, not_quarticArith108_ninetysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_ninetysix_1_1 : arithC 96 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_1_2 : arithC 96 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_1_3 : arithC 96 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_1_3, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_1_6 : arithC 96 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_1_6, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_2_1 : arithC 96 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_2_2 : arithC 96 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_2_3 : arithC 96 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_2_3, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_2_6 : arithC 96 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_2_6, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_3_1 : arithC 96 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_3_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_3_2 : arithC 96 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_3_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_3_3 : arithC 96 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_3_3, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_3_6 : arithC 96 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_3_6, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_6_1 : arithC 96 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_6_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_6_2 : arithC 96 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_6_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_6_3 : arithC 96 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_6_3, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

theorem arithC_ninetysix_6_6 : arithC 96 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetysix_6_6, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetysix_3, oddPart108_ninetysix_6, totient_two_val, totient_four_val, totient108_ninetysix_6, totient108_ninetysix_12]

/-- The base alternating sum over `{2, 3}` at `k = 96`: exact value `35 / 144`. -/
theorem deltaSumOver_ninetysix_two_3 : deltaSumOver 96 {2, 3} = 35 / 144 := by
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
  norm_num [arithC_ninetysix_1_1, arithC_ninetysix_1_2, arithC_ninetysix_1_3, arithC_ninetysix_1_6, arithC_ninetysix_2_1, arithC_ninetysix_2_2, arithC_ninetysix_2_3, arithC_ninetysix_2_6, arithC_ninetysix_3_1, arithC_ninetysix_3_2, arithC_ninetysix_3_3, arithC_ninetysix_3_6, arithC_ninetysix_6_1, arithC_ninetysix_6_2, arithC_ninetysix_6_3, arithC_ninetysix_6_6]

theorem primeSetUpTo_ninetysix_eq : primeSetUpTo 96 = insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))))))))))))) := by decide

/-- The base sum at `k = 96`, `yB = 96`: exact value `294476044977923209765636189789203145407556474226613101164331327754932747596307687 / 1478869849524487729650999787092160128777301039349804909657581965080354881536000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_ninetysix_primeSetUpTo_96 :
    deltaSumOver 96 (primeSetUpTo 96) = 294476044977923209765636189789203145407556474226613101164331327754932747596307687 / 1478869849524487729650999787092160128777301039349804909657581965080354881536000000 := by
  have hP108_ninetysix_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_89 : D2InvAtPrime (96 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_83 : D2InvAtPrime (96 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_79 : D2InvAtPrime (96 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_73 : D2InvAtPrime (96 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_71 : D2InvAtPrime (96 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_67 : D2InvAtPrime (96 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_61 : D2InvAtPrime (96 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_59 : D2InvAtPrime (96 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_53 : D2InvAtPrime (96 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_47 : D2InvAtPrime (96 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_43 : D2InvAtPrime (96 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_41 : D2InvAtPrime (96 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_37 : D2InvAtPrime (96 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_31 : D2InvAtPrime (96 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_29 : D2InvAtPrime (96 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_23 : D2InvAtPrime (96 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) : Finset ℕ) := by decide
  have hD2108_ninetysix_19 : D2InvAtPrime (96 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ) := by decide
  have hD2108_ninetysix_17 : D2InvAtPrime (96 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ) := by decide
  have hD2108_ninetysix_13 : D2InvAtPrime (96 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_11 : ∀ q' ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3})) : Finset ℕ) := by decide
  have hD2108_ninetysix_11 : D2InvAtPrime (96 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_7 : ∀ q' ∈ (insert 5 ({2, 3}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm108_ninetysix_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hD2108_ninetysix_7 : D2InvAtPrime (96 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetysix_5 : ∀ q' ∈ ({2, 3} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm108_ninetysix_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hD2108_ninetysix_5 : D2InvAtPrime (96 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_ninetysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm108_ninetysix_89 hP108_ninetysix_89 hD2108_ninetysix_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm108_ninetysix_83 hP108_ninetysix_83 hD2108_ninetysix_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm108_ninetysix_79 hP108_ninetysix_79 hD2108_ninetysix_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm108_ninetysix_73 hP108_ninetysix_73 hD2108_ninetysix_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm108_ninetysix_71 hP108_ninetysix_71 hD2108_ninetysix_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm108_ninetysix_67 hP108_ninetysix_67 hD2108_ninetysix_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm108_ninetysix_61 hP108_ninetysix_61 hD2108_ninetysix_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm108_ninetysix_59 hP108_ninetysix_59 hD2108_ninetysix_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm108_ninetysix_53 hP108_ninetysix_53 hD2108_ninetysix_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm108_ninetysix_47 hP108_ninetysix_47 hD2108_ninetysix_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm108_ninetysix_43 hP108_ninetysix_43 hD2108_ninetysix_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm108_ninetysix_41 hP108_ninetysix_41 hD2108_ninetysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm108_ninetysix_37 hP108_ninetysix_37 hD2108_ninetysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm108_ninetysix_31 hP108_ninetysix_31 hD2108_ninetysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm108_ninetysix_29 hP108_ninetysix_29 hD2108_ninetysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm108_ninetysix_23 hP108_ninetysix_23 hD2108_ninetysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm108_ninetysix_19 hP108_ninetysix_19 hD2108_ninetysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm108_ninetysix_17 hP108_ninetysix_17 hD2108_ninetysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm108_ninetysix_13 hP108_ninetysix_13 hD2108_ninetysix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm108_ninetysix_11 hP108_ninetysix_11 hD2108_ninetysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm108_ninetysix_7 hP108_ninetysix_7 hD2108_ninetysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm108_ninetysix_5 hP108_ninetysix_5 hD2108_ninetysix_5, deltaSumOver_ninetysix_two_3]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 96`** (`yB = 96`, value `294476044977923209765636189789203145407556474226613101164331327754932747596307687 / 1478869849524487729650999787092160128777301039349804909657581965080354881536000000 > 0`). -/
theorem deltaBasePosFour_ninetysix : DeltaBasePosFour (96 : ℤ) := by
  refine ⟨96, by norm_num, ?_⟩
  rw [deltaSumOver_ninetysix_primeSetUpTo_96]
  norm_num

/-- `padicValRat 3 (96 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_ninetysix : padicValRat 3 (96 : ℚ) = 1 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (96 : ℚ) = (2 ^ 5) * 3 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 96` discharged** (witness prime 3, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_ninetysix : HrAll (96 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_ninetysix⟩

/-- **Master-route corollary at `k = 96`: `(A 96).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 96`, `AbcConjecture`, and `HTADFour 96`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_ninetysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (96 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (96 : ℤ)) :
    (A (96 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨48, by norm_num⟩ hrAll_ninetysix deltaBasePosFour_ninetysix hU habc hhtad

/-! ## k = 92 (witness prime 23, base primes {2, 23}) -/
theorem squarefree108_ninetytwo_nat_46 : Squarefree (46 : ℕ) := by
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

theorem sqfInt108_ninetytwo_base_23 : sqfInt (23 : ℤ) = 23 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 23).squarefree)

theorem sqfInt108_ninetytwo_base_46 : sqfInt (46 : ℤ) = 46 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree108_ninetytwo_nat_46)

theorem sqfInt108_ninetytwo_self : sqfInt (92 : ℤ) = 23 := by
  rw [show (92 : ℤ) = (23 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetytwo_base_23]

theorem sqfInt108_ninetytwo_four : sqfInt (368 : ℤ) = 23 := by
  rw [show (368 : ℤ) = (92 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt108_ninetytwo_self]

theorem sqfInt108_ninetytwo_92 : sqfInt (92 : ℤ) = 23 := by
  rw [show (92 : ℤ) = (23 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetytwo_base_23]
theorem sqfInt108_ninetytwo_neg_92 : sqfInt (-92 : ℤ) = -23 := by
  rw [show (-92 : ℤ) = -(92 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetytwo_92]

theorem sqfInt108_ninetytwo_184 : sqfInt (184 : ℤ) = 46 := by
  rw [show (184 : ℤ) = (46 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetytwo_base_46]
theorem sqfInt108_ninetytwo_neg_184 : sqfInt (-184 : ℤ) = -46 := by
  rw [show (-184 : ℤ) = -(184 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetytwo_184]

theorem sqfInt108_ninetytwo_771751936 : sqfInt (771751936 : ℤ) = 46 := by
  rw [show (771751936 : ℤ) = (46 : ℤ) * (4096 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetytwo_base_46]
theorem sqfInt108_ninetytwo_neg_771751936 : sqfInt (-771751936 : ℤ) = -46 := by
  rw [show (-771751936 : ℤ) = -(771751936 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetytwo_771751936]

theorem sqfInt108_ninetytwo_1469332310991197227605027959666916684870975488 : sqfInt (1469332310991197227605027959666916684870975488 : ℤ) = 23 := by
  rw [show (1469332310991197227605027959666916684870975488 : ℤ) = (23 : ℤ) * (7992747557714831343616 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetytwo_base_23]
theorem sqfInt108_ninetytwo_neg_1469332310991197227605027959666916684870975488 : sqfInt (-1469332310991197227605027959666916684870975488 : ℤ) = -23 := by
  rw [show (-1469332310991197227605027959666916684870975488 : ℤ) = -(1469332310991197227605027959666916684870975488 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetytwo_1469332310991197227605027959666916684870975488]

theorem sqfInt108_ninetytwo_2938664621982394455210055919333833369741950976 : sqfInt (2938664621982394455210055919333833369741950976 : ℤ) = 46 := by
  rw [show (2938664621982394455210055919333833369741950976 : ℤ) = (46 : ℤ) * (7992747557714831343616 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetytwo_base_46]
theorem sqfInt108_ninetytwo_neg_2938664621982394455210055919333833369741950976 : sqfInt (-2938664621982394455210055919333833369741950976 : ℤ) = -46 := by
  rw [show (-2938664621982394455210055919333833369741950976 : ℤ) = -(2938664621982394455210055919333833369741950976 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetytwo_2938664621982394455210055919333833369741950976]

theorem disc108_ninetytwo_92 : (quadDisc (sqfInt (92 : ℤ))).natAbs = 92 := by
  rw [sqfInt108_ninetytwo_92]; norm_num [quadDisc]
theorem disc108_ninetytwo_neg_92 : (quadDisc (sqfInt (-92 : ℤ))).natAbs = 23 := by
  rw [sqfInt108_ninetytwo_neg_92]; norm_num [quadDisc]

theorem disc108_ninetytwo_184 : (quadDisc (sqfInt (184 : ℤ))).natAbs = 184 := by
  rw [sqfInt108_ninetytwo_184]; norm_num [quadDisc]
theorem disc108_ninetytwo_neg_184 : (quadDisc (sqfInt (-184 : ℤ))).natAbs = 184 := by
  rw [sqfInt108_ninetytwo_neg_184]; norm_num [quadDisc]

theorem disc108_ninetytwo_771751936 : (quadDisc (sqfInt (771751936 : ℤ))).natAbs = 184 := by
  rw [sqfInt108_ninetytwo_771751936]; norm_num [quadDisc]
theorem disc108_ninetytwo_neg_771751936 : (quadDisc (sqfInt (-771751936 : ℤ))).natAbs = 184 := by
  rw [sqfInt108_ninetytwo_neg_771751936]; norm_num [quadDisc]

theorem disc108_ninetytwo_1469332310991197227605027959666916684870975488 : (quadDisc (sqfInt (1469332310991197227605027959666916684870975488 : ℤ))).natAbs = 92 := by
  rw [sqfInt108_ninetytwo_1469332310991197227605027959666916684870975488]; norm_num [quadDisc]
theorem disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488 : (quadDisc (sqfInt (-1469332310991197227605027959666916684870975488 : ℤ))).natAbs = 23 := by
  rw [sqfInt108_ninetytwo_neg_1469332310991197227605027959666916684870975488]; norm_num [quadDisc]

theorem disc108_ninetytwo_2938664621982394455210055919333833369741950976 : (quadDisc (sqfInt (2938664621982394455210055919333833369741950976 : ℤ))).natAbs = 184 := by
  rw [sqfInt108_ninetytwo_2938664621982394455210055919333833369741950976]; norm_num [quadDisc]
theorem disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976 : (quadDisc (sqfInt (-2938664621982394455210055919333833369741950976 : ℤ))).natAbs = 184 := by
  rw [sqfInt108_ninetytwo_neg_2938664621982394455210055919333833369741950976]; norm_num [quadDisc]

theorem not_quarticArith108_ninetytwo (l : ℕ) : ¬ quarticArith l (92 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt108_ninetytwo_self] at h <;> norm_num at h

theorem not_quarticArith108_ninetytwo_four (l : ℕ) : ¬ quarticArith l (368 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt108_ninetytwo_four] at h <;> norm_num at h

theorem factorization108_ninetytwo_23 : (23 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization108_ninetytwo_46 : (46 : ℕ).factorization 2 = 1 := by
  rw [show (46 : ℕ) = 2 * 23 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 23) by norm_num)]

theorem factorization108_ninetytwo_92 : (92 : ℕ).factorization 2 = 2 := by
  rw [show (92 : ℕ) = 2 ^ 2 * 23 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 23) by norm_num)]

theorem factorization108_ninetytwo_184 : (184 : ℕ).factorization 2 = 3 := by
  rw [show (184 : ℕ) = 2 ^ 3 * 23 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 23) by norm_num)]

theorem multiplicity108_ninetytwo_46 : multiplicity 2 (46 : ℕ) = 1 := by
  rw [← Nat.factorization_def 46 Nat.prime_two]; exact factorization108_ninetytwo_46

theorem multiplicity108_ninetytwo_92 : multiplicity 2 (92 : ℕ) = 2 := by
  rw [← Nat.factorization_def 92 Nat.prime_two]; exact factorization108_ninetytwo_92

theorem multiplicity108_ninetytwo_184 : multiplicity 2 (184 : ℕ) = 3 := by
  rw [← Nat.factorization_def 184 Nat.prime_two]; exact factorization108_ninetytwo_184

theorem oddPart108_ninetytwo_23 : oddPartN 23 = 23 := by
  unfold oddPartN; rw [factorization108_ninetytwo_23]; norm_num
theorem oddPart108_ninetytwo_46 : oddPartN 46 = 23 := by
  unfold oddPartN; rw [factorization108_ninetytwo_46]; norm_num
theorem totient108_ninetytwo_46 : (46 : ℕ).totient = 22 := by decide
theorem totient108_ninetytwo_92 : (92 : ℕ).totient = 44 := by decide

theorem d2arith_ninetytwo_1_1 : d2arith 1 1 92 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_1_2 : d2arith 1 2 92 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_1_23 : d2arith 1 23 92 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_1_46 : d2arith 1 46 92 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_2_1 : d2arith 2 1 92 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_2_2 : d2arith 2 2 92 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_2_23 : d2arith 2 23 92 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_2_46 : d2arith 2 46 92 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_23_1 : d2arith 23 1 92 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_23_2 : d2arith 23 2 92 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_23_23 : d2arith 23 23 92 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_23_46 : d2arith 23 46 92 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_46_1 : d2arith 46 1 92 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_46_2 : d2arith 46 2 92 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_46_23 : d2arith 46 23 92 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetytwo_46_46 : d2arith 46 46 92 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetytwo_92, disc108_ninetytwo_184, disc108_ninetytwo_771751936, disc108_ninetytwo_1469332310991197227605027959666916684870975488, disc108_ninetytwo_2938664621982394455210055919333833369741950976, disc108_ninetytwo_neg_92, disc108_ninetytwo_neg_184, disc108_ninetytwo_neg_771751936, disc108_ninetytwo_neg_1469332310991197227605027959666916684870975488, disc108_ninetytwo_neg_2938664621982394455210055919333833369741950976, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetytwo_46, multiplicity108_ninetytwo_92, multiplicity108_ninetytwo_184, not_quarticArith108_ninetytwo, not_quarticArith108_ninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_ninetytwo_1_1 : arithC 92 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_1_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_1_2 : arithC 92 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_1_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_1_23 : arithC 92 1 23 = 1 / 1012 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_1_23, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_1_46 : arithC 92 1 46 = 1 / 2024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_1_46, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_2_1 : arithC 92 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_2_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_2_2 : arithC 92 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_2_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_2_23 : arithC 92 2 23 = 1 / 2024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_2_23, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_2_46 : arithC 92 2 46 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_2_46, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_23_1 : arithC 92 23 1 = 1 / 1012 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_23_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_23_2 : arithC 92 23 2 = 1 / 2024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_23_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_23_23 : arithC 92 23 23 = 1 / 23276 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_23_23, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_23_46 : arithC 92 23 46 = 1 / 46552 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_23_46, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_46_1 : arithC 92 46 1 = 1 / 2024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_46_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_46_2 : arithC 92 46 2 = 1 / 4048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_46_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_46_23 : arithC 92 46 23 = 1 / 46552 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_46_23, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

theorem arithC_ninetytwo_46_46 : arithC 92 46 46 = 1 / 93104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetytwo_46_46, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetytwo_23, oddPart108_ninetytwo_46, totient_two_val, totient_four_val, totient108_ninetytwo_46, totient108_ninetytwo_92]

/-- The base alternating sum over `{2, 23}` at `k = 92`: exact value `14525 / 46552`. -/
theorem deltaSumOver_ninetytwo_two_23 : deltaSumOver 92 {2, 23} = 14525 / 46552 := by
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
  norm_num [arithC_ninetytwo_1_1, arithC_ninetytwo_1_2, arithC_ninetytwo_1_23, arithC_ninetytwo_1_46, arithC_ninetytwo_2_1, arithC_ninetytwo_2_2, arithC_ninetytwo_2_23, arithC_ninetytwo_2_46, arithC_ninetytwo_23_1, arithC_ninetytwo_23_2, arithC_ninetytwo_23_23, arithC_ninetytwo_23_46, arithC_ninetytwo_46_1, arithC_ninetytwo_46_2, arithC_ninetytwo_46_23, arithC_ninetytwo_46_46]

theorem primeSetUpTo_ninetytwo_eq : primeSetUpTo 92 = insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))))))))))))) := by decide

/-- The base sum at `k = 92`, `yB = 92`: exact value `330215525292245469417171609355614671810423028115756949464013392634704193802467 / 1781770903041551481507228659147180878044941011264825192358532488048620339200000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_ninetytwo_primeSetUpTo_92 :
    deltaSumOver 92 (primeSetUpTo 92) = 330215525292245469417171609355614671810423028115756949464013392634704193802467 / 1781770903041551481507228659147180878044941011264825192358532488048620339200000 := by
  have hP108_ninetytwo_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_89 : D2InvAtPrime (92 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_83 : D2InvAtPrime (92 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_79 : D2InvAtPrime (92 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_73 : D2InvAtPrime (92 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_71 : D2InvAtPrime (92 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_67 : D2InvAtPrime (92 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_61 : D2InvAtPrime (92 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_59 : D2InvAtPrime (92 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_53 : D2InvAtPrime (92 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_47 : D2InvAtPrime (92 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_43 : D2InvAtPrime (92 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_41 : D2InvAtPrime (92 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_37 : D2InvAtPrime (92 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_31 : ∀ q' ∈ (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_31 : (31 : ℕ) ∉ (insert 29 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_31 : D2InvAtPrime (92 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_29 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_29 : (29 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_29 : D2InvAtPrime (92 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_19 : D2InvAtPrime (92 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23}))))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_17 : D2InvAtPrime (92 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 23})))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_13 : D2InvAtPrime (92 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 23}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 23}))) : Finset ℕ) := by decide
  have hD2108_ninetytwo_11 : D2InvAtPrime (92 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 23})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 23})) : Finset ℕ) := by decide
  have hD2108_ninetytwo_7 : D2InvAtPrime (92 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_5 : ∀ q' ∈ (insert 3 ({2, 23}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm108_ninetytwo_5 : (5 : ℕ) ∉ (insert 3 ({2, 23}) : Finset ℕ) := by decide
  have hD2108_ninetytwo_5 : D2InvAtPrime (92 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetytwo_3 : ∀ q' ∈ ({2, 23} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm108_ninetytwo_3 : (3 : ℕ) ∉ ({2, 23} : Finset ℕ) := by decide
  have hD2108_ninetytwo_3 : D2InvAtPrime (92 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_ninetytwo_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm108_ninetytwo_89 hP108_ninetytwo_89 hD2108_ninetytwo_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm108_ninetytwo_83 hP108_ninetytwo_83 hD2108_ninetytwo_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm108_ninetytwo_79 hP108_ninetytwo_79 hD2108_ninetytwo_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm108_ninetytwo_73 hP108_ninetytwo_73 hD2108_ninetytwo_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm108_ninetytwo_71 hP108_ninetytwo_71 hD2108_ninetytwo_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm108_ninetytwo_67 hP108_ninetytwo_67 hD2108_ninetytwo_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm108_ninetytwo_61 hP108_ninetytwo_61 hD2108_ninetytwo_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm108_ninetytwo_59 hP108_ninetytwo_59 hD2108_ninetytwo_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm108_ninetytwo_53 hP108_ninetytwo_53 hD2108_ninetytwo_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm108_ninetytwo_47 hP108_ninetytwo_47 hD2108_ninetytwo_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm108_ninetytwo_43 hP108_ninetytwo_43 hD2108_ninetytwo_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm108_ninetytwo_41 hP108_ninetytwo_41 hD2108_ninetytwo_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm108_ninetytwo_37 hP108_ninetytwo_37 hD2108_ninetytwo_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm108_ninetytwo_31 hP108_ninetytwo_31 hD2108_ninetytwo_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm108_ninetytwo_29 hP108_ninetytwo_29 hD2108_ninetytwo_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm108_ninetytwo_19 hP108_ninetytwo_19 hD2108_ninetytwo_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm108_ninetytwo_17 hP108_ninetytwo_17 hD2108_ninetytwo_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm108_ninetytwo_13 hP108_ninetytwo_13 hD2108_ninetytwo_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm108_ninetytwo_11 hP108_ninetytwo_11 hD2108_ninetytwo_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm108_ninetytwo_7 hP108_ninetytwo_7 hD2108_ninetytwo_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm108_ninetytwo_5 hP108_ninetytwo_5 hD2108_ninetytwo_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm108_ninetytwo_3 hP108_ninetytwo_3 hD2108_ninetytwo_3, deltaSumOver_ninetytwo_two_23]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 92`** (`yB = 92`, value `330215525292245469417171609355614671810423028115756949464013392634704193802467 / 1781770903041551481507228659147180878044941011264825192358532488048620339200000 > 0`). -/
theorem deltaBasePosFour_ninetytwo : DeltaBasePosFour (92 : ℤ) := by
  refine ⟨92, by norm_num, ?_⟩
  rw [deltaSumOver_ninetytwo_primeSetUpTo_92]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 23 (92 : ℚ) = 1`, witness prime `23` for `HrAll`. -/
theorem padicValRat_23_ninetytwo : padicValRat 23 (92 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have h2 : padicValRat 23 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 23)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (23 ∣ 2) by norm_num)]
  have hrval : padicValRat 23 (23 : ℚ) = 1 := by
    have h := padicValRat.self (p := 23) (by norm_num : (1 : ℕ) < 23)
    simpa using h
  rw [show (92 : ℚ) = (2 ^ 2) * 23 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 92` discharged** (witness prime 23, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_ninetytwo : HrAll (92 : ℤ) :=
  HrAll_of_val_mem ⟨23, by norm_num, by norm_num, Or.inl padicValRat_23_ninetytwo⟩

/-- **Master-route corollary at `k = 92`: `(A 92).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 92`, `AbcConjecture`, and `HTADFour 92`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_ninetytwo_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (92 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (92 : ℤ)) :
    (A (92 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨46, by norm_num⟩ hrAll_ninetytwo deltaBasePosFour_ninetytwo hU habc hhtad

/-! ## k = 94 (witness prime 47, base primes {2, 47}) -/
theorem squarefree108_ninetyfour_nat_94 : Squarefree (94 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 94 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 10 := by
    by_contra h
    have hb : 10 ≤ x := by omega
    have hbb : 10 * 10 ≤ x * x := Nat.mul_le_mul hb hb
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

theorem sqfInt108_ninetyfour_base_47 : sqfInt (47 : ℤ) = 47 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 47).squarefree)

theorem sqfInt108_ninetyfour_base_94 : sqfInt (94 : ℤ) = 94 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree108_ninetyfour_nat_94)

theorem sqfInt108_ninetyfour_self : sqfInt (94 : ℤ) = 94 := sqfInt108_ninetyfour_base_94

theorem sqfInt108_ninetyfour_four : sqfInt (376 : ℤ) = 94 := by
  rw [show (376 : ℤ) = (94 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt108_ninetyfour_self]

theorem sqfInt108_ninetyfour_94 : sqfInt (94 : ℤ) = 94 := sqfInt108_ninetyfour_base_94
theorem sqfInt108_ninetyfour_neg_94 : sqfInt (-94 : ℤ) = -94 := by
  rw [show (-94 : ℤ) = -(94 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetyfour_94]

theorem sqfInt108_ninetyfour_188 : sqfInt (188 : ℤ) = 47 := by
  rw [show (188 : ℤ) = (47 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetyfour_base_47]
theorem sqfInt108_ninetyfour_neg_188 : sqfInt (-188 : ℤ) = -47 := by
  rw [show (-188 : ℤ) = -(188 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetyfour_188]

theorem sqfInt108_ninetyfour_13229323905400832 : sqfInt (13229323905400832 : ℤ) = 47 := by
  rw [show (13229323905400832 : ℤ) = (47 : ℤ) * (16777216 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetyfour_base_47]
theorem sqfInt108_ninetyfour_neg_13229323905400832 : sqfInt (-13229323905400832 : ℤ) = -47 := by
  rw [show (-13229323905400832 : ℤ) = -(13229323905400832 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetyfour_13229323905400832]

theorem sqfInt108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : sqfInt (545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : ℤ) = 94 := by
  rw [show (545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : ℤ) = (94 : ℤ) * (2409576021839340871044919550282633620681129984 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetyfour_base_94]
theorem sqfInt108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : sqfInt (-545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : ℤ) = -94 := by
  rw [show (-545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : ℤ) = -(545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064]

theorem sqfInt108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : sqfInt (1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : ℤ) = 47 := by
  rw [show (1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : ℤ) = (47 : ℤ) * (4819152043678681742089839100565267241362259968 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetyfour_base_47]
theorem sqfInt108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : sqfInt (-1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : ℤ) = -47 := by
  rw [show (-1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : ℤ) = -(1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128]

theorem disc108_ninetyfour_94 : (quadDisc (sqfInt (94 : ℤ))).natAbs = 376 := by
  rw [sqfInt108_ninetyfour_94]; norm_num [quadDisc]
theorem disc108_ninetyfour_neg_94 : (quadDisc (sqfInt (-94 : ℤ))).natAbs = 376 := by
  rw [sqfInt108_ninetyfour_neg_94]; norm_num [quadDisc]

theorem disc108_ninetyfour_188 : (quadDisc (sqfInt (188 : ℤ))).natAbs = 188 := by
  rw [sqfInt108_ninetyfour_188]; norm_num [quadDisc]
theorem disc108_ninetyfour_neg_188 : (quadDisc (sqfInt (-188 : ℤ))).natAbs = 47 := by
  rw [sqfInt108_ninetyfour_neg_188]; norm_num [quadDisc]

theorem disc108_ninetyfour_13229323905400832 : (quadDisc (sqfInt (13229323905400832 : ℤ))).natAbs = 188 := by
  rw [sqfInt108_ninetyfour_13229323905400832]; norm_num [quadDisc]
theorem disc108_ninetyfour_neg_13229323905400832 : (quadDisc (sqfInt (-13229323905400832 : ℤ))).natAbs = 47 := by
  rw [sqfInt108_ninetyfour_neg_13229323905400832]; norm_num [quadDisc]

theorem disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : (quadDisc (sqfInt (545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : ℤ))).natAbs = 376 := by
  rw [sqfInt108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064]; norm_num [quadDisc]
theorem disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : (quadDisc (sqfInt (-545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064 : ℤ))).natAbs = 376 := by
  rw [sqfInt108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064]; norm_num [quadDisc]

theorem disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : (quadDisc (sqfInt (1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : ℤ))).natAbs = 188 := by
  rw [sqfInt108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128]; norm_num [quadDisc]
theorem disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : (quadDisc (sqfInt (-1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128 : ℤ))).natAbs = 47 := by
  rw [sqfInt108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128]; norm_num [quadDisc]

theorem not_quarticArith108_ninetyfour (l : ℕ) : ¬ quarticArith l (94 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt108_ninetyfour_self] at h <;> norm_num at h

theorem not_quarticArith108_ninetyfour_four (l : ℕ) : ¬ quarticArith l (376 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt108_ninetyfour_four] at h <;> norm_num at h

theorem factorization108_ninetyfour_47 : (47 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization108_ninetyfour_94 : (94 : ℕ).factorization 2 = 1 := by
  rw [show (94 : ℕ) = 2 * 47 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 47) by norm_num)]

theorem factorization108_ninetyfour_188 : (188 : ℕ).factorization 2 = 2 := by
  rw [show (188 : ℕ) = 2 ^ 2 * 47 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 47) by norm_num)]

theorem multiplicity108_ninetyfour_94 : multiplicity 2 (94 : ℕ) = 1 := by
  rw [← Nat.factorization_def 94 Nat.prime_two]; exact factorization108_ninetyfour_94

theorem multiplicity108_ninetyfour_188 : multiplicity 2 (188 : ℕ) = 2 := by
  rw [← Nat.factorization_def 188 Nat.prime_two]; exact factorization108_ninetyfour_188

theorem oddPart108_ninetyfour_47 : oddPartN 47 = 47 := by
  unfold oddPartN; rw [factorization108_ninetyfour_47]; norm_num
theorem oddPart108_ninetyfour_94 : oddPartN 94 = 47 := by
  unfold oddPartN; rw [factorization108_ninetyfour_94]; norm_num
theorem totient108_ninetyfour_94 : (94 : ℕ).totient = 46 := by decide
theorem totient108_ninetyfour_188 : (188 : ℕ).totient = 92 := by decide

theorem d2arith_ninetyfour_1_1 : d2arith 1 1 94 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_1_2 : d2arith 1 2 94 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_1_47 : d2arith 1 47 94 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_1_94 : d2arith 1 94 94 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_2_1 : d2arith 2 1 94 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_2_2 : d2arith 2 2 94 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_2_47 : d2arith 2 47 94 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_2_94 : d2arith 2 94 94 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_47_1 : d2arith 47 1 94 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_47_2 : d2arith 47 2 94 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_47_47 : d2arith 47 47 94 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_47_94 : d2arith 47 94 94 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_94_1 : d2arith 94 1 94 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_94_2 : d2arith 94 2 94 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_94_47 : d2arith 94 47 94 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyfour_94_94 : d2arith 94 94 94 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyfour_94, disc108_ninetyfour_188, disc108_ninetyfour_13229323905400832, disc108_ninetyfour_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, disc108_ninetyfour_neg_94, disc108_ninetyfour_neg_188, disc108_ninetyfour_neg_13229323905400832, disc108_ninetyfour_neg_545769320872171749147459527294011657455382795249310461308549791650780531060481048219760984064, disc108_ninetyfour_neg_1091538641744343498294919054588023314910765590498620922617099583301561062120962096439521968128, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyfour_94, multiplicity108_ninetyfour_188, not_quarticArith108_ninetyfour, not_quarticArith108_ninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_ninetyfour_1_1 : arithC 94 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_1_2 : arithC 94 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_1_47 : arithC 94 1 47 = 1 / 4324 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_1_47, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_1_94 : arithC 94 1 94 = 1 / 17296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_1_94, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_2_1 : arithC 94 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_2_2 : arithC 94 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_2_47 : arithC 94 2 47 = 1 / 8648 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_2_47, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_2_94 : arithC 94 2 94 = 1 / 17296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_2_94, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_47_1 : arithC 94 47 1 = 1 / 4324 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_47_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_47_2 : arithC 94 47 2 = 1 / 17296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_47_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_47_47 : arithC 94 47 47 = 1 / 203228 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_47_47, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_47_94 : arithC 94 47 94 = 1 / 812912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_47_94, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_94_1 : arithC 94 94 1 = 1 / 8648 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_94_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_94_2 : arithC 94 94 2 = 1 / 17296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_94_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_94_47 : arithC 94 94 47 = 1 / 406456 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_94_47, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

theorem arithC_ninetyfour_94_94 : arithC 94 94 94 = 1 / 812912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyfour_94_94, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyfour_47, oddPart108_ninetyfour_94, totient_two_val, totient_four_val, totient108_ninetyfour_94, totient108_ninetyfour_188]

/-- The base alternating sum over `{2, 47}` at `k = 94`: exact value `253849 / 812912`. -/
theorem deltaSumOver_ninetyfour_two_47 : deltaSumOver 94 {2, 47} = 253849 / 812912 := by
  have hpow : ({2, 47} : Finset ℕ).powerset = {∅, {2}, {47}, {2, 47}} := by decide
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
  norm_num [arithC_ninetyfour_1_1, arithC_ninetyfour_1_2, arithC_ninetyfour_1_47, arithC_ninetyfour_1_94, arithC_ninetyfour_2_1, arithC_ninetyfour_2_2, arithC_ninetyfour_2_47, arithC_ninetyfour_2_94, arithC_ninetyfour_47_1, arithC_ninetyfour_47_2, arithC_ninetyfour_47_47, arithC_ninetyfour_47_94, arithC_ninetyfour_94_1, arithC_ninetyfour_94_2, arithC_ninetyfour_94_47, arithC_ninetyfour_94_94]

theorem primeSetUpTo_ninetyfour_eq : primeSetUpTo 94 = insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))))))))))))) := by decide

/-- The base sum at `k = 94`, `yB = 94`: exact value `9572224899683915400610324512597320557927093355437491932969892552776322136104613139 / 51760444733357070537784992548225604507205536377243171838015368777812420853760000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_ninetyfour_primeSetUpTo_94 :
    deltaSumOver 94 (primeSetUpTo 94) = 9572224899683915400610324512597320557927093355437491932969892552776322136104613139 / 51760444733357070537784992548225604507205536377243171838015368777812420853760000000 := by
  have hP108_ninetyfour_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_89 : D2InvAtPrime (94 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_83 : D2InvAtPrime (94 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_79 : D2InvAtPrime (94 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_73 : D2InvAtPrime (94 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_71 : D2InvAtPrime (94 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_67 : D2InvAtPrime (94 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_61 : D2InvAtPrime (94 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_59 : ∀ q' ∈ (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_59 : (59 : ℕ) ∉ (insert 53 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_59 : D2InvAtPrime (94 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_53 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_53 : (53 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_53 : D2InvAtPrime (94 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_43 : D2InvAtPrime (94 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_41 : D2InvAtPrime (94 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_37 : D2InvAtPrime (94 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_31 : D2InvAtPrime (94 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_29 : D2InvAtPrime (94 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_23 : D2InvAtPrime (94 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_19 : D2InvAtPrime (94 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47}))))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_17 : D2InvAtPrime (94 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 47})))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_13 : D2InvAtPrime (94 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 47}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 47}))) : Finset ℕ) := by decide
  have hD2108_ninetyfour_11 : D2InvAtPrime (94 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 47})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 47})) : Finset ℕ) := by decide
  have hD2108_ninetyfour_7 : D2InvAtPrime (94 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_5 : ∀ q' ∈ (insert 3 ({2, 47}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyfour_5 : (5 : ℕ) ∉ (insert 3 ({2, 47}) : Finset ℕ) := by decide
  have hD2108_ninetyfour_5 : D2InvAtPrime (94 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyfour_3 : ∀ q' ∈ ({2, 47} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm108_ninetyfour_3 : (3 : ℕ) ∉ ({2, 47} : Finset ℕ) := by decide
  have hD2108_ninetyfour_3 : D2InvAtPrime (94 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_ninetyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm108_ninetyfour_89 hP108_ninetyfour_89 hD2108_ninetyfour_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm108_ninetyfour_83 hP108_ninetyfour_83 hD2108_ninetyfour_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm108_ninetyfour_79 hP108_ninetyfour_79 hD2108_ninetyfour_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm108_ninetyfour_73 hP108_ninetyfour_73 hD2108_ninetyfour_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm108_ninetyfour_71 hP108_ninetyfour_71 hD2108_ninetyfour_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm108_ninetyfour_67 hP108_ninetyfour_67 hD2108_ninetyfour_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm108_ninetyfour_61 hP108_ninetyfour_61 hD2108_ninetyfour_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm108_ninetyfour_59 hP108_ninetyfour_59 hD2108_ninetyfour_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm108_ninetyfour_53 hP108_ninetyfour_53 hD2108_ninetyfour_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm108_ninetyfour_43 hP108_ninetyfour_43 hD2108_ninetyfour_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm108_ninetyfour_41 hP108_ninetyfour_41 hD2108_ninetyfour_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm108_ninetyfour_37 hP108_ninetyfour_37 hD2108_ninetyfour_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm108_ninetyfour_31 hP108_ninetyfour_31 hD2108_ninetyfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm108_ninetyfour_29 hP108_ninetyfour_29 hD2108_ninetyfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm108_ninetyfour_23 hP108_ninetyfour_23 hD2108_ninetyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm108_ninetyfour_19 hP108_ninetyfour_19 hD2108_ninetyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm108_ninetyfour_17 hP108_ninetyfour_17 hD2108_ninetyfour_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm108_ninetyfour_13 hP108_ninetyfour_13 hD2108_ninetyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm108_ninetyfour_11 hP108_ninetyfour_11 hD2108_ninetyfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm108_ninetyfour_7 hP108_ninetyfour_7 hD2108_ninetyfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm108_ninetyfour_5 hP108_ninetyfour_5 hD2108_ninetyfour_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm108_ninetyfour_3 hP108_ninetyfour_3 hD2108_ninetyfour_3, deltaSumOver_ninetyfour_two_47]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 94`** (`yB = 94`, value `9572224899683915400610324512597320557927093355437491932969892552776322136104613139 / 51760444733357070537784992548225604507205536377243171838015368777812420853760000000 > 0`). -/
theorem deltaBasePosFour_ninetyfour : DeltaBasePosFour (94 : ℤ) := by
  refine ⟨94, by norm_num, ?_⟩
  rw [deltaSumOver_ninetyfour_primeSetUpTo_94]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 47 (94 : ℚ) = 1`, witness prime `47` for `HrAll`. -/
theorem padicValRat_47_ninetyfour : padicValRat 47 (94 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  have h2 : padicValRat 47 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 47)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (47 ∣ 2) by norm_num)]
  have hrval : padicValRat 47 (47 : ℚ) = 1 := by
    have h := padicValRat.self (p := 47) (by norm_num : (1 : ℕ) < 47)
    simpa using h
  rw [show (94 : ℚ) = 2 * 47 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 94` discharged** (witness prime 47, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_ninetyfour : HrAll (94 : ℤ) :=
  HrAll_of_val_mem ⟨47, by norm_num, by norm_num, Or.inl padicValRat_47_ninetyfour⟩

/-- **Master-route corollary at `k = 94`: `(A 94).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 94`, `AbcConjecture`, and `HTADFour 94`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_ninetyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (94 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (94 : ℤ)) :
    (A (94 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨47, by norm_num⟩ hrAll_ninetyfour deltaBasePosFour_ninetyfour hU habc hhtad

/-! ## k = 98 (witness prime 7, base primes {2, 7}) -/
theorem sqfInt108_ninetyeight_base_1 : sqfInt (1 : ℤ) = 1 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simp)

theorem sqfInt108_ninetyeight_base_2 : sqfInt (2 : ℤ) = 2 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using Nat.prime_two.squarefree)

theorem sqfInt108_ninetyeight_self : sqfInt (98 : ℤ) = 2 := by
  rw [show (98 : ℤ) = (2 : ℤ) * (7 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetyeight_base_2]

theorem sqfInt108_ninetyeight_four : sqfInt (392 : ℤ) = 2 := by
  rw [show (392 : ℤ) = (98 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt108_ninetyeight_self]

theorem sqfInt108_ninetyeight_98 : sqfInt (98 : ℤ) = 2 := by
  rw [show (98 : ℤ) = (2 : ℤ) * (7 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetyeight_base_2]
theorem sqfInt108_ninetyeight_neg_98 : sqfInt (-98 : ℤ) = -2 := by
  rw [show (-98 : ℤ) = -(98 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetyeight_98]

theorem sqfInt108_ninetyeight_196 : sqfInt (196 : ℤ) = 1 := by
  rw [show (196 : ℤ) = (1 : ℤ) * (14 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetyeight_base_1]
theorem sqfInt108_ninetyeight_neg_196 : sqfInt (-196 : ℤ) = -1 := by
  rw [show (-196 : ℤ) = -(196 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetyeight_196]

theorem sqfInt108_ninetyeight_12544 : sqfInt (12544 : ℤ) = 1 := by
  rw [show (12544 : ℤ) = (1 : ℤ) * (112 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetyeight_base_1]
theorem sqfInt108_ninetyeight_neg_12544 : sqfInt (-12544 : ℤ) = -1 := by
  rw [show (-12544 : ℤ) = -(12544 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetyeight_12544]

theorem sqfInt108_ninetyeight_86812553324672 : sqfInt (86812553324672 : ℤ) = 2 := by
  rw [show (86812553324672 : ℤ) = (2 : ℤ) * (6588344 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetyeight_base_2]
theorem sqfInt108_ninetyeight_neg_86812553324672 : sqfInt (-86812553324672 : ℤ) = -2 := by
  rw [show (-86812553324672 : ℤ) = -(86812553324672 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetyeight_86812553324672]

theorem sqfInt108_ninetyeight_173625106649344 : sqfInt (173625106649344 : ℤ) = 1 := by
  rw [show (173625106649344 : ℤ) = (1 : ℤ) * (13176688 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_ninetyeight_base_1]
theorem sqfInt108_ninetyeight_neg_173625106649344 : sqfInt (-173625106649344 : ℤ) = -1 := by
  rw [show (-173625106649344 : ℤ) = -(173625106649344 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_ninetyeight_173625106649344]

theorem disc108_ninetyeight_98 : (quadDisc (sqfInt (98 : ℤ))).natAbs = 8 := by
  rw [sqfInt108_ninetyeight_98]; norm_num [quadDisc]
theorem disc108_ninetyeight_neg_98 : (quadDisc (sqfInt (-98 : ℤ))).natAbs = 8 := by
  rw [sqfInt108_ninetyeight_neg_98]; norm_num [quadDisc]

theorem disc108_ninetyeight_196 : (quadDisc (sqfInt (196 : ℤ))).natAbs = 1 := by
  rw [sqfInt108_ninetyeight_196]; norm_num [quadDisc]
theorem disc108_ninetyeight_neg_196 : (quadDisc (sqfInt (-196 : ℤ))).natAbs = 4 := by
  rw [sqfInt108_ninetyeight_neg_196]; norm_num [quadDisc]

theorem disc108_ninetyeight_12544 : (quadDisc (sqfInt (12544 : ℤ))).natAbs = 1 := by
  rw [sqfInt108_ninetyeight_12544]; norm_num [quadDisc]
theorem disc108_ninetyeight_neg_12544 : (quadDisc (sqfInt (-12544 : ℤ))).natAbs = 4 := by
  rw [sqfInt108_ninetyeight_neg_12544]; norm_num [quadDisc]

theorem disc108_ninetyeight_86812553324672 : (quadDisc (sqfInt (86812553324672 : ℤ))).natAbs = 8 := by
  rw [sqfInt108_ninetyeight_86812553324672]; norm_num [quadDisc]
theorem disc108_ninetyeight_neg_86812553324672 : (quadDisc (sqfInt (-86812553324672 : ℤ))).natAbs = 8 := by
  rw [sqfInt108_ninetyeight_neg_86812553324672]; norm_num [quadDisc]

theorem disc108_ninetyeight_173625106649344 : (quadDisc (sqfInt (173625106649344 : ℤ))).natAbs = 1 := by
  rw [sqfInt108_ninetyeight_173625106649344]; norm_num [quadDisc]
theorem disc108_ninetyeight_neg_173625106649344 : (quadDisc (sqfInt (-173625106649344 : ℤ))).natAbs = 4 := by
  rw [sqfInt108_ninetyeight_neg_173625106649344]; norm_num [quadDisc]

theorem not_quarticArith108_ninetyeight (l : ℕ) : ¬ quarticArith l (98 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt108_ninetyeight_self] at h <;> norm_num at h

theorem not_quarticArith108_ninetyeight_four (l : ℕ) : ¬ quarticArith l (392 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt108_ninetyeight_four] at h <;> norm_num at h

theorem factorization108_ninetyeight_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization108_ninetyeight_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization108_ninetyeight_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization108_ninetyeight_98 : (98 : ℕ).factorization 2 = 1 := by
  rw [show (98 : ℕ) = 2 * 49 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 49) by norm_num)]

theorem factorization108_ninetyeight_196 : (196 : ℕ).factorization 2 = 2 := by
  rw [show (196 : ℕ) = 2 ^ 2 * 49 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 49) by norm_num)]

theorem multiplicity108_ninetyeight_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization108_ninetyeight_14

theorem multiplicity108_ninetyeight_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization108_ninetyeight_28

theorem multiplicity108_ninetyeight_98 : multiplicity 2 (98 : ℕ) = 1 := by
  rw [← Nat.factorization_def 98 Nat.prime_two]; exact factorization108_ninetyeight_98

theorem multiplicity108_ninetyeight_196 : multiplicity 2 (196 : ℕ) = 2 := by
  rw [← Nat.factorization_def 196 Nat.prime_two]; exact factorization108_ninetyeight_196

theorem oddPart108_ninetyeight_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization108_ninetyeight_7]; norm_num
theorem oddPart108_ninetyeight_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization108_ninetyeight_14]; norm_num
theorem totient108_ninetyeight_14 : (14 : ℕ).totient = 6 := by decide
theorem totient108_ninetyeight_28 : (28 : ℕ).totient = 12 := by decide

theorem d2arith_ninetyeight_1_1 : d2arith 1 1 98 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_1_2 : d2arith 1 2 98 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_1_7 : d2arith 1 7 98 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_1_14 : d2arith 1 14 98 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_2_1 : d2arith 2 1 98 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_2_2 : d2arith 2 2 98 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_2_7 : d2arith 2 7 98 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_2_14 : d2arith 2 14 98 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_7_1 : d2arith 7 1 98 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_7_2 : d2arith 7 2 98 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_7_7 : d2arith 7 7 98 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_7_14 : d2arith 7 14 98 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_14_1 : d2arith 14 1 98 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_14_2 : d2arith 14 2 98 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_14_7 : d2arith 14 7 98 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninetyeight_14_14 : d2arith 14 14 98 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_ninetyeight_98, disc108_ninetyeight_196, disc108_ninetyeight_12544, disc108_ninetyeight_86812553324672, disc108_ninetyeight_173625106649344, disc108_ninetyeight_neg_98, disc108_ninetyeight_neg_196, disc108_ninetyeight_neg_12544, disc108_ninetyeight_neg_86812553324672, disc108_ninetyeight_neg_173625106649344, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_ninetyeight_14, multiplicity108_ninetyeight_28, multiplicity108_ninetyeight_98, multiplicity108_ninetyeight_196, not_quarticArith108_ninetyeight, not_quarticArith108_ninetyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_ninetyeight_1_1 : arithC 98 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_1_2 : arithC 98 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_1_7 : arithC 98 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_1_7, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_1_14 : arithC 98 1 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_1_14, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_2_1 : arithC 98 2 1 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_2_2 : arithC 98 2 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_2_7 : arithC 98 2 7 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_2_7, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_2_14 : arithC 98 2 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_2_14, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_7_1 : arithC 98 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_7_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_7_2 : arithC 98 7 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_7_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_7_7 : arithC 98 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_7_7, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_7_14 : arithC 98 7 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_7_14, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_14_1 : arithC 98 14 1 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_14_1, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_14_2 : arithC 98 14 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_14_2, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_14_7 : arithC 98 14 7 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_14_7, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

theorem arithC_ninetyeight_14_14 : arithC 98 14 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninetyeight_14_14, oddPartN_one_val, oddPartN_two_val, oddPart108_ninetyeight_7, oddPart108_ninetyeight_14, totient_two_val, totient_four_val, totient108_ninetyeight_14, totient108_ninetyeight_28]

/-- The base alternating sum over `{2, 7}` at `k = 98`: exact value `281 / 1176`. -/
theorem deltaSumOver_ninetyeight_two_7 : deltaSumOver 98 {2, 7} = 281 / 1176 := by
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
  norm_num [arithC_ninetyeight_1_1, arithC_ninetyeight_1_2, arithC_ninetyeight_1_7, arithC_ninetyeight_1_14, arithC_ninetyeight_2_1, arithC_ninetyeight_2_2, arithC_ninetyeight_2_7, arithC_ninetyeight_2_14, arithC_ninetyeight_7_1, arithC_ninetyeight_7_2, arithC_ninetyeight_7_7, arithC_ninetyeight_7_14, arithC_ninetyeight_14_1, arithC_ninetyeight_14_2, arithC_ninetyeight_14_7, arithC_ninetyeight_14_14]

theorem primeSetUpTo_ninetyeight_eq : primeSetUpTo 98 = insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))))))) := by decide

/-- The base sum at `k = 98`, `yB = 98`: exact value `5091496455648534878588242877965583443950687224700916580943240256746205194343280308819 / 34428090096930074346275275043505487797935568196063458296828508147070661642158080000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_ninetyeight_primeSetUpTo_98 :
    deltaSumOver 98 (primeSetUpTo 98) = 5091496455648534878588242877965583443950687224700916580943240256746205194343280308819 / 34428090096930074346275275043505487797935568196063458296828508147070661642158080000000 := by
  have hP108_ninetyeight_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_97 : D2InvAtPrime (98 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_89 : D2InvAtPrime (98 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_83 : D2InvAtPrime (98 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_79 : D2InvAtPrime (98 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_73 : D2InvAtPrime (98 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_71 : D2InvAtPrime (98 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_67 : D2InvAtPrime (98 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_61 : D2InvAtPrime (98 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_59 : D2InvAtPrime (98 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_53 : D2InvAtPrime (98 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_47 : D2InvAtPrime (98 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_43 : D2InvAtPrime (98 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_41 : D2InvAtPrime (98 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_37 : D2InvAtPrime (98 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_31 : D2InvAtPrime (98 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_29 : D2InvAtPrime (98 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_23 : D2InvAtPrime (98 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_19 : D2InvAtPrime (98 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_17 : D2InvAtPrime (98 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_13 : ∀ q' ∈ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_13 : (13 : ℕ) ∉ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ) := by decide
  have hD2108_ninetyeight_13 : D2InvAtPrime (98 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_11 : ∀ q' ∈ (insert 5 (insert 3 ({2, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_11 : (11 : ℕ) ∉ (insert 5 (insert 3 ({2, 7})) : Finset ℕ) := by decide
  have hD2108_ninetyeight_11 : D2InvAtPrime (98 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_5 : ∀ q' ∈ (insert 3 ({2, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm108_ninetyeight_5 : (5 : ℕ) ∉ (insert 3 ({2, 7}) : Finset ℕ) := by decide
  have hD2108_ninetyeight_5 : D2InvAtPrime (98 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_ninetyeight_3 : ∀ q' ∈ ({2, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm108_ninetyeight_3 : (3 : ℕ) ∉ ({2, 7} : Finset ℕ) := by decide
  have hD2108_ninetyeight_3 : D2InvAtPrime (98 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_ninetyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm108_ninetyeight_97 hP108_ninetyeight_97 hD2108_ninetyeight_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm108_ninetyeight_89 hP108_ninetyeight_89 hD2108_ninetyeight_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm108_ninetyeight_83 hP108_ninetyeight_83 hD2108_ninetyeight_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm108_ninetyeight_79 hP108_ninetyeight_79 hD2108_ninetyeight_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm108_ninetyeight_73 hP108_ninetyeight_73 hD2108_ninetyeight_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm108_ninetyeight_71 hP108_ninetyeight_71 hD2108_ninetyeight_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm108_ninetyeight_67 hP108_ninetyeight_67 hD2108_ninetyeight_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm108_ninetyeight_61 hP108_ninetyeight_61 hD2108_ninetyeight_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm108_ninetyeight_59 hP108_ninetyeight_59 hD2108_ninetyeight_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm108_ninetyeight_53 hP108_ninetyeight_53 hD2108_ninetyeight_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm108_ninetyeight_47 hP108_ninetyeight_47 hD2108_ninetyeight_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm108_ninetyeight_43 hP108_ninetyeight_43 hD2108_ninetyeight_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm108_ninetyeight_41 hP108_ninetyeight_41 hD2108_ninetyeight_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm108_ninetyeight_37 hP108_ninetyeight_37 hD2108_ninetyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm108_ninetyeight_31 hP108_ninetyeight_31 hD2108_ninetyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm108_ninetyeight_29 hP108_ninetyeight_29 hD2108_ninetyeight_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm108_ninetyeight_23 hP108_ninetyeight_23 hD2108_ninetyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm108_ninetyeight_19 hP108_ninetyeight_19 hD2108_ninetyeight_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm108_ninetyeight_17 hP108_ninetyeight_17 hD2108_ninetyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm108_ninetyeight_13 hP108_ninetyeight_13 hD2108_ninetyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm108_ninetyeight_11 hP108_ninetyeight_11 hD2108_ninetyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm108_ninetyeight_5 hP108_ninetyeight_5 hD2108_ninetyeight_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm108_ninetyeight_3 hP108_ninetyeight_3 hD2108_ninetyeight_3, deltaSumOver_ninetyeight_two_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 98`** (`yB = 98`, value `5091496455648534878588242877965583443950687224700916580943240256746205194343280308819 / 34428090096930074346275275043505487797935568196063458296828508147070661642158080000000 > 0`). -/
theorem deltaBasePosFour_ninetyeight : DeltaBasePosFour (98 : ℤ) := by
  refine ⟨98, by norm_num, ?_⟩
  rw [deltaSumOver_ninetyeight_primeSetUpTo_98]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 7 (98 : ℚ) = 2`, witness prime `7` for `HrAll`. -/
theorem padicValRat_7_ninetyeight : padicValRat 7 (98 : ℚ) = 2 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h2 : padicValRat 7 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 7)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (7 ∣ 2) by norm_num)]
  have hrval : padicValRat 7 (7 : ℚ) = 1 := by
    have h := padicValRat.self (p := 7) (by norm_num : (1 : ℕ) < 7)
    simpa using h
  rw [show (98 : ℚ) = 2 * (7 ^ 2) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 98` discharged** (witness prime 7, valuation `2`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_ninetyeight : HrAll (98 : ℤ) :=
  HrAll_of_val_mem ⟨7, by norm_num, by norm_num, Or.inr padicValRat_7_ninetyeight⟩

/-- **Master-route corollary at `k = 98`: `(A 98).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 98`, `AbcConjecture`, and `HTADFour 98`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_ninetyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (98 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (98 : ℤ)) :
    (A (98 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨49, by norm_num⟩ hrAll_ninetyeight deltaBasePosFour_ninetyeight hU habc hhtad

/-! ## k = 100 (witness prime 5, base primes {2, 5}) -/
theorem squarefree108_hundred_nat_10 : Squarefree (10 : ℕ) := by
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

theorem sqfInt108_hundred_base_1 : sqfInt (1 : ℤ) = 1 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simp)

theorem sqfInt108_hundred_base_2 : sqfInt (2 : ℤ) = 2 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using Nat.prime_two.squarefree)

theorem sqfInt108_hundred_base_5 : sqfInt (5 : ℤ) = 5 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 5).squarefree)

theorem sqfInt108_hundred_base_10 : sqfInt (10 : ℤ) = 10 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree108_hundred_nat_10)

theorem sqfInt108_hundred_self : sqfInt (100 : ℤ) = 1 := by
  rw [show (100 : ℤ) = (1 : ℤ) * (10 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_hundred_base_1]

theorem sqfInt108_hundred_four : sqfInt (400 : ℤ) = 1 := by
  rw [show (400 : ℤ) = (100 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt108_hundred_self]

theorem sqfInt108_hundred_100 : sqfInt (100 : ℤ) = 1 := by
  rw [show (100 : ℤ) = (1 : ℤ) * (10 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_hundred_base_1]
theorem sqfInt108_hundred_neg_100 : sqfInt (-100 : ℤ) = -1 := by
  rw [show (-100 : ℤ) = -(100 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_hundred_100]

theorem sqfInt108_hundred_200 : sqfInt (200 : ℤ) = 2 := by
  rw [show (200 : ℤ) = (2 : ℤ) * (10 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_hundred_base_2]
theorem sqfInt108_hundred_neg_200 : sqfInt (-200 : ℤ) = -2 := by
  rw [show (-200 : ℤ) = -(200 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_hundred_200]

theorem sqfInt108_hundred_3200 : sqfInt (3200 : ℤ) = 2 := by
  rw [show (3200 : ℤ) = (2 : ℤ) * (40 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_hundred_base_2]
theorem sqfInt108_hundred_neg_3200 : sqfInt (-3200 : ℤ) = -2 := by
  rw [show (-3200 : ℤ) = -(3200 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_hundred_3200]

theorem sqfInt108_hundred_10000000000 : sqfInt (10000000000 : ℤ) = 1 := by
  rw [show (10000000000 : ℤ) = (1 : ℤ) * (100000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_hundred_base_1]
theorem sqfInt108_hundred_neg_10000000000 : sqfInt (-10000000000 : ℤ) = -1 := by
  rw [show (-10000000000 : ℤ) = -(10000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_hundred_10000000000]

theorem sqfInt108_hundred_20000000000 : sqfInt (20000000000 : ℤ) = 2 := by
  rw [show (20000000000 : ℤ) = (2 : ℤ) * (100000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_hundred_base_2]
theorem sqfInt108_hundred_neg_20000000000 : sqfInt (-20000000000 : ℤ) = -2 := by
  rw [show (-20000000000 : ℤ) = -(20000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_hundred_20000000000]

theorem sqfInt108_hundred_20 : sqfInt (20 : ℤ) = 5 := by
  rw [show (20 : ℤ) = (5 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_hundred_base_5]
theorem sqfInt108_hundred_neg_20 : sqfInt (-20 : ℤ) = -5 := by
  rw [show (-20 : ℤ) = -(20 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_hundred_20]

theorem disc108_hundred_100 : (quadDisc (sqfInt (100 : ℤ))).natAbs = 1 := by
  rw [sqfInt108_hundred_100]; norm_num [quadDisc]
theorem disc108_hundred_neg_100 : (quadDisc (sqfInt (-100 : ℤ))).natAbs = 4 := by
  rw [sqfInt108_hundred_neg_100]; norm_num [quadDisc]

theorem disc108_hundred_200 : (quadDisc (sqfInt (200 : ℤ))).natAbs = 8 := by
  rw [sqfInt108_hundred_200]; norm_num [quadDisc]
theorem disc108_hundred_neg_200 : (quadDisc (sqfInt (-200 : ℤ))).natAbs = 8 := by
  rw [sqfInt108_hundred_neg_200]; norm_num [quadDisc]

theorem disc108_hundred_3200 : (quadDisc (sqfInt (3200 : ℤ))).natAbs = 8 := by
  rw [sqfInt108_hundred_3200]; norm_num [quadDisc]
theorem disc108_hundred_neg_3200 : (quadDisc (sqfInt (-3200 : ℤ))).natAbs = 8 := by
  rw [sqfInt108_hundred_neg_3200]; norm_num [quadDisc]

theorem disc108_hundred_10000000000 : (quadDisc (sqfInt (10000000000 : ℤ))).natAbs = 1 := by
  rw [sqfInt108_hundred_10000000000]; norm_num [quadDisc]
theorem disc108_hundred_neg_10000000000 : (quadDisc (sqfInt (-10000000000 : ℤ))).natAbs = 4 := by
  rw [sqfInt108_hundred_neg_10000000000]; norm_num [quadDisc]

theorem disc108_hundred_20000000000 : (quadDisc (sqfInt (20000000000 : ℤ))).natAbs = 8 := by
  rw [sqfInt108_hundred_20000000000]; norm_num [quadDisc]
theorem disc108_hundred_neg_20000000000 : (quadDisc (sqfInt (-20000000000 : ℤ))).natAbs = 8 := by
  rw [sqfInt108_hundred_neg_20000000000]; norm_num [quadDisc]

theorem disc108_hundred_10 : (quadDisc (sqfInt (10 : ℤ))).natAbs = 40 := by
  rw [sqfInt108_hundred_base_10]; norm_num [quadDisc]
theorem disc108_hundred_neg_10 : (quadDisc (sqfInt (-10 : ℤ))).natAbs = 40 := by
  rw [show (-10 : ℤ) = -(10 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_hundred_base_10]; norm_num [quadDisc]
theorem disc108_hundred_20 : (quadDisc (sqfInt (20 : ℤ))).natAbs = 5 := by
  rw [sqfInt108_hundred_20]; norm_num [quadDisc]
theorem disc108_hundred_neg_20 : (quadDisc (sqfInt (-20 : ℤ))).natAbs = 20 := by
  rw [sqfInt108_hundred_neg_20]; norm_num [quadDisc]

theorem not_quarticArith108_hundred_100_at_1 : ¬ quarticArith 1 (100 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt108_hundred_self] at ht
    have ht2 : t ^ 2 = 10 ^ 2 := by
      have h : t ^ 2 = 100 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 10 ∨ t = -10 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc108_hundred_10, disc108_hundred_neg_10] at hd
  · rw [sqfInt108_hundred_self] at h2
    norm_num at h2

theorem not_quarticArith108_hundred_100_at_2 : ¬ quarticArith 2 (100 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt108_hundred_self] at ht
    have ht2 : t ^ 2 = 10 ^ 2 := by
      have h : t ^ 2 = 100 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 10 ∨ t = -10 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc108_hundred_10, disc108_hundred_neg_10] at hd
  · rw [sqfInt108_hundred_self] at h2
    norm_num at h2

theorem not_quarticArith108_hundred_100_at_5 : ¬ quarticArith 5 (100 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt108_hundred_self] at ht
    have ht2 : t ^ 2 = 10 ^ 2 := by
      have h : t ^ 2 = 100 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 10 ∨ t = -10 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc108_hundred_10, disc108_hundred_neg_10] at hd
  · rw [sqfInt108_hundred_self] at h2
    norm_num at h2

theorem not_quarticArith108_hundred_100_at_10 : ¬ quarticArith 10 (100 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt108_hundred_self] at ht
    have ht2 : t ^ 2 = 10 ^ 2 := by
      have h : t ^ 2 = 100 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 10 ∨ t = -10 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc108_hundred_10, disc108_hundred_neg_10] at hd
  · rw [sqfInt108_hundred_self] at h2
    norm_num at h2

theorem not_quarticArith108_hundred_400_at_1 : ¬ quarticArith 1 (400 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt108_hundred_four] at ht
    have ht2 : t ^ 2 = 20 ^ 2 := by
      have h : t ^ 2 = 400 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 20 ∨ t = -20 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc108_hundred_20, disc108_hundred_neg_20] at hd
  · rw [sqfInt108_hundred_four] at h2
    norm_num at h2

theorem not_quarticArith108_hundred_400_at_2 : ¬ quarticArith 2 (400 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt108_hundred_four] at ht
    have ht2 : t ^ 2 = 20 ^ 2 := by
      have h : t ^ 2 = 400 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 20 ∨ t = -20 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc108_hundred_20, disc108_hundred_neg_20] at hd
  · rw [sqfInt108_hundred_four] at h2
    norm_num at h2

theorem quarticArith108_hundred_400_at_5 : quarticArith 5 (400 : ℤ) := by
  refine ⟨20, ?_, Or.inl ⟨sqfInt108_hundred_four, Or.inl ?_⟩⟩
  · rw [sqfInt108_hundred_four]; norm_num
  · norm_num [disc108_hundred_20]

theorem quarticArith108_hundred_400_at_10 : quarticArith 10 (400 : ℤ) := by
  refine ⟨20, ?_, Or.inl ⟨sqfInt108_hundred_four, Or.inl ?_⟩⟩
  · rw [sqfInt108_hundred_four]; norm_num
  · norm_num [disc108_hundred_20]

theorem factorization108_hundred_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization108_hundred_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization108_hundred_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization108_hundred_100 : (100 : ℕ).factorization 2 = 2 := by
  rw [show (100 : ℕ) = 2 ^ 2 * 25 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 25) by norm_num)]

theorem factorization108_hundred_200 : (200 : ℕ).factorization 2 = 3 := by
  rw [show (200 : ℕ) = 2 ^ 3 * 25 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 25) by norm_num)]

theorem multiplicity108_hundred_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization108_hundred_10

theorem multiplicity108_hundred_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization108_hundred_20

theorem multiplicity108_hundred_100 : multiplicity 2 (100 : ℕ) = 2 := by
  rw [← Nat.factorization_def 100 Nat.prime_two]; exact factorization108_hundred_100

theorem multiplicity108_hundred_200 : multiplicity 2 (200 : ℕ) = 3 := by
  rw [← Nat.factorization_def 200 Nat.prime_two]; exact factorization108_hundred_200

theorem oddPart108_hundred_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization108_hundred_5]; norm_num
theorem oddPart108_hundred_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization108_hundred_10]; norm_num
theorem totient108_hundred_10 : (10 : ℕ).totient = 4 := by decide
theorem totient108_hundred_20 : (20 : ℕ).totient = 8 := by decide

theorem d2arith_hundred_1_1 : d2arith 1 1 100 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_1_2 : d2arith 1 2 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_1_5 : d2arith 1 5 100 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_1_10 : d2arith 1 10 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_2_1 : d2arith 2 1 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_2_2 : d2arith 2 2 100 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_2_5 : d2arith 2 5 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_2_10 : d2arith 2 10 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_5_1 : d2arith 5 1 100 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_5_2 : d2arith 5 2 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_5_5 : d2arith 5 5 100 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_5_10 : d2arith 5 10 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_10_1 : d2arith 10 1 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_10_2 : d2arith 10 2 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_10_5 : d2arith 10 5 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem d2arith_hundred_10_10 : d2arith 10 10 100 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_hundred_100, disc108_hundred_200, disc108_hundred_3200, disc108_hundred_10000000000, disc108_hundred_20000000000, disc108_hundred_neg_100, disc108_hundred_neg_200, disc108_hundred_neg_3200, disc108_hundred_neg_10000000000, disc108_hundred_neg_20000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_hundred_10, multiplicity108_hundred_20, multiplicity108_hundred_100, multiplicity108_hundred_200, not_quarticArith108_hundred_100_at_1, not_quarticArith108_hundred_100_at_2, not_quarticArith108_hundred_100_at_5, not_quarticArith108_hundred_100_at_10, not_quarticArith108_hundred_400_at_1, not_quarticArith108_hundred_400_at_2, quarticArith108_hundred_400_at_5, quarticArith108_hundred_400_at_10, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundred_1_1 : arithC 100 1 1 = 1 / 1 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_1_1, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_1_2 : arithC 100 1 2 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_1_2, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_1_5 : arithC 100 1 5 = 1 / 20 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_1_5, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_1_10 : arithC 100 1 10 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_1_10, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_2_1 : arithC 100 2 1 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_2_1, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_2_2 : arithC 100 2 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_2_2, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_2_5 : arithC 100 2 5 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_2_5, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_2_10 : arithC 100 2 10 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_2_10, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_5_1 : arithC 100 5 1 = 1 / 20 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_5_1, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_5_2 : arithC 100 5 2 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_5_2, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_5_5 : arithC 100 5 5 = 1 / 100 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_5_5, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_5_10 : arithC 100 5 10 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_5_10, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_10_1 : arithC 100 10 1 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_10_1, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_10_2 : arithC 100 10 2 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_10_2, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_10_5 : arithC 100 10 5 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_10_5, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

theorem arithC_hundred_10_10 : arithC 100 10 10 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundred_10_10, oddPartN_one_val, oddPartN_two_val, oddPart108_hundred_5, oddPart108_hundred_10, totient_two_val, totient_four_val, totient108_hundred_10, totient108_hundred_20]

/-- The base alternating sum over `{2, 5}` at `k = 100`: exact value `223 / 400`. -/
theorem deltaSumOver_hundred_two_5 : deltaSumOver 100 {2, 5} = 223 / 400 := by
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
  norm_num [arithC_hundred_1_1, arithC_hundred_1_2, arithC_hundred_1_5, arithC_hundred_1_10, arithC_hundred_2_1, arithC_hundred_2_2, arithC_hundred_2_5, arithC_hundred_2_10, arithC_hundred_5_1, arithC_hundred_5_2, arithC_hundred_5_5, arithC_hundred_5_10, arithC_hundred_10_1, arithC_hundred_10_2, arithC_hundred_10_5, arithC_hundred_10_10]

theorem primeSetUpTo_hundred_eq : primeSetUpTo 100 = insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))))))))))))) := by decide

/-- The base sum at `k = 100`, `yB = 100`: exact value `87338746893047944455782935522025008307769480854484953657718659788800289102965500682049 / 240996630678510520423926925304538414585548977372444208077799557029494631495106560000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundred_primeSetUpTo_100 :
    deltaSumOver 100 (primeSetUpTo 100) = 87338746893047944455782935522025008307769480854484953657718659788800289102965500682049 / 240996630678510520423926925304538414585548977372444208077799557029494631495106560000000 := by
  have hP108_hundred_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_97 : D2InvAtPrime (100 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_89 : D2InvAtPrime (100 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_83 : D2InvAtPrime (100 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_79 : D2InvAtPrime (100 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_73 : D2InvAtPrime (100 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_71 : D2InvAtPrime (100 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_67 : D2InvAtPrime (100 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_61 : D2InvAtPrime (100 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_59 : D2InvAtPrime (100 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_53 : D2InvAtPrime (100 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_47 : D2InvAtPrime (100 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_43 : D2InvAtPrime (100 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_41 : D2InvAtPrime (100 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))))) : Finset ℕ) := by decide
  have hD2108_hundred_37 : D2InvAtPrime (100 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))))) : Finset ℕ) := by decide
  have hD2108_hundred_31 : D2InvAtPrime (100 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))))) : Finset ℕ) := by decide
  have hD2108_hundred_29 : D2InvAtPrime (100 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))))) : Finset ℕ) := by decide
  have hD2108_hundred_23 : D2InvAtPrime (100 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5}))))) : Finset ℕ) := by decide
  have hD2108_hundred_19 : D2InvAtPrime (100 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 3 ({2, 5})))) : Finset ℕ) := by decide
  have hD2108_hundred_17 : D2InvAtPrime (100 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 3 ({2, 5}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 3 ({2, 5}))) : Finset ℕ) := by decide
  have hD2108_hundred_13 : D2InvAtPrime (100 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_11 : ∀ q' ∈ (insert 7 (insert 3 ({2, 5})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_11 : (11 : ℕ) ∉ (insert 7 (insert 3 ({2, 5})) : Finset ℕ) := by decide
  have hD2108_hundred_11 : D2InvAtPrime (100 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_7 : ∀ q' ∈ (insert 3 ({2, 5}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm108_hundred_7 : (7 : ℕ) ∉ (insert 3 ({2, 5}) : Finset ℕ) := by decide
  have hD2108_hundred_7 : D2InvAtPrime (100 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_hundred_3 : ∀ q' ∈ ({2, 5} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm108_hundred_3 : (3 : ℕ) ∉ ({2, 5} : Finset ℕ) := by decide
  have hD2108_hundred_3 : D2InvAtPrime (100 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundred_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm108_hundred_97 hP108_hundred_97 hD2108_hundred_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm108_hundred_89 hP108_hundred_89 hD2108_hundred_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm108_hundred_83 hP108_hundred_83 hD2108_hundred_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm108_hundred_79 hP108_hundred_79 hD2108_hundred_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm108_hundred_73 hP108_hundred_73 hD2108_hundred_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm108_hundred_71 hP108_hundred_71 hD2108_hundred_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm108_hundred_67 hP108_hundred_67 hD2108_hundred_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm108_hundred_61 hP108_hundred_61 hD2108_hundred_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm108_hundred_59 hP108_hundred_59 hD2108_hundred_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm108_hundred_53 hP108_hundred_53 hD2108_hundred_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm108_hundred_47 hP108_hundred_47 hD2108_hundred_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm108_hundred_43 hP108_hundred_43 hD2108_hundred_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm108_hundred_41 hP108_hundred_41 hD2108_hundred_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm108_hundred_37 hP108_hundred_37 hD2108_hundred_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm108_hundred_31 hP108_hundred_31 hD2108_hundred_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm108_hundred_29 hP108_hundred_29 hD2108_hundred_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm108_hundred_23 hP108_hundred_23 hD2108_hundred_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm108_hundred_19 hP108_hundred_19 hD2108_hundred_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm108_hundred_17 hP108_hundred_17 hD2108_hundred_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm108_hundred_13 hP108_hundred_13 hD2108_hundred_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm108_hundred_11 hP108_hundred_11 hD2108_hundred_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm108_hundred_7 hP108_hundred_7 hD2108_hundred_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm108_hundred_3 hP108_hundred_3 hD2108_hundred_3, deltaSumOver_hundred_two_5]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 100`** (`yB = 100`, value `87338746893047944455782935522025008307769480854484953657718659788800289102965500682049 / 240996630678510520423926925304538414585548977372444208077799557029494631495106560000000 > 0`). -/
theorem deltaBasePosFour_hundred : DeltaBasePosFour (100 : ℤ) := by
  refine ⟨100, by norm_num, ?_⟩
  rw [deltaSumOver_hundred_primeSetUpTo_100]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 5 (100 : ℚ) = 2`, witness prime `5` for `HrAll`. -/
theorem padicValRat_5_hundred : padicValRat 5 (100 : ℚ) = 2 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : padicValRat 5 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 2) by norm_num)]
  have hrval : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  rw [show (100 : ℚ) = (2 ^ 2) * (5 ^ 2) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 100` discharged** (witness prime 5, valuation `2`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundred : HrAll (100 : ℤ) :=
  HrAll_of_val_mem ⟨5, by norm_num, by norm_num, Or.inr padicValRat_5_hundred⟩

/-- **Master-route corollary at `k = 100`: `(A 100).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 100`, `AbcConjecture`, and `HTADFour 100`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundred_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (100 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (100 : ℤ)) :
    (A (100 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨50, by norm_num⟩ hrAll_hundred deltaBasePosFour_hundred hU habc hhtad

/-! ## k = -30 (witness prime 3, base primes {2, 3, 5}) -/
theorem squarefree108_neg_thirty_nat_15 : Squarefree (15 : ℕ) := by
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

theorem squarefree108_neg_thirty_nat_30 : Squarefree (30 : ℕ) := by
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

theorem sqfInt108_neg_thirty_base_15 : sqfInt (15 : ℤ) = 15 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree108_neg_thirty_nat_15)

theorem sqfInt108_neg_thirty_base_30 : sqfInt (30 : ℤ) = 30 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree108_neg_thirty_nat_30)

theorem sqfInt108_neg_thirty_self : sqfInt (-30 : ℤ) = -30 := by
  rw [show (-30 : ℤ) = -(30 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_base_30]

theorem sqfInt108_neg_thirty_four : sqfInt (-120 : ℤ) = -30 := by
  rw [show (-120 : ℤ) = (-30 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt108_neg_thirty_self]

theorem sqfInt108_neg_thirty_30 : sqfInt (30 : ℤ) = 30 := sqfInt108_neg_thirty_base_30
theorem sqfInt108_neg_thirty_neg_30 : sqfInt (-30 : ℤ) = -30 := by
  rw [show (-30 : ℤ) = -(30 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_30]

theorem sqfInt108_neg_thirty_60 : sqfInt (60 : ℤ) = 15 := by
  rw [show (60 : ℤ) = (15 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_15]
theorem sqfInt108_neg_thirty_neg_60 : sqfInt (-60 : ℤ) = -15 := by
  rw [show (-60 : ℤ) = -(60 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_60]

theorem sqfInt108_neg_thirty_240 : sqfInt (240 : ℤ) = 15 := by
  rw [show (240 : ℤ) = (15 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_15]
theorem sqfInt108_neg_thirty_neg_240 : sqfInt (-240 : ℤ) = -15 := by
  rw [show (-240 : ℤ) = -(240 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_240]

theorem sqfInt108_neg_thirty_960 : sqfInt (960 : ℤ) = 15 := by
  rw [show (960 : ℤ) = (15 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_15]
theorem sqfInt108_neg_thirty_neg_960 : sqfInt (-960 : ℤ) = -15 := by
  rw [show (-960 : ℤ) = -(960 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_960]

theorem sqfInt108_neg_thirty_27000 : sqfInt (27000 : ℤ) = 30 := by
  rw [show (27000 : ℤ) = (30 : ℤ) * (30 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_30]
theorem sqfInt108_neg_thirty_neg_27000 : sqfInt (-27000 : ℤ) = -30 := by
  rw [show (-27000 : ℤ) = -(27000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_27000]

theorem sqfInt108_neg_thirty_54000 : sqfInt (54000 : ℤ) = 15 := by
  rw [show (54000 : ℤ) = (15 : ℤ) * (60 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_15]
theorem sqfInt108_neg_thirty_neg_54000 : sqfInt (-54000 : ℤ) = -15 := by
  rw [show (-54000 : ℤ) = -(54000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_54000]

theorem sqfInt108_neg_thirty_864000 : sqfInt (864000 : ℤ) = 15 := by
  rw [show (864000 : ℤ) = (15 : ℤ) * (240 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_15]
theorem sqfInt108_neg_thirty_neg_864000 : sqfInt (-864000 : ℤ) = -15 := by
  rw [show (-864000 : ℤ) = -(864000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_864000]

theorem sqfInt108_neg_thirty_983040 : sqfInt (983040 : ℤ) = 15 := by
  rw [show (983040 : ℤ) = (15 : ℤ) * (256 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_15]
theorem sqfInt108_neg_thirty_neg_983040 : sqfInt (-983040 : ℤ) = -15 := by
  rw [show (-983040 : ℤ) = -(983040 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_983040]

theorem sqfInt108_neg_thirty_24300000 : sqfInt (24300000 : ℤ) = 30 := by
  rw [show (24300000 : ℤ) = (30 : ℤ) * (900 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_30]
theorem sqfInt108_neg_thirty_neg_24300000 : sqfInt (-24300000 : ℤ) = -30 := by
  rw [show (-24300000 : ℤ) = -(24300000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_24300000]

theorem sqfInt108_neg_thirty_48600000 : sqfInt (48600000 : ℤ) = 15 := by
  rw [show (48600000 : ℤ) = (15 : ℤ) * (1800 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_15]
theorem sqfInt108_neg_thirty_neg_48600000 : sqfInt (-48600000 : ℤ) = -15 := by
  rw [show (-48600000 : ℤ) = -(48600000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_48600000]

theorem sqfInt108_neg_thirty_194400000 : sqfInt (194400000 : ℤ) = 15 := by
  rw [show (194400000 : ℤ) = (15 : ℤ) * (3600 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_15]
theorem sqfInt108_neg_thirty_neg_194400000 : sqfInt (-194400000 : ℤ) = -15 := by
  rw [show (-194400000 : ℤ) = -(194400000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_194400000]

theorem sqfInt108_neg_thirty_14348907000000000000000 : sqfInt (14348907000000000000000 : ℤ) = 30 := by
  rw [show (14348907000000000000000 : ℤ) = (30 : ℤ) * (21870000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_30]
theorem sqfInt108_neg_thirty_neg_14348907000000000000000 : sqfInt (-14348907000000000000000 : ℤ) = -30 := by
  rw [show (-14348907000000000000000 : ℤ) = -(14348907000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_14348907000000000000000]

theorem sqfInt108_neg_thirty_28697814000000000000000 : sqfInt (28697814000000000000000 : ℤ) = 15 := by
  rw [show (28697814000000000000000 : ℤ) = (15 : ℤ) * (43740000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt108_neg_thirty_base_15]
theorem sqfInt108_neg_thirty_neg_28697814000000000000000 : sqfInt (-28697814000000000000000 : ℤ) = -15 := by
  rw [show (-28697814000000000000000 : ℤ) = -(28697814000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt108_neg_thirty_28697814000000000000000]

theorem disc108_neg_thirty_30 : (quadDisc (sqfInt (30 : ℤ))).natAbs = 120 := by
  rw [sqfInt108_neg_thirty_30]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_30 : (quadDisc (sqfInt (-30 : ℤ))).natAbs = 120 := by
  rw [sqfInt108_neg_thirty_neg_30]; norm_num [quadDisc]

theorem disc108_neg_thirty_60 : (quadDisc (sqfInt (60 : ℤ))).natAbs = 60 := by
  rw [sqfInt108_neg_thirty_60]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_60 : (quadDisc (sqfInt (-60 : ℤ))).natAbs = 15 := by
  rw [sqfInt108_neg_thirty_neg_60]; norm_num [quadDisc]

theorem disc108_neg_thirty_240 : (quadDisc (sqfInt (240 : ℤ))).natAbs = 60 := by
  rw [sqfInt108_neg_thirty_240]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_240 : (quadDisc (sqfInt (-240 : ℤ))).natAbs = 15 := by
  rw [sqfInt108_neg_thirty_neg_240]; norm_num [quadDisc]

theorem disc108_neg_thirty_960 : (quadDisc (sqfInt (960 : ℤ))).natAbs = 60 := by
  rw [sqfInt108_neg_thirty_960]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_960 : (quadDisc (sqfInt (-960 : ℤ))).natAbs = 15 := by
  rw [sqfInt108_neg_thirty_neg_960]; norm_num [quadDisc]

theorem disc108_neg_thirty_27000 : (quadDisc (sqfInt (27000 : ℤ))).natAbs = 120 := by
  rw [sqfInt108_neg_thirty_27000]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_27000 : (quadDisc (sqfInt (-27000 : ℤ))).natAbs = 120 := by
  rw [sqfInt108_neg_thirty_neg_27000]; norm_num [quadDisc]

theorem disc108_neg_thirty_54000 : (quadDisc (sqfInt (54000 : ℤ))).natAbs = 60 := by
  rw [sqfInt108_neg_thirty_54000]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_54000 : (quadDisc (sqfInt (-54000 : ℤ))).natAbs = 15 := by
  rw [sqfInt108_neg_thirty_neg_54000]; norm_num [quadDisc]

theorem disc108_neg_thirty_864000 : (quadDisc (sqfInt (864000 : ℤ))).natAbs = 60 := by
  rw [sqfInt108_neg_thirty_864000]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_864000 : (quadDisc (sqfInt (-864000 : ℤ))).natAbs = 15 := by
  rw [sqfInt108_neg_thirty_neg_864000]; norm_num [quadDisc]

theorem disc108_neg_thirty_983040 : (quadDisc (sqfInt (983040 : ℤ))).natAbs = 60 := by
  rw [sqfInt108_neg_thirty_983040]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_983040 : (quadDisc (sqfInt (-983040 : ℤ))).natAbs = 15 := by
  rw [sqfInt108_neg_thirty_neg_983040]; norm_num [quadDisc]

theorem disc108_neg_thirty_24300000 : (quadDisc (sqfInt (24300000 : ℤ))).natAbs = 120 := by
  rw [sqfInt108_neg_thirty_24300000]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_24300000 : (quadDisc (sqfInt (-24300000 : ℤ))).natAbs = 120 := by
  rw [sqfInt108_neg_thirty_neg_24300000]; norm_num [quadDisc]

theorem disc108_neg_thirty_48600000 : (quadDisc (sqfInt (48600000 : ℤ))).natAbs = 60 := by
  rw [sqfInt108_neg_thirty_48600000]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_48600000 : (quadDisc (sqfInt (-48600000 : ℤ))).natAbs = 15 := by
  rw [sqfInt108_neg_thirty_neg_48600000]; norm_num [quadDisc]

theorem disc108_neg_thirty_194400000 : (quadDisc (sqfInt (194400000 : ℤ))).natAbs = 60 := by
  rw [sqfInt108_neg_thirty_194400000]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_194400000 : (quadDisc (sqfInt (-194400000 : ℤ))).natAbs = 15 := by
  rw [sqfInt108_neg_thirty_neg_194400000]; norm_num [quadDisc]

theorem disc108_neg_thirty_14348907000000000000000 : (quadDisc (sqfInt (14348907000000000000000 : ℤ))).natAbs = 120 := by
  rw [sqfInt108_neg_thirty_14348907000000000000000]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_14348907000000000000000 : (quadDisc (sqfInt (-14348907000000000000000 : ℤ))).natAbs = 120 := by
  rw [sqfInt108_neg_thirty_neg_14348907000000000000000]; norm_num [quadDisc]

theorem disc108_neg_thirty_28697814000000000000000 : (quadDisc (sqfInt (28697814000000000000000 : ℤ))).natAbs = 60 := by
  rw [sqfInt108_neg_thirty_28697814000000000000000]; norm_num [quadDisc]
theorem disc108_neg_thirty_neg_28697814000000000000000 : (quadDisc (sqfInt (-28697814000000000000000 : ℤ))).natAbs = 15 := by
  rw [sqfInt108_neg_thirty_neg_28697814000000000000000]; norm_num [quadDisc]

theorem not_quarticArith108_neg_thirty (l : ℕ) : ¬ quarticArith l (-30 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt108_neg_thirty_self] at h <;> norm_num at h

theorem not_quarticArith108_neg_thirty_four (l : ℕ) : ¬ quarticArith l (-120 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt108_neg_thirty_four] at h <;> norm_num at h

theorem factorization108_neg_thirty_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization108_neg_thirty_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization108_neg_thirty_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization108_neg_thirty_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization108_neg_thirty_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization108_neg_thirty_15 : (15 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization108_neg_thirty_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization108_neg_thirty_30 : (30 : ℕ).factorization 2 = 1 := by
  rw [show (30 : ℕ) = 2 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]

theorem factorization108_neg_thirty_60 : (60 : ℕ).factorization 2 = 2 := by
  rw [show (60 : ℕ) = 2 ^ 2 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]

theorem multiplicity108_neg_thirty_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization108_neg_thirty_6

theorem multiplicity108_neg_thirty_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization108_neg_thirty_10

theorem multiplicity108_neg_thirty_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization108_neg_thirty_12

theorem multiplicity108_neg_thirty_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization108_neg_thirty_20

theorem multiplicity108_neg_thirty_30 : multiplicity 2 (30 : ℕ) = 1 := by
  rw [← Nat.factorization_def 30 Nat.prime_two]; exact factorization108_neg_thirty_30

theorem multiplicity108_neg_thirty_60 : multiplicity 2 (60 : ℕ) = 2 := by
  rw [← Nat.factorization_def 60 Nat.prime_two]; exact factorization108_neg_thirty_60

theorem oddPart108_neg_thirty_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization108_neg_thirty_3]; norm_num
theorem oddPart108_neg_thirty_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization108_neg_thirty_5]; norm_num
theorem oddPart108_neg_thirty_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization108_neg_thirty_6]; norm_num
theorem oddPart108_neg_thirty_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization108_neg_thirty_10]; norm_num
theorem oddPart108_neg_thirty_15 : oddPartN 15 = 15 := by
  unfold oddPartN; rw [factorization108_neg_thirty_15]; norm_num
theorem oddPart108_neg_thirty_30 : oddPartN 30 = 15 := by
  unfold oddPartN; rw [factorization108_neg_thirty_30]; norm_num
theorem totient108_neg_thirty_6 : (6 : ℕ).totient = 2 := by decide
theorem totient108_neg_thirty_10 : (10 : ℕ).totient = 4 := by decide
theorem totient108_neg_thirty_12 : (12 : ℕ).totient = 4 := by decide
theorem totient108_neg_thirty_20 : (20 : ℕ).totient = 8 := by decide
theorem totient108_neg_thirty_30 : (30 : ℕ).totient = 8 := by decide
theorem totient108_neg_thirty_60 : (60 : ℕ).totient = 16 := by decide

theorem d2arith_neg_thirty_1_1 : d2arith 1 1 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_1_2 : d2arith 1 2 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_1_3 : d2arith 1 3 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_1_5 : d2arith 1 5 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_1_6 : d2arith 1 6 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_1_10 : d2arith 1 10 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_1_15 : d2arith 1 15 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_1_30 : d2arith 1 30 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_2_1 : d2arith 2 1 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_2_2 : d2arith 2 2 (-30) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_2_3 : d2arith 2 3 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_2_5 : d2arith 2 5 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_2_6 : d2arith 2 6 (-30) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_2_10 : d2arith 2 10 (-30) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_2_15 : d2arith 2 15 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_2_30 : d2arith 2 30 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_3_1 : d2arith 3 1 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_3_2 : d2arith 3 2 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_3_3 : d2arith 3 3 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_3_5 : d2arith 3 5 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_3_6 : d2arith 3 6 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_3_10 : d2arith 3 10 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_3_15 : d2arith 3 15 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_3_30 : d2arith 3 30 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_5_1 : d2arith 5 1 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_5_2 : d2arith 5 2 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_5_3 : d2arith 5 3 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_5_5 : d2arith 5 5 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_5_6 : d2arith 5 6 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_5_10 : d2arith 5 10 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_5_15 : d2arith 5 15 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_5_30 : d2arith 5 30 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_6_1 : d2arith 6 1 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_6_2 : d2arith 6 2 (-30) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_6_3 : d2arith 6 3 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_6_5 : d2arith 6 5 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_6_6 : d2arith 6 6 (-30) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_6_10 : d2arith 6 10 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_6_15 : d2arith 6 15 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_6_30 : d2arith 6 30 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_10_1 : d2arith 10 1 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_10_2 : d2arith 10 2 (-30) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_10_3 : d2arith 10 3 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_10_5 : d2arith 10 5 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_10_6 : d2arith 10 6 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_10_10 : d2arith 10 10 (-30) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_10_15 : d2arith 10 15 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_10_30 : d2arith 10 30 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_15_1 : d2arith 15 1 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_15_2 : d2arith 15 2 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_15_3 : d2arith 15 3 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_15_5 : d2arith 15 5 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_15_6 : d2arith 15 6 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_15_10 : d2arith 15 10 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_15_15 : d2arith 15 15 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_15_30 : d2arith 15 30 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_30_1 : d2arith 30 1 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_30_2 : d2arith 30 2 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_30_3 : d2arith 30 3 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_30_5 : d2arith 30 5 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_30_6 : d2arith 30 6 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_30_10 : d2arith 30 10 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_30_15 : d2arith 30 15 (-30) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_thirty_30_30 : d2arith 30 30 (-30) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc108_neg_thirty_30, disc108_neg_thirty_60, disc108_neg_thirty_240, disc108_neg_thirty_960, disc108_neg_thirty_27000, disc108_neg_thirty_54000, disc108_neg_thirty_864000, disc108_neg_thirty_983040, disc108_neg_thirty_24300000, disc108_neg_thirty_48600000, disc108_neg_thirty_194400000, disc108_neg_thirty_14348907000000000000000, disc108_neg_thirty_28697814000000000000000, disc108_neg_thirty_neg_30, disc108_neg_thirty_neg_60, disc108_neg_thirty_neg_240, disc108_neg_thirty_neg_960, disc108_neg_thirty_neg_27000, disc108_neg_thirty_neg_54000, disc108_neg_thirty_neg_864000, disc108_neg_thirty_neg_983040, disc108_neg_thirty_neg_24300000, disc108_neg_thirty_neg_48600000, disc108_neg_thirty_neg_194400000, disc108_neg_thirty_neg_14348907000000000000000, disc108_neg_thirty_neg_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity108_neg_thirty_6, multiplicity108_neg_thirty_10, multiplicity108_neg_thirty_12, multiplicity108_neg_thirty_20, multiplicity108_neg_thirty_30, multiplicity108_neg_thirty_60, not_quarticArith108_neg_thirty, not_quarticArith108_neg_thirty_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_thirty_1_1 : arithC (-30) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_1_1, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_1_2 : arithC (-30) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_1_2, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_1_3 : arithC (-30) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_1_3, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_1_5 : arithC (-30) 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_1_5, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_1_6 : arithC (-30) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_1_6, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_1_10 : arithC (-30) 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_1_10, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_1_15 : arithC (-30) 1 15 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_1_15, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_1_30 : arithC (-30) 1 30 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_1_30, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_2_1 : arithC (-30) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_2_1, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_2_2 : arithC (-30) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_2_2, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_2_3 : arithC (-30) 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_2_3, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_2_5 : arithC (-30) 2 5 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_2_5, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_2_6 : arithC (-30) 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_2_6, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_2_10 : arithC (-30) 2 10 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_2_10, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_2_15 : arithC (-30) 2 15 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_2_15, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_2_30 : arithC (-30) 2 30 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_2_30, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_3_1 : arithC (-30) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_3_1, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_3_2 : arithC (-30) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_3_2, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_3_3 : arithC (-30) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_3_3, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_3_5 : arithC (-30) 3 5 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_3_5, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_3_6 : arithC (-30) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_3_6, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_3_10 : arithC (-30) 3 10 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_3_10, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_3_15 : arithC (-30) 3 15 = 1 / 720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_3_15, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_3_30 : arithC (-30) 3 30 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_3_30, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_5_1 : arithC (-30) 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_5_1, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_5_2 : arithC (-30) 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_5_2, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_5_3 : arithC (-30) 5 3 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_5_3, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_5_5 : arithC (-30) 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_5_5, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_5_6 : arithC (-30) 5 6 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_5_6, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_5_10 : arithC (-30) 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_5_10, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_5_15 : arithC (-30) 5 15 = 1 / 1200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_5_15, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_5_30 : arithC (-30) 5 30 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_5_30, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_6_1 : arithC (-30) 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_6_1, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_6_2 : arithC (-30) 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_6_2, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_6_3 : arithC (-30) 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_6_3, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_6_5 : arithC (-30) 6 5 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_6_5, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_6_6 : arithC (-30) 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_6_6, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_6_10 : arithC (-30) 6 10 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_6_10, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_6_15 : arithC (-30) 6 15 = 1 / 1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_6_15, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_6_30 : arithC (-30) 6 30 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_6_30, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_10_1 : arithC (-30) 10 1 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_10_1, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_10_2 : arithC (-30) 10 2 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_10_2, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_10_3 : arithC (-30) 10 3 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_10_3, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_10_5 : arithC (-30) 10 5 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_10_5, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_10_6 : arithC (-30) 10 6 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_10_6, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_10_10 : arithC (-30) 10 10 = 1 / 1600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_10_10, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_10_15 : arithC (-30) 10 15 = 1 / 2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_10_15, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_10_30 : arithC (-30) 10 30 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_10_30, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_15_1 : arithC (-30) 15 1 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_15_1, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_15_2 : arithC (-30) 15 2 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_15_2, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_15_3 : arithC (-30) 15 3 = 1 / 720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_15_3, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_15_5 : arithC (-30) 15 5 = 1 / 1200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_15_5, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_15_6 : arithC (-30) 15 6 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_15_6, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_15_10 : arithC (-30) 15 10 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_15_10, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_15_15 : arithC (-30) 15 15 = 1 / 3600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_15_15, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_15_30 : arithC (-30) 15 30 = 1 / 14400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_15_30, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_30_1 : arithC (-30) 30 1 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_30_1, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_30_2 : arithC (-30) 30 2 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_30_2, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_30_3 : arithC (-30) 30 3 = 1 / 1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_30_3, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_30_5 : arithC (-30) 30 5 = 1 / 2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_30_5, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_30_6 : arithC (-30) 30 6 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_30_6, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_30_10 : arithC (-30) 30 10 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_30_10, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_30_15 : arithC (-30) 30 15 = 1 / 7200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_30_15, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

theorem arithC_neg_thirty_30_30 : arithC (-30) 30 30 = 1 / 14400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirty_30_30, oddPartN_one_val, oddPartN_two_val, oddPart108_neg_thirty_3, oddPart108_neg_thirty_5, oddPart108_neg_thirty_6, oddPart108_neg_thirty_10, oddPart108_neg_thirty_15, oddPart108_neg_thirty_30, totient_two_val, totient_four_val, totient108_neg_thirty_6, totient108_neg_thirty_10, totient108_neg_thirty_12, totient108_neg_thirty_20, totient108_neg_thirty_30, totient108_neg_thirty_60]

/-- The base alternating sum over `{2, 3, 5}` at `k = -30`: exact value `587 / 2880`. -/
theorem deltaSumOver_neg_thirty_two_3_5 : deltaSumOver (-30) {2, 3, 5} = 587 / 2880 := by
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
  norm_num [arithC_neg_thirty_1_1, arithC_neg_thirty_1_2, arithC_neg_thirty_1_3, arithC_neg_thirty_1_5, arithC_neg_thirty_1_6, arithC_neg_thirty_1_10, arithC_neg_thirty_1_15, arithC_neg_thirty_1_30, arithC_neg_thirty_2_1, arithC_neg_thirty_2_2, arithC_neg_thirty_2_3, arithC_neg_thirty_2_5, arithC_neg_thirty_2_6, arithC_neg_thirty_2_10, arithC_neg_thirty_2_15, arithC_neg_thirty_2_30, arithC_neg_thirty_3_1, arithC_neg_thirty_3_2, arithC_neg_thirty_3_3, arithC_neg_thirty_3_5, arithC_neg_thirty_3_6, arithC_neg_thirty_3_10, arithC_neg_thirty_3_15, arithC_neg_thirty_3_30, arithC_neg_thirty_5_1, arithC_neg_thirty_5_2, arithC_neg_thirty_5_3, arithC_neg_thirty_5_5, arithC_neg_thirty_5_6, arithC_neg_thirty_5_10, arithC_neg_thirty_5_15, arithC_neg_thirty_5_30, arithC_neg_thirty_6_1, arithC_neg_thirty_6_2, arithC_neg_thirty_6_3, arithC_neg_thirty_6_5, arithC_neg_thirty_6_6, arithC_neg_thirty_6_10, arithC_neg_thirty_6_15, arithC_neg_thirty_6_30, arithC_neg_thirty_10_1, arithC_neg_thirty_10_2, arithC_neg_thirty_10_3, arithC_neg_thirty_10_5, arithC_neg_thirty_10_6, arithC_neg_thirty_10_10, arithC_neg_thirty_10_15, arithC_neg_thirty_10_30, arithC_neg_thirty_15_1, arithC_neg_thirty_15_2, arithC_neg_thirty_15_3, arithC_neg_thirty_15_5, arithC_neg_thirty_15_6, arithC_neg_thirty_15_10, arithC_neg_thirty_15_15, arithC_neg_thirty_15_30, arithC_neg_thirty_30_1, arithC_neg_thirty_30_2, arithC_neg_thirty_30_3, arithC_neg_thirty_30_5, arithC_neg_thirty_30_6, arithC_neg_thirty_30_10, arithC_neg_thirty_30_15, arithC_neg_thirty_30_30]

theorem primeSetUpTo_neg_thirty_eq : primeSetUpTo 30 = insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))) := by decide

/-- The base sum at `k = -30`, `yB = 30`: exact value `92497257664642834599791 / 498701080347279615590400 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_thirty_primeSetUpTo_30 :
    deltaSumOver (-30) (primeSetUpTo 30) = 92497257664642834599791 / 498701080347279615590400 := by
  have hP108_neg_thirty_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_neg_thirty_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))) : Finset ℕ) := by decide
  have hD2108_neg_thirty_29 : D2InvAtPrime (-30 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_neg_thirty_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_neg_thirty_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))) : Finset ℕ) := by decide
  have hD2108_neg_thirty_23 : D2InvAtPrime (-30 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_neg_thirty_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_neg_thirty_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))) : Finset ℕ) := by decide
  have hD2108_neg_thirty_19 : D2InvAtPrime (-30 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_neg_thirty_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 ({2, 3, 5}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_neg_thirty_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 ({2, 3, 5}))) : Finset ℕ) := by decide
  have hD2108_neg_thirty_17 : D2InvAtPrime (-30 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_neg_thirty_13 : ∀ q' ∈ (insert 11 (insert 7 ({2, 3, 5})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_neg_thirty_13 : (13 : ℕ) ∉ (insert 11 (insert 7 ({2, 3, 5})) : Finset ℕ) := by decide
  have hD2108_neg_thirty_13 : D2InvAtPrime (-30 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_neg_thirty_11 : ∀ q' ∈ (insert 7 ({2, 3, 5}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm108_neg_thirty_11 : (11 : ℕ) ∉ (insert 7 ({2, 3, 5}) : Finset ℕ) := by decide
  have hD2108_neg_thirty_11 : D2InvAtPrime (-30 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP108_neg_thirty_7 : ∀ q' ∈ ({2, 3, 5} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm108_neg_thirty_7 : (7 : ℕ) ∉ ({2, 3, 5} : Finset ℕ) := by decide
  have hD2108_neg_thirty_7 : D2InvAtPrime (-30 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_thirty_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm108_neg_thirty_29 hP108_neg_thirty_29 hD2108_neg_thirty_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm108_neg_thirty_23 hP108_neg_thirty_23 hD2108_neg_thirty_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm108_neg_thirty_19 hP108_neg_thirty_19 hD2108_neg_thirty_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm108_neg_thirty_17 hP108_neg_thirty_17 hD2108_neg_thirty_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm108_neg_thirty_13 hP108_neg_thirty_13 hD2108_neg_thirty_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm108_neg_thirty_11 hP108_neg_thirty_11 hD2108_neg_thirty_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm108_neg_thirty_7 hP108_neg_thirty_7 hD2108_neg_thirty_7, deltaSumOver_neg_thirty_two_3_5]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -30`** (`yB = 30`, value `92497257664642834599791 / 498701080347279615590400 > 0`). -/
theorem deltaBasePosFour_neg_thirty : DeltaBasePosFour (-30 : ℤ) := by
  refine ⟨30, by norm_num, ?_⟩
  rw [deltaSumOver_neg_thirty_primeSetUpTo_30]
  norm_num

/-- `padicValRat 3 (-30 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_neg_thirty : padicValRat 3 (-30 : ℚ) = 1 := by
  have hneg : padicValRat 3 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have h5 : padicValRat 3 (5 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 5) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (-30 : ℚ) = ((-1) * 2) * (3 * 5) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), hneg, h2, hrval, h5]
  norm_num

/-- **`HrAll -30` discharged** (witness prime 3, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_thirty : HrAll (-30 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_neg_thirty⟩

/-- **Master-route corollary at `k = -30`: `(A -30).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -30`, `AbcConjecture`, and `HTADFour -30`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_thirty_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-30 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-30 : ℤ)) :
    (A (-30 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-15, by norm_num⟩ hrAll_neg_thirty deltaBasePosFour_neg_thirty hU habc hhtad

end ProofGen.Erdos479
