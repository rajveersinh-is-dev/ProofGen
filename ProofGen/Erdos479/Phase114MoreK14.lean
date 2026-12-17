module

public import ProofGen.Erdos479.Phase113MoreK13
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 114 — Master corollaries at `k = 160, 158, 164, 166, -58, 156`

This file extends the Phase 113 master corollaries by exact replication of the
Phase 102-113 template (Phase 75/82 finite-check machinery, Phase 73 `d2arith`,
Phase 76/82 `sqfInt`/`quadDisc` values).  For each `k` it discharges
unconditionally `HrAll k` via an odd prime witness `r₀` with
`padicValRat r₀ (k : ℚ) = 1` (Phase 82's `HrAll_of_val_mem`), and
`DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational values of
`deltaSumOver k (primeSetUpTo yB)` recorded below: primes `∤ k` are factored
out by Phase 75's `deltaSumOver_insert_prime` (with `d2InvAtPrime_of_not_dvd`),
leaving the base alternating sum over `{2} ∪ {odd p ∣ k}`, whose `arithC` terms
are evaluated from the `d2arith` values.  For every `k` here `sqfInt k ∉ {±1}`.

The `d2arith`/`arithC` numeral values below were cross-checked against a Python
mirror of the Phase 73/75 definitions before generation; the mirror reproduces
the known base sums exactly (`k = 12 → 5/18`, `k = 60 → 289/1440` over `{2, 3, 5}`,
`k = 150 → 637/2880`, `k = 154 → 26098/88935`, `k = 146 → 479465/1534752`) and all
Phase 113 `d2arith`/`arithC`/base/full values, and the `padicValRat` valuations
and `sqfInt` values were verified by direct factorization.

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

/-! ## k = 160 (witness prime 5, base primes {2, 5}) -/

theorem squarefree114_hundredsixty_nat_10 : Squarefree (10 : ℕ) := by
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

theorem sqfInt114_hundredsixty_base_5 : sqfInt (5 : ℤ) = 5 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 5).squarefree)
theorem sqfInt114_hundredsixty_base_10 : sqfInt (10 : ℤ) = 10 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree114_hundredsixty_nat_10)

theorem sqfInt114_hundredsixty_self : sqfInt (160 : ℤ) = 10 := by
  rw [show (160 : ℤ) = (10 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixty_base_10]
theorem sqfInt114_hundredsixty_four : sqfInt (640 : ℤ) = 10 := by
  rw [show (640 : ℤ) = (160 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt114_hundredsixty_self]
theorem sqfInt114_hundredsixty_160 : sqfInt (160 : ℤ) = 10 := by
  rw [show (160 : ℤ) = (10 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixty_base_10]
theorem sqfInt114_hundredsixty_neg_160 : sqfInt (-160 : ℤ) = -10 := by
  rw [show (-160 : ℤ) = -(160 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixty_160]
theorem sqfInt114_hundredsixty_320 : sqfInt (320 : ℤ) = 5 := by
  rw [show (320 : ℤ) = (5 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixty_base_5]
theorem sqfInt114_hundredsixty_neg_320 : sqfInt (-320 : ℤ) = -5 := by
  rw [show (-320 : ℤ) = -(320 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixty_320]
theorem sqfInt114_hundredsixty_5120 : sqfInt (5120 : ℤ) = 5 := by
  rw [show (5120 : ℤ) = (5 : ℤ) * (32 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixty_base_5]
theorem sqfInt114_hundredsixty_neg_5120 : sqfInt (-5120 : ℤ) = -5 := by
  rw [show (-5120 : ℤ) = -(5120 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixty_5120]
theorem sqfInt114_hundredsixty_104857600000 : sqfInt (104857600000 : ℤ) = 10 := by
  rw [show (104857600000 : ℤ) = (10 : ℤ) * (102400 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixty_base_10]
theorem sqfInt114_hundredsixty_neg_104857600000 : sqfInt (-104857600000 : ℤ) = -10 := by
  rw [show (-104857600000 : ℤ) = -(104857600000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixty_104857600000]
theorem sqfInt114_hundredsixty_209715200000 : sqfInt (209715200000 : ℤ) = 5 := by
  rw [show (209715200000 : ℤ) = (5 : ℤ) * (204800 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixty_base_5]
theorem sqfInt114_hundredsixty_neg_209715200000 : sqfInt (-209715200000 : ℤ) = -5 := by
  rw [show (-209715200000 : ℤ) = -(209715200000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixty_209715200000]

theorem disc114_hundredsixty_160 : (quadDisc (sqfInt (160 : ℤ))).natAbs = 40 := by
  rw [sqfInt114_hundredsixty_160]; norm_num [quadDisc]
theorem disc114_hundredsixty_320 : (quadDisc (sqfInt (320 : ℤ))).natAbs = 5 := by
  rw [sqfInt114_hundredsixty_320]; norm_num [quadDisc]
theorem disc114_hundredsixty_5120 : (quadDisc (sqfInt (5120 : ℤ))).natAbs = 5 := by
  rw [sqfInt114_hundredsixty_5120]; norm_num [quadDisc]
theorem disc114_hundredsixty_104857600000 : (quadDisc (sqfInt (104857600000 : ℤ))).natAbs = 40 := by
  rw [sqfInt114_hundredsixty_104857600000]; norm_num [quadDisc]
theorem disc114_hundredsixty_209715200000 : (quadDisc (sqfInt (209715200000 : ℤ))).natAbs = 5 := by
  rw [sqfInt114_hundredsixty_209715200000]; norm_num [quadDisc]
theorem disc114_hundredsixty_neg_160 : (quadDisc (sqfInt (-160 : ℤ))).natAbs = 40 := by
  rw [sqfInt114_hundredsixty_neg_160]; norm_num [quadDisc]
theorem disc114_hundredsixty_neg_320 : (quadDisc (sqfInt (-320 : ℤ))).natAbs = 20 := by
  rw [sqfInt114_hundredsixty_neg_320]; norm_num [quadDisc]
theorem disc114_hundredsixty_neg_5120 : (quadDisc (sqfInt (-5120 : ℤ))).natAbs = 20 := by
  rw [sqfInt114_hundredsixty_neg_5120]; norm_num [quadDisc]
theorem disc114_hundredsixty_neg_104857600000 : (quadDisc (sqfInt (-104857600000 : ℤ))).natAbs = 40 := by
  rw [sqfInt114_hundredsixty_neg_104857600000]; norm_num [quadDisc]
theorem disc114_hundredsixty_neg_209715200000 : (quadDisc (sqfInt (-209715200000 : ℤ))).natAbs = 20 := by
  rw [sqfInt114_hundredsixty_neg_209715200000]; norm_num [quadDisc]

theorem not_quarticArith114_hundredsixty (l : ℕ) : ¬ quarticArith l (160 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_hundredsixty_self] at h <;> norm_num at h
theorem not_quarticArith114_hundredsixty_four (l : ℕ) : ¬ quarticArith l (640 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_hundredsixty_four] at h <;> norm_num at h

theorem factorization114_hundredsixty_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization114_hundredsixty_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization114_hundredsixty_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization114_hundredsixty_160 : (160 : ℕ).factorization 2 = 5 := by
  rw [show (160 : ℕ) = 2 ^ 5 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization114_hundredsixty_320 : (320 : ℕ).factorization 2 = 6 := by
  rw [show (320 : ℕ) = 2 ^ 6 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem multiplicity114_hundredsixty_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization114_hundredsixty_10
theorem multiplicity114_hundredsixty_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization114_hundredsixty_20
theorem multiplicity114_hundredsixty_160 : multiplicity 2 (160 : ℕ) = 5 := by
  rw [← Nat.factorization_def 160 Nat.prime_two]; exact factorization114_hundredsixty_160
theorem multiplicity114_hundredsixty_320 : multiplicity 2 (320 : ℕ) = 6 := by
  rw [← Nat.factorization_def 320 Nat.prime_two]; exact factorization114_hundredsixty_320

theorem oddPart114_hundredsixty_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization114_hundredsixty_5]; norm_num
theorem oddPart114_hundredsixty_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization114_hundredsixty_10]; norm_num
theorem totient114_hundredsixty_10 : (10 : ℕ).totient = 4 := by decide
theorem totient114_hundredsixty_20 : (20 : ℕ).totient = 8 := by decide

theorem d2arith_hundredsixty_1_1 : d2arith 1 1 (160) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_1_2 : d2arith 1 2 (160) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_1_5 : d2arith 1 5 (160) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_1_10 : d2arith 1 10 (160) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_2_1 : d2arith 2 1 (160) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_2_2 : d2arith 2 2 (160) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_2_5 : d2arith 2 5 (160) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_2_10 : d2arith 2 10 (160) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_5_1 : d2arith 5 1 (160) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_5_2 : d2arith 5 2 (160) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_5_5 : d2arith 5 5 (160) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_5_10 : d2arith 5 10 (160) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_10_1 : d2arith 10 1 (160) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_10_2 : d2arith 10 2 (160) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_10_5 : d2arith 10 5 (160) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixty_10_10 : d2arith 10 10 (160) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixty_160, disc114_hundredsixty_320, disc114_hundredsixty_5120, disc114_hundredsixty_104857600000, disc114_hundredsixty_209715200000, disc114_hundredsixty_neg_160, disc114_hundredsixty_neg_320, disc114_hundredsixty_neg_5120, disc114_hundredsixty_neg_104857600000, disc114_hundredsixty_neg_209715200000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixty_10, multiplicity114_hundredsixty_20, multiplicity114_hundredsixty_160, multiplicity114_hundredsixty_320, not_quarticArith114_hundredsixty, not_quarticArith114_hundredsixty_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredsixty_1_1 : arithC (160) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_1_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_1_2 : arithC (160) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_1_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_1_5 : arithC (160) 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_1_5, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_1_10 : arithC (160) 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_1_10, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_2_1 : arithC (160) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_2_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_2_2 : arithC (160) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_2_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_2_5 : arithC (160) 2 5 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_2_5, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_2_10 : arithC (160) 2 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_2_10, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_5_1 : arithC (160) 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_5_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_5_2 : arithC (160) 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_5_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_5_5 : arithC (160) 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_5_5, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_5_10 : arithC (160) 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_5_10, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_10_1 : arithC (160) 10 1 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_10_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_10_2 : arithC (160) 10 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_10_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_10_5 : arithC (160) 10 5 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_10_5, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]
theorem arithC_hundredsixty_10_10 : arithC (160) 10 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixty_10_10, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixty_5, oddPart114_hundredsixty_10, totient_two_val, totient_four_val, totient114_hundredsixty_10, totient114_hundredsixty_20]

theorem deltaSumOver_hundredsixty_2_5 : deltaSumOver (160) {2, 5} = 29 / 100 := by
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
  norm_num [arithC_hundredsixty_1_1, arithC_hundredsixty_1_2, arithC_hundredsixty_1_5, arithC_hundredsixty_1_10, arithC_hundredsixty_2_1, arithC_hundredsixty_2_2, arithC_hundredsixty_2_5, arithC_hundredsixty_2_10, arithC_hundredsixty_5_1, arithC_hundredsixty_5_2, arithC_hundredsixty_5_5, arithC_hundredsixty_5_10, arithC_hundredsixty_10_1, arithC_hundredsixty_10_2, arithC_hundredsixty_10_5, arithC_hundredsixty_10_10]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredsixty_eq : primeSetUpTo 160 = insert 3 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))))))))))))) := by decide

set_option maxRecDepth 8192 in
/-- The base sum at `k = 160`, `yB = 160`: exact value `151000391866109765969886861071599412767007722972488668474513564483558674883073591230388953915924929502226973852227737361257395164561914317703 / 802276603582563716810222163145705129947736211598109166185272810299981668046118003531476004482833617421597909046328778785256636416000000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredsixty_primeSetUpTo_160 :
    deltaSumOver (160) (primeSetUpTo 160) = 151000391866109765969886861071599412767007722972488668474513564483558674883073591230388953915924929502226973852227737361257395164561914317703 / 802276603582563716810222163145705129947736211598109166185272810299981668046118003531476004482833617421597909046328778785256636416000000000000 := by
  have hP114_hundredsixty_3 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_3 : (3 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_3 : D2InvAtPrime (160 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_7 : D2InvAtPrime (160 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_11 : D2InvAtPrime (160 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_13 : D2InvAtPrime (160 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_17 : D2InvAtPrime (160 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_19 : D2InvAtPrime (160 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_23 : D2InvAtPrime (160 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_29 : D2InvAtPrime (160 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_31 : D2InvAtPrime (160 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_37 : D2InvAtPrime (160 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_41 : D2InvAtPrime (160 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_43 : D2InvAtPrime (160 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_47 : D2InvAtPrime (160 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_53 : D2InvAtPrime (160 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_59 : D2InvAtPrime (160 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_61 : D2InvAtPrime (160 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_67 : D2InvAtPrime (160 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_71 : D2InvAtPrime (160 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_73 : D2InvAtPrime (160 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_79 : D2InvAtPrime (160 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_83 : D2InvAtPrime (160 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_89 : D2InvAtPrime (160 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_97 : D2InvAtPrime (160 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_101 : D2InvAtPrime (160 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_103 : D2InvAtPrime (160 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_107 : D2InvAtPrime (160 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_109 : D2InvAtPrime (160 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_113 : D2InvAtPrime (160 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_127 : D2InvAtPrime (160 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5}))))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_131 : D2InvAtPrime (160 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 (insert 157 ({2, 5})))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_137 : D2InvAtPrime (160 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_139 : ∀ q' ∈ (insert 149 (insert 151 (insert 157 ({2, 5}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_139 : (139 : ℕ) ∉ (insert 149 (insert 151 (insert 157 ({2, 5}))) : Finset ℕ) := by decide
  have hD2114_hundredsixty_139 : D2InvAtPrime (160 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_149 : ∀ q' ∈ (insert 151 (insert 157 ({2, 5})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_149 : (149 : ℕ) ∉ (insert 151 (insert 157 ({2, 5})) : Finset ℕ) := by decide
  have hD2114_hundredsixty_149 : D2InvAtPrime (160 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_151 : ∀ q' ∈ (insert 157 ({2, 5}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixty_151 : (151 : ℕ) ∉ (insert 157 ({2, 5}) : Finset ℕ) := by decide
  have hD2114_hundredsixty_151 : D2InvAtPrime (160 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixty_157 : ∀ q' ∈ ({2, 5} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm114_hundredsixty_157 : (157 : ℕ) ∉ ({2, 5} : Finset ℕ) := by decide
  have hD2114_hundredsixty_157 : D2InvAtPrime (160 : ℤ) 157 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredsixty_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm114_hundredsixty_3 hP114_hundredsixty_3 hD2114_hundredsixty_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm114_hundredsixty_7 hP114_hundredsixty_7 hD2114_hundredsixty_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm114_hundredsixty_11 hP114_hundredsixty_11 hD2114_hundredsixty_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm114_hundredsixty_13 hP114_hundredsixty_13 hD2114_hundredsixty_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm114_hundredsixty_17 hP114_hundredsixty_17 hD2114_hundredsixty_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm114_hundredsixty_19 hP114_hundredsixty_19 hD2114_hundredsixty_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm114_hundredsixty_23 hP114_hundredsixty_23 hD2114_hundredsixty_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm114_hundredsixty_29 hP114_hundredsixty_29 hD2114_hundredsixty_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm114_hundredsixty_31 hP114_hundredsixty_31 hD2114_hundredsixty_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm114_hundredsixty_37 hP114_hundredsixty_37 hD2114_hundredsixty_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm114_hundredsixty_41 hP114_hundredsixty_41 hD2114_hundredsixty_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm114_hundredsixty_43 hP114_hundredsixty_43 hD2114_hundredsixty_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm114_hundredsixty_47 hP114_hundredsixty_47 hD2114_hundredsixty_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm114_hundredsixty_53 hP114_hundredsixty_53 hD2114_hundredsixty_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm114_hundredsixty_59 hP114_hundredsixty_59 hD2114_hundredsixty_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm114_hundredsixty_61 hP114_hundredsixty_61 hD2114_hundredsixty_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm114_hundredsixty_67 hP114_hundredsixty_67 hD2114_hundredsixty_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm114_hundredsixty_71 hP114_hundredsixty_71 hD2114_hundredsixty_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm114_hundredsixty_73 hP114_hundredsixty_73 hD2114_hundredsixty_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm114_hundredsixty_79 hP114_hundredsixty_79 hD2114_hundredsixty_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm114_hundredsixty_83 hP114_hundredsixty_83 hD2114_hundredsixty_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm114_hundredsixty_89 hP114_hundredsixty_89 hD2114_hundredsixty_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm114_hundredsixty_97 hP114_hundredsixty_97 hD2114_hundredsixty_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm114_hundredsixty_101 hP114_hundredsixty_101 hD2114_hundredsixty_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm114_hundredsixty_103 hP114_hundredsixty_103 hD2114_hundredsixty_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm114_hundredsixty_107 hP114_hundredsixty_107 hD2114_hundredsixty_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm114_hundredsixty_109 hP114_hundredsixty_109 hD2114_hundredsixty_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm114_hundredsixty_113 hP114_hundredsixty_113 hD2114_hundredsixty_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm114_hundredsixty_127 hP114_hundredsixty_127 hD2114_hundredsixty_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm114_hundredsixty_131 hP114_hundredsixty_131 hD2114_hundredsixty_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm114_hundredsixty_137 hP114_hundredsixty_137 hD2114_hundredsixty_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm114_hundredsixty_139 hP114_hundredsixty_139 hD2114_hundredsixty_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm114_hundredsixty_149 hP114_hundredsixty_149 hD2114_hundredsixty_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm114_hundredsixty_151 hP114_hundredsixty_151 hD2114_hundredsixty_151, deltaSumOver_insert_prime (by norm_num : Nat.Prime 157) (by norm_num) hnm114_hundredsixty_157 hP114_hundredsixty_157 hD2114_hundredsixty_157, deltaSumOver_hundredsixty_2_5]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 160`** (`yB = 160`, value `151000391866109765969886861071599412767007722972488668474513564483558674883073591230388953915924929502226973852227737361257395164561914317703 / 802276603582563716810222163145705129947736211598109166185272810299981668046118003531476004482833617421597909046328778785256636416000000000000` > 0). -/
theorem deltaBasePosFour_hundredsixty : DeltaBasePosFour (160 : ℤ) := by
  refine ⟨160, by norm_num, ?_⟩
  rw [deltaSumOver_hundredsixty_primeSetUpTo_160]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 5 (160 : ℚ) = 1`, witness prime `5` for `HrAll`. -/
theorem padicValRat_5_hundredsixty : padicValRat 5 (160 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : padicValRat 5 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 2) by norm_num)]
  have hrval : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  rw [show (160 : ℚ) = (2 ^ 5) * 5 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 160` discharged** (witness prime 5, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredsixty : HrAll (160 : ℤ) :=
  HrAll_of_val_mem ⟨5, by norm_num, by norm_num, Or.inl padicValRat_5_hundredsixty⟩

/-- **Master-route corollary at `k = 160`: `(A 160).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 160`, `AbcConjecture`, and `HTADFour 160`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredsixty_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (160 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (160 : ℤ)) :
    (A (160 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨80, by norm_num⟩ hrAll_hundredsixty deltaBasePosFour_hundredsixty hU habc hhtad

/-! ## k = 158 (witness prime 79, base primes {2, 79}) -/

theorem squarefree114_hundredfiftyeight_nat_158 : Squarefree (158 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 158 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 13 := by
    by_contra h
    have hb : 13 ≤ x := by omega
    have hbb : 13 * 13 ≤ x * x := Nat.mul_le_mul hb hb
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
  · norm_num at hx
  · norm_num at hx

theorem sqfInt114_hundredfiftyeight_base_79 : sqfInt (79 : ℤ) = 79 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 79).squarefree)
theorem sqfInt114_hundredfiftyeight_base_158 : sqfInt (158 : ℤ) = 158 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree114_hundredfiftyeight_nat_158)

theorem sqfInt114_hundredfiftyeight_self : sqfInt (158 : ℤ) = 158 := sqfInt114_hundredfiftyeight_base_158
theorem sqfInt114_hundredfiftyeight_four : sqfInt (632 : ℤ) = 158 := by
  rw [show (632 : ℤ) = (158 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt114_hundredfiftyeight_self]
theorem sqfInt114_hundredfiftyeight_158 : sqfInt (158 : ℤ) = 158 := sqfInt114_hundredfiftyeight_base_158
theorem sqfInt114_hundredfiftyeight_neg_158 : sqfInt (-158 : ℤ) = -158 := by
  rw [show (-158 : ℤ) = -(158 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftyeight_158]
theorem sqfInt114_hundredfiftyeight_316 : sqfInt (316 : ℤ) = 79 := by
  rw [show (316 : ℤ) = (79 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftyeight_base_79]
theorem sqfInt114_hundredfiftyeight_neg_316 : sqfInt (-316 : ℤ) = -79 := by
  rw [show (-316 : ℤ) = -(316 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftyeight_316]
theorem sqfInt114_hundredfiftyeight_95505139749555704801787904 : sqfInt (95505139749555704801787904 : ℤ) = 79 := by
  rw [show (95505139749555704801787904 : ℤ) = (79 : ℤ) * (1099511627776 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftyeight_base_79]
theorem sqfInt114_hundredfiftyeight_neg_95505139749555704801787904 : sqfInt (-95505139749555704801787904 : ℤ) = -79 := by
  rw [show (-95505139749555704801787904 : ℤ) = -(95505139749555704801787904 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftyeight_95505139749555704801787904]
theorem sqfInt114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : sqfInt (494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : ℤ) = 158 := by
  rw [show (494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : ℤ) = (158 : ℤ) * (55927626812838734667902338340143736669129480201307663698190731813423942164070606569472 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftyeight_base_158]
theorem sqfInt114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : sqfInt (-494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : ℤ) = -158 := by
  rw [show (-494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : ℤ) = -(494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872]
theorem sqfInt114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : sqfInt (988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : ℤ) = 79 := by
  rw [show (988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : ℤ) = (79 : ℤ) * (111855253625677469335804676680287473338258960402615327396381463626847884328141213138944 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftyeight_base_79]
theorem sqfInt114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : sqfInt (-988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : ℤ) = -79 := by
  rw [show (-988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : ℤ) = -(988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744]

theorem disc114_hundredfiftyeight_158 : (quadDisc (sqfInt (158 : ℤ))).natAbs = 632 := by
  rw [sqfInt114_hundredfiftyeight_158]; norm_num [quadDisc]
theorem disc114_hundredfiftyeight_316 : (quadDisc (sqfInt (316 : ℤ))).natAbs = 316 := by
  rw [sqfInt114_hundredfiftyeight_316]; norm_num [quadDisc]
theorem disc114_hundredfiftyeight_95505139749555704801787904 : (quadDisc (sqfInt (95505139749555704801787904 : ℤ))).natAbs = 316 := by
  rw [sqfInt114_hundredfiftyeight_95505139749555704801787904]; norm_num [quadDisc]
theorem disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : (quadDisc (sqfInt (494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : ℤ))).natAbs = 632 := by
  rw [sqfInt114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872]; norm_num [quadDisc]
theorem disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : (quadDisc (sqfInt (988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : ℤ))).natAbs = 316 := by
  rw [sqfInt114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744]; norm_num [quadDisc]
theorem disc114_hundredfiftyeight_neg_158 : (quadDisc (sqfInt (-158 : ℤ))).natAbs = 632 := by
  rw [sqfInt114_hundredfiftyeight_neg_158]; norm_num [quadDisc]
theorem disc114_hundredfiftyeight_neg_316 : (quadDisc (sqfInt (-316 : ℤ))).natAbs = 79 := by
  rw [sqfInt114_hundredfiftyeight_neg_316]; norm_num [quadDisc]
theorem disc114_hundredfiftyeight_neg_95505139749555704801787904 : (quadDisc (sqfInt (-95505139749555704801787904 : ℤ))).natAbs = 79 := by
  rw [sqfInt114_hundredfiftyeight_neg_95505139749555704801787904]; norm_num [quadDisc]
theorem disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : (quadDisc (sqfInt (-494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872 : ℤ))).natAbs = 632 := by
  rw [sqfInt114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872]; norm_num [quadDisc]
theorem disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : (quadDisc (sqfInt (-988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744 : ℤ))).natAbs = 79 := by
  rw [sqfInt114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744]; norm_num [quadDisc]

theorem not_quarticArith114_hundredfiftyeight (l : ℕ) : ¬ quarticArith l (158 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_hundredfiftyeight_self] at h <;> norm_num at h
theorem not_quarticArith114_hundredfiftyeight_four (l : ℕ) : ¬ quarticArith l (632 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_hundredfiftyeight_four] at h <;> norm_num at h

theorem factorization114_hundredfiftyeight_79 : (79 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization114_hundredfiftyeight_158 : (158 : ℕ).factorization 2 = 1 := by
  rw [show (158 : ℕ) = 2 * 79 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 79) by norm_num)]
theorem factorization114_hundredfiftyeight_316 : (316 : ℕ).factorization 2 = 2 := by
  rw [show (316 : ℕ) = 2 ^ 2 * 79 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 79) by norm_num)]

theorem multiplicity114_hundredfiftyeight_158 : multiplicity 2 (158 : ℕ) = 1 := by
  rw [← Nat.factorization_def 158 Nat.prime_two]; exact factorization114_hundredfiftyeight_158
theorem multiplicity114_hundredfiftyeight_316 : multiplicity 2 (316 : ℕ) = 2 := by
  rw [← Nat.factorization_def 316 Nat.prime_two]; exact factorization114_hundredfiftyeight_316

theorem oddPart114_hundredfiftyeight_79 : oddPartN 79 = 79 := by
  unfold oddPartN; rw [factorization114_hundredfiftyeight_79]; norm_num
theorem oddPart114_hundredfiftyeight_158 : oddPartN 158 = 79 := by
  unfold oddPartN; rw [factorization114_hundredfiftyeight_158]; norm_num
theorem totient114_hundredfiftyeight_158 : (158 : ℕ).totient = 78 := by decide
set_option maxRecDepth 8192 in
theorem totient114_hundredfiftyeight_316 : (316 : ℕ).totient = 156 := by decide

theorem d2arith_hundredfiftyeight_1_1 : d2arith 1 1 (158) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_1_2 : d2arith 1 2 (158) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_1_79 : d2arith 1 79 (158) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_1_158 : d2arith 1 158 (158) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_2_1 : d2arith 2 1 (158) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_2_2 : d2arith 2 2 (158) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_2_79 : d2arith 2 79 (158) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_2_158 : d2arith 2 158 (158) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_79_1 : d2arith 79 1 (158) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_79_2 : d2arith 79 2 (158) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_79_79 : d2arith 79 79 (158) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_79_158 : d2arith 79 158 (158) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_158_1 : d2arith 158 1 (158) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_158_2 : d2arith 158 2 (158) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_158_79 : d2arith 158 79 (158) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftyeight_158_158 : d2arith 158 158 (158) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftyeight_158, disc114_hundredfiftyeight_316, disc114_hundredfiftyeight_95505139749555704801787904, disc114_hundredfiftyeight_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, disc114_hundredfiftyeight_neg_158, disc114_hundredfiftyeight_neg_316, disc114_hundredfiftyeight_neg_95505139749555704801787904, disc114_hundredfiftyeight_neg_494208111664752989650693428984927338460925474150950976397541786646076981482377430678292712936890602227893942223875457143924565727947337637833054501779409696950039489252687872, disc114_hundredfiftyeight_neg_988416223329505979301386857969854676921850948301901952795083573292153962964754861356585425873781204455787884447750914287849131455894675275666109003558819393900078978505375744, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftyeight_158, multiplicity114_hundredfiftyeight_316, not_quarticArith114_hundredfiftyeight, not_quarticArith114_hundredfiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredfiftyeight_1_1 : arithC (158) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_1_2 : arithC (158) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_1_79 : arithC (158) 1 79 = 1 / 12324 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_1_79, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_1_158 : arithC (158) 1 158 = 1 / 49296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_1_158, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_2_1 : arithC (158) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_2_2 : arithC (158) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_2_79 : arithC (158) 2 79 = 1 / 24648 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_2_79, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_2_158 : arithC (158) 2 158 = 1 / 49296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_2_158, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_79_1 : arithC (158) 79 1 = 1 / 12324 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_79_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_79_2 : arithC (158) 79 2 = 1 / 49296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_79_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_79_79 : arithC (158) 79 79 = 1 / 973596 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_79_79, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_79_158 : arithC (158) 79 158 = 1 / 3894384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_79_158, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_158_1 : arithC (158) 158 1 = 1 / 24648 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_158_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_158_2 : arithC (158) 158 2 = 1 / 49296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_158_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_158_79 : arithC (158) 158 79 = 1 / 1947192 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_158_79, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]
theorem arithC_hundredfiftyeight_158_158 : arithC (158) 158 158 = 1 / 3894384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftyeight_158_158, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftyeight_79, oddPart114_hundredfiftyeight_158, totient_two_val, totient_four_val, totient114_hundredfiftyeight_158, totient114_hundredfiftyeight_316]

theorem deltaSumOver_hundredfiftyeight_2_79 : deltaSumOver (158) {2, 79} = 1216681 / 3894384 := by
  have hpow : ({2, 79} : Finset ℕ).powerset = {∅, {2}, {79}, {2, 79}} := by decide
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
  norm_num [arithC_hundredfiftyeight_1_1, arithC_hundredfiftyeight_1_2, arithC_hundredfiftyeight_1_79, arithC_hundredfiftyeight_1_158, arithC_hundredfiftyeight_2_1, arithC_hundredfiftyeight_2_2, arithC_hundredfiftyeight_2_79, arithC_hundredfiftyeight_2_158, arithC_hundredfiftyeight_79_1, arithC_hundredfiftyeight_79_2, arithC_hundredfiftyeight_79_79, arithC_hundredfiftyeight_79_158, arithC_hundredfiftyeight_158_1, arithC_hundredfiftyeight_158_2, arithC_hundredfiftyeight_158_79, arithC_hundredfiftyeight_158_158]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredfiftyeight_eq : primeSetUpTo 158 = insert 3 (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))))))))))))) := by decide

set_option maxRecDepth 8192 in
/-- The base sum at `k = 158`, `yB = 158`: exact value `169235496129636727195137823981192280638377862780569625702776102665674489457630147145442357664632546797195554837991090392104249226048218945631 / 916887546951501390640253900737948719940269956112124761354597497485693334909849146893115433694666991338969038910090032897436155904000000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredfiftyeight_primeSetUpTo_158 :
    deltaSumOver (158) (primeSetUpTo 158) = 169235496129636727195137823981192280638377862780569625702776102665674489457630147145442357664632546797195554837991090392104249226048218945631 / 916887546951501390640253900737948719940269956112124761354597497485693334909849146893115433694666991338969038910090032897436155904000000000000 := by
  have hP114_hundredfiftyeight_3 : ∀ q' ∈ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_3 : (3 : ℕ) ∉ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_3 : D2InvAtPrime (158 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_5 : D2InvAtPrime (158 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_7 : D2InvAtPrime (158 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_11 : D2InvAtPrime (158 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_13 : D2InvAtPrime (158 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_17 : D2InvAtPrime (158 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_19 : D2InvAtPrime (158 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_23 : D2InvAtPrime (158 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_29 : D2InvAtPrime (158 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_31 : D2InvAtPrime (158 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_37 : D2InvAtPrime (158 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_41 : D2InvAtPrime (158 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_43 : D2InvAtPrime (158 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_47 : D2InvAtPrime (158 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_53 : D2InvAtPrime (158 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_59 : D2InvAtPrime (158 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_61 : D2InvAtPrime (158 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_67 : D2InvAtPrime (158 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_71 : ∀ q' ∈ (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_71 : (71 : ℕ) ∉ (insert 73 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_71 : D2InvAtPrime (158 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_73 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_73 : (73 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_73 : D2InvAtPrime (158 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_83 : D2InvAtPrime (158 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_89 : D2InvAtPrime (158 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_97 : D2InvAtPrime (158 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_101 : D2InvAtPrime (158 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_103 : D2InvAtPrime (158 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_107 : D2InvAtPrime (158 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_109 : D2InvAtPrime (158 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_113 : D2InvAtPrime (158 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_127 : D2InvAtPrime (158 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79}))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_131 : D2InvAtPrime (158 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 (insert 157 ({2, 79})))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_137 : D2InvAtPrime (158 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_139 : ∀ q' ∈ (insert 149 (insert 151 (insert 157 ({2, 79}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_139 : (139 : ℕ) ∉ (insert 149 (insert 151 (insert 157 ({2, 79}))) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_139 : D2InvAtPrime (158 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_149 : ∀ q' ∈ (insert 151 (insert 157 ({2, 79})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_149 : (149 : ℕ) ∉ (insert 151 (insert 157 ({2, 79})) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_149 : D2InvAtPrime (158 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_151 : ∀ q' ∈ (insert 157 ({2, 79}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_151 : (151 : ℕ) ∉ (insert 157 ({2, 79}) : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_151 : D2InvAtPrime (158 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftyeight_157 : ∀ q' ∈ ({2, 79} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm114_hundredfiftyeight_157 : (157 : ℕ) ∉ ({2, 79} : Finset ℕ) := by decide
  have hD2114_hundredfiftyeight_157 : D2InvAtPrime (158 : ℤ) 157 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredfiftyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm114_hundredfiftyeight_3 hP114_hundredfiftyeight_3 hD2114_hundredfiftyeight_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm114_hundredfiftyeight_5 hP114_hundredfiftyeight_5 hD2114_hundredfiftyeight_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm114_hundredfiftyeight_7 hP114_hundredfiftyeight_7 hD2114_hundredfiftyeight_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm114_hundredfiftyeight_11 hP114_hundredfiftyeight_11 hD2114_hundredfiftyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm114_hundredfiftyeight_13 hP114_hundredfiftyeight_13 hD2114_hundredfiftyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm114_hundredfiftyeight_17 hP114_hundredfiftyeight_17 hD2114_hundredfiftyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm114_hundredfiftyeight_19 hP114_hundredfiftyeight_19 hD2114_hundredfiftyeight_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm114_hundredfiftyeight_23 hP114_hundredfiftyeight_23 hD2114_hundredfiftyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm114_hundredfiftyeight_29 hP114_hundredfiftyeight_29 hD2114_hundredfiftyeight_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm114_hundredfiftyeight_31 hP114_hundredfiftyeight_31 hD2114_hundredfiftyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm114_hundredfiftyeight_37 hP114_hundredfiftyeight_37 hD2114_hundredfiftyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm114_hundredfiftyeight_41 hP114_hundredfiftyeight_41 hD2114_hundredfiftyeight_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm114_hundredfiftyeight_43 hP114_hundredfiftyeight_43 hD2114_hundredfiftyeight_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm114_hundredfiftyeight_47 hP114_hundredfiftyeight_47 hD2114_hundredfiftyeight_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm114_hundredfiftyeight_53 hP114_hundredfiftyeight_53 hD2114_hundredfiftyeight_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm114_hundredfiftyeight_59 hP114_hundredfiftyeight_59 hD2114_hundredfiftyeight_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm114_hundredfiftyeight_61 hP114_hundredfiftyeight_61 hD2114_hundredfiftyeight_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm114_hundredfiftyeight_67 hP114_hundredfiftyeight_67 hD2114_hundredfiftyeight_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm114_hundredfiftyeight_71 hP114_hundredfiftyeight_71 hD2114_hundredfiftyeight_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm114_hundredfiftyeight_73 hP114_hundredfiftyeight_73 hD2114_hundredfiftyeight_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm114_hundredfiftyeight_83 hP114_hundredfiftyeight_83 hD2114_hundredfiftyeight_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm114_hundredfiftyeight_89 hP114_hundredfiftyeight_89 hD2114_hundredfiftyeight_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm114_hundredfiftyeight_97 hP114_hundredfiftyeight_97 hD2114_hundredfiftyeight_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm114_hundredfiftyeight_101 hP114_hundredfiftyeight_101 hD2114_hundredfiftyeight_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm114_hundredfiftyeight_103 hP114_hundredfiftyeight_103 hD2114_hundredfiftyeight_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm114_hundredfiftyeight_107 hP114_hundredfiftyeight_107 hD2114_hundredfiftyeight_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm114_hundredfiftyeight_109 hP114_hundredfiftyeight_109 hD2114_hundredfiftyeight_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm114_hundredfiftyeight_113 hP114_hundredfiftyeight_113 hD2114_hundredfiftyeight_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm114_hundredfiftyeight_127 hP114_hundredfiftyeight_127 hD2114_hundredfiftyeight_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm114_hundredfiftyeight_131 hP114_hundredfiftyeight_131 hD2114_hundredfiftyeight_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm114_hundredfiftyeight_137 hP114_hundredfiftyeight_137 hD2114_hundredfiftyeight_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm114_hundredfiftyeight_139 hP114_hundredfiftyeight_139 hD2114_hundredfiftyeight_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm114_hundredfiftyeight_149 hP114_hundredfiftyeight_149 hD2114_hundredfiftyeight_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm114_hundredfiftyeight_151 hP114_hundredfiftyeight_151 hD2114_hundredfiftyeight_151, deltaSumOver_insert_prime (by norm_num : Nat.Prime 157) (by norm_num) hnm114_hundredfiftyeight_157 hP114_hundredfiftyeight_157 hD2114_hundredfiftyeight_157, deltaSumOver_hundredfiftyeight_2_79]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 158`** (`yB = 158`, value `169235496129636727195137823981192280638377862780569625702776102665674489457630147145442357664632546797195554837991090392104249226048218945631 / 916887546951501390640253900737948719940269956112124761354597497485693334909849146893115433694666991338969038910090032897436155904000000000000` > 0). -/
theorem deltaBasePosFour_hundredfiftyeight : DeltaBasePosFour (158 : ℤ) := by
  refine ⟨158, by norm_num, ?_⟩
  rw [deltaSumOver_hundredfiftyeight_primeSetUpTo_158]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 79 (158 : ℚ) = 1`, witness prime `79` for `HrAll`. -/
theorem padicValRat_79_hundredfiftyeight : padicValRat 79 (158 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  have h2 : padicValRat 79 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 79)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (79 ∣ 2) by norm_num)]
  have hrval : padicValRat 79 (79 : ℚ) = 1 := by
    have h := padicValRat.self (p := 79) (by norm_num : (1 : ℕ) < 79)
    simpa using h
  rw [show (158 : ℚ) = 2 * 79 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 158` discharged** (witness prime 79, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredfiftyeight : HrAll (158 : ℤ) :=
  HrAll_of_val_mem ⟨79, by norm_num, by norm_num, Or.inl padicValRat_79_hundredfiftyeight⟩

/-- **Master-route corollary at `k = 158`: `(A 158).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 158`, `AbcConjecture`, and `HTADFour 158`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredfiftyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (158 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (158 : ℤ)) :
    (A (158 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨79, by norm_num⟩ hrAll_hundredfiftyeight deltaBasePosFour_hundredfiftyeight hU habc hhtad

/-! ## k = 164 (witness prime 41, base primes {2, 41}) -/

theorem squarefree114_hundredsixtyfour_nat_82 : Squarefree (82 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 82 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt114_hundredsixtyfour_base_41 : sqfInt (41 : ℤ) = 41 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 41).squarefree)
theorem sqfInt114_hundredsixtyfour_base_82 : sqfInt (82 : ℤ) = 82 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree114_hundredsixtyfour_nat_82)

theorem sqfInt114_hundredsixtyfour_self : sqfInt (164 : ℤ) = 41 := by
  rw [show (164 : ℤ) = (41 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixtyfour_base_41]
theorem sqfInt114_hundredsixtyfour_four : sqfInt (656 : ℤ) = 41 := by
  rw [show (656 : ℤ) = (164 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt114_hundredsixtyfour_self]
theorem sqfInt114_hundredsixtyfour_164 : sqfInt (164 : ℤ) = 41 := by
  rw [show (164 : ℤ) = (41 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixtyfour_base_41]
theorem sqfInt114_hundredsixtyfour_neg_164 : sqfInt (-164 : ℤ) = -41 := by
  rw [show (-164 : ℤ) = -(164 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixtyfour_164]
theorem sqfInt114_hundredsixtyfour_328 : sqfInt (328 : ℤ) = 82 := by
  rw [show (328 : ℤ) = (82 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixtyfour_base_82]
theorem sqfInt114_hundredsixtyfour_neg_328 : sqfInt (-328 : ℤ) = -82 := by
  rw [show (-328 : ℤ) = -(328 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixtyfour_328]
theorem sqfInt114_hundredsixtyfour_360639813910528 : sqfInt (360639813910528 : ℤ) = 82 := by
  rw [show (360639813910528 : ℤ) = (82 : ℤ) * (2097152 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixtyfour_base_82]
theorem sqfInt114_hundredsixtyfour_neg_360639813910528 : sqfInt (-360639813910528 : ℤ) = -82 := by
  rw [show (-360639813910528 : ℤ) = -(360639813910528 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixtyfour_360639813910528]
theorem sqfInt114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : sqfInt (6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : ℤ) = 41 := by
  rw [show (6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : ℤ) = (41 : ℤ) * (396193144622414891737822577541240110975025152 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixtyfour_base_41]
theorem sqfInt114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : sqfInt (-6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : ℤ) = -41 := by
  rw [show (-6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : ℤ) = -(6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264]
theorem sqfInt114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : sqfInt (12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : ℤ) = 82 := by
  rw [show (12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : ℤ) = (82 : ℤ) * (396193144622414891737822577541240110975025152 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixtyfour_base_82]
theorem sqfInt114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : sqfInt (-12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : ℤ) = -82 := by
  rw [show (-12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : ℤ) = -(12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528]

theorem disc114_hundredsixtyfour_164 : (quadDisc (sqfInt (164 : ℤ))).natAbs = 41 := by
  rw [sqfInt114_hundredsixtyfour_164]; norm_num [quadDisc]
theorem disc114_hundredsixtyfour_328 : (quadDisc (sqfInt (328 : ℤ))).natAbs = 328 := by
  rw [sqfInt114_hundredsixtyfour_328]; norm_num [quadDisc]
theorem disc114_hundredsixtyfour_360639813910528 : (quadDisc (sqfInt (360639813910528 : ℤ))).natAbs = 328 := by
  rw [sqfInt114_hundredsixtyfour_360639813910528]; norm_num [quadDisc]
theorem disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : (quadDisc (sqfInt (6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : ℤ))).natAbs = 41 := by
  rw [sqfInt114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264]; norm_num [quadDisc]
theorem disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : (quadDisc (sqfInt (12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : ℤ))).natAbs = 328 := by
  rw [sqfInt114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528]; norm_num [quadDisc]
theorem disc114_hundredsixtyfour_neg_164 : (quadDisc (sqfInt (-164 : ℤ))).natAbs = 164 := by
  rw [sqfInt114_hundredsixtyfour_neg_164]; norm_num [quadDisc]
theorem disc114_hundredsixtyfour_neg_328 : (quadDisc (sqfInt (-328 : ℤ))).natAbs = 328 := by
  rw [sqfInt114_hundredsixtyfour_neg_328]; norm_num [quadDisc]
theorem disc114_hundredsixtyfour_neg_360639813910528 : (quadDisc (sqfInt (-360639813910528 : ℤ))).natAbs = 328 := by
  rw [sqfInt114_hundredsixtyfour_neg_360639813910528]; norm_num [quadDisc]
theorem disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : (quadDisc (sqfInt (-6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264 : ℤ))).natAbs = 164 := by
  rw [sqfInt114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264]; norm_num [quadDisc]
theorem disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : (quadDisc (sqfInt (-12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528 : ℤ))).natAbs = 328 := by
  rw [sqfInt114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528]; norm_num [quadDisc]

theorem not_quarticArith114_hundredsixtyfour (l : ℕ) : ¬ quarticArith l (164 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_hundredsixtyfour_self] at h <;> norm_num at h
theorem not_quarticArith114_hundredsixtyfour_four (l : ℕ) : ¬ quarticArith l (656 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_hundredsixtyfour_four] at h <;> norm_num at h

theorem factorization114_hundredsixtyfour_41 : (41 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization114_hundredsixtyfour_82 : (82 : ℕ).factorization 2 = 1 := by
  rw [show (82 : ℕ) = 2 * 41 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 41) by norm_num)]
theorem factorization114_hundredsixtyfour_164 : (164 : ℕ).factorization 2 = 2 := by
  rw [show (164 : ℕ) = 2 ^ 2 * 41 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 41) by norm_num)]
theorem factorization114_hundredsixtyfour_328 : (328 : ℕ).factorization 2 = 3 := by
  rw [show (328 : ℕ) = 2 ^ 3 * 41 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 41) by norm_num)]

theorem multiplicity114_hundredsixtyfour_82 : multiplicity 2 (82 : ℕ) = 1 := by
  rw [← Nat.factorization_def 82 Nat.prime_two]; exact factorization114_hundredsixtyfour_82
theorem multiplicity114_hundredsixtyfour_164 : multiplicity 2 (164 : ℕ) = 2 := by
  rw [← Nat.factorization_def 164 Nat.prime_two]; exact factorization114_hundredsixtyfour_164
theorem multiplicity114_hundredsixtyfour_328 : multiplicity 2 (328 : ℕ) = 3 := by
  rw [← Nat.factorization_def 328 Nat.prime_two]; exact factorization114_hundredsixtyfour_328

theorem oddPart114_hundredsixtyfour_41 : oddPartN 41 = 41 := by
  unfold oddPartN; rw [factorization114_hundredsixtyfour_41]; norm_num
theorem oddPart114_hundredsixtyfour_82 : oddPartN 82 = 41 := by
  unfold oddPartN; rw [factorization114_hundredsixtyfour_82]; norm_num
theorem totient114_hundredsixtyfour_82 : (82 : ℕ).totient = 40 := by decide
theorem totient114_hundredsixtyfour_164 : (164 : ℕ).totient = 80 := by decide

theorem d2arith_hundredsixtyfour_1_1 : d2arith 1 1 (164) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_1_2 : d2arith 1 2 (164) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_1_41 : d2arith 1 41 (164) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_1_82 : d2arith 1 82 (164) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_2_1 : d2arith 2 1 (164) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_2_2 : d2arith 2 2 (164) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_2_41 : d2arith 2 41 (164) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_2_82 : d2arith 2 82 (164) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_41_1 : d2arith 41 1 (164) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_41_2 : d2arith 41 2 (164) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_41_41 : d2arith 41 41 (164) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_41_82 : d2arith 41 82 (164) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_82_1 : d2arith 82 1 (164) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_82_2 : d2arith 82 2 (164) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_82_41 : d2arith 82 41 (164) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtyfour_82_82 : d2arith 82 82 (164) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtyfour_164, disc114_hundredsixtyfour_328, disc114_hundredsixtyfour_360639813910528, disc114_hundredsixtyfour_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, disc114_hundredsixtyfour_neg_164, disc114_hundredsixtyfour_neg_328, disc114_hundredsixtyfour_neg_360639813910528, disc114_hundredsixtyfour_neg_6435729321677708243945671353977533552429147227552668204105767894512008949719866968337547264, disc114_hundredsixtyfour_neg_12871458643355416487891342707955067104858294455105336408211535789024017899439733936675094528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtyfour_82, multiplicity114_hundredsixtyfour_164, multiplicity114_hundredsixtyfour_328, not_quarticArith114_hundredsixtyfour, not_quarticArith114_hundredsixtyfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredsixtyfour_1_1 : arithC (164) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_1_2 : arithC (164) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_1_41 : arithC (164) 1 41 = 1 / 1640 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_1_41, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_1_82 : arithC (164) 1 82 = 1 / 6560 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_1_82, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_2_1 : arithC (164) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_2_2 : arithC (164) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_2_41 : arithC (164) 2 41 = 1 / 6560 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_2_41, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_2_82 : arithC (164) 2 82 = 1 / 13120 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_2_82, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_41_1 : arithC (164) 41 1 = 1 / 1640 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_41_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_41_2 : arithC (164) 41 2 = 1 / 6560 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_41_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_41_41 : arithC (164) 41 41 = 1 / 67240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_41_41, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_41_82 : arithC (164) 41 82 = 1 / 268960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_41_82, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_82_1 : arithC (164) 82 1 = 1 / 6560 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_82_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_82_2 : arithC (164) 82 2 = 1 / 13120 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_82_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_82_41 : arithC (164) 82 41 = 1 / 268960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_82_41, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]
theorem arithC_hundredsixtyfour_82_82 : arithC (164) 82 82 = 1 / 537920 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtyfour_82_82, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtyfour_41, oddPart114_hundredsixtyfour_82, totient_two_val, totient_four_val, totient114_hundredsixtyfour_82, totient114_hundredsixtyfour_164]

theorem deltaSumOver_hundredsixtyfour_2_41 : deltaSumOver (164) {2, 41} = 33539 / 107584 := by
  have hpow : ({2, 41} : Finset ℕ).powerset = {∅, {2}, {41}, {2, 41}} := by decide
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
  norm_num [arithC_hundredsixtyfour_1_1, arithC_hundredsixtyfour_1_2, arithC_hundredsixtyfour_1_41, arithC_hundredsixtyfour_1_82, arithC_hundredsixtyfour_2_1, arithC_hundredsixtyfour_2_2, arithC_hundredsixtyfour_2_41, arithC_hundredsixtyfour_2_82, arithC_hundredsixtyfour_41_1, arithC_hundredsixtyfour_41_2, arithC_hundredsixtyfour_41_41, arithC_hundredsixtyfour_41_82, arithC_hundredsixtyfour_82_1, arithC_hundredsixtyfour_82_2, arithC_hundredsixtyfour_82_41, arithC_hundredsixtyfour_82_82]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredsixtyfour_eq : primeSetUpTo 164 = insert 3 (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))))))))))))) := by decide

set_option maxRecDepth 8192 in
/-- The base sum at `k = 164`, `yB = 164`: exact value `13226168816393209232414715417661592614388542779759491423082417574017909986755654819053316407112676497889169128267837973712844648265557796248726453 / 71753585601138533682967031890372048099910386530159507837776522682417755761192812388656650930346261480861474181053699956662199248119398400000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredsixtyfour_primeSetUpTo_164 :
    deltaSumOver (164) (primeSetUpTo 164) = 13226168816393209232414715417661592614388542779759491423082417574017909986755654819053316407112676497889169128267837973712844648265557796248726453 / 71753585601138533682967031890372048099910386530159507837776522682417755761192812388656650930346261480861474181053699956662199248119398400000000000 := by
  have hP114_hundredsixtyfour_3 : ∀ q' ∈ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_3 : (3 : ℕ) ∉ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_3 : D2InvAtPrime (164 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_5 : D2InvAtPrime (164 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_7 : D2InvAtPrime (164 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_11 : D2InvAtPrime (164 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_13 : D2InvAtPrime (164 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_17 : D2InvAtPrime (164 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_19 : D2InvAtPrime (164 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_23 : D2InvAtPrime (164 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_29 : D2InvAtPrime (164 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_31 : ∀ q' ∈ (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_31 : (31 : ℕ) ∉ (insert 37 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_31 : D2InvAtPrime (164 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_37 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_37 : (37 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_37 : D2InvAtPrime (164 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_43 : D2InvAtPrime (164 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_47 : D2InvAtPrime (164 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_53 : D2InvAtPrime (164 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_59 : D2InvAtPrime (164 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_61 : D2InvAtPrime (164 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_67 : D2InvAtPrime (164 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_71 : D2InvAtPrime (164 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_73 : D2InvAtPrime (164 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_79 : D2InvAtPrime (164 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_83 : D2InvAtPrime (164 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_89 : D2InvAtPrime (164 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_97 : D2InvAtPrime (164 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_101 : D2InvAtPrime (164 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_103 : D2InvAtPrime (164 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_107 : D2InvAtPrime (164 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_109 : D2InvAtPrime (164 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_113 : D2InvAtPrime (164 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_127 : D2InvAtPrime (164 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_131 : D2InvAtPrime (164 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41}))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_137 : D2InvAtPrime (164 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_139 : ∀ q' ∈ (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_139 : (139 : ℕ) ∉ (insert 149 (insert 151 (insert 157 (insert 163 ({2, 41})))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_139 : D2InvAtPrime (164 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_149 : ∀ q' ∈ (insert 151 (insert 157 (insert 163 ({2, 41}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_149 : (149 : ℕ) ∉ (insert 151 (insert 157 (insert 163 ({2, 41}))) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_149 : D2InvAtPrime (164 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_151 : ∀ q' ∈ (insert 157 (insert 163 ({2, 41})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_151 : (151 : ℕ) ∉ (insert 157 (insert 163 ({2, 41})) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_151 : D2InvAtPrime (164 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_157 : ∀ q' ∈ (insert 163 ({2, 41}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_157 : (157 : ℕ) ∉ (insert 163 ({2, 41}) : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_157 : D2InvAtPrime (164 : ℤ) 157 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtyfour_163 : ∀ q' ∈ ({2, 41} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm114_hundredsixtyfour_163 : (163 : ℕ) ∉ ({2, 41} : Finset ℕ) := by decide
  have hD2114_hundredsixtyfour_163 : D2InvAtPrime (164 : ℤ) 163 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredsixtyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm114_hundredsixtyfour_3 hP114_hundredsixtyfour_3 hD2114_hundredsixtyfour_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm114_hundredsixtyfour_5 hP114_hundredsixtyfour_5 hD2114_hundredsixtyfour_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm114_hundredsixtyfour_7 hP114_hundredsixtyfour_7 hD2114_hundredsixtyfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm114_hundredsixtyfour_11 hP114_hundredsixtyfour_11 hD2114_hundredsixtyfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm114_hundredsixtyfour_13 hP114_hundredsixtyfour_13 hD2114_hundredsixtyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm114_hundredsixtyfour_17 hP114_hundredsixtyfour_17 hD2114_hundredsixtyfour_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm114_hundredsixtyfour_19 hP114_hundredsixtyfour_19 hD2114_hundredsixtyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm114_hundredsixtyfour_23 hP114_hundredsixtyfour_23 hD2114_hundredsixtyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm114_hundredsixtyfour_29 hP114_hundredsixtyfour_29 hD2114_hundredsixtyfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm114_hundredsixtyfour_31 hP114_hundredsixtyfour_31 hD2114_hundredsixtyfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm114_hundredsixtyfour_37 hP114_hundredsixtyfour_37 hD2114_hundredsixtyfour_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm114_hundredsixtyfour_43 hP114_hundredsixtyfour_43 hD2114_hundredsixtyfour_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm114_hundredsixtyfour_47 hP114_hundredsixtyfour_47 hD2114_hundredsixtyfour_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm114_hundredsixtyfour_53 hP114_hundredsixtyfour_53 hD2114_hundredsixtyfour_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm114_hundredsixtyfour_59 hP114_hundredsixtyfour_59 hD2114_hundredsixtyfour_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm114_hundredsixtyfour_61 hP114_hundredsixtyfour_61 hD2114_hundredsixtyfour_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm114_hundredsixtyfour_67 hP114_hundredsixtyfour_67 hD2114_hundredsixtyfour_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm114_hundredsixtyfour_71 hP114_hundredsixtyfour_71 hD2114_hundredsixtyfour_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm114_hundredsixtyfour_73 hP114_hundredsixtyfour_73 hD2114_hundredsixtyfour_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm114_hundredsixtyfour_79 hP114_hundredsixtyfour_79 hD2114_hundredsixtyfour_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm114_hundredsixtyfour_83 hP114_hundredsixtyfour_83 hD2114_hundredsixtyfour_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm114_hundredsixtyfour_89 hP114_hundredsixtyfour_89 hD2114_hundredsixtyfour_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm114_hundredsixtyfour_97 hP114_hundredsixtyfour_97 hD2114_hundredsixtyfour_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm114_hundredsixtyfour_101 hP114_hundredsixtyfour_101 hD2114_hundredsixtyfour_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm114_hundredsixtyfour_103 hP114_hundredsixtyfour_103 hD2114_hundredsixtyfour_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm114_hundredsixtyfour_107 hP114_hundredsixtyfour_107 hD2114_hundredsixtyfour_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm114_hundredsixtyfour_109 hP114_hundredsixtyfour_109 hD2114_hundredsixtyfour_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm114_hundredsixtyfour_113 hP114_hundredsixtyfour_113 hD2114_hundredsixtyfour_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm114_hundredsixtyfour_127 hP114_hundredsixtyfour_127 hD2114_hundredsixtyfour_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm114_hundredsixtyfour_131 hP114_hundredsixtyfour_131 hD2114_hundredsixtyfour_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm114_hundredsixtyfour_137 hP114_hundredsixtyfour_137 hD2114_hundredsixtyfour_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm114_hundredsixtyfour_139 hP114_hundredsixtyfour_139 hD2114_hundredsixtyfour_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm114_hundredsixtyfour_149 hP114_hundredsixtyfour_149 hD2114_hundredsixtyfour_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm114_hundredsixtyfour_151 hP114_hundredsixtyfour_151 hD2114_hundredsixtyfour_151, deltaSumOver_insert_prime (by norm_num : Nat.Prime 157) (by norm_num) hnm114_hundredsixtyfour_157 hP114_hundredsixtyfour_157 hD2114_hundredsixtyfour_157, deltaSumOver_insert_prime (by norm_num : Nat.Prime 163) (by norm_num) hnm114_hundredsixtyfour_163 hP114_hundredsixtyfour_163 hD2114_hundredsixtyfour_163, deltaSumOver_hundredsixtyfour_2_41]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 164`** (`yB = 164`, value `13226168816393209232414715417661592614388542779759491423082417574017909986755654819053316407112676497889169128267837973712844648265557796248726453 / 71753585601138533682967031890372048099910386530159507837776522682417755761192812388656650930346261480861474181053699956662199248119398400000000000` > 0). -/
theorem deltaBasePosFour_hundredsixtyfour : DeltaBasePosFour (164 : ℤ) := by
  refine ⟨164, by norm_num, ?_⟩
  rw [deltaSumOver_hundredsixtyfour_primeSetUpTo_164]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 41 (164 : ℚ) = 1`, witness prime `41` for `HrAll`. -/
theorem padicValRat_41_hundredsixtyfour : padicValRat 41 (164 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have h2 : padicValRat 41 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 41)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (41 ∣ 2) by norm_num)]
  have hrval : padicValRat 41 (41 : ℚ) = 1 := by
    have h := padicValRat.self (p := 41) (by norm_num : (1 : ℕ) < 41)
    simpa using h
  rw [show (164 : ℚ) = (2 ^ 2) * 41 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 164` discharged** (witness prime 41, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredsixtyfour : HrAll (164 : ℤ) :=
  HrAll_of_val_mem ⟨41, by norm_num, by norm_num, Or.inl padicValRat_41_hundredsixtyfour⟩

/-- **Master-route corollary at `k = 164`: `(A 164).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 164`, `AbcConjecture`, and `HTADFour 164`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredsixtyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (164 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (164 : ℤ)) :
    (A (164 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨82, by norm_num⟩ hrAll_hundredsixtyfour deltaBasePosFour_hundredsixtyfour hU habc hhtad

/-! ## k = 166 (witness prime 83, base primes {2, 83}) -/

theorem squarefree114_hundredsixtysix_nat_166 : Squarefree (166 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 166 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 13 := by
    by_contra h
    have hb : 13 ≤ x := by omega
    have hbb : 13 * 13 ≤ x * x := Nat.mul_le_mul hb hb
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
  · norm_num at hx
  · norm_num at hx

theorem sqfInt114_hundredsixtysix_base_83 : sqfInt (83 : ℤ) = 83 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 83).squarefree)
theorem sqfInt114_hundredsixtysix_base_166 : sqfInt (166 : ℤ) = 166 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree114_hundredsixtysix_nat_166)

theorem sqfInt114_hundredsixtysix_self : sqfInt (166 : ℤ) = 166 := sqfInt114_hundredsixtysix_base_166
theorem sqfInt114_hundredsixtysix_four : sqfInt (664 : ℤ) = 166 := by
  rw [show (664 : ℤ) = (166 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt114_hundredsixtysix_self]
theorem sqfInt114_hundredsixtysix_166 : sqfInt (166 : ℤ) = 166 := sqfInt114_hundredsixtysix_base_166
theorem sqfInt114_hundredsixtysix_neg_166 : sqfInt (-166 : ℤ) = -166 := by
  rw [show (-166 : ℤ) = -(166 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixtysix_166]
theorem sqfInt114_hundredsixtysix_332 : sqfInt (332 : ℤ) = 83 := by
  rw [show (332 : ℤ) = (83 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixtysix_base_83]
theorem sqfInt114_hundredsixtysix_neg_332 : sqfInt (-332 : ℤ) = -83 := by
  rw [show (-332 : ℤ) = -(332 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixtysix_332]
theorem sqfInt114_hundredsixtysix_1605453488448227544009801728 : sqfInt (1605453488448227544009801728 : ℤ) = 83 := by
  rw [show (1605453488448227544009801728 : ℤ) = (83 : ℤ) * (4398046511104 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixtysix_base_83]
theorem sqfInt114_hundredsixtysix_neg_1605453488448227544009801728 : sqfInt (-1605453488448227544009801728 : ℤ) = -83 := by
  rw [show (-1605453488448227544009801728 : ℤ) = -(1605453488448227544009801728 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixtysix_1605453488448227544009801728]
theorem sqfInt114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : sqfInt (18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : ℤ) = 166 := by
  rw [show (18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : ℤ) = (166 : ℤ) * (10578683154697725682055577647915232308753482664645451966071596688381728342417800065519190016 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixtysix_base_166]
theorem sqfInt114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : sqfInt (-18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : ℤ) = -166 := by
  rw [show (-18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : ℤ) = -(18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496]
theorem sqfInt114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : sqfInt (37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : ℤ) = 83 := by
  rw [show (37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : ℤ) = (83 : ℤ) * (21157366309395451364111155295830464617506965329290903932143193376763456684835600131038380032 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredsixtysix_base_83]
theorem sqfInt114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : sqfInt (-37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : ℤ) = -83 := by
  rw [show (-37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : ℤ) = -(37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992]

theorem disc114_hundredsixtysix_166 : (quadDisc (sqfInt (166 : ℤ))).natAbs = 664 := by
  rw [sqfInt114_hundredsixtysix_166]; norm_num [quadDisc]
theorem disc114_hundredsixtysix_332 : (quadDisc (sqfInt (332 : ℤ))).natAbs = 332 := by
  rw [sqfInt114_hundredsixtysix_332]; norm_num [quadDisc]
theorem disc114_hundredsixtysix_1605453488448227544009801728 : (quadDisc (sqfInt (1605453488448227544009801728 : ℤ))).natAbs = 332 := by
  rw [sqfInt114_hundredsixtysix_1605453488448227544009801728]; norm_num [quadDisc]
theorem disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : (quadDisc (sqfInt (18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : ℤ))).natAbs = 664 := by
  rw [sqfInt114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496]; norm_num [quadDisc]
theorem disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : (quadDisc (sqfInt (37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : ℤ))).natAbs = 332 := by
  rw [sqfInt114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992]; norm_num [quadDisc]
theorem disc114_hundredsixtysix_neg_166 : (quadDisc (sqfInt (-166 : ℤ))).natAbs = 664 := by
  rw [sqfInt114_hundredsixtysix_neg_166]; norm_num [quadDisc]
theorem disc114_hundredsixtysix_neg_332 : (quadDisc (sqfInt (-332 : ℤ))).natAbs = 83 := by
  rw [sqfInt114_hundredsixtysix_neg_332]; norm_num [quadDisc]
theorem disc114_hundredsixtysix_neg_1605453488448227544009801728 : (quadDisc (sqfInt (-1605453488448227544009801728 : ℤ))).natAbs = 83 := by
  rw [sqfInt114_hundredsixtysix_neg_1605453488448227544009801728]; norm_num [quadDisc]
theorem disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : (quadDisc (sqfInt (-18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496 : ℤ))).natAbs = 664 := by
  rw [sqfInt114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496]; norm_num [quadDisc]
theorem disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : (quadDisc (sqfInt (-37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992 : ℤ))).natAbs = 83 := by
  rw [sqfInt114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992]; norm_num [quadDisc]

theorem not_quarticArith114_hundredsixtysix (l : ℕ) : ¬ quarticArith l (166 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_hundredsixtysix_self] at h <;> norm_num at h
theorem not_quarticArith114_hundredsixtysix_four (l : ℕ) : ¬ quarticArith l (664 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_hundredsixtysix_four] at h <;> norm_num at h

theorem factorization114_hundredsixtysix_83 : (83 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization114_hundredsixtysix_166 : (166 : ℕ).factorization 2 = 1 := by
  rw [show (166 : ℕ) = 2 * 83 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 83) by norm_num)]
theorem factorization114_hundredsixtysix_332 : (332 : ℕ).factorization 2 = 2 := by
  rw [show (332 : ℕ) = 2 ^ 2 * 83 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 83) by norm_num)]

theorem multiplicity114_hundredsixtysix_166 : multiplicity 2 (166 : ℕ) = 1 := by
  rw [← Nat.factorization_def 166 Nat.prime_two]; exact factorization114_hundredsixtysix_166
theorem multiplicity114_hundredsixtysix_332 : multiplicity 2 (332 : ℕ) = 2 := by
  rw [← Nat.factorization_def 332 Nat.prime_two]; exact factorization114_hundredsixtysix_332

theorem oddPart114_hundredsixtysix_83 : oddPartN 83 = 83 := by
  unfold oddPartN; rw [factorization114_hundredsixtysix_83]; norm_num
theorem oddPart114_hundredsixtysix_166 : oddPartN 166 = 83 := by
  unfold oddPartN; rw [factorization114_hundredsixtysix_166]; norm_num
theorem totient114_hundredsixtysix_166 : (166 : ℕ).totient = 82 := by decide
set_option maxRecDepth 8192 in
theorem totient114_hundredsixtysix_332 : (332 : ℕ).totient = 164 := by decide

theorem d2arith_hundredsixtysix_1_1 : d2arith 1 1 (166) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_1_2 : d2arith 1 2 (166) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_1_83 : d2arith 1 83 (166) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_1_166 : d2arith 1 166 (166) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_2_1 : d2arith 2 1 (166) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_2_2 : d2arith 2 2 (166) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_2_83 : d2arith 2 83 (166) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_2_166 : d2arith 2 166 (166) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_83_1 : d2arith 83 1 (166) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_83_2 : d2arith 83 2 (166) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_83_83 : d2arith 83 83 (166) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_83_166 : d2arith 83 166 (166) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_166_1 : d2arith 166 1 (166) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_166_2 : d2arith 166 2 (166) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_166_83 : d2arith 166 83 (166) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixtysix_166_166 : d2arith 166 166 (166) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredsixtysix_166, disc114_hundredsixtysix_332, disc114_hundredsixtysix_1605453488448227544009801728, disc114_hundredsixtysix_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, disc114_hundredsixtysix_neg_166, disc114_hundredsixtysix_neg_332, disc114_hundredsixtysix_neg_1605453488448227544009801728, disc114_hundredsixtysix_neg_18576817189722580642003146093254004223956177661092271404291661387359586176236794495565686850167721030663622649973479988998030567499734596676623491231260840149031664746220818550537322496, disc114_hundredsixtysix_neg_37153634379445161284006292186508008447912355322184542808583322774719172352473588991131373700335442061327245299946959977996061134999469193353246982462521680298063329492441637101074644992, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredsixtysix_166, multiplicity114_hundredsixtysix_332, not_quarticArith114_hundredsixtysix, not_quarticArith114_hundredsixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredsixtysix_1_1 : arithC (166) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_1_2 : arithC (166) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_1_83 : arithC (166) 1 83 = 1 / 13612 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_1_83, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_1_166 : arithC (166) 1 166 = 1 / 54448 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_1_166, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_2_1 : arithC (166) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_2_2 : arithC (166) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_2_83 : arithC (166) 2 83 = 1 / 27224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_2_83, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_2_166 : arithC (166) 2 166 = 1 / 54448 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_2_166, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_83_1 : arithC (166) 83 1 = 1 / 13612 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_83_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_83_2 : arithC (166) 83 2 = 1 / 54448 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_83_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_83_83 : arithC (166) 83 83 = 1 / 1129796 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_83_83, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_83_166 : arithC (166) 83 166 = 1 / 4519184 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_83_166, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_166_1 : arithC (166) 166 1 = 1 / 27224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_166_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_166_2 : arithC (166) 166 2 = 1 / 54448 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_166_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_166_83 : arithC (166) 166 83 = 1 / 2259592 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_166_83, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]
theorem arithC_hundredsixtysix_166_166 : arithC (166) 166 166 = 1 / 4519184 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixtysix_166_166, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredsixtysix_83, oddPart114_hundredsixtysix_166, totient_two_val, totient_four_val, totient114_hundredsixtysix_166, totient114_hundredsixtysix_332]

theorem deltaSumOver_hundredsixtysix_2_83 : deltaSumOver (166) {2, 83} = 1411915 / 4519184 := by
  have hpow : ({2, 83} : Finset ℕ).powerset = {∅, {2}, {83}, {2, 83}} := by decide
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
  norm_num [arithC_hundredsixtysix_1_1, arithC_hundredsixtysix_1_2, arithC_hundredsixtysix_1_83, arithC_hundredsixtysix_1_166, arithC_hundredsixtysix_2_1, arithC_hundredsixtysix_2_2, arithC_hundredsixtysix_2_83, arithC_hundredsixtysix_2_166, arithC_hundredsixtysix_83_1, arithC_hundredsixtysix_83_2, arithC_hundredsixtysix_83_83, arithC_hundredsixtysix_83_166, arithC_hundredsixtysix_166_1, arithC_hundredsixtysix_166_2, arithC_hundredsixtysix_166_83, arithC_hundredsixtysix_166_166]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredsixtysix_eq : primeSetUpTo 166 = insert 3 (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))))))))))))) := by decide

set_option maxRecDepth 8192 in
/-- The base sum at `k = 166`, `yB = 166`: exact value `145672052562069385362748573842398340950655793890324331639375889667824667076702877210738855774042433793080519287613177748543361807816670376502035273 / 789289441612523870512637350794092529099014251831754586215541749506595313373120936275223160233808876289476215991590699523284191729313382400000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredsixtysix_primeSetUpTo_166 :
    deltaSumOver (166) (primeSetUpTo 166) = 145672052562069385362748573842398340950655793890324331639375889667824667076702877210738855774042433793080519287613177748543361807816670376502035273 / 789289441612523870512637350794092529099014251831754586215541749506595313373120936275223160233808876289476215991590699523284191729313382400000000000 := by
  have hP114_hundredsixtysix_3 : ∀ q' ∈ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_3 : (3 : ℕ) ∉ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_3 : D2InvAtPrime (166 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_5 : D2InvAtPrime (166 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_7 : D2InvAtPrime (166 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_11 : D2InvAtPrime (166 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_13 : D2InvAtPrime (166 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_17 : D2InvAtPrime (166 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_19 : D2InvAtPrime (166 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_23 : D2InvAtPrime (166 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_29 : D2InvAtPrime (166 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_31 : D2InvAtPrime (166 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_37 : D2InvAtPrime (166 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_41 : D2InvAtPrime (166 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_43 : D2InvAtPrime (166 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_47 : D2InvAtPrime (166 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_53 : D2InvAtPrime (166 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_59 : D2InvAtPrime (166 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_61 : D2InvAtPrime (166 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_67 : D2InvAtPrime (166 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_71 : D2InvAtPrime (166 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_73 : ∀ q' ∈ (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_73 : (73 : ℕ) ∉ (insert 79 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_73 : D2InvAtPrime (166 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_79 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_79 : (79 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_79 : D2InvAtPrime (166 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_89 : D2InvAtPrime (166 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_97 : D2InvAtPrime (166 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_101 : D2InvAtPrime (166 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_103 : D2InvAtPrime (166 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_107 : D2InvAtPrime (166 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_109 : D2InvAtPrime (166 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_113 : D2InvAtPrime (166 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_127 : D2InvAtPrime (166 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_131 : D2InvAtPrime (166 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83}))))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_137 : D2InvAtPrime (166 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_139 : ∀ q' ∈ (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_139 : (139 : ℕ) ∉ (insert 149 (insert 151 (insert 157 (insert 163 ({2, 83})))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_139 : D2InvAtPrime (166 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_149 : ∀ q' ∈ (insert 151 (insert 157 (insert 163 ({2, 83}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_149 : (149 : ℕ) ∉ (insert 151 (insert 157 (insert 163 ({2, 83}))) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_149 : D2InvAtPrime (166 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_151 : ∀ q' ∈ (insert 157 (insert 163 ({2, 83})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_151 : (151 : ℕ) ∉ (insert 157 (insert 163 ({2, 83})) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_151 : D2InvAtPrime (166 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_157 : ∀ q' ∈ (insert 163 ({2, 83}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_157 : (157 : ℕ) ∉ (insert 163 ({2, 83}) : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_157 : D2InvAtPrime (166 : ℤ) 157 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredsixtysix_163 : ∀ q' ∈ ({2, 83} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm114_hundredsixtysix_163 : (163 : ℕ) ∉ ({2, 83} : Finset ℕ) := by decide
  have hD2114_hundredsixtysix_163 : D2InvAtPrime (166 : ℤ) 163 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredsixtysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm114_hundredsixtysix_3 hP114_hundredsixtysix_3 hD2114_hundredsixtysix_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm114_hundredsixtysix_5 hP114_hundredsixtysix_5 hD2114_hundredsixtysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm114_hundredsixtysix_7 hP114_hundredsixtysix_7 hD2114_hundredsixtysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm114_hundredsixtysix_11 hP114_hundredsixtysix_11 hD2114_hundredsixtysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm114_hundredsixtysix_13 hP114_hundredsixtysix_13 hD2114_hundredsixtysix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm114_hundredsixtysix_17 hP114_hundredsixtysix_17 hD2114_hundredsixtysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm114_hundredsixtysix_19 hP114_hundredsixtysix_19 hD2114_hundredsixtysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm114_hundredsixtysix_23 hP114_hundredsixtysix_23 hD2114_hundredsixtysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm114_hundredsixtysix_29 hP114_hundredsixtysix_29 hD2114_hundredsixtysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm114_hundredsixtysix_31 hP114_hundredsixtysix_31 hD2114_hundredsixtysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm114_hundredsixtysix_37 hP114_hundredsixtysix_37 hD2114_hundredsixtysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm114_hundredsixtysix_41 hP114_hundredsixtysix_41 hD2114_hundredsixtysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm114_hundredsixtysix_43 hP114_hundredsixtysix_43 hD2114_hundredsixtysix_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm114_hundredsixtysix_47 hP114_hundredsixtysix_47 hD2114_hundredsixtysix_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm114_hundredsixtysix_53 hP114_hundredsixtysix_53 hD2114_hundredsixtysix_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm114_hundredsixtysix_59 hP114_hundredsixtysix_59 hD2114_hundredsixtysix_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm114_hundredsixtysix_61 hP114_hundredsixtysix_61 hD2114_hundredsixtysix_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm114_hundredsixtysix_67 hP114_hundredsixtysix_67 hD2114_hundredsixtysix_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm114_hundredsixtysix_71 hP114_hundredsixtysix_71 hD2114_hundredsixtysix_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm114_hundredsixtysix_73 hP114_hundredsixtysix_73 hD2114_hundredsixtysix_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm114_hundredsixtysix_79 hP114_hundredsixtysix_79 hD2114_hundredsixtysix_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm114_hundredsixtysix_89 hP114_hundredsixtysix_89 hD2114_hundredsixtysix_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm114_hundredsixtysix_97 hP114_hundredsixtysix_97 hD2114_hundredsixtysix_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm114_hundredsixtysix_101 hP114_hundredsixtysix_101 hD2114_hundredsixtysix_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm114_hundredsixtysix_103 hP114_hundredsixtysix_103 hD2114_hundredsixtysix_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm114_hundredsixtysix_107 hP114_hundredsixtysix_107 hD2114_hundredsixtysix_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm114_hundredsixtysix_109 hP114_hundredsixtysix_109 hD2114_hundredsixtysix_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm114_hundredsixtysix_113 hP114_hundredsixtysix_113 hD2114_hundredsixtysix_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm114_hundredsixtysix_127 hP114_hundredsixtysix_127 hD2114_hundredsixtysix_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm114_hundredsixtysix_131 hP114_hundredsixtysix_131 hD2114_hundredsixtysix_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm114_hundredsixtysix_137 hP114_hundredsixtysix_137 hD2114_hundredsixtysix_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm114_hundredsixtysix_139 hP114_hundredsixtysix_139 hD2114_hundredsixtysix_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm114_hundredsixtysix_149 hP114_hundredsixtysix_149 hD2114_hundredsixtysix_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm114_hundredsixtysix_151 hP114_hundredsixtysix_151 hD2114_hundredsixtysix_151, deltaSumOver_insert_prime (by norm_num : Nat.Prime 157) (by norm_num) hnm114_hundredsixtysix_157 hP114_hundredsixtysix_157 hD2114_hundredsixtysix_157, deltaSumOver_insert_prime (by norm_num : Nat.Prime 163) (by norm_num) hnm114_hundredsixtysix_163 hP114_hundredsixtysix_163 hD2114_hundredsixtysix_163, deltaSumOver_hundredsixtysix_2_83]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 166`** (`yB = 166`, value `145672052562069385362748573842398340950655793890324331639375889667824667076702877210738855774042433793080519287613177748543361807816670376502035273 / 789289441612523870512637350794092529099014251831754586215541749506595313373120936275223160233808876289476215991590699523284191729313382400000000000` > 0). -/
theorem deltaBasePosFour_hundredsixtysix : DeltaBasePosFour (166 : ℤ) := by
  refine ⟨166, by norm_num, ?_⟩
  rw [deltaSumOver_hundredsixtysix_primeSetUpTo_166]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 83 (166 : ℚ) = 1`, witness prime `83` for `HrAll`. -/
theorem padicValRat_83_hundredsixtysix : padicValRat 83 (166 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  have h2 : padicValRat 83 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 83)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (83 ∣ 2) by norm_num)]
  have hrval : padicValRat 83 (83 : ℚ) = 1 := by
    have h := padicValRat.self (p := 83) (by norm_num : (1 : ℕ) < 83)
    simpa using h
  rw [show (166 : ℚ) = 2 * 83 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 166` discharged** (witness prime 83, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredsixtysix : HrAll (166 : ℤ) :=
  HrAll_of_val_mem ⟨83, by norm_num, by norm_num, Or.inl padicValRat_83_hundredsixtysix⟩

/-- **Master-route corollary at `k = 166`: `(A 166).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 166`, `AbcConjecture`, and `HTADFour 166`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredsixtysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (166 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (166 : ℤ)) :
    (A (166 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨83, by norm_num⟩ hrAll_hundredsixtysix deltaBasePosFour_hundredsixtysix hU habc hhtad

/-! ## k = -58 (witness prime 29, base primes {2, 29}) -/

theorem squarefree114_neg_fiftyeight_nat_58 : Squarefree (58 : ℕ) := by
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

theorem sqfInt114_neg_fiftyeight_base_29 : sqfInt (29 : ℤ) = 29 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 29).squarefree)
theorem sqfInt114_neg_fiftyeight_base_58 : sqfInt (58 : ℤ) = 58 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree114_neg_fiftyeight_nat_58)

theorem sqfInt114_neg_fiftyeight_self : sqfInt (-58 : ℤ) = -58 := by
  rw [show (-58 : ℤ) = -(58 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_neg_fiftyeight_base_58]
theorem sqfInt114_neg_fiftyeight_four : sqfInt (-232 : ℤ) = -58 := by
  rw [show (-232 : ℤ) = (-58 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt114_neg_fiftyeight_self]
theorem sqfInt114_neg_fiftyeight_58 : sqfInt (58 : ℤ) = 58 := sqfInt114_neg_fiftyeight_base_58
theorem sqfInt114_neg_fiftyeight_neg_58 : sqfInt (-58 : ℤ) = -58 := by
  rw [show (-58 : ℤ) = -(58 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_neg_fiftyeight_58]
theorem sqfInt114_neg_fiftyeight_116 : sqfInt (116 : ℤ) = 29 := by
  rw [show (116 : ℤ) = (29 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_neg_fiftyeight_base_29]
theorem sqfInt114_neg_fiftyeight_neg_116 : sqfInt (-116 : ℤ) = -29 := by
  rw [show (-116 : ℤ) = -(116 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_neg_fiftyeight_116]
theorem sqfInt114_neg_fiftyeight_31138512896 : sqfInt (31138512896 : ℤ) = 29 := by
  rw [show (31138512896 : ℤ) = (29 : ℤ) * (32768 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_neg_fiftyeight_base_29]
theorem sqfInt114_neg_fiftyeight_neg_31138512896 : sqfInt (-31138512896 : ℤ) = -29 := by
  rw [show (-31138512896 : ℤ) = -(31138512896 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_neg_fiftyeight_31138512896]
theorem sqfInt114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728 : sqfInt (1378516006777431104836763434029972462511887354953728 : ℤ) = 58 := by
  rw [show (1378516006777431104836763434029972462511887354953728 : ℤ) = (58 : ℤ) * (4875194084160298409672704 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_neg_fiftyeight_base_58]
theorem sqfInt114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728 : sqfInt (-1378516006777431104836763434029972462511887354953728 : ℤ) = -58 := by
  rw [show (-1378516006777431104836763434029972462511887354953728 : ℤ) = -(1378516006777431104836763434029972462511887354953728 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728]
theorem sqfInt114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456 : sqfInt (2757032013554862209673526868059944925023774709907456 : ℤ) = 29 := by
  rw [show (2757032013554862209673526868059944925023774709907456 : ℤ) = (29 : ℤ) * (9750388168320596819345408 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_neg_fiftyeight_base_29]
theorem sqfInt114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456 : sqfInt (-2757032013554862209673526868059944925023774709907456 : ℤ) = -29 := by
  rw [show (-2757032013554862209673526868059944925023774709907456 : ℤ) = -(2757032013554862209673526868059944925023774709907456 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456]

theorem disc114_neg_fiftyeight_58 : (quadDisc (sqfInt (58 : ℤ))).natAbs = 232 := by
  rw [sqfInt114_neg_fiftyeight_58]; norm_num [quadDisc]
theorem disc114_neg_fiftyeight_116 : (quadDisc (sqfInt (116 : ℤ))).natAbs = 29 := by
  rw [sqfInt114_neg_fiftyeight_116]; norm_num [quadDisc]
theorem disc114_neg_fiftyeight_31138512896 : (quadDisc (sqfInt (31138512896 : ℤ))).natAbs = 29 := by
  rw [sqfInt114_neg_fiftyeight_31138512896]; norm_num [quadDisc]
theorem disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728 : (quadDisc (sqfInt (1378516006777431104836763434029972462511887354953728 : ℤ))).natAbs = 232 := by
  rw [sqfInt114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728]; norm_num [quadDisc]
theorem disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456 : (quadDisc (sqfInt (2757032013554862209673526868059944925023774709907456 : ℤ))).natAbs = 29 := by
  rw [sqfInt114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456]; norm_num [quadDisc]
theorem disc114_neg_fiftyeight_neg_58 : (quadDisc (sqfInt (-58 : ℤ))).natAbs = 232 := by
  rw [sqfInt114_neg_fiftyeight_neg_58]; norm_num [quadDisc]
theorem disc114_neg_fiftyeight_neg_116 : (quadDisc (sqfInt (-116 : ℤ))).natAbs = 116 := by
  rw [sqfInt114_neg_fiftyeight_neg_116]; norm_num [quadDisc]
theorem disc114_neg_fiftyeight_neg_31138512896 : (quadDisc (sqfInt (-31138512896 : ℤ))).natAbs = 116 := by
  rw [sqfInt114_neg_fiftyeight_neg_31138512896]; norm_num [quadDisc]
theorem disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728 : (quadDisc (sqfInt (-1378516006777431104836763434029972462511887354953728 : ℤ))).natAbs = 232 := by
  rw [sqfInt114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728]; norm_num [quadDisc]
theorem disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456 : (quadDisc (sqfInt (-2757032013554862209673526868059944925023774709907456 : ℤ))).natAbs = 116 := by
  rw [sqfInt114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456]; norm_num [quadDisc]

theorem not_quarticArith114_neg_fiftyeight (l : ℕ) : ¬ quarticArith l (-58 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_neg_fiftyeight_self] at h <;> norm_num at h
theorem not_quarticArith114_neg_fiftyeight_four (l : ℕ) : ¬ quarticArith l (-232 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_neg_fiftyeight_four] at h <;> norm_num at h

theorem factorization114_neg_fiftyeight_29 : (29 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization114_neg_fiftyeight_58 : (58 : ℕ).factorization 2 = 1 := by
  rw [show (58 : ℕ) = 2 * 29 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 29) by norm_num)]
theorem factorization114_neg_fiftyeight_116 : (116 : ℕ).factorization 2 = 2 := by
  rw [show (116 : ℕ) = 2 ^ 2 * 29 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 29) by norm_num)]

theorem multiplicity114_neg_fiftyeight_58 : multiplicity 2 (58 : ℕ) = 1 := by
  rw [← Nat.factorization_def 58 Nat.prime_two]; exact factorization114_neg_fiftyeight_58
theorem multiplicity114_neg_fiftyeight_116 : multiplicity 2 (116 : ℕ) = 2 := by
  rw [← Nat.factorization_def 116 Nat.prime_two]; exact factorization114_neg_fiftyeight_116

theorem oddPart114_neg_fiftyeight_29 : oddPartN 29 = 29 := by
  unfold oddPartN; rw [factorization114_neg_fiftyeight_29]; norm_num
theorem oddPart114_neg_fiftyeight_58 : oddPartN 58 = 29 := by
  unfold oddPartN; rw [factorization114_neg_fiftyeight_58]; norm_num
theorem totient114_neg_fiftyeight_58 : (58 : ℕ).totient = 28 := by decide
theorem totient114_neg_fiftyeight_116 : (116 : ℕ).totient = 56 := by decide

theorem d2arith_neg_fiftyeight_1_1 : d2arith 1 1 (-58) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_1_2 : d2arith 1 2 (-58) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_1_29 : d2arith 1 29 (-58) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_1_58 : d2arith 1 58 (-58) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_2_1 : d2arith 2 1 (-58) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_2_2 : d2arith 2 2 (-58) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_2_29 : d2arith 2 29 (-58) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_2_58 : d2arith 2 58 (-58) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_29_1 : d2arith 29 1 (-58) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_29_2 : d2arith 29 2 (-58) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_29_29 : d2arith 29 29 (-58) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_29_58 : d2arith 29 58 (-58) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_58_1 : d2arith 58 1 (-58) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_58_2 : d2arith 58 2 (-58) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_58_29 : d2arith 58 29 (-58) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_fiftyeight_58_58 : d2arith 58 58 (-58) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_neg_fiftyeight_58, disc114_neg_fiftyeight_116, disc114_neg_fiftyeight_31138512896, disc114_neg_fiftyeight_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_2757032013554862209673526868059944925023774709907456, disc114_neg_fiftyeight_neg_58, disc114_neg_fiftyeight_neg_116, disc114_neg_fiftyeight_neg_31138512896, disc114_neg_fiftyeight_neg_1378516006777431104836763434029972462511887354953728, disc114_neg_fiftyeight_neg_2757032013554862209673526868059944925023774709907456, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_neg_fiftyeight_58, multiplicity114_neg_fiftyeight_116, not_quarticArith114_neg_fiftyeight, not_quarticArith114_neg_fiftyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_fiftyeight_1_1 : arithC (-58) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_1_2 : arithC (-58) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_1_29 : arithC (-58) 1 29 = 1 / 1624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_1_29, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_1_58 : arithC (-58) 1 58 = 1 / 6496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_1_58, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_2_1 : arithC (-58) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_2_2 : arithC (-58) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_2_29 : arithC (-58) 2 29 = 1 / 3248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_2_29, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_2_58 : arithC (-58) 2 58 = 1 / 6496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_2_58, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_29_1 : arithC (-58) 29 1 = 1 / 1624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_29_1, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_29_2 : arithC (-58) 29 2 = 1 / 6496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_29_2, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_29_29 : arithC (-58) 29 29 = 1 / 47096 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_29_29, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_29_58 : arithC (-58) 29 58 = 1 / 188384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_29_58, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_58_1 : arithC (-58) 58 1 = 1 / 3248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_58_1, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_58_2 : arithC (-58) 58 2 = 1 / 6496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_58_2, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_58_29 : arithC (-58) 58 29 = 1 / 94192 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_58_29, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]
theorem arithC_neg_fiftyeight_58_58 : arithC (-58) 58 58 = 1 / 188384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_fiftyeight_58_58, oddPartN_one_val, oddPartN_two_val, oddPart114_neg_fiftyeight_29, oddPart114_neg_fiftyeight_58, totient_two_val, totient_four_val, totient114_neg_fiftyeight_58, totient114_neg_fiftyeight_116]

theorem deltaSumOver_neg_fiftyeight_2_29 : deltaSumOver (-58) {2, 29} = 14689 / 47096 := by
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
  norm_num [arithC_neg_fiftyeight_1_1, arithC_neg_fiftyeight_1_2, arithC_neg_fiftyeight_1_29, arithC_neg_fiftyeight_1_58, arithC_neg_fiftyeight_2_1, arithC_neg_fiftyeight_2_2, arithC_neg_fiftyeight_2_29, arithC_neg_fiftyeight_2_58, arithC_neg_fiftyeight_29_1, arithC_neg_fiftyeight_29_2, arithC_neg_fiftyeight_29_29, arithC_neg_fiftyeight_29_58, arithC_neg_fiftyeight_58_1, arithC_neg_fiftyeight_58_2, arithC_neg_fiftyeight_58_29, arithC_neg_fiftyeight_58_58]

theorem primeSetUpTo_neg_fiftyeight_eq : primeSetUpTo 58 = insert 3 (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))))))))))))) := by decide

/-- The base sum at `k = -58`, `yB = 58`: exact value `13183831565074628905508359033367405460504010531 / 71039261322402833779623893102879362881945600000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_fiftyeight_primeSetUpTo_58 :
    deltaSumOver (-58) (primeSetUpTo 58) = 13183831565074628905508359033367405460504010531 / 71039261322402833779623893102879362881945600000 := by
  have hP114_neg_fiftyeight_3 : ∀ q' ∈ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_3 : (3 : ℕ) ∉ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29}))))))))))))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_3 : D2InvAtPrime (-58 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))))))))))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_5 : D2InvAtPrime (-58 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29}))))))))))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_7 : D2InvAtPrime (-58 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))))))))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_11 : D2InvAtPrime (-58 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29}))))))))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_13 : D2InvAtPrime (-58 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))))))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_17 : D2InvAtPrime (-58 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_19 : ∀ q' ∈ (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_19 : (19 : ℕ) ∉ (insert 23 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29}))))))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_19 : D2InvAtPrime (-58 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_23 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_23 : (23 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_23 : D2InvAtPrime (-58 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29}))))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_31 : D2InvAtPrime (-58 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 ({2, 29})))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_37 : D2InvAtPrime (-58 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 ({2, 29}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 ({2, 29}))) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_41 : D2InvAtPrime (-58 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_43 : ∀ q' ∈ (insert 47 (insert 53 ({2, 29})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_43 : (43 : ℕ) ∉ (insert 47 (insert 53 ({2, 29})) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_43 : D2InvAtPrime (-58 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_47 : ∀ q' ∈ (insert 53 ({2, 29}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_47 : (47 : ℕ) ∉ (insert 53 ({2, 29}) : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_47 : D2InvAtPrime (-58 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_neg_fiftyeight_53 : ∀ q' ∈ ({2, 29} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm114_neg_fiftyeight_53 : (53 : ℕ) ∉ ({2, 29} : Finset ℕ) := by decide
  have hD2114_neg_fiftyeight_53 : D2InvAtPrime (-58 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_fiftyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm114_neg_fiftyeight_3 hP114_neg_fiftyeight_3 hD2114_neg_fiftyeight_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm114_neg_fiftyeight_5 hP114_neg_fiftyeight_5 hD2114_neg_fiftyeight_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm114_neg_fiftyeight_7 hP114_neg_fiftyeight_7 hD2114_neg_fiftyeight_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm114_neg_fiftyeight_11 hP114_neg_fiftyeight_11 hD2114_neg_fiftyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm114_neg_fiftyeight_13 hP114_neg_fiftyeight_13 hD2114_neg_fiftyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm114_neg_fiftyeight_17 hP114_neg_fiftyeight_17 hD2114_neg_fiftyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm114_neg_fiftyeight_19 hP114_neg_fiftyeight_19 hD2114_neg_fiftyeight_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm114_neg_fiftyeight_23 hP114_neg_fiftyeight_23 hD2114_neg_fiftyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm114_neg_fiftyeight_31 hP114_neg_fiftyeight_31 hD2114_neg_fiftyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm114_neg_fiftyeight_37 hP114_neg_fiftyeight_37 hD2114_neg_fiftyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm114_neg_fiftyeight_41 hP114_neg_fiftyeight_41 hD2114_neg_fiftyeight_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm114_neg_fiftyeight_43 hP114_neg_fiftyeight_43 hD2114_neg_fiftyeight_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm114_neg_fiftyeight_47 hP114_neg_fiftyeight_47 hD2114_neg_fiftyeight_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm114_neg_fiftyeight_53 hP114_neg_fiftyeight_53 hD2114_neg_fiftyeight_53, deltaSumOver_neg_fiftyeight_2_29]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -58`** (`yB = 58`, value `13183831565074628905508359033367405460504010531 / 71039261322402833779623893102879362881945600000` > 0). -/
theorem deltaBasePosFour_neg_fiftyeight : DeltaBasePosFour (-58 : ℤ) := by
  refine ⟨58, by norm_num, ?_⟩
  rw [deltaSumOver_neg_fiftyeight_primeSetUpTo_58]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 29 (-58 : ℚ) = 1`, witness prime `29` for `HrAll`. -/
theorem padicValRat_29_neg_fiftyeight : padicValRat 29 (-58 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have hneg : padicValRat 29 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 29)]
    simp
  have h2 : padicValRat 29 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 29)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (29 ∣ 2) by norm_num)]
  have hrval : padicValRat 29 (29 : ℚ) = 1 := by
    have h := padicValRat.self (p := 29) (by norm_num : (1 : ℕ) < 29)
    simpa using h
  rw [show (-58 : ℚ) = ((-1) * 2) * 29 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), hneg, h2, hrval]
  norm_num

/-- **`HrAll -58` discharged** (witness prime 29, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_fiftyeight : HrAll (-58 : ℤ) :=
  HrAll_of_val_mem ⟨29, by norm_num, by norm_num, Or.inl padicValRat_29_neg_fiftyeight⟩

/-- **Master-route corollary at `k = -58`: `(A -58).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -58`, `AbcConjecture`, and `HTADFour -58`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_fiftyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-58 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-58 : ℤ)) :
    (A (-58 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-29, by norm_num⟩ hrAll_neg_fiftyeight deltaBasePosFour_neg_fiftyeight hU habc hhtad

/-! ## k = 156 (witness prime 13, base primes {2, 3, 13}) -/

theorem squarefree114_hundredfiftysix_nat_39 : Squarefree (39 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 39 := Nat.le_of_dvd (by norm_num) hx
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

theorem squarefree114_hundredfiftysix_nat_78 : Squarefree (78 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 78 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 9 := by
    by_contra h
    have hb : 9 ≤ x := by omega
    have hbb : 9 * 9 ≤ x * x := Nat.mul_le_mul hb hb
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

theorem sqfInt114_hundredfiftysix_base_39 : sqfInt (39 : ℤ) = 39 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree114_hundredfiftysix_nat_39)
theorem sqfInt114_hundredfiftysix_base_78 : sqfInt (78 : ℤ) = 78 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree114_hundredfiftysix_nat_78)

theorem sqfInt114_hundredfiftysix_self : sqfInt (156 : ℤ) = 39 := by
  rw [show (156 : ℤ) = (39 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_39]
theorem sqfInt114_hundredfiftysix_four : sqfInt (624 : ℤ) = 39 := by
  rw [show (624 : ℤ) = (156 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt114_hundredfiftysix_self]
theorem sqfInt114_hundredfiftysix_156 : sqfInt (156 : ℤ) = 39 := by
  rw [show (156 : ℤ) = (39 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_39]
theorem sqfInt114_hundredfiftysix_neg_156 : sqfInt (-156 : ℤ) = -39 := by
  rw [show (-156 : ℤ) = -(156 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_156]
theorem sqfInt114_hundredfiftysix_312 : sqfInt (312 : ℤ) = 78 := by
  rw [show (312 : ℤ) = (78 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_78]
theorem sqfInt114_hundredfiftysix_neg_312 : sqfInt (-312 : ℤ) = -78 := by
  rw [show (-312 : ℤ) = -(312 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_312]
theorem sqfInt114_hundredfiftysix_1248 : sqfInt (1248 : ℤ) = 78 := by
  rw [show (1248 : ℤ) = (78 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_78]
theorem sqfInt114_hundredfiftysix_neg_1248 : sqfInt (-1248 : ℤ) = -78 := by
  rw [show (-1248 : ℤ) = -(1248 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_1248]
theorem sqfInt114_hundredfiftysix_1277952 : sqfInt (1277952 : ℤ) = 78 := by
  rw [show (1277952 : ℤ) = (78 : ℤ) * (128 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_78]
theorem sqfInt114_hundredfiftysix_neg_1277952 : sqfInt (-1277952 : ℤ) = -78 := by
  rw [show (-1277952 : ℤ) = -(1277952 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_1277952]
theorem sqfInt114_hundredfiftysix_3796416 : sqfInt (3796416 : ℤ) = 39 := by
  rw [show (3796416 : ℤ) = (39 : ℤ) * (312 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_39]
theorem sqfInt114_hundredfiftysix_neg_3796416 : sqfInt (-3796416 : ℤ) = -39 := by
  rw [show (-3796416 : ℤ) = -(3796416 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_3796416]
theorem sqfInt114_hundredfiftysix_7592832 : sqfInt (7592832 : ℤ) = 78 := by
  rw [show (7592832 : ℤ) = (78 : ℤ) * (312 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_78]
theorem sqfInt114_hundredfiftysix_neg_7592832 : sqfInt (-7592832 : ℤ) = -78 := by
  rw [show (-7592832 : ℤ) = -(7592832 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_7592832]
theorem sqfInt114_hundredfiftysix_31100239872 : sqfInt (31100239872 : ℤ) = 78 := by
  rw [show (31100239872 : ℤ) = (78 : ℤ) * (19968 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_78]
theorem sqfInt114_hundredfiftysix_neg_31100239872 : sqfInt (-31100239872 : ℤ) = -78 := by
  rw [show (-31100239872 : ℤ) = -(31100239872 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_31100239872]
theorem sqfInt114_hundredfiftysix_85761906966528 : sqfInt (85761906966528 : ℤ) = 78 := by
  rw [show (85761906966528 : ℤ) = (78 : ℤ) * (1048576 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_78]
theorem sqfInt114_hundredfiftysix_neg_85761906966528 : sqfInt (-85761906966528 : ℤ) = -78 := by
  rw [show (-85761906966528 : ℤ) = -(85761906966528 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_85761906966528]
theorem sqfInt114_hundredfiftysix_32405578483833249047003529216 : sqfInt (32405578483833249047003529216 : ℤ) = 39 := by
  rw [show (32405578483833249047003529216 : ℤ) = (39 : ℤ) * (28825548890112 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_39]
theorem sqfInt114_hundredfiftysix_neg_32405578483833249047003529216 : sqfInt (-32405578483833249047003529216 : ℤ) = -39 := by
  rw [show (-32405578483833249047003529216 : ℤ) = -(32405578483833249047003529216 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_32405578483833249047003529216]
theorem sqfInt114_hundredfiftysix_64811156967666498094007058432 : sqfInt (64811156967666498094007058432 : ℤ) = 78 := by
  rw [show (64811156967666498094007058432 : ℤ) = (78 : ℤ) * (28825548890112 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_78]
theorem sqfInt114_hundredfiftysix_neg_64811156967666498094007058432 : sqfInt (-64811156967666498094007058432 : ℤ) = -78 := by
  rw [show (-64811156967666498094007058432 : ℤ) = -(64811156967666498094007058432 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_64811156967666498094007058432]
theorem sqfInt114_hundredfiftysix_259244627870665992376028233728 : sqfInt (259244627870665992376028233728 : ℤ) = 78 := by
  rw [show (259244627870665992376028233728 : ℤ) = (78 : ℤ) * (57651097780224 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_78]
theorem sqfInt114_hundredfiftysix_neg_259244627870665992376028233728 : sqfInt (-259244627870665992376028233728 : ℤ) = -78 := by
  rw [show (-259244627870665992376028233728 : ℤ) = -(259244627870665992376028233728 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_259244627870665992376028233728]
theorem sqfInt114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : sqfInt (34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : ℤ) = 39 := by
  rw [show (34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : ℤ) = (39 : ℤ) * (934108586898096819802135463311615765512192 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_39]
theorem sqfInt114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : sqfInt (-34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : ℤ) = -39 := by
  rw [show (-34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : ℤ) = -(34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696]
theorem sqfInt114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : sqfInt (68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : ℤ) = 78 := by
  rw [show (68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : ℤ) = (78 : ℤ) * (934108586898096819802135463311615765512192 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt114_hundredfiftysix_base_78]
theorem sqfInt114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : sqfInt (-68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : ℤ) = -78 := by
  rw [show (-68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : ℤ) = -(68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392]

theorem disc114_hundredfiftysix_156 : (quadDisc (sqfInt (156 : ℤ))).natAbs = 156 := by
  rw [sqfInt114_hundredfiftysix_156]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_312 : (quadDisc (sqfInt (312 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_312]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_1248 : (quadDisc (sqfInt (1248 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_1248]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_1277952 : (quadDisc (sqfInt (1277952 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_1277952]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_3796416 : (quadDisc (sqfInt (3796416 : ℤ))).natAbs = 156 := by
  rw [sqfInt114_hundredfiftysix_3796416]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_7592832 : (quadDisc (sqfInt (7592832 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_7592832]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_31100239872 : (quadDisc (sqfInt (31100239872 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_31100239872]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_85761906966528 : (quadDisc (sqfInt (85761906966528 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_85761906966528]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_32405578483833249047003529216 : (quadDisc (sqfInt (32405578483833249047003529216 : ℤ))).natAbs = 156 := by
  rw [sqfInt114_hundredfiftysix_32405578483833249047003529216]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_64811156967666498094007058432 : (quadDisc (sqfInt (64811156967666498094007058432 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_64811156967666498094007058432]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_259244627870665992376028233728 : (quadDisc (sqfInt (259244627870665992376028233728 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_259244627870665992376028233728]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : (quadDisc (sqfInt (34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : ℤ))).natAbs = 156 := by
  rw [sqfInt114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : (quadDisc (sqfInt (68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_156 : (quadDisc (sqfInt (-156 : ℤ))).natAbs = 39 := by
  rw [sqfInt114_hundredfiftysix_neg_156]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_312 : (quadDisc (sqfInt (-312 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_neg_312]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_1248 : (quadDisc (sqfInt (-1248 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_neg_1248]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_1277952 : (quadDisc (sqfInt (-1277952 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_neg_1277952]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_3796416 : (quadDisc (sqfInt (-3796416 : ℤ))).natAbs = 39 := by
  rw [sqfInt114_hundredfiftysix_neg_3796416]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_7592832 : (quadDisc (sqfInt (-7592832 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_neg_7592832]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_31100239872 : (quadDisc (sqfInt (-31100239872 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_neg_31100239872]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_85761906966528 : (quadDisc (sqfInt (-85761906966528 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_neg_85761906966528]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_32405578483833249047003529216 : (quadDisc (sqfInt (-32405578483833249047003529216 : ℤ))).natAbs = 39 := by
  rw [sqfInt114_hundredfiftysix_neg_32405578483833249047003529216]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_64811156967666498094007058432 : (quadDisc (sqfInt (-64811156967666498094007058432 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_neg_64811156967666498094007058432]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_259244627870665992376028233728 : (quadDisc (sqfInt (-259244627870665992376028233728 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_neg_259244627870665992376028233728]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : (quadDisc (sqfInt (-34029795232553612609501163490138191576295486410289878981415696868376115733967925149696 : ℤ))).natAbs = 39 := by
  rw [sqfInt114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696]; norm_num [quadDisc]
theorem disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : (quadDisc (sqfInt (-68059590465107225219002326980276383152590972820579757962831393736752231467935850299392 : ℤ))).natAbs = 312 := by
  rw [sqfInt114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392]; norm_num [quadDisc]

theorem not_quarticArith114_hundredfiftysix (l : ℕ) : ¬ quarticArith l (156 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_hundredfiftysix_self] at h <;> norm_num at h
theorem not_quarticArith114_hundredfiftysix_four (l : ℕ) : ¬ quarticArith l (624 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt114_hundredfiftysix_four] at h <;> norm_num at h

theorem factorization114_hundredfiftysix_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization114_hundredfiftysix_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization114_hundredfiftysix_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization114_hundredfiftysix_13 : (13 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization114_hundredfiftysix_26 : (26 : ℕ).factorization 2 = 1 := by
  rw [show (26 : ℕ) = 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]
theorem factorization114_hundredfiftysix_39 : (39 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization114_hundredfiftysix_52 : (52 : ℕ).factorization 2 = 2 := by
  rw [show (52 : ℕ) = 2 ^ 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]
theorem factorization114_hundredfiftysix_78 : (78 : ℕ).factorization 2 = 1 := by
  rw [show (78 : ℕ) = 2 * 39 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 39) by norm_num)]
theorem factorization114_hundredfiftysix_156 : (156 : ℕ).factorization 2 = 2 := by
  rw [show (156 : ℕ) = 2 ^ 2 * 39 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 39) by norm_num)]
theorem factorization114_hundredfiftysix_312 : (312 : ℕ).factorization 2 = 3 := by
  rw [show (312 : ℕ) = 2 ^ 3 * 39 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 39) by norm_num)]

theorem multiplicity114_hundredfiftysix_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization114_hundredfiftysix_6
theorem multiplicity114_hundredfiftysix_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization114_hundredfiftysix_12
theorem multiplicity114_hundredfiftysix_26 : multiplicity 2 (26 : ℕ) = 1 := by
  rw [← Nat.factorization_def 26 Nat.prime_two]; exact factorization114_hundredfiftysix_26
theorem multiplicity114_hundredfiftysix_52 : multiplicity 2 (52 : ℕ) = 2 := by
  rw [← Nat.factorization_def 52 Nat.prime_two]; exact factorization114_hundredfiftysix_52
theorem multiplicity114_hundredfiftysix_78 : multiplicity 2 (78 : ℕ) = 1 := by
  rw [← Nat.factorization_def 78 Nat.prime_two]; exact factorization114_hundredfiftysix_78
theorem multiplicity114_hundredfiftysix_156 : multiplicity 2 (156 : ℕ) = 2 := by
  rw [← Nat.factorization_def 156 Nat.prime_two]; exact factorization114_hundredfiftysix_156
theorem multiplicity114_hundredfiftysix_312 : multiplicity 2 (312 : ℕ) = 3 := by
  rw [← Nat.factorization_def 312 Nat.prime_two]; exact factorization114_hundredfiftysix_312

theorem oddPart114_hundredfiftysix_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization114_hundredfiftysix_3]; norm_num
theorem oddPart114_hundredfiftysix_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization114_hundredfiftysix_6]; norm_num
theorem oddPart114_hundredfiftysix_13 : oddPartN 13 = 13 := by
  unfold oddPartN; rw [factorization114_hundredfiftysix_13]; norm_num
theorem oddPart114_hundredfiftysix_26 : oddPartN 26 = 13 := by
  unfold oddPartN; rw [factorization114_hundredfiftysix_26]; norm_num
theorem oddPart114_hundredfiftysix_39 : oddPartN 39 = 39 := by
  unfold oddPartN; rw [factorization114_hundredfiftysix_39]; norm_num
theorem oddPart114_hundredfiftysix_78 : oddPartN 78 = 39 := by
  unfold oddPartN; rw [factorization114_hundredfiftysix_78]; norm_num
theorem totient114_hundredfiftysix_6 : (6 : ℕ).totient = 2 := by decide
theorem totient114_hundredfiftysix_12 : (12 : ℕ).totient = 4 := by decide
theorem totient114_hundredfiftysix_26 : (26 : ℕ).totient = 12 := by decide
theorem totient114_hundredfiftysix_52 : (52 : ℕ).totient = 24 := by decide
theorem totient114_hundredfiftysix_78 : (78 : ℕ).totient = 24 := by decide
theorem totient114_hundredfiftysix_156 : (156 : ℕ).totient = 48 := by decide

theorem d2arith_hundredfiftysix_1_1 : d2arith 1 1 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_1_2 : d2arith 1 2 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_1_3 : d2arith 1 3 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_1_6 : d2arith 1 6 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_1_13 : d2arith 1 13 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_1_26 : d2arith 1 26 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_1_39 : d2arith 1 39 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_1_78 : d2arith 1 78 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_2_1 : d2arith 2 1 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_2_2 : d2arith 2 2 (156) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_2_3 : d2arith 2 3 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_2_6 : d2arith 2 6 (156) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_2_13 : d2arith 2 13 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_2_26 : d2arith 2 26 (156) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_2_39 : d2arith 2 39 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_2_78 : d2arith 2 78 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_3_1 : d2arith 3 1 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_3_2 : d2arith 3 2 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_3_3 : d2arith 3 3 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_3_6 : d2arith 3 6 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_3_13 : d2arith 3 13 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_3_26 : d2arith 3 26 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_3_39 : d2arith 3 39 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_3_78 : d2arith 3 78 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_6_1 : d2arith 6 1 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_6_2 : d2arith 6 2 (156) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_6_3 : d2arith 6 3 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_6_6 : d2arith 6 6 (156) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_6_13 : d2arith 6 13 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_6_26 : d2arith 6 26 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_6_39 : d2arith 6 39 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_6_78 : d2arith 6 78 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_13_1 : d2arith 13 1 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_13_2 : d2arith 13 2 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_13_3 : d2arith 13 3 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_13_6 : d2arith 13 6 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_13_13 : d2arith 13 13 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_13_26 : d2arith 13 26 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_13_39 : d2arith 13 39 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_13_78 : d2arith 13 78 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_26_1 : d2arith 26 1 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_26_2 : d2arith 26 2 (156) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_26_3 : d2arith 26 3 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_26_6 : d2arith 26 6 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_26_13 : d2arith 26 13 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_26_26 : d2arith 26 26 (156) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_26_39 : d2arith 26 39 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_26_78 : d2arith 26 78 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_39_1 : d2arith 39 1 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_39_2 : d2arith 39 2 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_39_3 : d2arith 39 3 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_39_6 : d2arith 39 6 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_39_13 : d2arith 39 13 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_39_26 : d2arith 39 26 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_39_39 : d2arith 39 39 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_39_78 : d2arith 39 78 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_78_1 : d2arith 78 1 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_78_2 : d2arith 78 2 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_78_3 : d2arith 78 3 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_78_6 : d2arith 78 6 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_78_13 : d2arith 78 13 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_78_26 : d2arith 78 26 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_78_39 : d2arith 78 39 (156) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfiftysix_78_78 : d2arith 78 78 (156) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc114_hundredfiftysix_156, disc114_hundredfiftysix_312, disc114_hundredfiftysix_1248, disc114_hundredfiftysix_1277952, disc114_hundredfiftysix_3796416, disc114_hundredfiftysix_7592832, disc114_hundredfiftysix_31100239872, disc114_hundredfiftysix_85761906966528, disc114_hundredfiftysix_32405578483833249047003529216, disc114_hundredfiftysix_64811156967666498094007058432, disc114_hundredfiftysix_259244627870665992376028233728, disc114_hundredfiftysix_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, disc114_hundredfiftysix_neg_156, disc114_hundredfiftysix_neg_312, disc114_hundredfiftysix_neg_1248, disc114_hundredfiftysix_neg_1277952, disc114_hundredfiftysix_neg_3796416, disc114_hundredfiftysix_neg_7592832, disc114_hundredfiftysix_neg_31100239872, disc114_hundredfiftysix_neg_85761906966528, disc114_hundredfiftysix_neg_32405578483833249047003529216, disc114_hundredfiftysix_neg_64811156967666498094007058432, disc114_hundredfiftysix_neg_259244627870665992376028233728, disc114_hundredfiftysix_neg_34029795232553612609501163490138191576295486410289878981415696868376115733967925149696, disc114_hundredfiftysix_neg_68059590465107225219002326980276383152590972820579757962831393736752231467935850299392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity114_hundredfiftysix_6, multiplicity114_hundredfiftysix_12, multiplicity114_hundredfiftysix_26, multiplicity114_hundredfiftysix_52, multiplicity114_hundredfiftysix_78, multiplicity114_hundredfiftysix_156, multiplicity114_hundredfiftysix_312, not_quarticArith114_hundredfiftysix, not_quarticArith114_hundredfiftysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredfiftysix_1_1 : arithC (156) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_1_2 : arithC (156) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_1_3 : arithC (156) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_1_3, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_1_6 : arithC (156) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_1_6, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_1_13 : arithC (156) 1 13 = 1 / 312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_1_13, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_1_26 : arithC (156) 1 26 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_1_26, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_1_39 : arithC (156) 1 39 = 1 / 1872 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_1_39, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_1_78 : arithC (156) 1 78 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_1_78, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_2_1 : arithC (156) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_2_2 : arithC (156) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_2_3 : arithC (156) 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_2_3, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_2_6 : arithC (156) 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_2_6, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_2_13 : arithC (156) 2 13 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_2_13, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_2_26 : arithC (156) 2 26 = 1 / 2496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_2_26, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_2_39 : arithC (156) 2 39 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_2_39, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_2_78 : arithC (156) 2 78 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_2_78, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_3_1 : arithC (156) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_3_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_3_2 : arithC (156) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_3_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_3_3 : arithC (156) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_3_3, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_3_6 : arithC (156) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_3_6, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_3_13 : arithC (156) 3 13 = 1 / 1872 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_3_13, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_3_26 : arithC (156) 3 26 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_3_26, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_3_39 : arithC (156) 3 39 = 1 / 5616 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_3_39, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_3_78 : arithC (156) 3 78 = 1 / 11232 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_3_78, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_6_1 : arithC (156) 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_6_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_6_2 : arithC (156) 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_6_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_6_3 : arithC (156) 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_6_3, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_6_6 : arithC (156) 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_6_6, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_6_13 : arithC (156) 6 13 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_6_13, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_6_26 : arithC (156) 6 26 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_6_26, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_6_39 : arithC (156) 6 39 = 1 / 11232 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_6_39, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_6_78 : arithC (156) 6 78 = 1 / 22464 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_6_78, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_13_1 : arithC (156) 13 1 = 1 / 312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_13_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_13_2 : arithC (156) 13 2 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_13_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_13_3 : arithC (156) 13 3 = 1 / 1872 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_13_3, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_13_6 : arithC (156) 13 6 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_13_6, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_13_13 : arithC (156) 13 13 = 1 / 4056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_13_13, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_13_26 : arithC (156) 13 26 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_13_26, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_13_39 : arithC (156) 13 39 = 1 / 24336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_13_39, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_13_78 : arithC (156) 13 78 = 1 / 48672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_13_78, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_26_1 : arithC (156) 26 1 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_26_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_26_2 : arithC (156) 26 2 = 1 / 2496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_26_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_26_3 : arithC (156) 26 3 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_26_3, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_26_6 : arithC (156) 26 6 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_26_6, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_26_13 : arithC (156) 26 13 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_26_13, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_26_26 : arithC (156) 26 26 = 1 / 32448 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_26_26, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_26_39 : arithC (156) 26 39 = 1 / 48672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_26_39, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_26_78 : arithC (156) 26 78 = 1 / 97344 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_26_78, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_39_1 : arithC (156) 39 1 = 1 / 1872 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_39_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_39_2 : arithC (156) 39 2 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_39_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_39_3 : arithC (156) 39 3 = 1 / 5616 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_39_3, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_39_6 : arithC (156) 39 6 = 1 / 11232 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_39_6, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_39_13 : arithC (156) 39 13 = 1 / 24336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_39_13, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_39_26 : arithC (156) 39 26 = 1 / 48672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_39_26, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_39_39 : arithC (156) 39 39 = 1 / 73008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_39_39, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_39_78 : arithC (156) 39 78 = 1 / 146016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_39_78, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_78_1 : arithC (156) 78 1 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_78_1, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_78_2 : arithC (156) 78 2 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_78_2, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_78_3 : arithC (156) 78 3 = 1 / 11232 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_78_3, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_78_6 : arithC (156) 78 6 = 1 / 22464 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_78_6, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_78_13 : arithC (156) 78 13 = 1 / 48672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_78_13, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_78_26 : arithC (156) 78 26 = 1 / 97344 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_78_26, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_78_39 : arithC (156) 78 39 = 1 / 146016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_78_39, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]
theorem arithC_hundredfiftysix_78_78 : arithC (156) 78 78 = 1 / 292032 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfiftysix_78_78, oddPartN_one_val, oddPartN_two_val, oddPart114_hundredfiftysix_3, oddPart114_hundredfiftysix_6, oddPart114_hundredfiftysix_13, oddPart114_hundredfiftysix_26, oddPart114_hundredfiftysix_39, oddPart114_hundredfiftysix_78, totient_two_val, totient_four_val, totient114_hundredfiftysix_6, totient114_hundredfiftysix_12, totient114_hundredfiftysix_26, totient114_hundredfiftysix_52, totient114_hundredfiftysix_78, totient114_hundredfiftysix_156]

theorem deltaSumOver_hundredfiftysix_2_3_13 : deltaSumOver (156) {2, 3, 13} = 32455 / 146016 := by
  have hpow : ({2, 3, 13} : Finset ℕ).powerset = {∅, {2}, {3}, {13}, {2, 3}, {2, 13}, {3, 13}, {2, 3, 13}} := by decide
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
  norm_num [arithC_hundredfiftysix_1_1, arithC_hundredfiftysix_1_2, arithC_hundredfiftysix_1_3, arithC_hundredfiftysix_1_6, arithC_hundredfiftysix_1_13, arithC_hundredfiftysix_1_26, arithC_hundredfiftysix_1_39, arithC_hundredfiftysix_1_78, arithC_hundredfiftysix_2_1, arithC_hundredfiftysix_2_2, arithC_hundredfiftysix_2_3, arithC_hundredfiftysix_2_6, arithC_hundredfiftysix_2_13, arithC_hundredfiftysix_2_26, arithC_hundredfiftysix_2_39, arithC_hundredfiftysix_2_78, arithC_hundredfiftysix_3_1, arithC_hundredfiftysix_3_2, arithC_hundredfiftysix_3_3, arithC_hundredfiftysix_3_6, arithC_hundredfiftysix_3_13, arithC_hundredfiftysix_3_26, arithC_hundredfiftysix_3_39, arithC_hundredfiftysix_3_78, arithC_hundredfiftysix_6_1, arithC_hundredfiftysix_6_2, arithC_hundredfiftysix_6_3, arithC_hundredfiftysix_6_6, arithC_hundredfiftysix_6_13, arithC_hundredfiftysix_6_26, arithC_hundredfiftysix_6_39, arithC_hundredfiftysix_6_78, arithC_hundredfiftysix_13_1, arithC_hundredfiftysix_13_2, arithC_hundredfiftysix_13_3, arithC_hundredfiftysix_13_6, arithC_hundredfiftysix_13_13, arithC_hundredfiftysix_13_26, arithC_hundredfiftysix_13_39, arithC_hundredfiftysix_13_78, arithC_hundredfiftysix_26_1, arithC_hundredfiftysix_26_2, arithC_hundredfiftysix_26_3, arithC_hundredfiftysix_26_6, arithC_hundredfiftysix_26_13, arithC_hundredfiftysix_26_26, arithC_hundredfiftysix_26_39, arithC_hundredfiftysix_26_78, arithC_hundredfiftysix_39_1, arithC_hundredfiftysix_39_2, arithC_hundredfiftysix_39_3, arithC_hundredfiftysix_39_6, arithC_hundredfiftysix_39_13, arithC_hundredfiftysix_39_26, arithC_hundredfiftysix_39_39, arithC_hundredfiftysix_39_78, arithC_hundredfiftysix_78_1, arithC_hundredfiftysix_78_2, arithC_hundredfiftysix_78_3, arithC_hundredfiftysix_78_6, arithC_hundredfiftysix_78_13, arithC_hundredfiftysix_78_26, arithC_hundredfiftysix_78_39, arithC_hundredfiftysix_78_78]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredfiftysix_eq : primeSetUpTo 156 = insert 5 (insert 7 (insert 11 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))))))))))))) := by decide

set_option maxRecDepth 8192 in
/-- The base sum at `k = 156`, `yB = 156`: exact value `57051299104506350382514722458977481478070366930893205202035104753398974673763930216273767520982275860730295387727063984493256156728917 / 309981320050678658579879474737970681684270476189745615560670986478725754564028678274005515333504736953145171173303187721420800000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredfiftysix_primeSetUpTo_156 :
    deltaSumOver (156) (primeSetUpTo 156) = 57051299104506350382514722458977481478070366930893205202035104753398974673763930216273767520982275860730295387727063984493256156728917 / 309981320050678658579879474737970681684270476189745615560670986478725754564028678274005515333504736953145171173303187721420800000000000 := by
  have hP114_hundredfiftysix_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_5 : D2InvAtPrime (156 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_7 : ∀ q' ∈ (insert 11 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_7 : (7 : ℕ) ∉ (insert 11 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_7 : D2InvAtPrime (156 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_11 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_11 : (11 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_11 : D2InvAtPrime (156 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_17 : D2InvAtPrime (156 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_19 : D2InvAtPrime (156 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_23 : D2InvAtPrime (156 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_29 : D2InvAtPrime (156 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_31 : D2InvAtPrime (156 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_37 : D2InvAtPrime (156 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_41 : D2InvAtPrime (156 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_43 : D2InvAtPrime (156 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_47 : D2InvAtPrime (156 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_53 : D2InvAtPrime (156 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_59 : D2InvAtPrime (156 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_61 : D2InvAtPrime (156 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_67 : D2InvAtPrime (156 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_71 : D2InvAtPrime (156 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_73 : D2InvAtPrime (156 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_79 : D2InvAtPrime (156 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_83 : D2InvAtPrime (156 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_89 : D2InvAtPrime (156 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_97 : D2InvAtPrime (156 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_101 : D2InvAtPrime (156 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_103 : D2InvAtPrime (156 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_107 : D2InvAtPrime (156 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_109 : D2InvAtPrime (156 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_113 : D2InvAtPrime (156 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13}))))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_127 : D2InvAtPrime (156 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 ({2, 3, 13})))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_131 : D2InvAtPrime (156 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 ({2, 3, 13}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 ({2, 3, 13}))) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_137 : D2InvAtPrime (156 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_139 : ∀ q' ∈ (insert 149 (insert 151 ({2, 3, 13})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_139 : (139 : ℕ) ∉ (insert 149 (insert 151 ({2, 3, 13})) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_139 : D2InvAtPrime (156 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_149 : ∀ q' ∈ (insert 151 ({2, 3, 13}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_149 : (149 : ℕ) ∉ (insert 151 ({2, 3, 13}) : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_149 : D2InvAtPrime (156 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP114_hundredfiftysix_151 : ∀ q' ∈ ({2, 3, 13} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm114_hundredfiftysix_151 : (151 : ℕ) ∉ ({2, 3, 13} : Finset ℕ) := by decide
  have hD2114_hundredfiftysix_151 : D2InvAtPrime (156 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredfiftysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm114_hundredfiftysix_5 hP114_hundredfiftysix_5 hD2114_hundredfiftysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm114_hundredfiftysix_7 hP114_hundredfiftysix_7 hD2114_hundredfiftysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm114_hundredfiftysix_11 hP114_hundredfiftysix_11 hD2114_hundredfiftysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm114_hundredfiftysix_17 hP114_hundredfiftysix_17 hD2114_hundredfiftysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm114_hundredfiftysix_19 hP114_hundredfiftysix_19 hD2114_hundredfiftysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm114_hundredfiftysix_23 hP114_hundredfiftysix_23 hD2114_hundredfiftysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm114_hundredfiftysix_29 hP114_hundredfiftysix_29 hD2114_hundredfiftysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm114_hundredfiftysix_31 hP114_hundredfiftysix_31 hD2114_hundredfiftysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm114_hundredfiftysix_37 hP114_hundredfiftysix_37 hD2114_hundredfiftysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm114_hundredfiftysix_41 hP114_hundredfiftysix_41 hD2114_hundredfiftysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm114_hundredfiftysix_43 hP114_hundredfiftysix_43 hD2114_hundredfiftysix_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm114_hundredfiftysix_47 hP114_hundredfiftysix_47 hD2114_hundredfiftysix_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm114_hundredfiftysix_53 hP114_hundredfiftysix_53 hD2114_hundredfiftysix_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm114_hundredfiftysix_59 hP114_hundredfiftysix_59 hD2114_hundredfiftysix_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm114_hundredfiftysix_61 hP114_hundredfiftysix_61 hD2114_hundredfiftysix_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm114_hundredfiftysix_67 hP114_hundredfiftysix_67 hD2114_hundredfiftysix_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm114_hundredfiftysix_71 hP114_hundredfiftysix_71 hD2114_hundredfiftysix_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm114_hundredfiftysix_73 hP114_hundredfiftysix_73 hD2114_hundredfiftysix_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm114_hundredfiftysix_79 hP114_hundredfiftysix_79 hD2114_hundredfiftysix_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm114_hundredfiftysix_83 hP114_hundredfiftysix_83 hD2114_hundredfiftysix_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm114_hundredfiftysix_89 hP114_hundredfiftysix_89 hD2114_hundredfiftysix_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm114_hundredfiftysix_97 hP114_hundredfiftysix_97 hD2114_hundredfiftysix_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm114_hundredfiftysix_101 hP114_hundredfiftysix_101 hD2114_hundredfiftysix_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm114_hundredfiftysix_103 hP114_hundredfiftysix_103 hD2114_hundredfiftysix_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm114_hundredfiftysix_107 hP114_hundredfiftysix_107 hD2114_hundredfiftysix_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm114_hundredfiftysix_109 hP114_hundredfiftysix_109 hD2114_hundredfiftysix_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm114_hundredfiftysix_113 hP114_hundredfiftysix_113 hD2114_hundredfiftysix_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm114_hundredfiftysix_127 hP114_hundredfiftysix_127 hD2114_hundredfiftysix_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm114_hundredfiftysix_131 hP114_hundredfiftysix_131 hD2114_hundredfiftysix_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm114_hundredfiftysix_137 hP114_hundredfiftysix_137 hD2114_hundredfiftysix_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm114_hundredfiftysix_139 hP114_hundredfiftysix_139 hD2114_hundredfiftysix_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm114_hundredfiftysix_149 hP114_hundredfiftysix_149 hD2114_hundredfiftysix_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm114_hundredfiftysix_151 hP114_hundredfiftysix_151 hD2114_hundredfiftysix_151, deltaSumOver_hundredfiftysix_2_3_13]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 156`** (`yB = 156`, value `57051299104506350382514722458977481478070366930893205202035104753398974673763930216273767520982275860730295387727063984493256156728917 / 309981320050678658579879474737970681684270476189745615560670986478725754564028678274005515333504736953145171173303187721420800000000000` > 0). -/
theorem deltaBasePosFour_hundredfiftysix : DeltaBasePosFour (156 : ℤ) := by
  refine ⟨156, by norm_num, ?_⟩
  rw [deltaSumOver_hundredfiftysix_primeSetUpTo_156]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 13 (156 : ℚ) = 1`, witness prime `13` for `HrAll`. -/
theorem padicValRat_13_hundredfiftysix : padicValRat 13 (156 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h4 : padicValRat 13 (4 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 13)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (13 ∣ 4) by norm_num)]
  have h3 : padicValRat 13 (3 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 13)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (13 ∣ 3) by norm_num)]
  have hrval : padicValRat 13 (13 : ℚ) = 1 := by
    have h := padicValRat.self (p := 13) (by norm_num : (1 : ℕ) < 13)
    simpa using h
  rw [show (156 : ℚ) = 4 * (3 * 13) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), h4, h3, hrval]
  norm_num

/-- **`HrAll 156` discharged** (witness prime 13, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredfiftysix : HrAll (156 : ℤ) :=
  HrAll_of_val_mem ⟨13, by norm_num, by norm_num, Or.inl padicValRat_13_hundredfiftysix⟩

/-- **Master-route corollary at `k = 156`: `(A 156).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 156`, `AbcConjecture`, and `HTADFour 156`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredfiftysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (156 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (156 : ℤ)) :
    (A (156 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨78, by norm_num⟩ hrAll_hundredfiftysix deltaBasePosFour_hundredfiftysix hU habc hhtad

end ProofGen.Erdos479
