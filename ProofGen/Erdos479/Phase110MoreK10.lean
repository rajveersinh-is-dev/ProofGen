module

public import ProofGen.Erdos479.Phase109MoreK9
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 110 — Master corollaries at `k = 112, 116, 118, -38, 114, 120`

This file extends the Phase 109 master corollaries to the six values
`k ∈ {112, 116, 118, -38, 114, 120}` by exact replication of the
Phase 102-109 template (Phase 75/82 finite-check machinery,
Phase 73 `d2arith`, Phase 76/82 `sqfInt`/`quadDisc` values).  For each
`k` it discharges unconditionally:

- `HrAll k` via an odd prime witness `r₀` with
  `padicValRat r₀ (k : ℚ) = 1` (`r₀ = 7, 29, 59, 19, 3, 3`
  respectively for `k = 112, 116, 118, -38, 114, 120`), using Phase 82's
  generic criterion `HrAll_of_val_mem`;
- `DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational
  values of `deltaSumOver k (primeSetUpTo yB)` recorded in the
  `deltaSumOver_<k>_primeSetUpTo_<yB>` theorems: primes `∤ k` are
  factored out by Phase 75's `deltaSumOver_insert_prime` (with
  `d2InvAtPrime_of_not_dvd`), leaving the base alternating sum over
  `{2} ∪ {odd p ∣ k}`, whose `arithC` terms are evaluated from the
  `d2arith` values.  Every `quarticArith` condition is false:
  `sqfInt k = sqfInt (4k) ∉ {±1}` (`sqfInt = 7, 29, 118, -38, 114, 30`
  respectively).

The `d2arith`/`arithC` numeral values below were cross-checked
against a Python mirror of the Phase 73/75 definitions before
generation; the mirror reproduces the known base sums exactly
(`k = 12 → 5/18`, `k = 60 → 289/1440` over `{2, 3, 5}`,
`k = 90 → 377/1800` over `{2, 3, 5}`, `k = -30 → 587/2880` over
`{2, 3, 5}`, `k = 104 → 1255/4056` over `{2, 13}`, and the Phase 109
full `primeSetUpTo` sums), and the `padicValRat` valuations and `sqfInt`
values were verified by direct factorization (`112 = 2^4·7`,
`116 = 2^2·29`, `118 = 2·59`, `-38 = -2·19`, `114 = 2·3·19`,
`120 = 2^3·3·5`).  Each target has an odd prime of valuation `1`, so
no `k` is excluded here.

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

/-! ## k = 112 (witness prime 7, base primes {2, 7}) -/

theorem squarefree110_hundredtwelve_nat_14 : Squarefree (14 : ℕ) := by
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

theorem sqfInt110_hundredtwelve_base_7 : sqfInt (7 : ℤ) = 7 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 7).squarefree)
theorem sqfInt110_hundredtwelve_base_14 : sqfInt (14 : ℤ) = 14 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree110_hundredtwelve_nat_14)
theorem sqfInt110_hundredtwelve_self : sqfInt (112 : ℤ) = 7 := by
  rw [show (112 : ℤ) = (7 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwelve_base_7]
theorem sqfInt110_hundredtwelve_four : sqfInt (448 : ℤ) = 7 := by
  rw [show (448 : ℤ) = (112 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt110_hundredtwelve_self]
theorem sqfInt110_hundredtwelve_112 : sqfInt (112 : ℤ) = 7 := by
  rw [show (112 : ℤ) = (7 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwelve_base_7]
theorem sqfInt110_hundredtwelve_neg_112 : sqfInt (-112 : ℤ) = -7 := by
  rw [show (-112 : ℤ) = -(112 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwelve_112]
theorem sqfInt110_hundredtwelve_224 : sqfInt (224 : ℤ) = 14 := by
  rw [show (224 : ℤ) = (14 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwelve_base_14]
theorem sqfInt110_hundredtwelve_neg_224 : sqfInt (-224 : ℤ) = -14 := by
  rw [show (-224 : ℤ) = -(224 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwelve_224]
theorem sqfInt110_hundredtwelve_14336 : sqfInt (14336 : ℤ) = 14 := by
  rw [show (14336 : ℤ) = (14 : ℤ) * (32 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwelve_base_14]
theorem sqfInt110_hundredtwelve_neg_14336 : sqfInt (-14336 : ℤ) = -14 := by
  rw [show (-14336 : ℤ) = -(14336 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwelve_14336]
theorem sqfInt110_hundredtwelve_221068140740608 : sqfInt (221068140740608 : ℤ) = 7 := by
  rw [show (221068140740608 : ℤ) = (7 : ℤ) * (5619712 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwelve_base_7]
theorem sqfInt110_hundredtwelve_neg_221068140740608 : sqfInt (-221068140740608 : ℤ) = -7 := by
  rw [show (-221068140740608 : ℤ) = -(221068140740608 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwelve_221068140740608]
theorem sqfInt110_hundredtwelve_442136281481216 : sqfInt (442136281481216 : ℤ) = 14 := by
  rw [show (442136281481216 : ℤ) = (14 : ℤ) * (5619712 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwelve_base_14]
theorem sqfInt110_hundredtwelve_neg_442136281481216 : sqfInt (-442136281481216 : ℤ) = -14 := by
  rw [show (-442136281481216 : ℤ) = -(442136281481216 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwelve_442136281481216]

theorem disc110_hundredtwelve_112 : (quadDisc (sqfInt (112 : ℤ))).natAbs = 28 := by
  rw [sqfInt110_hundredtwelve_112]; norm_num [quadDisc]
theorem disc110_hundredtwelve_224 : (quadDisc (sqfInt (224 : ℤ))).natAbs = 56 := by
  rw [sqfInt110_hundredtwelve_224]; norm_num [quadDisc]
theorem disc110_hundredtwelve_14336 : (quadDisc (sqfInt (14336 : ℤ))).natAbs = 56 := by
  rw [sqfInt110_hundredtwelve_14336]; norm_num [quadDisc]
theorem disc110_hundredtwelve_221068140740608 : (quadDisc (sqfInt (221068140740608 : ℤ))).natAbs = 28 := by
  rw [sqfInt110_hundredtwelve_221068140740608]; norm_num [quadDisc]
theorem disc110_hundredtwelve_442136281481216 : (quadDisc (sqfInt (442136281481216 : ℤ))).natAbs = 56 := by
  rw [sqfInt110_hundredtwelve_442136281481216]; norm_num [quadDisc]
theorem disc110_hundredtwelve_neg_112 : (quadDisc (sqfInt (-112 : ℤ))).natAbs = 7 := by
  rw [sqfInt110_hundredtwelve_neg_112]; norm_num [quadDisc]
theorem disc110_hundredtwelve_neg_224 : (quadDisc (sqfInt (-224 : ℤ))).natAbs = 56 := by
  rw [sqfInt110_hundredtwelve_neg_224]; norm_num [quadDisc]
theorem disc110_hundredtwelve_neg_14336 : (quadDisc (sqfInt (-14336 : ℤ))).natAbs = 56 := by
  rw [sqfInt110_hundredtwelve_neg_14336]; norm_num [quadDisc]
theorem disc110_hundredtwelve_neg_221068140740608 : (quadDisc (sqfInt (-221068140740608 : ℤ))).natAbs = 7 := by
  rw [sqfInt110_hundredtwelve_neg_221068140740608]; norm_num [quadDisc]
theorem disc110_hundredtwelve_neg_442136281481216 : (quadDisc (sqfInt (-442136281481216 : ℤ))).natAbs = 56 := by
  rw [sqfInt110_hundredtwelve_neg_442136281481216]; norm_num [quadDisc]

theorem not_quarticArith110_hundredtwelve (l : ℕ) : ¬ quarticArith l (112 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_hundredtwelve_self] at h <;> norm_num at h

theorem not_quarticArith110_hundredtwelve_four (l : ℕ) : ¬ quarticArith l (448 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_hundredtwelve_four] at h <;> norm_num at h

theorem factorization110_hundredtwelve_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization110_hundredtwelve_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem factorization110_hundredtwelve_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem factorization110_hundredtwelve_112 : (112 : ℕ).factorization 2 = 4 := by
  rw [show (112 : ℕ) = 2 ^ 4 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem factorization110_hundredtwelve_224 : (224 : ℕ).factorization 2 = 5 := by
  rw [show (224 : ℕ) = 2 ^ 5 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem multiplicity110_hundredtwelve_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization110_hundredtwelve_14
theorem multiplicity110_hundredtwelve_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization110_hundredtwelve_28
theorem multiplicity110_hundredtwelve_112 : multiplicity 2 (112 : ℕ) = 4 := by
  rw [← Nat.factorization_def 112 Nat.prime_two]; exact factorization110_hundredtwelve_112
theorem multiplicity110_hundredtwelve_224 : multiplicity 2 (224 : ℕ) = 5 := by
  rw [← Nat.factorization_def 224 Nat.prime_two]; exact factorization110_hundredtwelve_224
theorem oddPart110_hundredtwelve_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization110_hundredtwelve_7]; norm_num
theorem oddPart110_hundredtwelve_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization110_hundredtwelve_14]; norm_num
theorem totient110_hundredtwelve_14 : (14 : ℕ).totient = 6 := by decide
theorem totient110_hundredtwelve_28 : (28 : ℕ).totient = 12 := by decide

theorem d2arith_hundredtwelve_1_1 : d2arith 1 1 (112) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_1_2 : d2arith 1 2 (112) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_1_7 : d2arith 1 7 (112) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_1_14 : d2arith 1 14 (112) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_2_1 : d2arith 2 1 (112) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_2_2 : d2arith 2 2 (112) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_2_7 : d2arith 2 7 (112) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_2_14 : d2arith 2 14 (112) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_7_1 : d2arith 7 1 (112) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_7_2 : d2arith 7 2 (112) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_7_7 : d2arith 7 7 (112) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_7_14 : d2arith 7 14 (112) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_14_1 : d2arith 14 1 (112) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_14_2 : d2arith 14 2 (112) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_14_7 : d2arith 14 7 (112) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwelve_14_14 : d2arith 14 14 (112) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwelve_112, disc110_hundredtwelve_224, disc110_hundredtwelve_14336, disc110_hundredtwelve_221068140740608, disc110_hundredtwelve_442136281481216, disc110_hundredtwelve_neg_112, disc110_hundredtwelve_neg_224, disc110_hundredtwelve_neg_14336, disc110_hundredtwelve_neg_221068140740608, disc110_hundredtwelve_neg_442136281481216, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwelve_14, multiplicity110_hundredtwelve_28, multiplicity110_hundredtwelve_112, multiplicity110_hundredtwelve_224, not_quarticArith110_hundredtwelve, not_quarticArith110_hundredtwelve_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredtwelve_1_1 : arithC (112) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_1_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_1_2 : arithC (112) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_1_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_1_7 : arithC (112) 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_1_7, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_1_14 : arithC (112) 1 14 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_1_14, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_2_1 : arithC (112) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_2_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_2_2 : arithC (112) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_2_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_2_7 : arithC (112) 2 7 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_2_7, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_2_14 : arithC (112) 2 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_2_14, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_7_1 : arithC (112) 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_7_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_7_2 : arithC (112) 7 2 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_7_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_7_7 : arithC (112) 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_7_7, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_7_14 : arithC (112) 7 14 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_7_14, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_14_1 : arithC (112) 14 1 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_14_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_14_2 : arithC (112) 14 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_14_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_14_7 : arithC (112) 14 7 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_14_7, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]
theorem arithC_hundredtwelve_14_14 : arithC (112) 14 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwelve_14_14, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwelve_7, oddPart110_hundredtwelve_14, totient_two_val, totient_four_val, totient110_hundredtwelve_14, totient110_hundredtwelve_28]

/-- The base alternating sum over `{2, 7}` at `k = 112`: exact value `361 / 1176`. -/
theorem deltaSumOver_hundredtwelve_2_7 : deltaSumOver (112) {2, 7} = 361 / 1176 := by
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
  norm_num [arithC_hundredtwelve_1_1, arithC_hundredtwelve_1_2, arithC_hundredtwelve_1_7, arithC_hundredtwelve_1_14, arithC_hundredtwelve_2_1, arithC_hundredtwelve_2_2, arithC_hundredtwelve_2_7, arithC_hundredtwelve_2_14, arithC_hundredtwelve_7_1, arithC_hundredtwelve_7_2, arithC_hundredtwelve_7_7, arithC_hundredtwelve_7_14, arithC_hundredtwelve_14_1, arithC_hundredtwelve_14_2, arithC_hundredtwelve_14_7, arithC_hundredtwelve_14_14]

theorem primeSetUpTo_hundredtwelve_eq : primeSetUpTo 112 = insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 112`, `yB = 112`: exact value `315376386988505595844747088054004625074586090881440809172301139225216389491258421785968289253110153089 / 1661167105734190468481100788105576499119081835491453364371729328610874042341258418248067579904000000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredtwelve_primeSetUpTo_112 :
    deltaSumOver (112) (primeSetUpTo 112) = 315376386988505595844747088054004625074586090881440809172301139225216389491258421785968289253110153089 / 1661167105734190468481100788105576499119081835491453364371729328610874042341258418248067579904000000000 := by
  have hP110_hundredtwelve_109 : ∀ q' ∈ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_109 : (109 : ℕ) ∉ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_109 : D2InvAtPrime (112 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_107 : ∀ q' ∈ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_107 : (107 : ℕ) ∉ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_107 : D2InvAtPrime (112 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_103 : ∀ q' ∈ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_103 : (103 : ℕ) ∉ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_103 : D2InvAtPrime (112 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_101 : ∀ q' ∈ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_101 : (101 : ℕ) ∉ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_101 : D2InvAtPrime (112 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_97 : D2InvAtPrime (112 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_89 : D2InvAtPrime (112 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_83 : D2InvAtPrime (112 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_79 : D2InvAtPrime (112 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_73 : D2InvAtPrime (112 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_71 : D2InvAtPrime (112 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_67 : D2InvAtPrime (112 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_61 : D2InvAtPrime (112 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_59 : D2InvAtPrime (112 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_53 : D2InvAtPrime (112 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_47 : D2InvAtPrime (112 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_43 : D2InvAtPrime (112 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_41 : D2InvAtPrime (112 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_37 : D2InvAtPrime (112 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_31 : D2InvAtPrime (112 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_29 : D2InvAtPrime (112 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_23 : D2InvAtPrime (112 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7}))))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_19 : D2InvAtPrime (112 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 5 (insert 3 ({2, 7})))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_17 : D2InvAtPrime (112 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_13 : ∀ q' ∈ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_13 : (13 : ℕ) ∉ (insert 11 (insert 5 (insert 3 ({2, 7}))) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_13 : D2InvAtPrime (112 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_11 : ∀ q' ∈ (insert 5 (insert 3 ({2, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_11 : (11 : ℕ) ∉ (insert 5 (insert 3 ({2, 7})) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_11 : D2InvAtPrime (112 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_5 : ∀ q' ∈ (insert 3 ({2, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_5 : (5 : ℕ) ∉ (insert 3 ({2, 7}) : Finset ℕ) := by decide
  have hD2110_hundredtwelve_5 : D2InvAtPrime (112 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwelve_3 : ∀ q' ∈ ({2, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm110_hundredtwelve_3 : (3 : ℕ) ∉ ({2, 7} : Finset ℕ) := by decide
  have hD2110_hundredtwelve_3 : D2InvAtPrime (112 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredtwelve_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm110_hundredtwelve_109 hP110_hundredtwelve_109 hD2110_hundredtwelve_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm110_hundredtwelve_107 hP110_hundredtwelve_107 hD2110_hundredtwelve_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm110_hundredtwelve_103 hP110_hundredtwelve_103 hD2110_hundredtwelve_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm110_hundredtwelve_101 hP110_hundredtwelve_101 hD2110_hundredtwelve_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm110_hundredtwelve_97 hP110_hundredtwelve_97 hD2110_hundredtwelve_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm110_hundredtwelve_89 hP110_hundredtwelve_89 hD2110_hundredtwelve_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm110_hundredtwelve_83 hP110_hundredtwelve_83 hD2110_hundredtwelve_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm110_hundredtwelve_79 hP110_hundredtwelve_79 hD2110_hundredtwelve_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm110_hundredtwelve_73 hP110_hundredtwelve_73 hD2110_hundredtwelve_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm110_hundredtwelve_71 hP110_hundredtwelve_71 hD2110_hundredtwelve_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm110_hundredtwelve_67 hP110_hundredtwelve_67 hD2110_hundredtwelve_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm110_hundredtwelve_61 hP110_hundredtwelve_61 hD2110_hundredtwelve_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm110_hundredtwelve_59 hP110_hundredtwelve_59 hD2110_hundredtwelve_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm110_hundredtwelve_53 hP110_hundredtwelve_53 hD2110_hundredtwelve_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm110_hundredtwelve_47 hP110_hundredtwelve_47 hD2110_hundredtwelve_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm110_hundredtwelve_43 hP110_hundredtwelve_43 hD2110_hundredtwelve_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm110_hundredtwelve_41 hP110_hundredtwelve_41 hD2110_hundredtwelve_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm110_hundredtwelve_37 hP110_hundredtwelve_37 hD2110_hundredtwelve_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm110_hundredtwelve_31 hP110_hundredtwelve_31 hD2110_hundredtwelve_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm110_hundredtwelve_29 hP110_hundredtwelve_29 hD2110_hundredtwelve_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm110_hundredtwelve_23 hP110_hundredtwelve_23 hD2110_hundredtwelve_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm110_hundredtwelve_19 hP110_hundredtwelve_19 hD2110_hundredtwelve_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm110_hundredtwelve_17 hP110_hundredtwelve_17 hD2110_hundredtwelve_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm110_hundredtwelve_13 hP110_hundredtwelve_13 hD2110_hundredtwelve_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm110_hundredtwelve_11 hP110_hundredtwelve_11 hD2110_hundredtwelve_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm110_hundredtwelve_5 hP110_hundredtwelve_5 hD2110_hundredtwelve_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm110_hundredtwelve_3 hP110_hundredtwelve_3 hD2110_hundredtwelve_3, deltaSumOver_hundredtwelve_2_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 112`** (`yB = 112`, value `315376386988505595844747088054004625074586090881440809172301139225216389491258421785968289253110153089 / 1661167105734190468481100788105576499119081835491453364371729328610874042341258418248067579904000000000 > 0`). -/
theorem deltaBasePosFour_hundredtwelve : DeltaBasePosFour (112 : ℤ) := by
  refine ⟨112, by norm_num, ?_⟩
  rw [deltaSumOver_hundredtwelve_primeSetUpTo_112]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 7 (112 : ℚ) = 1`, witness prime `7` for `HrAll`. -/
theorem padicValRat_7_hundredtwelve : padicValRat 7 (112 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h2 : padicValRat 7 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 7)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (7 ∣ 2) by norm_num)]
  have hrval : padicValRat 7 (7 : ℚ) = 1 := by
    have h := padicValRat.self (p := 7) (by norm_num : (1 : ℕ) < 7)
    simpa using h
  rw [show (112 : ℚ) = (2 ^ 4) * 7 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 112` discharged** (witness prime 7, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredtwelve : HrAll (112 : ℤ) :=
  HrAll_of_val_mem ⟨7, by norm_num, by norm_num, Or.inl padicValRat_7_hundredtwelve⟩

/-- **Master-route corollary at `k = 112`: `(A 112).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 112`, `AbcConjecture`, and `HTADFour 112`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredtwelve_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (112 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (112 : ℤ)) :
    (A (112 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨56, by norm_num⟩ hrAll_hundredtwelve deltaBasePosFour_hundredtwelve hU habc hhtad

/-! ## k = 116 (witness prime 29, base primes {2, 29}) -/

theorem squarefree110_hundredsixteen_nat_58 : Squarefree (58 : ℕ) := by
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

theorem sqfInt110_hundredsixteen_base_29 : sqfInt (29 : ℤ) = 29 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 29).squarefree)
theorem sqfInt110_hundredsixteen_base_58 : sqfInt (58 : ℤ) = 58 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree110_hundredsixteen_nat_58)
theorem sqfInt110_hundredsixteen_self : sqfInt (116 : ℤ) = 29 := by
  rw [show (116 : ℤ) = (29 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredsixteen_base_29]
theorem sqfInt110_hundredsixteen_four : sqfInt (464 : ℤ) = 29 := by
  rw [show (464 : ℤ) = (116 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt110_hundredsixteen_self]
theorem sqfInt110_hundredsixteen_116 : sqfInt (116 : ℤ) = 29 := by
  rw [show (116 : ℤ) = (29 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredsixteen_base_29]
theorem sqfInt110_hundredsixteen_neg_116 : sqfInt (-116 : ℤ) = -29 := by
  rw [show (-116 : ℤ) = -(116 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredsixteen_116]
theorem sqfInt110_hundredsixteen_232 : sqfInt (232 : ℤ) = 58 := by
  rw [show (232 : ℤ) = (58 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredsixteen_base_58]
theorem sqfInt110_hundredsixteen_neg_232 : sqfInt (-232 : ℤ) = -58 := by
  rw [show (-232 : ℤ) = -(232 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredsixteen_232]
theorem sqfInt110_hundredsixteen_62277025792 : sqfInt (62277025792 : ℤ) = 58 := by
  rw [show (62277025792 : ℤ) = (58 : ℤ) * (32768 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredsixteen_base_58]
theorem sqfInt110_hundredsixteen_neg_62277025792 : sqfInt (-62277025792 : ℤ) = -58 := by
  rw [show (-62277025792 : ℤ) = -(62277025792 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredsixteen_62277025792]
theorem sqfInt110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936 : sqfInt (740085145765197618270880795955923151283642775095275669159936 : ℤ) = 29 := by
  rw [show (740085145765197618270880795955923151283642775095275669159936 : ℤ) = (29 : ℤ) * (159750359749764658288155164672 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredsixteen_base_29]
theorem sqfInt110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936 : sqfInt (-740085145765197618270880795955923151283642775095275669159936 : ℤ) = -29 := by
  rw [show (-740085145765197618270880795955923151283642775095275669159936 : ℤ) = -(740085145765197618270880795955923151283642775095275669159936 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936]
theorem sqfInt110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872 : sqfInt (1480170291530395236541761591911846302567285550190551338319872 : ℤ) = 58 := by
  rw [show (1480170291530395236541761591911846302567285550190551338319872 : ℤ) = (58 : ℤ) * (159750359749764658288155164672 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredsixteen_base_58]
theorem sqfInt110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872 : sqfInt (-1480170291530395236541761591911846302567285550190551338319872 : ℤ) = -58 := by
  rw [show (-1480170291530395236541761591911846302567285550190551338319872 : ℤ) = -(1480170291530395236541761591911846302567285550190551338319872 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872]

theorem disc110_hundredsixteen_116 : (quadDisc (sqfInt (116 : ℤ))).natAbs = 29 := by
  rw [sqfInt110_hundredsixteen_116]; norm_num [quadDisc]
theorem disc110_hundredsixteen_232 : (quadDisc (sqfInt (232 : ℤ))).natAbs = 232 := by
  rw [sqfInt110_hundredsixteen_232]; norm_num [quadDisc]
theorem disc110_hundredsixteen_62277025792 : (quadDisc (sqfInt (62277025792 : ℤ))).natAbs = 232 := by
  rw [sqfInt110_hundredsixteen_62277025792]; norm_num [quadDisc]
theorem disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936 : (quadDisc (sqfInt (740085145765197618270880795955923151283642775095275669159936 : ℤ))).natAbs = 29 := by
  rw [sqfInt110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936]; norm_num [quadDisc]
theorem disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872 : (quadDisc (sqfInt (1480170291530395236541761591911846302567285550190551338319872 : ℤ))).natAbs = 232 := by
  rw [sqfInt110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872]; norm_num [quadDisc]
theorem disc110_hundredsixteen_neg_116 : (quadDisc (sqfInt (-116 : ℤ))).natAbs = 116 := by
  rw [sqfInt110_hundredsixteen_neg_116]; norm_num [quadDisc]
theorem disc110_hundredsixteen_neg_232 : (quadDisc (sqfInt (-232 : ℤ))).natAbs = 232 := by
  rw [sqfInt110_hundredsixteen_neg_232]; norm_num [quadDisc]
theorem disc110_hundredsixteen_neg_62277025792 : (quadDisc (sqfInt (-62277025792 : ℤ))).natAbs = 232 := by
  rw [sqfInt110_hundredsixteen_neg_62277025792]; norm_num [quadDisc]
theorem disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936 : (quadDisc (sqfInt (-740085145765197618270880795955923151283642775095275669159936 : ℤ))).natAbs = 116 := by
  rw [sqfInt110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936]; norm_num [quadDisc]
theorem disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872 : (quadDisc (sqfInt (-1480170291530395236541761591911846302567285550190551338319872 : ℤ))).natAbs = 232 := by
  rw [sqfInt110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872]; norm_num [quadDisc]

theorem not_quarticArith110_hundredsixteen (l : ℕ) : ¬ quarticArith l (116 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_hundredsixteen_self] at h <;> norm_num at h

theorem not_quarticArith110_hundredsixteen_four (l : ℕ) : ¬ quarticArith l (464 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_hundredsixteen_four] at h <;> norm_num at h

theorem factorization110_hundredsixteen_29 : (29 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization110_hundredsixteen_58 : (58 : ℕ).factorization 2 = 1 := by
  rw [show (58 : ℕ) = 2 * 29 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 29) by norm_num)]
theorem factorization110_hundredsixteen_116 : (116 : ℕ).factorization 2 = 2 := by
  rw [show (116 : ℕ) = 2 ^ 2 * 29 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 29) by norm_num)]
theorem factorization110_hundredsixteen_232 : (232 : ℕ).factorization 2 = 3 := by
  rw [show (232 : ℕ) = 2 ^ 3 * 29 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 29) by norm_num)]

theorem multiplicity110_hundredsixteen_58 : multiplicity 2 (58 : ℕ) = 1 := by
  rw [← Nat.factorization_def 58 Nat.prime_two]; exact factorization110_hundredsixteen_58
theorem multiplicity110_hundredsixteen_116 : multiplicity 2 (116 : ℕ) = 2 := by
  rw [← Nat.factorization_def 116 Nat.prime_two]; exact factorization110_hundredsixteen_116
theorem multiplicity110_hundredsixteen_232 : multiplicity 2 (232 : ℕ) = 3 := by
  rw [← Nat.factorization_def 232 Nat.prime_two]; exact factorization110_hundredsixteen_232
theorem oddPart110_hundredsixteen_29 : oddPartN 29 = 29 := by
  unfold oddPartN; rw [factorization110_hundredsixteen_29]; norm_num
theorem oddPart110_hundredsixteen_58 : oddPartN 58 = 29 := by
  unfold oddPartN; rw [factorization110_hundredsixteen_58]; norm_num
theorem totient110_hundredsixteen_58 : (58 : ℕ).totient = 28 := by decide
theorem totient110_hundredsixteen_116 : (116 : ℕ).totient = 56 := by decide

theorem d2arith_hundredsixteen_1_1 : d2arith 1 1 (116) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_1_2 : d2arith 1 2 (116) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_1_29 : d2arith 1 29 (116) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_1_58 : d2arith 1 58 (116) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_2_1 : d2arith 2 1 (116) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_2_2 : d2arith 2 2 (116) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_2_29 : d2arith 2 29 (116) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_2_58 : d2arith 2 58 (116) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_29_1 : d2arith 29 1 (116) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_29_2 : d2arith 29 2 (116) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_29_29 : d2arith 29 29 (116) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_29_58 : d2arith 29 58 (116) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_58_1 : d2arith 58 1 (116) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_58_2 : d2arith 58 2 (116) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_58_29 : d2arith 58 29 (116) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredsixteen_58_58 : d2arith 58 58 (116) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredsixteen_116, disc110_hundredsixteen_232, disc110_hundredsixteen_62277025792, disc110_hundredsixteen_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_1480170291530395236541761591911846302567285550190551338319872, disc110_hundredsixteen_neg_116, disc110_hundredsixteen_neg_232, disc110_hundredsixteen_neg_62277025792, disc110_hundredsixteen_neg_740085145765197618270880795955923151283642775095275669159936, disc110_hundredsixteen_neg_1480170291530395236541761591911846302567285550190551338319872, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredsixteen_58, multiplicity110_hundredsixteen_116, multiplicity110_hundredsixteen_232, not_quarticArith110_hundredsixteen, not_quarticArith110_hundredsixteen_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredsixteen_1_1 : arithC (116) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_1_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_1_2 : arithC (116) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_1_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_1_29 : arithC (116) 1 29 = 1 / 812 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_1_29, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_1_58 : arithC (116) 1 58 = 1 / 3248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_1_58, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_2_1 : arithC (116) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_2_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_2_2 : arithC (116) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_2_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_2_29 : arithC (116) 2 29 = 1 / 3248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_2_29, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_2_58 : arithC (116) 2 58 = 1 / 6496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_2_58, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_29_1 : arithC (116) 29 1 = 1 / 812 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_29_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_29_2 : arithC (116) 29 2 = 1 / 3248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_29_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_29_29 : arithC (116) 29 29 = 1 / 23548 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_29_29, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_29_58 : arithC (116) 29 58 = 1 / 94192 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_29_58, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_58_1 : arithC (116) 58 1 = 1 / 3248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_58_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_58_2 : arithC (116) 58 2 = 1 / 6496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_58_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_58_29 : arithC (116) 58 29 = 1 / 94192 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_58_29, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]
theorem arithC_hundredsixteen_58_58 : arithC (116) 58 58 = 1 / 188384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredsixteen_58_58, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredsixteen_29, oddPart110_hundredsixteen_58, totient_two_val, totient_four_val, totient110_hundredsixteen_58, totient110_hundredsixteen_116]

/-- The base alternating sum over `{2, 29}` at `k = 116`: exact value `58585 / 188384`. -/
theorem deltaSumOver_hundredsixteen_2_29 : deltaSumOver (116) {2, 29} = 58585 / 188384 := by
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
  norm_num [arithC_hundredsixteen_1_1, arithC_hundredsixteen_1_2, arithC_hundredsixteen_1_29, arithC_hundredsixteen_1_58, arithC_hundredsixteen_2_1, arithC_hundredsixteen_2_2, arithC_hundredsixteen_2_29, arithC_hundredsixteen_2_58, arithC_hundredsixteen_29_1, arithC_hundredsixteen_29_2, arithC_hundredsixteen_29_29, arithC_hundredsixteen_29_58, arithC_hundredsixteen_58_1, arithC_hundredsixteen_58_2, arithC_hundredsixteen_58_29, arithC_hundredsixteen_58_58]

theorem primeSetUpTo_hundredsixteen_eq : primeSetUpTo 116 = insert 113 (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 116`, `yB = 116`: exact value `2755386424792069462167209802031535939245870515821777262650936539960402993347553487620907309892608935355491 / 14954811529757755979199899464649000193890141862665458117035245131481022854450086544682685966791475200000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredsixteen_primeSetUpTo_116 :
    deltaSumOver (116) (primeSetUpTo 116) = 2755386424792069462167209802031535939245870515821777262650936539960402993347553487620907309892608935355491 / 14954811529757755979199899464649000193890141862665458117035245131481022854450086544682685966791475200000000 := by
  have hP110_hundredsixteen_113 : ∀ q' ∈ (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_113 : (113 : ℕ) ∉ (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_113 : D2InvAtPrime (116 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_109 : ∀ q' ∈ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_109 : (109 : ℕ) ∉ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_109 : D2InvAtPrime (116 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_107 : ∀ q' ∈ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_107 : (107 : ℕ) ∉ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_107 : D2InvAtPrime (116 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_103 : ∀ q' ∈ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_103 : (103 : ℕ) ∉ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_103 : D2InvAtPrime (116 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_101 : ∀ q' ∈ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_101 : (101 : ℕ) ∉ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_101 : D2InvAtPrime (116 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_97 : D2InvAtPrime (116 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_89 : D2InvAtPrime (116 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_83 : D2InvAtPrime (116 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_79 : D2InvAtPrime (116 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_73 : D2InvAtPrime (116 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_71 : D2InvAtPrime (116 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_67 : D2InvAtPrime (116 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_61 : D2InvAtPrime (116 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_59 : D2InvAtPrime (116 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_53 : D2InvAtPrime (116 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_47 : D2InvAtPrime (116 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_43 : D2InvAtPrime (116 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_41 : D2InvAtPrime (116 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_37 : ∀ q' ∈ (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_37 : (37 : ℕ) ∉ (insert 31 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_37 : D2InvAtPrime (116 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_31 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_31 : (31 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_31 : D2InvAtPrime (116 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_23 : D2InvAtPrime (116 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_19 : D2InvAtPrime (116 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29}))))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_17 : D2InvAtPrime (116 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 29})))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_13 : D2InvAtPrime (116 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 29}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 29}))) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_11 : D2InvAtPrime (116 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 29})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 29})) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_7 : D2InvAtPrime (116 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_5 : ∀ q' ∈ (insert 3 ({2, 29}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_5 : (5 : ℕ) ∉ (insert 3 ({2, 29}) : Finset ℕ) := by decide
  have hD2110_hundredsixteen_5 : D2InvAtPrime (116 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredsixteen_3 : ∀ q' ∈ ({2, 29} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm110_hundredsixteen_3 : (3 : ℕ) ∉ ({2, 29} : Finset ℕ) := by decide
  have hD2110_hundredsixteen_3 : D2InvAtPrime (116 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredsixteen_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm110_hundredsixteen_113 hP110_hundredsixteen_113 hD2110_hundredsixteen_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm110_hundredsixteen_109 hP110_hundredsixteen_109 hD2110_hundredsixteen_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm110_hundredsixteen_107 hP110_hundredsixteen_107 hD2110_hundredsixteen_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm110_hundredsixteen_103 hP110_hundredsixteen_103 hD2110_hundredsixteen_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm110_hundredsixteen_101 hP110_hundredsixteen_101 hD2110_hundredsixteen_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm110_hundredsixteen_97 hP110_hundredsixteen_97 hD2110_hundredsixteen_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm110_hundredsixteen_89 hP110_hundredsixteen_89 hD2110_hundredsixteen_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm110_hundredsixteen_83 hP110_hundredsixteen_83 hD2110_hundredsixteen_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm110_hundredsixteen_79 hP110_hundredsixteen_79 hD2110_hundredsixteen_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm110_hundredsixteen_73 hP110_hundredsixteen_73 hD2110_hundredsixteen_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm110_hundredsixteen_71 hP110_hundredsixteen_71 hD2110_hundredsixteen_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm110_hundredsixteen_67 hP110_hundredsixteen_67 hD2110_hundredsixteen_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm110_hundredsixteen_61 hP110_hundredsixteen_61 hD2110_hundredsixteen_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm110_hundredsixteen_59 hP110_hundredsixteen_59 hD2110_hundredsixteen_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm110_hundredsixteen_53 hP110_hundredsixteen_53 hD2110_hundredsixteen_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm110_hundredsixteen_47 hP110_hundredsixteen_47 hD2110_hundredsixteen_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm110_hundredsixteen_43 hP110_hundredsixteen_43 hD2110_hundredsixteen_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm110_hundredsixteen_41 hP110_hundredsixteen_41 hD2110_hundredsixteen_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm110_hundredsixteen_37 hP110_hundredsixteen_37 hD2110_hundredsixteen_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm110_hundredsixteen_31 hP110_hundredsixteen_31 hD2110_hundredsixteen_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm110_hundredsixteen_23 hP110_hundredsixteen_23 hD2110_hundredsixteen_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm110_hundredsixteen_19 hP110_hundredsixteen_19 hD2110_hundredsixteen_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm110_hundredsixteen_17 hP110_hundredsixteen_17 hD2110_hundredsixteen_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm110_hundredsixteen_13 hP110_hundredsixteen_13 hD2110_hundredsixteen_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm110_hundredsixteen_11 hP110_hundredsixteen_11 hD2110_hundredsixteen_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm110_hundredsixteen_7 hP110_hundredsixteen_7 hD2110_hundredsixteen_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm110_hundredsixteen_5 hP110_hundredsixteen_5 hD2110_hundredsixteen_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm110_hundredsixteen_3 hP110_hundredsixteen_3 hD2110_hundredsixteen_3, deltaSumOver_hundredsixteen_2_29]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 116`** (`yB = 116`, value `2755386424792069462167209802031535939245870515821777262650936539960402993347553487620907309892608935355491 / 14954811529757755979199899464649000193890141862665458117035245131481022854450086544682685966791475200000000 > 0`). -/
theorem deltaBasePosFour_hundredsixteen : DeltaBasePosFour (116 : ℤ) := by
  refine ⟨116, by norm_num, ?_⟩
  rw [deltaSumOver_hundredsixteen_primeSetUpTo_116]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 29 (116 : ℚ) = 1`, witness prime `29` for `HrAll`. -/
theorem padicValRat_29_hundredsixteen : padicValRat 29 (116 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have h2 : padicValRat 29 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 29)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (29 ∣ 2) by norm_num)]
  have hrval : padicValRat 29 (29 : ℚ) = 1 := by
    have h := padicValRat.self (p := 29) (by norm_num : (1 : ℕ) < 29)
    simpa using h
  rw [show (116 : ℚ) = (2 ^ 2) * 29 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 116` discharged** (witness prime 29, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredsixteen : HrAll (116 : ℤ) :=
  HrAll_of_val_mem ⟨29, by norm_num, by norm_num, Or.inl padicValRat_29_hundredsixteen⟩

/-- **Master-route corollary at `k = 116`: `(A 116).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 116`, `AbcConjecture`, and `HTADFour 116`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredsixteen_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (116 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (116 : ℤ)) :
    (A (116 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨58, by norm_num⟩ hrAll_hundredsixteen deltaBasePosFour_hundredsixteen hU habc hhtad

/-! ## k = 118 (witness prime 59, base primes {2, 59}) -/

theorem squarefree110_hundredeighteen_nat_118 : Squarefree (118 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 118 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt110_hundredeighteen_base_59 : sqfInt (59 : ℤ) = 59 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 59).squarefree)
theorem sqfInt110_hundredeighteen_base_118 : sqfInt (118 : ℤ) = 118 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree110_hundredeighteen_nat_118)
theorem sqfInt110_hundredeighteen_self : sqfInt (118 : ℤ) = 118 := sqfInt110_hundredeighteen_base_118
theorem sqfInt110_hundredeighteen_four : sqfInt (472 : ℤ) = 118 := by
  rw [show (472 : ℤ) = (118 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt110_hundredeighteen_self]
theorem sqfInt110_hundredeighteen_118 : sqfInt (118 : ℤ) = 118 := sqfInt110_hundredeighteen_base_118
theorem sqfInt110_hundredeighteen_neg_118 : sqfInt (-118 : ℤ) = -118 := by
  rw [show (-118 : ℤ) = -(118 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredeighteen_118]
theorem sqfInt110_hundredeighteen_236 : sqfInt (236 : ℤ) = 59 := by
  rw [show (236 : ℤ) = (59 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredeighteen_base_59]
theorem sqfInt110_hundredeighteen_neg_236 : sqfInt (-236 : ℤ) = -59 := by
  rw [show (-236 : ℤ) = -(236 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredeighteen_236]
theorem sqfInt110_hundredeighteen_68022368771803971584 : sqfInt (68022368771803971584 : ℤ) = 59 := by
  rw [show (68022368771803971584 : ℤ) = (59 : ℤ) * (1073741824 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredeighteen_base_59]
theorem sqfInt110_hundredeighteen_neg_68022368771803971584 : sqfInt (-68022368771803971584 : ℤ) = -59 := by
  rw [show (-68022368771803971584 : ℤ) = -(68022368771803971584 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredeighteen_68022368771803971584]
theorem sqfInt110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : sqfInt (174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : ℤ) = 118 := by
  rw [show (174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : ℤ) = (118 : ℤ) * (1215005410490912278546268284742757764666229262318251978784768 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredeighteen_base_118]
theorem sqfInt110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : sqfInt (-174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : ℤ) = -118 := by
  rw [show (-174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : ℤ) = -(174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232]
theorem sqfInt110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : sqfInt (348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : ℤ) = 59 := by
  rw [show (348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : ℤ) = (59 : ℤ) * (2430010820981824557092536569485515529332458524636503957569536 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredeighteen_base_59]
theorem sqfInt110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : sqfInt (-348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : ℤ) = -59 := by
  rw [show (-348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : ℤ) = -(348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464]

theorem disc110_hundredeighteen_118 : (quadDisc (sqfInt (118 : ℤ))).natAbs = 472 := by
  rw [sqfInt110_hundredeighteen_118]; norm_num [quadDisc]
theorem disc110_hundredeighteen_236 : (quadDisc (sqfInt (236 : ℤ))).natAbs = 236 := by
  rw [sqfInt110_hundredeighteen_236]; norm_num [quadDisc]
theorem disc110_hundredeighteen_68022368771803971584 : (quadDisc (sqfInt (68022368771803971584 : ℤ))).natAbs = 236 := by
  rw [sqfInt110_hundredeighteen_68022368771803971584]; norm_num [quadDisc]
theorem disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : (quadDisc (sqfInt (174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : ℤ))).natAbs = 472 := by
  rw [sqfInt110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232]; norm_num [quadDisc]
theorem disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : (quadDisc (sqfInt (348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : ℤ))).natAbs = 236 := by
  rw [sqfInt110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464]; norm_num [quadDisc]
theorem disc110_hundredeighteen_neg_118 : (quadDisc (sqfInt (-118 : ℤ))).natAbs = 472 := by
  rw [sqfInt110_hundredeighteen_neg_118]; norm_num [quadDisc]
theorem disc110_hundredeighteen_neg_236 : (quadDisc (sqfInt (-236 : ℤ))).natAbs = 59 := by
  rw [sqfInt110_hundredeighteen_neg_236]; norm_num [quadDisc]
theorem disc110_hundredeighteen_neg_68022368771803971584 : (quadDisc (sqfInt (-68022368771803971584 : ℤ))).natAbs = 59 := by
  rw [sqfInt110_hundredeighteen_neg_68022368771803971584]; norm_num [quadDisc]
theorem disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : (quadDisc (sqfInt (-174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232 : ℤ))).natAbs = 472 := by
  rw [sqfInt110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232]; norm_num [quadDisc]
theorem disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : (quadDisc (sqfInt (-348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464 : ℤ))).natAbs = 59 := by
  rw [sqfInt110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464]; norm_num [quadDisc]

theorem not_quarticArith110_hundredeighteen (l : ℕ) : ¬ quarticArith l (118 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_hundredeighteen_self] at h <;> norm_num at h

theorem not_quarticArith110_hundredeighteen_four (l : ℕ) : ¬ quarticArith l (472 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_hundredeighteen_four] at h <;> norm_num at h

theorem factorization110_hundredeighteen_59 : (59 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization110_hundredeighteen_118 : (118 : ℕ).factorization 2 = 1 := by
  rw [show (118 : ℕ) = 2 * 59 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 59) by norm_num)]
theorem factorization110_hundredeighteen_236 : (236 : ℕ).factorization 2 = 2 := by
  rw [show (236 : ℕ) = 2 ^ 2 * 59 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 59) by norm_num)]

theorem multiplicity110_hundredeighteen_118 : multiplicity 2 (118 : ℕ) = 1 := by
  rw [← Nat.factorization_def 118 Nat.prime_two]; exact factorization110_hundredeighteen_118
theorem multiplicity110_hundredeighteen_236 : multiplicity 2 (236 : ℕ) = 2 := by
  rw [← Nat.factorization_def 236 Nat.prime_two]; exact factorization110_hundredeighteen_236
theorem oddPart110_hundredeighteen_59 : oddPartN 59 = 59 := by
  unfold oddPartN; rw [factorization110_hundredeighteen_59]; norm_num
theorem oddPart110_hundredeighteen_118 : oddPartN 118 = 59 := by
  unfold oddPartN; rw [factorization110_hundredeighteen_118]; norm_num
theorem totient110_hundredeighteen_118 : (118 : ℕ).totient = 58 := by decide
theorem totient110_hundredeighteen_236 : (236 : ℕ).totient = 116 := by decide

theorem d2arith_hundredeighteen_1_1 : d2arith 1 1 (118) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_1_2 : d2arith 1 2 (118) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_1_59 : d2arith 1 59 (118) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_1_118 : d2arith 1 118 (118) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_2_1 : d2arith 2 1 (118) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_2_2 : d2arith 2 2 (118) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_2_59 : d2arith 2 59 (118) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_2_118 : d2arith 2 118 (118) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_59_1 : d2arith 59 1 (118) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_59_2 : d2arith 59 2 (118) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_59_59 : d2arith 59 59 (118) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_59_118 : d2arith 59 118 (118) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_118_1 : d2arith 118 1 (118) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_118_2 : d2arith 118 2 (118) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_118_59 : d2arith 118 59 (118) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeighteen_118_118 : d2arith 118 118 (118) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredeighteen_118, disc110_hundredeighteen_236, disc110_hundredeighteen_68022368771803971584, disc110_hundredeighteen_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, disc110_hundredeighteen_neg_118, disc110_hundredeighteen_neg_236, disc110_hundredeighteen_neg_68022368771803971584, disc110_hundredeighteen_neg_174196101407618449355955118797477279853694347072131119543807172498542624292621797112687785507069513385616585696652120031232, disc110_hundredeighteen_neg_348392202815236898711910237594954559707388694144262239087614344997085248585243594225375571014139026771233171393304240062464, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredeighteen_118, multiplicity110_hundredeighteen_236, not_quarticArith110_hundredeighteen, not_quarticArith110_hundredeighteen_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredeighteen_1_1 : arithC (118) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_1_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_1_2 : arithC (118) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_1_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_1_59 : arithC (118) 1 59 = 1 / 6844 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_1_59, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_1_118 : arithC (118) 1 118 = 1 / 27376 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_1_118, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_2_1 : arithC (118) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_2_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_2_2 : arithC (118) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_2_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_2_59 : arithC (118) 2 59 = 1 / 13688 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_2_59, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_2_118 : arithC (118) 2 118 = 1 / 27376 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_2_118, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_59_1 : arithC (118) 59 1 = 1 / 6844 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_59_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_59_2 : arithC (118) 59 2 = 1 / 27376 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_59_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_59_59 : arithC (118) 59 59 = 1 / 403796 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_59_59, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_59_118 : arithC (118) 59 118 = 1 / 1615184 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_59_118, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_118_1 : arithC (118) 118 1 = 1 / 13688 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_118_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_118_2 : arithC (118) 118 2 = 1 / 27376 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_118_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_118_59 : arithC (118) 118 59 = 1 / 807592 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_118_59, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]
theorem arithC_hundredeighteen_118_118 : arithC (118) 118 118 = 1 / 1615184 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeighteen_118_118, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredeighteen_59, oddPart110_hundredeighteen_118, totient_two_val, totient_four_val, totient110_hundredeighteen_118, totient110_hundredeighteen_236]

/-- The base alternating sum over `{2, 59}` at `k = 118`: exact value `504511 / 1615184`. -/
theorem deltaSumOver_hundredeighteen_2_59 : deltaSumOver (118) {2, 59} = 504511 / 1615184 := by
  have hpow : ({2, 59} : Finset ℕ).powerset = {∅, {2}, {59}, {2, 59}} := by decide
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
  norm_num [arithC_hundredeighteen_1_1, arithC_hundredeighteen_1_2, arithC_hundredeighteen_1_59, arithC_hundredeighteen_1_118, arithC_hundredeighteen_2_1, arithC_hundredeighteen_2_2, arithC_hundredeighteen_2_59, arithC_hundredeighteen_2_118, arithC_hundredeighteen_59_1, arithC_hundredeighteen_59_2, arithC_hundredeighteen_59_59, arithC_hundredeighteen_59_118, arithC_hundredeighteen_118_1, arithC_hundredeighteen_118_2, arithC_hundredeighteen_118_59, arithC_hundredeighteen_118_118]

theorem primeSetUpTo_hundredeighteen_eq : primeSetUpTo 118 = insert 113 (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 118`, `yB = 118`: exact value `13812044187017452391877073951295713368155271751186987322240934184479173312714054788984600724763153425949983 / 74774057648788779895999497323245000969450709313327290585176225657405114272250432723413429833957376000000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredeighteen_primeSetUpTo_118 :
    deltaSumOver (118) (primeSetUpTo 118) = 13812044187017452391877073951295713368155271751186987322240934184479173312714054788984600724763153425949983 / 74774057648788779895999497323245000969450709313327290585176225657405114272250432723413429833957376000000000 := by
  have hP110_hundredeighteen_113 : ∀ q' ∈ (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_113 : (113 : ℕ) ∉ (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_113 : D2InvAtPrime (118 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_109 : ∀ q' ∈ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_109 : (109 : ℕ) ∉ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_109 : D2InvAtPrime (118 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_107 : ∀ q' ∈ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_107 : (107 : ℕ) ∉ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_107 : D2InvAtPrime (118 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_103 : ∀ q' ∈ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_103 : (103 : ℕ) ∉ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_103 : D2InvAtPrime (118 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_101 : ∀ q' ∈ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_101 : (101 : ℕ) ∉ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_101 : D2InvAtPrime (118 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_97 : D2InvAtPrime (118 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_89 : D2InvAtPrime (118 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_83 : D2InvAtPrime (118 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_79 : D2InvAtPrime (118 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_73 : D2InvAtPrime (118 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_71 : D2InvAtPrime (118 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_67 : ∀ q' ∈ (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_67 : (67 : ℕ) ∉ (insert 61 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_67 : D2InvAtPrime (118 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_61 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_61 : (61 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_61 : D2InvAtPrime (118 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_53 : D2InvAtPrime (118 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_47 : D2InvAtPrime (118 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_43 : D2InvAtPrime (118 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_41 : D2InvAtPrime (118 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_37 : D2InvAtPrime (118 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_31 : D2InvAtPrime (118 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_29 : D2InvAtPrime (118 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_23 : D2InvAtPrime (118 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_19 : D2InvAtPrime (118 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59}))))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_17 : D2InvAtPrime (118 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 59})))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_13 : D2InvAtPrime (118 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 59}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 59}))) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_11 : D2InvAtPrime (118 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 59})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 59})) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_7 : D2InvAtPrime (118 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_5 : ∀ q' ∈ (insert 3 ({2, 59}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_5 : (5 : ℕ) ∉ (insert 3 ({2, 59}) : Finset ℕ) := by decide
  have hD2110_hundredeighteen_5 : D2InvAtPrime (118 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredeighteen_3 : ∀ q' ∈ ({2, 59} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm110_hundredeighteen_3 : (3 : ℕ) ∉ ({2, 59} : Finset ℕ) := by decide
  have hD2110_hundredeighteen_3 : D2InvAtPrime (118 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredeighteen_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm110_hundredeighteen_113 hP110_hundredeighteen_113 hD2110_hundredeighteen_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm110_hundredeighteen_109 hP110_hundredeighteen_109 hD2110_hundredeighteen_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm110_hundredeighteen_107 hP110_hundredeighteen_107 hD2110_hundredeighteen_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm110_hundredeighteen_103 hP110_hundredeighteen_103 hD2110_hundredeighteen_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm110_hundredeighteen_101 hP110_hundredeighteen_101 hD2110_hundredeighteen_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm110_hundredeighteen_97 hP110_hundredeighteen_97 hD2110_hundredeighteen_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm110_hundredeighteen_89 hP110_hundredeighteen_89 hD2110_hundredeighteen_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm110_hundredeighteen_83 hP110_hundredeighteen_83 hD2110_hundredeighteen_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm110_hundredeighteen_79 hP110_hundredeighteen_79 hD2110_hundredeighteen_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm110_hundredeighteen_73 hP110_hundredeighteen_73 hD2110_hundredeighteen_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm110_hundredeighteen_71 hP110_hundredeighteen_71 hD2110_hundredeighteen_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm110_hundredeighteen_67 hP110_hundredeighteen_67 hD2110_hundredeighteen_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm110_hundredeighteen_61 hP110_hundredeighteen_61 hD2110_hundredeighteen_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm110_hundredeighteen_53 hP110_hundredeighteen_53 hD2110_hundredeighteen_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm110_hundredeighteen_47 hP110_hundredeighteen_47 hD2110_hundredeighteen_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm110_hundredeighteen_43 hP110_hundredeighteen_43 hD2110_hundredeighteen_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm110_hundredeighteen_41 hP110_hundredeighteen_41 hD2110_hundredeighteen_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm110_hundredeighteen_37 hP110_hundredeighteen_37 hD2110_hundredeighteen_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm110_hundredeighteen_31 hP110_hundredeighteen_31 hD2110_hundredeighteen_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm110_hundredeighteen_29 hP110_hundredeighteen_29 hD2110_hundredeighteen_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm110_hundredeighteen_23 hP110_hundredeighteen_23 hD2110_hundredeighteen_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm110_hundredeighteen_19 hP110_hundredeighteen_19 hD2110_hundredeighteen_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm110_hundredeighteen_17 hP110_hundredeighteen_17 hD2110_hundredeighteen_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm110_hundredeighteen_13 hP110_hundredeighteen_13 hD2110_hundredeighteen_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm110_hundredeighteen_11 hP110_hundredeighteen_11 hD2110_hundredeighteen_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm110_hundredeighteen_7 hP110_hundredeighteen_7 hD2110_hundredeighteen_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm110_hundredeighteen_5 hP110_hundredeighteen_5 hD2110_hundredeighteen_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm110_hundredeighteen_3 hP110_hundredeighteen_3 hD2110_hundredeighteen_3, deltaSumOver_hundredeighteen_2_59]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 118`** (`yB = 118`, value `13812044187017452391877073951295713368155271751186987322240934184479173312714054788984600724763153425949983 / 74774057648788779895999497323245000969450709313327290585176225657405114272250432723413429833957376000000000 > 0`). -/
theorem deltaBasePosFour_hundredeighteen : DeltaBasePosFour (118 : ℤ) := by
  refine ⟨118, by norm_num, ?_⟩
  rw [deltaSumOver_hundredeighteen_primeSetUpTo_118]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 59 (118 : ℚ) = 1`, witness prime `59` for `HrAll`. -/
theorem padicValRat_59_hundredeighteen : padicValRat 59 (118 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  have h2 : padicValRat 59 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 59)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (59 ∣ 2) by norm_num)]
  have hrval : padicValRat 59 (59 : ℚ) = 1 := by
    have h := padicValRat.self (p := 59) (by norm_num : (1 : ℕ) < 59)
    simpa using h
  rw [show (118 : ℚ) = 2 * 59 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 118` discharged** (witness prime 59, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredeighteen : HrAll (118 : ℤ) :=
  HrAll_of_val_mem ⟨59, by norm_num, by norm_num, Or.inl padicValRat_59_hundredeighteen⟩

/-- **Master-route corollary at `k = 118`: `(A 118).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 118`, `AbcConjecture`, and `HTADFour 118`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredeighteen_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (118 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (118 : ℤ)) :
    (A (118 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨59, by norm_num⟩ hrAll_hundredeighteen deltaBasePosFour_hundredeighteen hU habc hhtad

/-! ## k = -38 (witness prime 19, base primes {2, 19}) -/

theorem squarefree110_neg_thirtyeight_nat_38 : Squarefree (38 : ℕ) := by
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

theorem sqfInt110_neg_thirtyeight_base_19 : sqfInt (19 : ℤ) = 19 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 19).squarefree)
theorem sqfInt110_neg_thirtyeight_base_38 : sqfInt (38 : ℤ) = 38 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree110_neg_thirtyeight_nat_38)
theorem sqfInt110_neg_thirtyeight_self : sqfInt (-38 : ℤ) = -38 := by
  rw [show (-38 : ℤ) = -(38 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_neg_thirtyeight_base_38]
theorem sqfInt110_neg_thirtyeight_four : sqfInt (-152 : ℤ) = -38 := by
  rw [show (-152 : ℤ) = (-38 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt110_neg_thirtyeight_self]
theorem sqfInt110_neg_thirtyeight_38 : sqfInt (38 : ℤ) = 38 := sqfInt110_neg_thirtyeight_base_38
theorem sqfInt110_neg_thirtyeight_neg_38 : sqfInt (-38 : ℤ) = -38 := by
  rw [show (-38 : ℤ) = -(38 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_neg_thirtyeight_38]
theorem sqfInt110_neg_thirtyeight_76 : sqfInt (76 : ℤ) = 19 := by
  rw [show (76 : ℤ) = (19 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_neg_thirtyeight_base_19]
theorem sqfInt110_neg_thirtyeight_neg_76 : sqfInt (-76 : ℤ) = -19 := by
  rw [show (-76 : ℤ) = -(76 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_neg_thirtyeight_76]
theorem sqfInt110_neg_thirtyeight_19922944 : sqfInt (19922944 : ℤ) = 19 := by
  rw [show (19922944 : ℤ) = (19 : ℤ) * (1024 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_neg_thirtyeight_base_19]
theorem sqfInt110_neg_thirtyeight_neg_19922944 : sqfInt (-19922944 : ℤ) = -19 := by
  rw [show (-19922944 : ℤ) = -(19922944 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_neg_thirtyeight_19922944]
theorem sqfInt110_neg_thirtyeight_1037261684426834491014632701952 : sqfInt (1037261684426834491014632701952 : ℤ) = 38 := by
  rw [show (1037261684426834491014632701952 : ℤ) = (38 : ℤ) * (165216101262848 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_neg_thirtyeight_base_38]
theorem sqfInt110_neg_thirtyeight_neg_1037261684426834491014632701952 : sqfInt (-1037261684426834491014632701952 : ℤ) = -38 := by
  rw [show (-1037261684426834491014632701952 : ℤ) = -(1037261684426834491014632701952 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_neg_thirtyeight_1037261684426834491014632701952]
theorem sqfInt110_neg_thirtyeight_2074523368853668982029265403904 : sqfInt (2074523368853668982029265403904 : ℤ) = 19 := by
  rw [show (2074523368853668982029265403904 : ℤ) = (19 : ℤ) * (330432202525696 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_neg_thirtyeight_base_19]
theorem sqfInt110_neg_thirtyeight_neg_2074523368853668982029265403904 : sqfInt (-2074523368853668982029265403904 : ℤ) = -19 := by
  rw [show (-2074523368853668982029265403904 : ℤ) = -(2074523368853668982029265403904 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_neg_thirtyeight_2074523368853668982029265403904]

theorem disc110_neg_thirtyeight_38 : (quadDisc (sqfInt (38 : ℤ))).natAbs = 152 := by
  rw [sqfInt110_neg_thirtyeight_38]; norm_num [quadDisc]
theorem disc110_neg_thirtyeight_76 : (quadDisc (sqfInt (76 : ℤ))).natAbs = 76 := by
  rw [sqfInt110_neg_thirtyeight_76]; norm_num [quadDisc]
theorem disc110_neg_thirtyeight_19922944 : (quadDisc (sqfInt (19922944 : ℤ))).natAbs = 76 := by
  rw [sqfInt110_neg_thirtyeight_19922944]; norm_num [quadDisc]
theorem disc110_neg_thirtyeight_1037261684426834491014632701952 : (quadDisc (sqfInt (1037261684426834491014632701952 : ℤ))).natAbs = 152 := by
  rw [sqfInt110_neg_thirtyeight_1037261684426834491014632701952]; norm_num [quadDisc]
theorem disc110_neg_thirtyeight_2074523368853668982029265403904 : (quadDisc (sqfInt (2074523368853668982029265403904 : ℤ))).natAbs = 76 := by
  rw [sqfInt110_neg_thirtyeight_2074523368853668982029265403904]; norm_num [quadDisc]
theorem disc110_neg_thirtyeight_neg_38 : (quadDisc (sqfInt (-38 : ℤ))).natAbs = 152 := by
  rw [sqfInt110_neg_thirtyeight_neg_38]; norm_num [quadDisc]
theorem disc110_neg_thirtyeight_neg_76 : (quadDisc (sqfInt (-76 : ℤ))).natAbs = 19 := by
  rw [sqfInt110_neg_thirtyeight_neg_76]; norm_num [quadDisc]
theorem disc110_neg_thirtyeight_neg_19922944 : (quadDisc (sqfInt (-19922944 : ℤ))).natAbs = 19 := by
  rw [sqfInt110_neg_thirtyeight_neg_19922944]; norm_num [quadDisc]
theorem disc110_neg_thirtyeight_neg_1037261684426834491014632701952 : (quadDisc (sqfInt (-1037261684426834491014632701952 : ℤ))).natAbs = 152 := by
  rw [sqfInt110_neg_thirtyeight_neg_1037261684426834491014632701952]; norm_num [quadDisc]
theorem disc110_neg_thirtyeight_neg_2074523368853668982029265403904 : (quadDisc (sqfInt (-2074523368853668982029265403904 : ℤ))).natAbs = 19 := by
  rw [sqfInt110_neg_thirtyeight_neg_2074523368853668982029265403904]; norm_num [quadDisc]

theorem not_quarticArith110_neg_thirtyeight (l : ℕ) : ¬ quarticArith l (-38 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_neg_thirtyeight_self] at h <;> norm_num at h

theorem not_quarticArith110_neg_thirtyeight_four (l : ℕ) : ¬ quarticArith l (-152 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_neg_thirtyeight_four] at h <;> norm_num at h

theorem factorization110_neg_thirtyeight_19 : (19 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization110_neg_thirtyeight_38 : (38 : ℕ).factorization 2 = 1 := by
  rw [show (38 : ℕ) = 2 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]
theorem factorization110_neg_thirtyeight_76 : (76 : ℕ).factorization 2 = 2 := by
  rw [show (76 : ℕ) = 2 ^ 2 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]

theorem multiplicity110_neg_thirtyeight_38 : multiplicity 2 (38 : ℕ) = 1 := by
  rw [← Nat.factorization_def 38 Nat.prime_two]; exact factorization110_neg_thirtyeight_38
theorem multiplicity110_neg_thirtyeight_76 : multiplicity 2 (76 : ℕ) = 2 := by
  rw [← Nat.factorization_def 76 Nat.prime_two]; exact factorization110_neg_thirtyeight_76
theorem oddPart110_neg_thirtyeight_19 : oddPartN 19 = 19 := by
  unfold oddPartN; rw [factorization110_neg_thirtyeight_19]; norm_num
theorem oddPart110_neg_thirtyeight_38 : oddPartN 38 = 19 := by
  unfold oddPartN; rw [factorization110_neg_thirtyeight_38]; norm_num
theorem totient110_neg_thirtyeight_38 : (38 : ℕ).totient = 18 := by decide
theorem totient110_neg_thirtyeight_76 : (76 : ℕ).totient = 36 := by decide

theorem d2arith_neg_thirtyeight_1_1 : d2arith 1 1 (-38) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_1_2 : d2arith 1 2 (-38) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_1_19 : d2arith 1 19 (-38) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_1_38 : d2arith 1 38 (-38) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_2_1 : d2arith 2 1 (-38) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_2_2 : d2arith 2 2 (-38) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_2_19 : d2arith 2 19 (-38) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_2_38 : d2arith 2 38 (-38) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_19_1 : d2arith 19 1 (-38) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_19_2 : d2arith 19 2 (-38) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_19_19 : d2arith 19 19 (-38) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_19_38 : d2arith 19 38 (-38) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_38_1 : d2arith 38 1 (-38) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_38_2 : d2arith 38 2 (-38) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_38_19 : d2arith 38 19 (-38) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_thirtyeight_38_38 : d2arith 38 38 (-38) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_neg_thirtyeight_38, disc110_neg_thirtyeight_76, disc110_neg_thirtyeight_19922944, disc110_neg_thirtyeight_1037261684426834491014632701952, disc110_neg_thirtyeight_2074523368853668982029265403904, disc110_neg_thirtyeight_neg_38, disc110_neg_thirtyeight_neg_76, disc110_neg_thirtyeight_neg_19922944, disc110_neg_thirtyeight_neg_1037261684426834491014632701952, disc110_neg_thirtyeight_neg_2074523368853668982029265403904, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_neg_thirtyeight_38, multiplicity110_neg_thirtyeight_76, not_quarticArith110_neg_thirtyeight, not_quarticArith110_neg_thirtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_thirtyeight_1_1 : arithC (-38) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_1_2 : arithC (-38) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_1_19 : arithC (-38) 1 19 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_1_19, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_1_38 : arithC (-38) 1 38 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_1_38, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_2_1 : arithC (-38) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_2_2 : arithC (-38) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_2_19 : arithC (-38) 2 19 = 1 / 1368 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_2_19, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_2_38 : arithC (-38) 2 38 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_2_38, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_19_1 : arithC (-38) 19 1 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_19_1, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_19_2 : arithC (-38) 19 2 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_19_2, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_19_19 : arithC (-38) 19 19 = 1 / 12996 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_19_19, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_19_38 : arithC (-38) 19 38 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_19_38, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_38_1 : arithC (-38) 38 1 = 1 / 1368 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_38_1, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_38_2 : arithC (-38) 38 2 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_38_2, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_38_19 : arithC (-38) 38 19 = 1 / 25992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_38_19, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]
theorem arithC_neg_thirtyeight_38_38 : arithC (-38) 38 38 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_thirtyeight_38_38, oddPartN_one_val, oddPartN_two_val, oddPart110_neg_thirtyeight_19, oddPart110_neg_thirtyeight_38, totient_two_val, totient_four_val, totient110_neg_thirtyeight_38, totient110_neg_thirtyeight_76]

/-- The base alternating sum over `{2, 19}` at `k = -38`: exact value `16171 / 51984`. -/
theorem deltaSumOver_neg_thirtyeight_2_19 : deltaSumOver (-38) {2, 19} = 16171 / 51984 := by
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
  norm_num [arithC_neg_thirtyeight_1_1, arithC_neg_thirtyeight_1_2, arithC_neg_thirtyeight_1_19, arithC_neg_thirtyeight_1_38, arithC_neg_thirtyeight_2_1, arithC_neg_thirtyeight_2_2, arithC_neg_thirtyeight_2_19, arithC_neg_thirtyeight_2_38, arithC_neg_thirtyeight_19_1, arithC_neg_thirtyeight_19_2, arithC_neg_thirtyeight_19_19, arithC_neg_thirtyeight_19_38, arithC_neg_thirtyeight_38_1, arithC_neg_thirtyeight_38_2, arithC_neg_thirtyeight_38_19, arithC_neg_thirtyeight_38_38]

theorem primeSetUpTo_neg_thirtyeight_eq : primeSetUpTo 38 = insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))) := by decide

/-- The base sum at `k = -38`, `yB = 38`: exact value `660540716265233587052964674787431 / 3542916399918862614051260989440000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_thirtyeight_primeSetUpTo_38 :
    deltaSumOver (-38) (primeSetUpTo 38) = 660540716265233587052964674787431 / 3542916399918862614051260989440000 := by
  have hP110_neg_thirtyeight_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_neg_thirtyeight_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))) : Finset ℕ) := by decide
  have hD2110_neg_thirtyeight_37 : D2InvAtPrime (-38 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_neg_thirtyeight_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_neg_thirtyeight_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))) : Finset ℕ) := by decide
  have hD2110_neg_thirtyeight_31 : D2InvAtPrime (-38 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_neg_thirtyeight_29 : ∀ q' ∈ (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_neg_thirtyeight_29 : (29 : ℕ) ∉ (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))) : Finset ℕ) := by decide
  have hD2110_neg_thirtyeight_29 : D2InvAtPrime (-38 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_neg_thirtyeight_23 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_neg_thirtyeight_23 : (23 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))) : Finset ℕ) := by decide
  have hD2110_neg_thirtyeight_23 : D2InvAtPrime (-38 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_neg_thirtyeight_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_neg_thirtyeight_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))) : Finset ℕ) := by decide
  have hD2110_neg_thirtyeight_17 : D2InvAtPrime (-38 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_neg_thirtyeight_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_neg_thirtyeight_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))) : Finset ℕ) := by decide
  have hD2110_neg_thirtyeight_13 : D2InvAtPrime (-38 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_neg_thirtyeight_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 19}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_neg_thirtyeight_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 19}))) : Finset ℕ) := by decide
  have hD2110_neg_thirtyeight_11 : D2InvAtPrime (-38 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_neg_thirtyeight_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 19})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_neg_thirtyeight_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 19})) : Finset ℕ) := by decide
  have hD2110_neg_thirtyeight_7 : D2InvAtPrime (-38 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_neg_thirtyeight_5 : ∀ q' ∈ (insert 3 ({2, 19}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm110_neg_thirtyeight_5 : (5 : ℕ) ∉ (insert 3 ({2, 19}) : Finset ℕ) := by decide
  have hD2110_neg_thirtyeight_5 : D2InvAtPrime (-38 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_neg_thirtyeight_3 : ∀ q' ∈ ({2, 19} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm110_neg_thirtyeight_3 : (3 : ℕ) ∉ ({2, 19} : Finset ℕ) := by decide
  have hD2110_neg_thirtyeight_3 : D2InvAtPrime (-38 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_thirtyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm110_neg_thirtyeight_37 hP110_neg_thirtyeight_37 hD2110_neg_thirtyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm110_neg_thirtyeight_31 hP110_neg_thirtyeight_31 hD2110_neg_thirtyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm110_neg_thirtyeight_29 hP110_neg_thirtyeight_29 hD2110_neg_thirtyeight_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm110_neg_thirtyeight_23 hP110_neg_thirtyeight_23 hD2110_neg_thirtyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm110_neg_thirtyeight_17 hP110_neg_thirtyeight_17 hD2110_neg_thirtyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm110_neg_thirtyeight_13 hP110_neg_thirtyeight_13 hD2110_neg_thirtyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm110_neg_thirtyeight_11 hP110_neg_thirtyeight_11 hD2110_neg_thirtyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm110_neg_thirtyeight_7 hP110_neg_thirtyeight_7 hD2110_neg_thirtyeight_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm110_neg_thirtyeight_5 hP110_neg_thirtyeight_5 hD2110_neg_thirtyeight_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm110_neg_thirtyeight_3 hP110_neg_thirtyeight_3 hD2110_neg_thirtyeight_3, deltaSumOver_neg_thirtyeight_2_19]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -38`** (`yB = 38`, value `660540716265233587052964674787431 / 3542916399918862614051260989440000 > 0`). -/
theorem deltaBasePosFour_neg_thirtyeight : DeltaBasePosFour (-38 : ℤ) := by
  refine ⟨38, by norm_num, ?_⟩
  rw [deltaSumOver_neg_thirtyeight_primeSetUpTo_38]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 19 (-38 : ℚ) = 1`, witness prime `19` for `HrAll`. -/
theorem padicValRat_19_neg_thirtyeight : padicValRat 19 (-38 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h2 : padicValRat 19 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 19)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (19 ∣ 2) by norm_num)]
  have hrval : padicValRat 19 (19 : ℚ) = 1 := by
    have h := padicValRat.self (p := 19) (by norm_num : (1 : ℕ) < 19)
    simpa using h
  have hneg : padicValRat 19 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 19)]
    simp
  rw [show (-38 : ℚ) = ((-1) * 2) * 19 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), hneg, h2, hrval]
  norm_num

/-- **`HrAll -38` discharged** (witness prime 19, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_thirtyeight : HrAll (-38 : ℤ) :=
  HrAll_of_val_mem ⟨19, by norm_num, by norm_num, Or.inl padicValRat_19_neg_thirtyeight⟩

/-- **Master-route corollary at `k = -38`: `(A -38).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -38`, `AbcConjecture`, and `HTADFour -38`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_thirtyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-38 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-38 : ℤ)) :
    (A (-38 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-19, by norm_num⟩ hrAll_neg_thirtyeight deltaBasePosFour_neg_thirtyeight hU habc hhtad

/-! ## k = 114 (witness prime 3, base primes {2, 3, 19}) -/

theorem squarefree110_hundredfourteen_nat_57 : Squarefree (57 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 57 := Nat.le_of_dvd (by norm_num) hx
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

theorem squarefree110_hundredfourteen_nat_114 : Squarefree (114 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 114 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt110_hundredfourteen_base_57 : sqfInt (57 : ℤ) = 57 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree110_hundredfourteen_nat_57)
theorem sqfInt110_hundredfourteen_base_114 : sqfInt (114 : ℤ) = 114 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree110_hundredfourteen_nat_114)
theorem sqfInt110_hundredfourteen_self : sqfInt (114 : ℤ) = 114 := sqfInt110_hundredfourteen_base_114
theorem sqfInt110_hundredfourteen_four : sqfInt (456 : ℤ) = 114 := by
  rw [show (456 : ℤ) = (114 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt110_hundredfourteen_self]
theorem sqfInt110_hundredfourteen_114 : sqfInt (114 : ℤ) = 114 := sqfInt110_hundredfourteen_base_114
theorem sqfInt110_hundredfourteen_neg_114 : sqfInt (-114 : ℤ) = -114 := by
  rw [show (-114 : ℤ) = -(114 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_114]
theorem sqfInt110_hundredfourteen_228 : sqfInt (228 : ℤ) = 57 := by
  rw [show (228 : ℤ) = (57 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_57]
theorem sqfInt110_hundredfourteen_neg_228 : sqfInt (-228 : ℤ) = -57 := by
  rw [show (-228 : ℤ) = -(228 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_228]
theorem sqfInt110_hundredfourteen_912 : sqfInt (912 : ℤ) = 57 := by
  rw [show (912 : ℤ) = (57 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_57]
theorem sqfInt110_hundredfourteen_neg_912 : sqfInt (-912 : ℤ) = -57 := by
  rw [show (-912 : ℤ) = -(912 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_912]
theorem sqfInt110_hundredfourteen_1481544 : sqfInt (1481544 : ℤ) = 114 := by
  rw [show (1481544 : ℤ) = (114 : ℤ) * (114 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_114]
theorem sqfInt110_hundredfourteen_neg_1481544 : sqfInt (-1481544 : ℤ) = -114 := by
  rw [show (-1481544 : ℤ) = -(1481544 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_1481544]
theorem sqfInt110_hundredfourteen_2963088 : sqfInt (2963088 : ℤ) = 57 := by
  rw [show (2963088 : ℤ) = (57 : ℤ) * (228 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_57]
theorem sqfInt110_hundredfourteen_neg_2963088 : sqfInt (-2963088 : ℤ) = -57 := by
  rw [show (-2963088 : ℤ) = -(2963088 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_2963088]
theorem sqfInt110_hundredfourteen_59768832 : sqfInt (59768832 : ℤ) = 57 := by
  rw [show (59768832 : ℤ) = (57 : ℤ) * (1024 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_57]
theorem sqfInt110_hundredfourteen_neg_59768832 : sqfInt (-59768832 : ℤ) = -57 := by
  rw [show (-59768832 : ℤ) = -(59768832 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_59768832]
theorem sqfInt110_hundredfourteen_776755740672 : sqfInt (776755740672 : ℤ) = 57 := by
  rw [show (776755740672 : ℤ) = (57 : ℤ) * (116736 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_57]
theorem sqfInt110_hundredfourteen_neg_776755740672 : sqfInt (-776755740672 : ℤ) = -57 := by
  rw [show (-776755740672 : ℤ) = -(776755740672 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_776755740672]
theorem sqfInt110_hundredfourteen_16429131440647569408 : sqfInt (16429131440647569408 : ℤ) = 57 := by
  rw [show (16429131440647569408 : ℤ) = (57 : ℤ) * (536870912 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_57]
theorem sqfInt110_hundredfourteen_neg_16429131440647569408 : sqfInt (-16429131440647569408 : ℤ) = -57 := by
  rw [show (-16429131440647569408 : ℤ) = -(16429131440647569408 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_16429131440647569408]
theorem sqfInt110_hundredfourteen_1205569287004823709692865322636905283584 : sqfInt (1205569287004823709692865322636905283584 : ℤ) = 114 := by
  rw [show (1205569287004823709692865322636905283584 : ℤ) = (114 : ℤ) * (3251948521156637184 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_114]
theorem sqfInt110_hundredfourteen_neg_1205569287004823709692865322636905283584 : sqfInt (-1205569287004823709692865322636905283584 : ℤ) = -114 := by
  rw [show (-1205569287004823709692865322636905283584 : ℤ) = -(1205569287004823709692865322636905283584 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_1205569287004823709692865322636905283584]
theorem sqfInt110_hundredfourteen_2411138574009647419385730645273810567168 : sqfInt (2411138574009647419385730645273810567168 : ℤ) = 57 := by
  rw [show (2411138574009647419385730645273810567168 : ℤ) = (57 : ℤ) * (6503897042313274368 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_57]
theorem sqfInt110_hundredfourteen_neg_2411138574009647419385730645273810567168 : sqfInt (-2411138574009647419385730645273810567168 : ℤ) = -57 := by
  rw [show (-2411138574009647419385730645273810567168 : ℤ) = -(2411138574009647419385730645273810567168 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_2411138574009647419385730645273810567168]
theorem sqfInt110_hundredfourteen_9644554296038589677542922581095242268672 : sqfInt (9644554296038589677542922581095242268672 : ℤ) = 57 := by
  rw [show (9644554296038589677542922581095242268672 : ℤ) = (57 : ℤ) * (13007794084626548736 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_57]
theorem sqfInt110_hundredfourteen_neg_9644554296038589677542922581095242268672 : sqfInt (-9644554296038589677542922581095242268672 : ℤ) = -57 := by
  rw [show (-9644554296038589677542922581095242268672 : ℤ) = -(9644554296038589677542922581095242268672 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_9644554296038589677542922581095242268672]
theorem sqfInt110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : sqfInt (1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : ℤ) = 114 := by
  rw [show (1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : ℤ) = (114 : ℤ) * (3920449260027197960834770130503995885997170677359319187456 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_114]
theorem sqfInt110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : sqfInt (-1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : ℤ) = -114 := by
  rw [show (-1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : ℤ) = -(1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704]
theorem sqfInt110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : sqfInt (3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : ℤ) = 57 := by
  rw [show (3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : ℤ) = (57 : ℤ) * (7840898520054395921669540261007991771994341354718638374912 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredfourteen_base_57]
theorem sqfInt110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : sqfInt (-3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : ℤ) = -57 := by
  rw [show (-3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : ℤ) = -(3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408]

theorem disc110_hundredfourteen_114 : (quadDisc (sqfInt (114 : ℤ))).natAbs = 456 := by
  rw [sqfInt110_hundredfourteen_114]; norm_num [quadDisc]
theorem disc110_hundredfourteen_228 : (quadDisc (sqfInt (228 : ℤ))).natAbs = 57 := by
  rw [sqfInt110_hundredfourteen_228]; norm_num [quadDisc]
theorem disc110_hundredfourteen_912 : (quadDisc (sqfInt (912 : ℤ))).natAbs = 57 := by
  rw [sqfInt110_hundredfourteen_912]; norm_num [quadDisc]
theorem disc110_hundredfourteen_1481544 : (quadDisc (sqfInt (1481544 : ℤ))).natAbs = 456 := by
  rw [sqfInt110_hundredfourteen_1481544]; norm_num [quadDisc]
theorem disc110_hundredfourteen_2963088 : (quadDisc (sqfInt (2963088 : ℤ))).natAbs = 57 := by
  rw [sqfInt110_hundredfourteen_2963088]; norm_num [quadDisc]
theorem disc110_hundredfourteen_59768832 : (quadDisc (sqfInt (59768832 : ℤ))).natAbs = 57 := by
  rw [sqfInt110_hundredfourteen_59768832]; norm_num [quadDisc]
theorem disc110_hundredfourteen_776755740672 : (quadDisc (sqfInt (776755740672 : ℤ))).natAbs = 57 := by
  rw [sqfInt110_hundredfourteen_776755740672]; norm_num [quadDisc]
theorem disc110_hundredfourteen_16429131440647569408 : (quadDisc (sqfInt (16429131440647569408 : ℤ))).natAbs = 57 := by
  rw [sqfInt110_hundredfourteen_16429131440647569408]; norm_num [quadDisc]
theorem disc110_hundredfourteen_1205569287004823709692865322636905283584 : (quadDisc (sqfInt (1205569287004823709692865322636905283584 : ℤ))).natAbs = 456 := by
  rw [sqfInt110_hundredfourteen_1205569287004823709692865322636905283584]; norm_num [quadDisc]
theorem disc110_hundredfourteen_2411138574009647419385730645273810567168 : (quadDisc (sqfInt (2411138574009647419385730645273810567168 : ℤ))).natAbs = 57 := by
  rw [sqfInt110_hundredfourteen_2411138574009647419385730645273810567168]; norm_num [quadDisc]
theorem disc110_hundredfourteen_9644554296038589677542922581095242268672 : (quadDisc (sqfInt (9644554296038589677542922581095242268672 : ℤ))).natAbs = 57 := by
  rw [sqfInt110_hundredfourteen_9644554296038589677542922581095242268672]; norm_num [quadDisc]
theorem disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : (quadDisc (sqfInt (1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : ℤ))).natAbs = 456 := by
  rw [sqfInt110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704]; norm_num [quadDisc]
theorem disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : (quadDisc (sqfInt (3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : ℤ))).natAbs = 57 := by
  rw [sqfInt110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_114 : (quadDisc (sqfInt (-114 : ℤ))).natAbs = 456 := by
  rw [sqfInt110_hundredfourteen_neg_114]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_228 : (quadDisc (sqfInt (-228 : ℤ))).natAbs = 228 := by
  rw [sqfInt110_hundredfourteen_neg_228]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_912 : (quadDisc (sqfInt (-912 : ℤ))).natAbs = 228 := by
  rw [sqfInt110_hundredfourteen_neg_912]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_1481544 : (quadDisc (sqfInt (-1481544 : ℤ))).natAbs = 456 := by
  rw [sqfInt110_hundredfourteen_neg_1481544]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_2963088 : (quadDisc (sqfInt (-2963088 : ℤ))).natAbs = 228 := by
  rw [sqfInt110_hundredfourteen_neg_2963088]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_59768832 : (quadDisc (sqfInt (-59768832 : ℤ))).natAbs = 228 := by
  rw [sqfInt110_hundredfourteen_neg_59768832]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_776755740672 : (quadDisc (sqfInt (-776755740672 : ℤ))).natAbs = 228 := by
  rw [sqfInt110_hundredfourteen_neg_776755740672]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_16429131440647569408 : (quadDisc (sqfInt (-16429131440647569408 : ℤ))).natAbs = 228 := by
  rw [sqfInt110_hundredfourteen_neg_16429131440647569408]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_1205569287004823709692865322636905283584 : (quadDisc (sqfInt (-1205569287004823709692865322636905283584 : ℤ))).natAbs = 456 := by
  rw [sqfInt110_hundredfourteen_neg_1205569287004823709692865322636905283584]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_2411138574009647419385730645273810567168 : (quadDisc (sqfInt (-2411138574009647419385730645273810567168 : ℤ))).natAbs = 228 := by
  rw [sqfInt110_hundredfourteen_neg_2411138574009647419385730645273810567168]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_9644554296038589677542922581095242268672 : (quadDisc (sqfInt (-9644554296038589677542922581095242268672 : ℤ))).natAbs = 228 := by
  rw [sqfInt110_hundredfourteen_neg_9644554296038589677542922581095242268672]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : (quadDisc (sqfInt (-1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704 : ℤ))).natAbs = 456 := by
  rw [sqfInt110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704]; norm_num [quadDisc]
theorem disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : (quadDisc (sqfInt (-3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408 : ℤ))).natAbs = 228 := by
  rw [sqfInt110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408]; norm_num [quadDisc]

theorem not_quarticArith110_hundredfourteen (l : ℕ) : ¬ quarticArith l (114 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_hundredfourteen_self] at h <;> norm_num at h

theorem not_quarticArith110_hundredfourteen_four (l : ℕ) : ¬ quarticArith l (456 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_hundredfourteen_four] at h <;> norm_num at h

theorem factorization110_hundredfourteen_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization110_hundredfourteen_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization110_hundredfourteen_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization110_hundredfourteen_19 : (19 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization110_hundredfourteen_38 : (38 : ℕ).factorization 2 = 1 := by
  rw [show (38 : ℕ) = 2 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]
theorem factorization110_hundredfourteen_57 : (57 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization110_hundredfourteen_76 : (76 : ℕ).factorization 2 = 2 := by
  rw [show (76 : ℕ) = 2 ^ 2 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]
theorem factorization110_hundredfourteen_114 : (114 : ℕ).factorization 2 = 1 := by
  rw [show (114 : ℕ) = 2 * 57 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 57) by norm_num)]
theorem factorization110_hundredfourteen_228 : (228 : ℕ).factorization 2 = 2 := by
  rw [show (228 : ℕ) = 2 ^ 2 * 57 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 57) by norm_num)]

theorem multiplicity110_hundredfourteen_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization110_hundredfourteen_6
theorem multiplicity110_hundredfourteen_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization110_hundredfourteen_12
theorem multiplicity110_hundredfourteen_38 : multiplicity 2 (38 : ℕ) = 1 := by
  rw [← Nat.factorization_def 38 Nat.prime_two]; exact factorization110_hundredfourteen_38
theorem multiplicity110_hundredfourteen_76 : multiplicity 2 (76 : ℕ) = 2 := by
  rw [← Nat.factorization_def 76 Nat.prime_two]; exact factorization110_hundredfourteen_76
theorem multiplicity110_hundredfourteen_114 : multiplicity 2 (114 : ℕ) = 1 := by
  rw [← Nat.factorization_def 114 Nat.prime_two]; exact factorization110_hundredfourteen_114
theorem multiplicity110_hundredfourteen_228 : multiplicity 2 (228 : ℕ) = 2 := by
  rw [← Nat.factorization_def 228 Nat.prime_two]; exact factorization110_hundredfourteen_228
theorem oddPart110_hundredfourteen_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization110_hundredfourteen_3]; norm_num
theorem oddPart110_hundredfourteen_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization110_hundredfourteen_6]; norm_num
theorem oddPart110_hundredfourteen_19 : oddPartN 19 = 19 := by
  unfold oddPartN; rw [factorization110_hundredfourteen_19]; norm_num
theorem oddPart110_hundredfourteen_38 : oddPartN 38 = 19 := by
  unfold oddPartN; rw [factorization110_hundredfourteen_38]; norm_num
theorem oddPart110_hundredfourteen_57 : oddPartN 57 = 57 := by
  unfold oddPartN; rw [factorization110_hundredfourteen_57]; norm_num
theorem oddPart110_hundredfourteen_114 : oddPartN 114 = 57 := by
  unfold oddPartN; rw [factorization110_hundredfourteen_114]; norm_num
theorem totient110_hundredfourteen_6 : (6 : ℕ).totient = 2 := by decide
theorem totient110_hundredfourteen_12 : (12 : ℕ).totient = 4 := by decide
theorem totient110_hundredfourteen_38 : (38 : ℕ).totient = 18 := by decide
theorem totient110_hundredfourteen_76 : (76 : ℕ).totient = 36 := by decide
theorem totient110_hundredfourteen_114 : (114 : ℕ).totient = 36 := by decide
theorem totient110_hundredfourteen_228 : (228 : ℕ).totient = 72 := by decide

theorem d2arith_hundredfourteen_1_1 : d2arith 1 1 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_1_2 : d2arith 1 2 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_1_3 : d2arith 1 3 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_1_6 : d2arith 1 6 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_1_19 : d2arith 1 19 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_1_38 : d2arith 1 38 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_1_57 : d2arith 1 57 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_1_114 : d2arith 1 114 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_2_1 : d2arith 2 1 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_2_2 : d2arith 2 2 (114) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_2_3 : d2arith 2 3 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_2_6 : d2arith 2 6 (114) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_2_19 : d2arith 2 19 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_2_38 : d2arith 2 38 (114) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_2_57 : d2arith 2 57 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_2_114 : d2arith 2 114 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_3_1 : d2arith 3 1 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_3_2 : d2arith 3 2 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_3_3 : d2arith 3 3 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_3_6 : d2arith 3 6 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_3_19 : d2arith 3 19 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_3_38 : d2arith 3 38 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_3_57 : d2arith 3 57 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_3_114 : d2arith 3 114 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_6_1 : d2arith 6 1 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_6_2 : d2arith 6 2 (114) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_6_3 : d2arith 6 3 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_6_6 : d2arith 6 6 (114) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_6_19 : d2arith 6 19 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_6_38 : d2arith 6 38 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_6_57 : d2arith 6 57 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_6_114 : d2arith 6 114 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_19_1 : d2arith 19 1 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_19_2 : d2arith 19 2 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_19_3 : d2arith 19 3 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_19_6 : d2arith 19 6 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_19_19 : d2arith 19 19 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_19_38 : d2arith 19 38 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_19_57 : d2arith 19 57 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_19_114 : d2arith 19 114 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_38_1 : d2arith 38 1 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_38_2 : d2arith 38 2 (114) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_38_3 : d2arith 38 3 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_38_6 : d2arith 38 6 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_38_19 : d2arith 38 19 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_38_38 : d2arith 38 38 (114) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_38_57 : d2arith 38 57 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_38_114 : d2arith 38 114 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_57_1 : d2arith 57 1 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_57_2 : d2arith 57 2 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_57_3 : d2arith 57 3 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_57_6 : d2arith 57 6 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_57_19 : d2arith 57 19 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_57_38 : d2arith 57 38 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_57_57 : d2arith 57 57 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_57_114 : d2arith 57 114 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_114_1 : d2arith 114 1 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_114_2 : d2arith 114 2 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_114_3 : d2arith 114 3 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_114_6 : d2arith 114 6 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_114_19 : d2arith 114 19 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_114_38 : d2arith 114 38 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_114_57 : d2arith 114 57 (114) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredfourteen_114_114 : d2arith 114 114 (114) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredfourteen_114, disc110_hundredfourteen_228, disc110_hundredfourteen_912, disc110_hundredfourteen_1481544, disc110_hundredfourteen_2963088, disc110_hundredfourteen_59768832, disc110_hundredfourteen_776755740672, disc110_hundredfourteen_16429131440647569408, disc110_hundredfourteen_1205569287004823709692865322636905283584, disc110_hundredfourteen_2411138574009647419385730645273810567168, disc110_hundredfourteen_9644554296038589677542922581095242268672, disc110_hundredfourteen_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, disc110_hundredfourteen_neg_114, disc110_hundredfourteen_neg_228, disc110_hundredfourteen_neg_912, disc110_hundredfourteen_neg_1481544, disc110_hundredfourteen_neg_2963088, disc110_hundredfourteen_neg_59768832, disc110_hundredfourteen_neg_776755740672, disc110_hundredfourteen_neg_16429131440647569408, disc110_hundredfourteen_neg_1205569287004823709692865322636905283584, disc110_hundredfourteen_neg_2411138574009647419385730645273810567168, disc110_hundredfourteen_neg_9644554296038589677542922581095242268672, disc110_hundredfourteen_neg_1752171153651049661797710176326611599065039063202668106532935412665188330279780804979853569642924961264376567723720704, disc110_hundredfourteen_neg_3504342307302099323595420352653223198130078126405336213065870825330376660559561609959707139285849922528753135447441408, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredfourteen_6, multiplicity110_hundredfourteen_12, multiplicity110_hundredfourteen_38, multiplicity110_hundredfourteen_76, multiplicity110_hundredfourteen_114, multiplicity110_hundredfourteen_228, not_quarticArith110_hundredfourteen, not_quarticArith110_hundredfourteen_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredfourteen_1_1 : arithC (114) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_1_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_1_2 : arithC (114) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_1_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_1_3 : arithC (114) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_1_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_1_6 : arithC (114) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_1_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_1_19 : arithC (114) 1 19 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_1_19, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_1_38 : arithC (114) 1 38 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_1_38, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_1_57 : arithC (114) 1 57 = 1 / 4104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_1_57, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_1_114 : arithC (114) 1 114 = 1 / 16416 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_1_114, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_2_1 : arithC (114) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_2_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_2_2 : arithC (114) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_2_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_2_3 : arithC (114) 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_2_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_2_6 : arithC (114) 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_2_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_2_19 : arithC (114) 2 19 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_2_19, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_2_38 : arithC (114) 2 38 = 1 / 5472 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_2_38, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_2_57 : arithC (114) 2 57 = 1 / 8208 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_2_57, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_2_114 : arithC (114) 2 114 = 1 / 16416 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_2_114, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_3_1 : arithC (114) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_3_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_3_2 : arithC (114) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_3_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_3_3 : arithC (114) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_3_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_3_6 : arithC (114) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_3_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_3_19 : arithC (114) 3 19 = 1 / 4104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_3_19, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_3_38 : arithC (114) 3 38 = 1 / 16416 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_3_38, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_3_57 : arithC (114) 3 57 = 1 / 12312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_3_57, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_3_114 : arithC (114) 3 114 = 1 / 49248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_3_114, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_6_1 : arithC (114) 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_6_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_6_2 : arithC (114) 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_6_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_6_3 : arithC (114) 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_6_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_6_6 : arithC (114) 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_6_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_6_19 : arithC (114) 6 19 = 1 / 8208 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_6_19, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_6_38 : arithC (114) 6 38 = 1 / 16416 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_6_38, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_6_57 : arithC (114) 6 57 = 1 / 24624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_6_57, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_6_114 : arithC (114) 6 114 = 1 / 49248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_6_114, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_19_1 : arithC (114) 19 1 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_19_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_19_2 : arithC (114) 19 2 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_19_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_19_3 : arithC (114) 19 3 = 1 / 4104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_19_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_19_6 : arithC (114) 19 6 = 1 / 16416 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_19_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_19_19 : arithC (114) 19 19 = 1 / 12996 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_19_19, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_19_38 : arithC (114) 19 38 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_19_38, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_19_57 : arithC (114) 19 57 = 1 / 77976 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_19_57, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_19_114 : arithC (114) 19 114 = 1 / 311904 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_19_114, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_38_1 : arithC (114) 38 1 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_38_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_38_2 : arithC (114) 38 2 = 1 / 5472 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_38_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_38_3 : arithC (114) 38 3 = 1 / 8208 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_38_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_38_6 : arithC (114) 38 6 = 1 / 16416 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_38_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_38_19 : arithC (114) 38 19 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_38_19, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_38_38 : arithC (114) 38 38 = 1 / 103968 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_38_38, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_38_57 : arithC (114) 38 57 = 1 / 155952 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_38_57, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_38_114 : arithC (114) 38 114 = 1 / 311904 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_38_114, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_57_1 : arithC (114) 57 1 = 1 / 4104 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_57_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_57_2 : arithC (114) 57 2 = 1 / 16416 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_57_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_57_3 : arithC (114) 57 3 = 1 / 12312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_57_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_57_6 : arithC (114) 57 6 = 1 / 49248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_57_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_57_19 : arithC (114) 57 19 = 1 / 77976 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_57_19, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_57_38 : arithC (114) 57 38 = 1 / 311904 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_57_38, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_57_57 : arithC (114) 57 57 = 1 / 233928 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_57_57, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_57_114 : arithC (114) 57 114 = 1 / 935712 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_57_114, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_114_1 : arithC (114) 114 1 = 1 / 8208 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_114_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_114_2 : arithC (114) 114 2 = 1 / 16416 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_114_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_114_3 : arithC (114) 114 3 = 1 / 24624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_114_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_114_6 : arithC (114) 114 6 = 1 / 49248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_114_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_114_19 : arithC (114) 114 19 = 1 / 155952 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_114_19, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_114_38 : arithC (114) 114 38 = 1 / 311904 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_114_38, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_114_57 : arithC (114) 114 57 = 1 / 467856 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_114_57, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]
theorem arithC_hundredfourteen_114_114 : arithC (114) 114 114 = 1 / 935712 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredfourteen_114_114, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredfourteen_3, oddPart110_hundredfourteen_6, oddPart110_hundredfourteen_19, oddPart110_hundredfourteen_38, oddPart110_hundredfourteen_57, oddPart110_hundredfourteen_114, totient_two_val, totient_four_val, totient110_hundredfourteen_6, totient110_hundredfourteen_12, totient110_hundredfourteen_38, totient110_hundredfourteen_76, totient110_hundredfourteen_114, totient110_hundredfourteen_228]

/-- The base alternating sum over `{2, 3, 19}` at `k = 114`: exact value `104945 / 467856`. -/
theorem deltaSumOver_hundredfourteen_2_3_19 : deltaSumOver (114) {2, 3, 19} = 104945 / 467856 := by
  have hpow : ({2, 3, 19} : Finset ℕ).powerset = {∅, {2}, {3}, {19}, {2, 3}, {2, 19}, {3, 19}, {2, 3, 19}} := by decide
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
  norm_num [arithC_hundredfourteen_1_1, arithC_hundredfourteen_1_2, arithC_hundredfourteen_1_3, arithC_hundredfourteen_1_6, arithC_hundredfourteen_1_19, arithC_hundredfourteen_1_38, arithC_hundredfourteen_1_57, arithC_hundredfourteen_1_114, arithC_hundredfourteen_2_1, arithC_hundredfourteen_2_2, arithC_hundredfourteen_2_3, arithC_hundredfourteen_2_6, arithC_hundredfourteen_2_19, arithC_hundredfourteen_2_38, arithC_hundredfourteen_2_57, arithC_hundredfourteen_2_114, arithC_hundredfourteen_3_1, arithC_hundredfourteen_3_2, arithC_hundredfourteen_3_3, arithC_hundredfourteen_3_6, arithC_hundredfourteen_3_19, arithC_hundredfourteen_3_38, arithC_hundredfourteen_3_57, arithC_hundredfourteen_3_114, arithC_hundredfourteen_6_1, arithC_hundredfourteen_6_2, arithC_hundredfourteen_6_3, arithC_hundredfourteen_6_6, arithC_hundredfourteen_6_19, arithC_hundredfourteen_6_38, arithC_hundredfourteen_6_57, arithC_hundredfourteen_6_114, arithC_hundredfourteen_19_1, arithC_hundredfourteen_19_2, arithC_hundredfourteen_19_3, arithC_hundredfourteen_19_6, arithC_hundredfourteen_19_19, arithC_hundredfourteen_19_38, arithC_hundredfourteen_19_57, arithC_hundredfourteen_19_114, arithC_hundredfourteen_38_1, arithC_hundredfourteen_38_2, arithC_hundredfourteen_38_3, arithC_hundredfourteen_38_6, arithC_hundredfourteen_38_19, arithC_hundredfourteen_38_38, arithC_hundredfourteen_38_57, arithC_hundredfourteen_38_114, arithC_hundredfourteen_57_1, arithC_hundredfourteen_57_2, arithC_hundredfourteen_57_3, arithC_hundredfourteen_57_6, arithC_hundredfourteen_57_19, arithC_hundredfourteen_57_38, arithC_hundredfourteen_57_57, arithC_hundredfourteen_57_114, arithC_hundredfourteen_114_1, arithC_hundredfourteen_114_2, arithC_hundredfourteen_114_3, arithC_hundredfourteen_114_6, arithC_hundredfourteen_114_19, arithC_hundredfourteen_114_38, arithC_hundredfourteen_114_57, arithC_hundredfourteen_114_114]

theorem primeSetUpTo_hundredfourteen_eq : primeSetUpTo 114 = insert 113 (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 114`, `yB = 114`: exact value `686076639764832609529609264175364614509481019003591049948236790831681905044352668864287451591678730326919833 / 3716270665144802360831175016965276548181700252872366342083258415173034179330846506353647462747681587200000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredfourteen_primeSetUpTo_114 :
    deltaSumOver (114) (primeSetUpTo 114) = 686076639764832609529609264175364614509481019003591049948236790831681905044352668864287451591678730326919833 / 3716270665144802360831175016965276548181700252872366342083258415173034179330846506353647462747681587200000000 := by
  have hP110_hundredfourteen_113 : ∀ q' ∈ (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_113 : (113 : ℕ) ∉ (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_113 : D2InvAtPrime (114 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_109 : ∀ q' ∈ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_109 : (109 : ℕ) ∉ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_109 : D2InvAtPrime (114 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_107 : ∀ q' ∈ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_107 : (107 : ℕ) ∉ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_107 : D2InvAtPrime (114 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_103 : ∀ q' ∈ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_103 : (103 : ℕ) ∉ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_103 : D2InvAtPrime (114 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_101 : ∀ q' ∈ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_101 : (101 : ℕ) ∉ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_101 : D2InvAtPrime (114 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_97 : D2InvAtPrime (114 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_89 : D2InvAtPrime (114 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_83 : D2InvAtPrime (114 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_79 : D2InvAtPrime (114 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_73 : D2InvAtPrime (114 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_71 : D2InvAtPrime (114 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_67 : D2InvAtPrime (114 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_61 : D2InvAtPrime (114 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_59 : D2InvAtPrime (114 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_53 : D2InvAtPrime (114 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_47 : D2InvAtPrime (114 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_43 : D2InvAtPrime (114 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_41 : D2InvAtPrime (114 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_37 : D2InvAtPrime (114 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_31 : D2InvAtPrime (114 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_29 : ∀ q' ∈ (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_29 : (29 : ℕ) ∉ (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_29 : D2InvAtPrime (114 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_23 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_23 : (23 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19}))))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_23 : D2InvAtPrime (114 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3, 19})))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_17 : D2InvAtPrime (114 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 ({2, 3, 19}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 ({2, 3, 19}))) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_13 : D2InvAtPrime (114 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_11 : ∀ q' ∈ (insert 7 (insert 5 ({2, 3, 19})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3, 19})) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_11 : D2InvAtPrime (114 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_7 : ∀ q' ∈ (insert 5 ({2, 3, 19}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_7 : (7 : ℕ) ∉ (insert 5 ({2, 3, 19}) : Finset ℕ) := by decide
  have hD2110_hundredfourteen_7 : D2InvAtPrime (114 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredfourteen_5 : ∀ q' ∈ ({2, 3, 19} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm110_hundredfourteen_5 : (5 : ℕ) ∉ ({2, 3, 19} : Finset ℕ) := by decide
  have hD2110_hundredfourteen_5 : D2InvAtPrime (114 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredfourteen_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm110_hundredfourteen_113 hP110_hundredfourteen_113 hD2110_hundredfourteen_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm110_hundredfourteen_109 hP110_hundredfourteen_109 hD2110_hundredfourteen_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm110_hundredfourteen_107 hP110_hundredfourteen_107 hD2110_hundredfourteen_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm110_hundredfourteen_103 hP110_hundredfourteen_103 hD2110_hundredfourteen_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm110_hundredfourteen_101 hP110_hundredfourteen_101 hD2110_hundredfourteen_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm110_hundredfourteen_97 hP110_hundredfourteen_97 hD2110_hundredfourteen_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm110_hundredfourteen_89 hP110_hundredfourteen_89 hD2110_hundredfourteen_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm110_hundredfourteen_83 hP110_hundredfourteen_83 hD2110_hundredfourteen_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm110_hundredfourteen_79 hP110_hundredfourteen_79 hD2110_hundredfourteen_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm110_hundredfourteen_73 hP110_hundredfourteen_73 hD2110_hundredfourteen_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm110_hundredfourteen_71 hP110_hundredfourteen_71 hD2110_hundredfourteen_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm110_hundredfourteen_67 hP110_hundredfourteen_67 hD2110_hundredfourteen_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm110_hundredfourteen_61 hP110_hundredfourteen_61 hD2110_hundredfourteen_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm110_hundredfourteen_59 hP110_hundredfourteen_59 hD2110_hundredfourteen_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm110_hundredfourteen_53 hP110_hundredfourteen_53 hD2110_hundredfourteen_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm110_hundredfourteen_47 hP110_hundredfourteen_47 hD2110_hundredfourteen_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm110_hundredfourteen_43 hP110_hundredfourteen_43 hD2110_hundredfourteen_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm110_hundredfourteen_41 hP110_hundredfourteen_41 hD2110_hundredfourteen_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm110_hundredfourteen_37 hP110_hundredfourteen_37 hD2110_hundredfourteen_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm110_hundredfourteen_31 hP110_hundredfourteen_31 hD2110_hundredfourteen_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm110_hundredfourteen_29 hP110_hundredfourteen_29 hD2110_hundredfourteen_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm110_hundredfourteen_23 hP110_hundredfourteen_23 hD2110_hundredfourteen_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm110_hundredfourteen_17 hP110_hundredfourteen_17 hD2110_hundredfourteen_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm110_hundredfourteen_13 hP110_hundredfourteen_13 hD2110_hundredfourteen_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm110_hundredfourteen_11 hP110_hundredfourteen_11 hD2110_hundredfourteen_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm110_hundredfourteen_7 hP110_hundredfourteen_7 hD2110_hundredfourteen_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm110_hundredfourteen_5 hP110_hundredfourteen_5 hD2110_hundredfourteen_5, deltaSumOver_hundredfourteen_2_3_19]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 114`** (`yB = 114`, value `686076639764832609529609264175364614509481019003591049948236790831681905044352668864287451591678730326919833 / 3716270665144802360831175016965276548181700252872366342083258415173034179330846506353647462747681587200000000 > 0`). -/
theorem deltaBasePosFour_hundredfourteen : DeltaBasePosFour (114 : ℤ) := by
  refine ⟨114, by norm_num, ?_⟩
  rw [deltaSumOver_hundredfourteen_primeSetUpTo_114]
  norm_num

/-- `padicValRat 3 (114 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_hundredfourteen : padicValRat 3 (114 : ℚ) = 1 := by
  have h19 : padicValRat 3 (19 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 19) by norm_num)]
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (114 : ℚ) = 2 * (3 * 19) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), h2, hrval, h19]
  norm_num

/-- **`HrAll 114` discharged** (witness prime 3, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredfourteen : HrAll (114 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_hundredfourteen⟩

/-- **Master-route corollary at `k = 114`: `(A 114).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 114`, `AbcConjecture`, and `HTADFour 114`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredfourteen_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (114 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (114 : ℤ)) :
    (A (114 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨57, by norm_num⟩ hrAll_hundredfourteen deltaBasePosFour_hundredfourteen hU habc hhtad

/-! ## k = 120 (witness prime 3, base primes {2, 3, 5}) -/

theorem squarefree110_hundredtwenty_nat_15 : Squarefree (15 : ℕ) := by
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

theorem squarefree110_hundredtwenty_nat_30 : Squarefree (30 : ℕ) := by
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

theorem sqfInt110_hundredtwenty_base_15 : sqfInt (15 : ℤ) = 15 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree110_hundredtwenty_nat_15)
theorem sqfInt110_hundredtwenty_base_30 : sqfInt (30 : ℤ) = 30 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree110_hundredtwenty_nat_30)
theorem sqfInt110_hundredtwenty_self : sqfInt (120 : ℤ) = 30 := by
  rw [show (120 : ℤ) = (30 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_30]
theorem sqfInt110_hundredtwenty_four : sqfInt (480 : ℤ) = 30 := by
  rw [show (480 : ℤ) = (120 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt110_hundredtwenty_self]
theorem sqfInt110_hundredtwenty_120 : sqfInt (120 : ℤ) = 30 := by
  rw [show (120 : ℤ) = (30 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_30]
theorem sqfInt110_hundredtwenty_neg_120 : sqfInt (-120 : ℤ) = -30 := by
  rw [show (-120 : ℤ) = -(120 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_120]
theorem sqfInt110_hundredtwenty_240 : sqfInt (240 : ℤ) = 15 := by
  rw [show (240 : ℤ) = (15 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_15]
theorem sqfInt110_hundredtwenty_neg_240 : sqfInt (-240 : ℤ) = -15 := by
  rw [show (-240 : ℤ) = -(240 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_240]
theorem sqfInt110_hundredtwenty_960 : sqfInt (960 : ℤ) = 15 := by
  rw [show (960 : ℤ) = (15 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_15]
theorem sqfInt110_hundredtwenty_neg_960 : sqfInt (-960 : ℤ) = -15 := by
  rw [show (-960 : ℤ) = -(960 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_960]
theorem sqfInt110_hundredtwenty_3840 : sqfInt (3840 : ℤ) = 15 := by
  rw [show (3840 : ℤ) = (15 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_15]
theorem sqfInt110_hundredtwenty_neg_3840 : sqfInt (-3840 : ℤ) = -15 := by
  rw [show (-3840 : ℤ) = -(3840 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_3840]
theorem sqfInt110_hundredtwenty_1728000 : sqfInt (1728000 : ℤ) = 30 := by
  rw [show (1728000 : ℤ) = (30 : ℤ) * (240 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_30]
theorem sqfInt110_hundredtwenty_neg_1728000 : sqfInt (-1728000 : ℤ) = -30 := by
  rw [show (-1728000 : ℤ) = -(1728000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_1728000]
theorem sqfInt110_hundredtwenty_3456000 : sqfInt (3456000 : ℤ) = 15 := by
  rw [show (3456000 : ℤ) = (15 : ℤ) * (480 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_15]
theorem sqfInt110_hundredtwenty_neg_3456000 : sqfInt (-3456000 : ℤ) = -15 := by
  rw [show (-3456000 : ℤ) = -(3456000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_3456000]
theorem sqfInt110_hundredtwenty_3932160 : sqfInt (3932160 : ℤ) = 15 := by
  rw [show (3932160 : ℤ) = (15 : ℤ) * (512 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_15]
theorem sqfInt110_hundredtwenty_neg_3932160 : sqfInt (-3932160 : ℤ) = -15 := by
  rw [show (-3932160 : ℤ) = -(3932160 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_3932160]
theorem sqfInt110_hundredtwenty_55296000 : sqfInt (55296000 : ℤ) = 15 := by
  rw [show (55296000 : ℤ) = (15 : ℤ) * (1920 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_15]
theorem sqfInt110_hundredtwenty_neg_55296000 : sqfInt (-55296000 : ℤ) = -15 := by
  rw [show (-55296000 : ℤ) = -(55296000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_55296000]
theorem sqfInt110_hundredtwenty_24883200000 : sqfInt (24883200000 : ℤ) = 30 := by
  rw [show (24883200000 : ℤ) = (30 : ℤ) * (28800 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_30]
theorem sqfInt110_hundredtwenty_neg_24883200000 : sqfInt (-24883200000 : ℤ) = -30 := by
  rw [show (-24883200000 : ℤ) = -(24883200000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_24883200000]
theorem sqfInt110_hundredtwenty_49766400000 : sqfInt (49766400000 : ℤ) = 15 := by
  rw [show (49766400000 : ℤ) = (15 : ℤ) * (57600 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_15]
theorem sqfInt110_hundredtwenty_neg_49766400000 : sqfInt (-49766400000 : ℤ) = -15 := by
  rw [show (-49766400000 : ℤ) = -(49766400000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_49766400000]
theorem sqfInt110_hundredtwenty_199065600000 : sqfInt (199065600000 : ℤ) = 15 := by
  rw [show (199065600000 : ℤ) = (15 : ℤ) * (115200 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_15]
theorem sqfInt110_hundredtwenty_neg_199065600000 : sqfInt (-199065600000 : ℤ) = -15 := by
  rw [show (-199065600000 : ℤ) = -(199065600000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_199065600000]
theorem sqfInt110_hundredtwenty_15407021574586368000000000000000 : sqfInt (15407021574586368000000000000000 : ℤ) = 30 := by
  rw [show (15407021574586368000000000000000 : ℤ) = (30 : ℤ) * (716636160000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_30]
theorem sqfInt110_hundredtwenty_neg_15407021574586368000000000000000 : sqfInt (-15407021574586368000000000000000 : ℤ) = -30 := by
  rw [show (-15407021574586368000000000000000 : ℤ) = -(15407021574586368000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_15407021574586368000000000000000]
theorem sqfInt110_hundredtwenty_30814043149172736000000000000000 : sqfInt (30814043149172736000000000000000 : ℤ) = 15 := by
  rw [show (30814043149172736000000000000000 : ℤ) = (15 : ℤ) * (1433272320000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt110_hundredtwenty_base_15]
theorem sqfInt110_hundredtwenty_neg_30814043149172736000000000000000 : sqfInt (-30814043149172736000000000000000 : ℤ) = -15 := by
  rw [show (-30814043149172736000000000000000 : ℤ) = -(30814043149172736000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt110_hundredtwenty_30814043149172736000000000000000]

theorem disc110_hundredtwenty_120 : (quadDisc (sqfInt (120 : ℤ))).natAbs = 120 := by
  rw [sqfInt110_hundredtwenty_120]; norm_num [quadDisc]
theorem disc110_hundredtwenty_240 : (quadDisc (sqfInt (240 : ℤ))).natAbs = 60 := by
  rw [sqfInt110_hundredtwenty_240]; norm_num [quadDisc]
theorem disc110_hundredtwenty_960 : (quadDisc (sqfInt (960 : ℤ))).natAbs = 60 := by
  rw [sqfInt110_hundredtwenty_960]; norm_num [quadDisc]
theorem disc110_hundredtwenty_3840 : (quadDisc (sqfInt (3840 : ℤ))).natAbs = 60 := by
  rw [sqfInt110_hundredtwenty_3840]; norm_num [quadDisc]
theorem disc110_hundredtwenty_1728000 : (quadDisc (sqfInt (1728000 : ℤ))).natAbs = 120 := by
  rw [sqfInt110_hundredtwenty_1728000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_3456000 : (quadDisc (sqfInt (3456000 : ℤ))).natAbs = 60 := by
  rw [sqfInt110_hundredtwenty_3456000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_3932160 : (quadDisc (sqfInt (3932160 : ℤ))).natAbs = 60 := by
  rw [sqfInt110_hundredtwenty_3932160]; norm_num [quadDisc]
theorem disc110_hundredtwenty_55296000 : (quadDisc (sqfInt (55296000 : ℤ))).natAbs = 60 := by
  rw [sqfInt110_hundredtwenty_55296000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_24883200000 : (quadDisc (sqfInt (24883200000 : ℤ))).natAbs = 120 := by
  rw [sqfInt110_hundredtwenty_24883200000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_49766400000 : (quadDisc (sqfInt (49766400000 : ℤ))).natAbs = 60 := by
  rw [sqfInt110_hundredtwenty_49766400000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_199065600000 : (quadDisc (sqfInt (199065600000 : ℤ))).natAbs = 60 := by
  rw [sqfInt110_hundredtwenty_199065600000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_15407021574586368000000000000000 : (quadDisc (sqfInt (15407021574586368000000000000000 : ℤ))).natAbs = 120 := by
  rw [sqfInt110_hundredtwenty_15407021574586368000000000000000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_30814043149172736000000000000000 : (quadDisc (sqfInt (30814043149172736000000000000000 : ℤ))).natAbs = 60 := by
  rw [sqfInt110_hundredtwenty_30814043149172736000000000000000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_120 : (quadDisc (sqfInt (-120 : ℤ))).natAbs = 120 := by
  rw [sqfInt110_hundredtwenty_neg_120]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_240 : (quadDisc (sqfInt (-240 : ℤ))).natAbs = 15 := by
  rw [sqfInt110_hundredtwenty_neg_240]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_960 : (quadDisc (sqfInt (-960 : ℤ))).natAbs = 15 := by
  rw [sqfInt110_hundredtwenty_neg_960]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_3840 : (quadDisc (sqfInt (-3840 : ℤ))).natAbs = 15 := by
  rw [sqfInt110_hundredtwenty_neg_3840]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_1728000 : (quadDisc (sqfInt (-1728000 : ℤ))).natAbs = 120 := by
  rw [sqfInt110_hundredtwenty_neg_1728000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_3456000 : (quadDisc (sqfInt (-3456000 : ℤ))).natAbs = 15 := by
  rw [sqfInt110_hundredtwenty_neg_3456000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_3932160 : (quadDisc (sqfInt (-3932160 : ℤ))).natAbs = 15 := by
  rw [sqfInt110_hundredtwenty_neg_3932160]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_55296000 : (quadDisc (sqfInt (-55296000 : ℤ))).natAbs = 15 := by
  rw [sqfInt110_hundredtwenty_neg_55296000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_24883200000 : (quadDisc (sqfInt (-24883200000 : ℤ))).natAbs = 120 := by
  rw [sqfInt110_hundredtwenty_neg_24883200000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_49766400000 : (quadDisc (sqfInt (-49766400000 : ℤ))).natAbs = 15 := by
  rw [sqfInt110_hundredtwenty_neg_49766400000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_199065600000 : (quadDisc (sqfInt (-199065600000 : ℤ))).natAbs = 15 := by
  rw [sqfInt110_hundredtwenty_neg_199065600000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_15407021574586368000000000000000 : (quadDisc (sqfInt (-15407021574586368000000000000000 : ℤ))).natAbs = 120 := by
  rw [sqfInt110_hundredtwenty_neg_15407021574586368000000000000000]; norm_num [quadDisc]
theorem disc110_hundredtwenty_neg_30814043149172736000000000000000 : (quadDisc (sqfInt (-30814043149172736000000000000000 : ℤ))).natAbs = 15 := by
  rw [sqfInt110_hundredtwenty_neg_30814043149172736000000000000000]; norm_num [quadDisc]

theorem not_quarticArith110_hundredtwenty (l : ℕ) : ¬ quarticArith l (120 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_hundredtwenty_self] at h <;> norm_num at h

theorem not_quarticArith110_hundredtwenty_four (l : ℕ) : ¬ quarticArith l (480 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt110_hundredtwenty_four] at h <;> norm_num at h

theorem factorization110_hundredtwenty_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization110_hundredtwenty_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization110_hundredtwenty_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization110_hundredtwenty_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization110_hundredtwenty_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization110_hundredtwenty_15 : (15 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization110_hundredtwenty_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization110_hundredtwenty_30 : (30 : ℕ).factorization 2 = 1 := by
  rw [show (30 : ℕ) = 2 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]
theorem factorization110_hundredtwenty_60 : (60 : ℕ).factorization 2 = 2 := by
  rw [show (60 : ℕ) = 2 ^ 2 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]
theorem factorization110_hundredtwenty_120 : (120 : ℕ).factorization 2 = 3 := by
  rw [show (120 : ℕ) = 2 ^ 3 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]
theorem factorization110_hundredtwenty_240 : (240 : ℕ).factorization 2 = 4 := by
  rw [show (240 : ℕ) = 2 ^ 4 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]

theorem multiplicity110_hundredtwenty_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization110_hundredtwenty_6
theorem multiplicity110_hundredtwenty_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization110_hundredtwenty_10
theorem multiplicity110_hundredtwenty_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization110_hundredtwenty_12
theorem multiplicity110_hundredtwenty_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization110_hundredtwenty_20
theorem multiplicity110_hundredtwenty_30 : multiplicity 2 (30 : ℕ) = 1 := by
  rw [← Nat.factorization_def 30 Nat.prime_two]; exact factorization110_hundredtwenty_30
theorem multiplicity110_hundredtwenty_60 : multiplicity 2 (60 : ℕ) = 2 := by
  rw [← Nat.factorization_def 60 Nat.prime_two]; exact factorization110_hundredtwenty_60
theorem multiplicity110_hundredtwenty_120 : multiplicity 2 (120 : ℕ) = 3 := by
  rw [← Nat.factorization_def 120 Nat.prime_two]; exact factorization110_hundredtwenty_120
theorem multiplicity110_hundredtwenty_240 : multiplicity 2 (240 : ℕ) = 4 := by
  rw [← Nat.factorization_def 240 Nat.prime_two]; exact factorization110_hundredtwenty_240
theorem oddPart110_hundredtwenty_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization110_hundredtwenty_3]; norm_num
theorem oddPart110_hundredtwenty_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization110_hundredtwenty_5]; norm_num
theorem oddPart110_hundredtwenty_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization110_hundredtwenty_6]; norm_num
theorem oddPart110_hundredtwenty_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization110_hundredtwenty_10]; norm_num
theorem oddPart110_hundredtwenty_15 : oddPartN 15 = 15 := by
  unfold oddPartN; rw [factorization110_hundredtwenty_15]; norm_num
theorem oddPart110_hundredtwenty_30 : oddPartN 30 = 15 := by
  unfold oddPartN; rw [factorization110_hundredtwenty_30]; norm_num
theorem totient110_hundredtwenty_6 : (6 : ℕ).totient = 2 := by decide
theorem totient110_hundredtwenty_10 : (10 : ℕ).totient = 4 := by decide
theorem totient110_hundredtwenty_12 : (12 : ℕ).totient = 4 := by decide
theorem totient110_hundredtwenty_20 : (20 : ℕ).totient = 8 := by decide
theorem totient110_hundredtwenty_30 : (30 : ℕ).totient = 8 := by decide
theorem totient110_hundredtwenty_60 : (60 : ℕ).totient = 16 := by decide

theorem d2arith_hundredtwenty_1_1 : d2arith 1 1 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_1_2 : d2arith 1 2 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_1_3 : d2arith 1 3 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_1_5 : d2arith 1 5 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_1_6 : d2arith 1 6 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_1_10 : d2arith 1 10 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_1_15 : d2arith 1 15 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_1_30 : d2arith 1 30 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_2_1 : d2arith 2 1 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_2_2 : d2arith 2 2 (120) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_2_3 : d2arith 2 3 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_2_5 : d2arith 2 5 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_2_6 : d2arith 2 6 (120) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_2_10 : d2arith 2 10 (120) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_2_15 : d2arith 2 15 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_2_30 : d2arith 2 30 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_3_1 : d2arith 3 1 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_3_2 : d2arith 3 2 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_3_3 : d2arith 3 3 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_3_5 : d2arith 3 5 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_3_6 : d2arith 3 6 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_3_10 : d2arith 3 10 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_3_15 : d2arith 3 15 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_3_30 : d2arith 3 30 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_5_1 : d2arith 5 1 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_5_2 : d2arith 5 2 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_5_3 : d2arith 5 3 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_5_5 : d2arith 5 5 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_5_6 : d2arith 5 6 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_5_10 : d2arith 5 10 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_5_15 : d2arith 5 15 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_5_30 : d2arith 5 30 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_6_1 : d2arith 6 1 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_6_2 : d2arith 6 2 (120) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_6_3 : d2arith 6 3 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_6_5 : d2arith 6 5 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_6_6 : d2arith 6 6 (120) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_6_10 : d2arith 6 10 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_6_15 : d2arith 6 15 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_6_30 : d2arith 6 30 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_10_1 : d2arith 10 1 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_10_2 : d2arith 10 2 (120) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_10_3 : d2arith 10 3 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_10_5 : d2arith 10 5 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_10_6 : d2arith 10 6 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_10_10 : d2arith 10 10 (120) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_10_15 : d2arith 10 15 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_10_30 : d2arith 10 30 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_15_1 : d2arith 15 1 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_15_2 : d2arith 15 2 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_15_3 : d2arith 15 3 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_15_5 : d2arith 15 5 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_15_6 : d2arith 15 6 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_15_10 : d2arith 15 10 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_15_15 : d2arith 15 15 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_15_30 : d2arith 15 30 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_30_1 : d2arith 30 1 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_30_2 : d2arith 30 2 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_30_3 : d2arith 30 3 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_30_5 : d2arith 30 5 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_30_6 : d2arith 30 6 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_30_10 : d2arith 30 10 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_30_15 : d2arith 30 15 (120) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredtwenty_30_30 : d2arith 30 30 (120) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc110_hundredtwenty_120, disc110_hundredtwenty_240, disc110_hundredtwenty_960, disc110_hundredtwenty_3840, disc110_hundredtwenty_1728000, disc110_hundredtwenty_3456000, disc110_hundredtwenty_3932160, disc110_hundredtwenty_55296000, disc110_hundredtwenty_24883200000, disc110_hundredtwenty_49766400000, disc110_hundredtwenty_199065600000, disc110_hundredtwenty_15407021574586368000000000000000, disc110_hundredtwenty_30814043149172736000000000000000, disc110_hundredtwenty_neg_120, disc110_hundredtwenty_neg_240, disc110_hundredtwenty_neg_960, disc110_hundredtwenty_neg_3840, disc110_hundredtwenty_neg_1728000, disc110_hundredtwenty_neg_3456000, disc110_hundredtwenty_neg_3932160, disc110_hundredtwenty_neg_55296000, disc110_hundredtwenty_neg_24883200000, disc110_hundredtwenty_neg_49766400000, disc110_hundredtwenty_neg_199065600000, disc110_hundredtwenty_neg_15407021574586368000000000000000, disc110_hundredtwenty_neg_30814043149172736000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity110_hundredtwenty_6, multiplicity110_hundredtwenty_10, multiplicity110_hundredtwenty_12, multiplicity110_hundredtwenty_20, multiplicity110_hundredtwenty_30, multiplicity110_hundredtwenty_60, multiplicity110_hundredtwenty_120, multiplicity110_hundredtwenty_240, not_quarticArith110_hundredtwenty, not_quarticArith110_hundredtwenty_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredtwenty_1_1 : arithC (120) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_1_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_1_2 : arithC (120) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_1_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_1_3 : arithC (120) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_1_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_1_5 : arithC (120) 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_1_5, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_1_6 : arithC (120) 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_1_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_1_10 : arithC (120) 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_1_10, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_1_15 : arithC (120) 1 15 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_1_15, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_1_30 : arithC (120) 1 30 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_1_30, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_2_1 : arithC (120) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_2_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_2_2 : arithC (120) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_2_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_2_3 : arithC (120) 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_2_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_2_5 : arithC (120) 2 5 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_2_5, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_2_6 : arithC (120) 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_2_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_2_10 : arithC (120) 2 10 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_2_10, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_2_15 : arithC (120) 2 15 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_2_15, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_2_30 : arithC (120) 2 30 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_2_30, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_3_1 : arithC (120) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_3_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_3_2 : arithC (120) 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_3_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_3_3 : arithC (120) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_3_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_3_5 : arithC (120) 3 5 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_3_5, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_3_6 : arithC (120) 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_3_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_3_10 : arithC (120) 3 10 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_3_10, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_3_15 : arithC (120) 3 15 = 1 / 720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_3_15, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_3_30 : arithC (120) 3 30 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_3_30, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_5_1 : arithC (120) 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_5_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_5_2 : arithC (120) 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_5_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_5_3 : arithC (120) 5 3 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_5_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_5_5 : arithC (120) 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_5_5, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_5_6 : arithC (120) 5 6 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_5_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_5_10 : arithC (120) 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_5_10, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_5_15 : arithC (120) 5 15 = 1 / 1200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_5_15, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_5_30 : arithC (120) 5 30 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_5_30, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_6_1 : arithC (120) 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_6_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_6_2 : arithC (120) 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_6_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_6_3 : arithC (120) 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_6_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_6_5 : arithC (120) 6 5 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_6_5, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_6_6 : arithC (120) 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_6_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_6_10 : arithC (120) 6 10 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_6_10, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_6_15 : arithC (120) 6 15 = 1 / 1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_6_15, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_6_30 : arithC (120) 6 30 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_6_30, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_10_1 : arithC (120) 10 1 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_10_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_10_2 : arithC (120) 10 2 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_10_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_10_3 : arithC (120) 10 3 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_10_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_10_5 : arithC (120) 10 5 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_10_5, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_10_6 : arithC (120) 10 6 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_10_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_10_10 : arithC (120) 10 10 = 1 / 1600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_10_10, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_10_15 : arithC (120) 10 15 = 1 / 2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_10_15, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_10_30 : arithC (120) 10 30 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_10_30, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_15_1 : arithC (120) 15 1 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_15_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_15_2 : arithC (120) 15 2 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_15_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_15_3 : arithC (120) 15 3 = 1 / 720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_15_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_15_5 : arithC (120) 15 5 = 1 / 1200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_15_5, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_15_6 : arithC (120) 15 6 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_15_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_15_10 : arithC (120) 15 10 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_15_10, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_15_15 : arithC (120) 15 15 = 1 / 3600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_15_15, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_15_30 : arithC (120) 15 30 = 1 / 14400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_15_30, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_30_1 : arithC (120) 30 1 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_30_1, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_30_2 : arithC (120) 30 2 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_30_2, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_30_3 : arithC (120) 30 3 = 1 / 1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_30_3, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_30_5 : arithC (120) 30 5 = 1 / 2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_30_5, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_30_6 : arithC (120) 30 6 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_30_6, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_30_10 : arithC (120) 30 10 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_30_10, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_30_15 : arithC (120) 30 15 = 1 / 7200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_30_15, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]
theorem arithC_hundredtwenty_30_30 : arithC (120) 30 30 = 1 / 14400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredtwenty_30_30, oddPartN_one_val, oddPartN_two_val, oddPart110_hundredtwenty_3, oddPart110_hundredtwenty_5, oddPart110_hundredtwenty_6, oddPart110_hundredtwenty_10, oddPart110_hundredtwenty_15, oddPart110_hundredtwenty_30, totient_two_val, totient_four_val, totient110_hundredtwenty_6, totient110_hundredtwenty_10, totient110_hundredtwenty_12, totient110_hundredtwenty_20, totient110_hundredtwenty_30, totient110_hundredtwenty_60]

/-- The base alternating sum over `{2, 3, 5}` at `k = 120`: exact value `587 / 2880`. -/
theorem deltaSumOver_hundredtwenty_2_3_5 : deltaSumOver (120) {2, 3, 5} = 587 / 2880 := by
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
  norm_num [arithC_hundredtwenty_1_1, arithC_hundredtwenty_1_2, arithC_hundredtwenty_1_3, arithC_hundredtwenty_1_5, arithC_hundredtwenty_1_6, arithC_hundredtwenty_1_10, arithC_hundredtwenty_1_15, arithC_hundredtwenty_1_30, arithC_hundredtwenty_2_1, arithC_hundredtwenty_2_2, arithC_hundredtwenty_2_3, arithC_hundredtwenty_2_5, arithC_hundredtwenty_2_6, arithC_hundredtwenty_2_10, arithC_hundredtwenty_2_15, arithC_hundredtwenty_2_30, arithC_hundredtwenty_3_1, arithC_hundredtwenty_3_2, arithC_hundredtwenty_3_3, arithC_hundredtwenty_3_5, arithC_hundredtwenty_3_6, arithC_hundredtwenty_3_10, arithC_hundredtwenty_3_15, arithC_hundredtwenty_3_30, arithC_hundredtwenty_5_1, arithC_hundredtwenty_5_2, arithC_hundredtwenty_5_3, arithC_hundredtwenty_5_5, arithC_hundredtwenty_5_6, arithC_hundredtwenty_5_10, arithC_hundredtwenty_5_15, arithC_hundredtwenty_5_30, arithC_hundredtwenty_6_1, arithC_hundredtwenty_6_2, arithC_hundredtwenty_6_3, arithC_hundredtwenty_6_5, arithC_hundredtwenty_6_6, arithC_hundredtwenty_6_10, arithC_hundredtwenty_6_15, arithC_hundredtwenty_6_30, arithC_hundredtwenty_10_1, arithC_hundredtwenty_10_2, arithC_hundredtwenty_10_3, arithC_hundredtwenty_10_5, arithC_hundredtwenty_10_6, arithC_hundredtwenty_10_10, arithC_hundredtwenty_10_15, arithC_hundredtwenty_10_30, arithC_hundredtwenty_15_1, arithC_hundredtwenty_15_2, arithC_hundredtwenty_15_3, arithC_hundredtwenty_15_5, arithC_hundredtwenty_15_6, arithC_hundredtwenty_15_10, arithC_hundredtwenty_15_15, arithC_hundredtwenty_15_30, arithC_hundredtwenty_30_1, arithC_hundredtwenty_30_2, arithC_hundredtwenty_30_3, arithC_hundredtwenty_30_5, arithC_hundredtwenty_30_6, arithC_hundredtwenty_30_10, arithC_hundredtwenty_30_15, arithC_hundredtwenty_30_30]

theorem primeSetUpTo_hundredtwenty_eq : primeSetUpTo 120 = insert 113 (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))))))))))) := by decide

/-- The base sum at `k = 120`, `yB = 120`: exact value `19187526206201188326927468582159179985566980711568342766192529239992247284817524256674292919353728843770639 / 104683680708304291854399296252543001357230993038658206819246715920367159981150605812778801767540326400000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredtwenty_primeSetUpTo_120 :
    deltaSumOver (120) (primeSetUpTo 120) = 19187526206201188326927468582159179985566980711568342766192529239992247284817524256674292919353728843770639 / 104683680708304291854399296252543001357230993038658206819246715920367159981150605812778801767540326400000000 := by
  have hP110_hundredtwenty_113 : ∀ q' ∈ (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_113 : (113 : ℕ) ∉ (insert 109 (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_113 : D2InvAtPrime (120 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_109 : ∀ q' ∈ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_109 : (109 : ℕ) ∉ (insert 107 (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_109 : D2InvAtPrime (120 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_107 : ∀ q' ∈ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_107 : (107 : ℕ) ∉ (insert 103 (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_107 : D2InvAtPrime (120 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_103 : ∀ q' ∈ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_103 : (103 : ℕ) ∉ (insert 101 (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_103 : D2InvAtPrime (120 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_101 : ∀ q' ∈ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_101 : (101 : ℕ) ∉ (insert 97 (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_101 : D2InvAtPrime (120 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_97 : ∀ q' ∈ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_97 : (97 : ℕ) ∉ (insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_97 : D2InvAtPrime (120 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_89 : D2InvAtPrime (120 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_83 : D2InvAtPrime (120 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_79 : D2InvAtPrime (120 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_73 : D2InvAtPrime (120 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_71 : D2InvAtPrime (120 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_67 : D2InvAtPrime (120 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_61 : D2InvAtPrime (120 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_59 : D2InvAtPrime (120 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_53 : D2InvAtPrime (120 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_47 : D2InvAtPrime (120 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_43 : D2InvAtPrime (120 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_41 : D2InvAtPrime (120 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_37 : D2InvAtPrime (120 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_31 : D2InvAtPrime (120 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_29 : D2InvAtPrime (120 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_23 : D2InvAtPrime (120 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_19 : D2InvAtPrime (120 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 ({2, 3, 5}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 ({2, 3, 5}))) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_17 : D2InvAtPrime (120 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_13 : ∀ q' ∈ (insert 11 (insert 7 ({2, 3, 5})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_13 : (13 : ℕ) ∉ (insert 11 (insert 7 ({2, 3, 5})) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_13 : D2InvAtPrime (120 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_11 : ∀ q' ∈ (insert 7 ({2, 3, 5}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_11 : (11 : ℕ) ∉ (insert 7 ({2, 3, 5}) : Finset ℕ) := by decide
  have hD2110_hundredtwenty_11 : D2InvAtPrime (120 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP110_hundredtwenty_7 : ∀ q' ∈ ({2, 3, 5} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm110_hundredtwenty_7 : (7 : ℕ) ∉ ({2, 3, 5} : Finset ℕ) := by decide
  have hD2110_hundredtwenty_7 : D2InvAtPrime (120 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredtwenty_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm110_hundredtwenty_113 hP110_hundredtwenty_113 hD2110_hundredtwenty_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm110_hundredtwenty_109 hP110_hundredtwenty_109 hD2110_hundredtwenty_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm110_hundredtwenty_107 hP110_hundredtwenty_107 hD2110_hundredtwenty_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm110_hundredtwenty_103 hP110_hundredtwenty_103 hD2110_hundredtwenty_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm110_hundredtwenty_101 hP110_hundredtwenty_101 hD2110_hundredtwenty_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm110_hundredtwenty_97 hP110_hundredtwenty_97 hD2110_hundredtwenty_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm110_hundredtwenty_89 hP110_hundredtwenty_89 hD2110_hundredtwenty_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm110_hundredtwenty_83 hP110_hundredtwenty_83 hD2110_hundredtwenty_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm110_hundredtwenty_79 hP110_hundredtwenty_79 hD2110_hundredtwenty_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm110_hundredtwenty_73 hP110_hundredtwenty_73 hD2110_hundredtwenty_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm110_hundredtwenty_71 hP110_hundredtwenty_71 hD2110_hundredtwenty_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm110_hundredtwenty_67 hP110_hundredtwenty_67 hD2110_hundredtwenty_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm110_hundredtwenty_61 hP110_hundredtwenty_61 hD2110_hundredtwenty_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm110_hundredtwenty_59 hP110_hundredtwenty_59 hD2110_hundredtwenty_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm110_hundredtwenty_53 hP110_hundredtwenty_53 hD2110_hundredtwenty_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm110_hundredtwenty_47 hP110_hundredtwenty_47 hD2110_hundredtwenty_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm110_hundredtwenty_43 hP110_hundredtwenty_43 hD2110_hundredtwenty_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm110_hundredtwenty_41 hP110_hundredtwenty_41 hD2110_hundredtwenty_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm110_hundredtwenty_37 hP110_hundredtwenty_37 hD2110_hundredtwenty_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm110_hundredtwenty_31 hP110_hundredtwenty_31 hD2110_hundredtwenty_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm110_hundredtwenty_29 hP110_hundredtwenty_29 hD2110_hundredtwenty_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm110_hundredtwenty_23 hP110_hundredtwenty_23 hD2110_hundredtwenty_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm110_hundredtwenty_19 hP110_hundredtwenty_19 hD2110_hundredtwenty_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm110_hundredtwenty_17 hP110_hundredtwenty_17 hD2110_hundredtwenty_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm110_hundredtwenty_13 hP110_hundredtwenty_13 hD2110_hundredtwenty_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm110_hundredtwenty_11 hP110_hundredtwenty_11 hD2110_hundredtwenty_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm110_hundredtwenty_7 hP110_hundredtwenty_7 hD2110_hundredtwenty_7, deltaSumOver_hundredtwenty_2_3_5]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 120`** (`yB = 120`, value `19187526206201188326927468582159179985566980711568342766192529239992247284817524256674292919353728843770639 / 104683680708304291854399296252543001357230993038658206819246715920367159981150605812778801767540326400000000 > 0`). -/
theorem deltaBasePosFour_hundredtwenty : DeltaBasePosFour (120 : ℤ) := by
  refine ⟨120, by norm_num, ?_⟩
  rw [deltaSumOver_hundredtwenty_primeSetUpTo_120]
  norm_num

/-- `padicValRat 3 (120 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_hundredtwenty : padicValRat 3 (120 : ℚ) = 1 := by
  have h5 : padicValRat 3 (5 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 5) by norm_num)]
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (120 : ℚ) = (2 ^ 3) * (3 * 5) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval, h5]
  norm_num

/-- **`HrAll 120` discharged** (witness prime 3, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredtwenty : HrAll (120 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_hundredtwenty⟩

/-- **Master-route corollary at `k = 120`: `(A 120).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 120`, `AbcConjecture`, and `HTADFour 120`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredtwenty_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (120 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (120 : ℤ)) :
    (A (120 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨60, by norm_num⟩ hrAll_hundredtwenty deltaBasePosFour_hundredtwenty hU habc hhtad

end ProofGen.Erdos479
