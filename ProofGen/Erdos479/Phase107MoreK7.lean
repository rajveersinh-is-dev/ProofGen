module

public import ProofGen.Erdos479.Phase106MoreK6
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 107 — Master corollaries at `k = 82, -26, 88, 78, 84, 90`

This file extends the Phase 106 master corollaries to the six values
`k ∈ {82, -26, 88, 78, 84, 90}` by exact replication of the
Phase 102-106 template (Phase 75/82 finite-check machinery,
Phase 73 `d2arith`, Phase 76/82 `sqfInt`/`quadDisc` values).  For each
`k` it discharges unconditionally:

- `HrAll k` via an odd prime witness `r₀` with
  `padicValRat r₀ (k : ℚ) ∈ {1, 2}` (`r₀ = 41, 13, 11, 3, 3, 3`
  respectively for `k = 82, -26, 88, 78, 84, 90`; the valuation is
  `1` except at `k = 90`, where it is `2`), using Phase 82's
  generic criterion `HrAll_of_val_mem`;
- `DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational
  values of `deltaSumOver k (primeSetUpTo yB)` recorded in the
  `deltaSumOver_<k>_primeSetUpTo_<yB>` theorems: primes `∤ k` are
  factored out by Phase 75's `deltaSumOver_insert_prime` (with
  `d2InvAtPrime_of_not_dvd`), leaving the base alternating sum over
  `{2} ∪ {odd p ∣ k}`, whose `arithC` terms are evaluated from the
  `d2arith` values.  Every `quarticArith` condition is false since
  `sqfInt k = sqfInt (4k) ∉ {±1}` for all six values
  (`sqfInt = 82, -26, 22, 78, 21, 10` respectively).

The `d2arith`/`arithC` numeral values below were cross-checked
against a Python mirror of the Phase 73/75 definitions before
generation; the mirror reproduces the known base sums exactly
(`k = 12 → 5/18`, `k = 42 → 325/1512` over `{2, 3, 7}`,
`k = 60 → 289/1440` over `{2, 3, 5}`, `k = 66 → 3859/17424` over
`{2, 3, 11}`, and `k = 70 → 63869/235200` over `{2, 5, 7}`,
including the full `primeSetUpTo 60` sum).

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
/-! ## k = 82 (witness prime 41, base primes {2, 41}) -/
theorem squarefree107_eightytwo_nat_82 : Squarefree (82 : ℕ) := by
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

theorem sqfInt107_eightytwo_base_41 : sqfInt (41 : ℤ) = 41 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 41).squarefree)

theorem sqfInt107_eightytwo_base_82 : sqfInt (82 : ℤ) = 82 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree107_eightytwo_nat_82)

theorem sqfInt107_eightytwo_self : sqfInt (82 : ℤ) = 82 := sqfInt107_eightytwo_base_82

theorem sqfInt107_eightytwo_four : sqfInt (328 : ℤ) = 82 := by
  rw [show (328 : ℤ) = (82 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt107_eightytwo_self]

theorem sqfInt107_eightytwo_82 : sqfInt (82 : ℤ) = 82 := sqfInt107_eightytwo_base_82
theorem sqfInt107_eightytwo_neg_82 : sqfInt (-82 : ℤ) = -82 := by
  rw [show (-82 : ℤ) = -(82 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightytwo_82]

theorem sqfInt107_eightytwo_164 : sqfInt (164 : ℤ) = 41 := by
  rw [show (164 : ℤ) = (41 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightytwo_base_41]
theorem sqfInt107_eightytwo_neg_164 : sqfInt (-164 : ℤ) = -41 := by
  rw [show (-164 : ℤ) = -(164 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightytwo_164]

theorem sqfInt107_eightytwo_180319906955264 : sqfInt (180319906955264 : ℤ) = 41 := by
  rw [show (180319906955264 : ℤ) = (41 : ℤ) * (2097152 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightytwo_base_41]
theorem sqfInt107_eightytwo_neg_180319906955264 : sqfInt (-180319906955264 : ℤ) = -41 := by
  rw [show (-180319906955264 : ℤ) = -(180319906955264 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightytwo_180319906955264]

theorem sqfInt107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832 : sqfInt (2926630860055278500997552034267543400541920722186054355964082740007147071864832 : ℤ) = 82 := by
  rw [show (2926630860055278500997552034267543400541920722186054355964082740007147071864832 : ℤ) = (82 : ℤ) * (188919613181312032574569023867244773376 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightytwo_base_82]
theorem sqfInt107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832 : sqfInt (-2926630860055278500997552034267543400541920722186054355964082740007147071864832 : ℤ) = -82 := by
  rw [show (-2926630860055278500997552034267543400541920722186054355964082740007147071864832 : ℤ) = -(2926630860055278500997552034267543400541920722186054355964082740007147071864832 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832]

theorem sqfInt107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664 : sqfInt (5853261720110557001995104068535086801083841444372108711928165480014294143729664 : ℤ) = 41 := by
  rw [show (5853261720110557001995104068535086801083841444372108711928165480014294143729664 : ℤ) = (41 : ℤ) * (377839226362624065149138047734489546752 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightytwo_base_41]
theorem sqfInt107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664 : sqfInt (-5853261720110557001995104068535086801083841444372108711928165480014294143729664 : ℤ) = -41 := by
  rw [show (-5853261720110557001995104068535086801083841444372108711928165480014294143729664 : ℤ) = -(5853261720110557001995104068535086801083841444372108711928165480014294143729664 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664]

theorem disc107_eightytwo_82 : (quadDisc (sqfInt (82 : ℤ))).natAbs = 328 := by
  rw [sqfInt107_eightytwo_82]; norm_num [quadDisc]
theorem disc107_eightytwo_neg_82 : (quadDisc (sqfInt (-82 : ℤ))).natAbs = 328 := by
  rw [sqfInt107_eightytwo_neg_82]; norm_num [quadDisc]

theorem disc107_eightytwo_164 : (quadDisc (sqfInt (164 : ℤ))).natAbs = 41 := by
  rw [sqfInt107_eightytwo_164]; norm_num [quadDisc]
theorem disc107_eightytwo_neg_164 : (quadDisc (sqfInt (-164 : ℤ))).natAbs = 164 := by
  rw [sqfInt107_eightytwo_neg_164]; norm_num [quadDisc]

theorem disc107_eightytwo_180319906955264 : (quadDisc (sqfInt (180319906955264 : ℤ))).natAbs = 41 := by
  rw [sqfInt107_eightytwo_180319906955264]; norm_num [quadDisc]
theorem disc107_eightytwo_neg_180319906955264 : (quadDisc (sqfInt (-180319906955264 : ℤ))).natAbs = 164 := by
  rw [sqfInt107_eightytwo_neg_180319906955264]; norm_num [quadDisc]

theorem disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832 : (quadDisc (sqfInt (2926630860055278500997552034267543400541920722186054355964082740007147071864832 : ℤ))).natAbs = 328 := by
  rw [sqfInt107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832]; norm_num [quadDisc]
theorem disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832 : (quadDisc (sqfInt (-2926630860055278500997552034267543400541920722186054355964082740007147071864832 : ℤ))).natAbs = 328 := by
  rw [sqfInt107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832]; norm_num [quadDisc]

theorem disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664 : (quadDisc (sqfInt (5853261720110557001995104068535086801083841444372108711928165480014294143729664 : ℤ))).natAbs = 41 := by
  rw [sqfInt107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664]; norm_num [quadDisc]
theorem disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664 : (quadDisc (sqfInt (-5853261720110557001995104068535086801083841444372108711928165480014294143729664 : ℤ))).natAbs = 164 := by
  rw [sqfInt107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664]; norm_num [quadDisc]

theorem not_quarticArith107_eightytwo (l : ℕ) : ¬ quarticArith l (82 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_eightytwo_self] at h <;> norm_num at h

theorem not_quarticArith107_eightytwo_four (l : ℕ) : ¬ quarticArith l (328 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_eightytwo_four] at h <;> norm_num at h

theorem factorization107_eightytwo_41 : (41 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_eightytwo_82 : (82 : ℕ).factorization 2 = 1 := by
  rw [show (82 : ℕ) = 2 * 41 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 41) by norm_num)]

theorem factorization107_eightytwo_164 : (164 : ℕ).factorization 2 = 2 := by
  rw [show (164 : ℕ) = 2 ^ 2 * 41 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 41) by norm_num)]

theorem multiplicity107_eightytwo_82 : multiplicity 2 (82 : ℕ) = 1 := by
  rw [← Nat.factorization_def 82 Nat.prime_two]; exact factorization107_eightytwo_82

theorem multiplicity107_eightytwo_164 : multiplicity 2 (164 : ℕ) = 2 := by
  rw [← Nat.factorization_def 164 Nat.prime_two]; exact factorization107_eightytwo_164

theorem oddPart107_eightytwo_41 : oddPartN 41 = 41 := by
  unfold oddPartN; rw [factorization107_eightytwo_41]; norm_num
theorem oddPart107_eightytwo_82 : oddPartN 82 = 41 := by
  unfold oddPartN; rw [factorization107_eightytwo_82]; norm_num
theorem totient107_eightytwo_82 : (82 : ℕ).totient = 40 := by decide
theorem totient107_eightytwo_164 : (164 : ℕ).totient = 80 := by decide

theorem d2arith_eightytwo_1_1 : d2arith 1 1 82 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_1_2 : d2arith 1 2 82 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_1_41 : d2arith 1 41 82 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_1_82 : d2arith 1 82 82 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_2_1 : d2arith 2 1 82 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_2_2 : d2arith 2 2 82 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_2_41 : d2arith 2 41 82 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_2_82 : d2arith 2 82 82 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_41_1 : d2arith 41 1 82 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_41_2 : d2arith 41 2 82 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_41_41 : d2arith 41 41 82 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_41_82 : d2arith 41 82 82 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_82_1 : d2arith 82 1 82 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_82_2 : d2arith 82 2 82 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_82_41 : d2arith 82 41 82 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightytwo_82_82 : d2arith 82 82 82 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightytwo_82, disc107_eightytwo_164, disc107_eightytwo_180319906955264, disc107_eightytwo_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_5853261720110557001995104068535086801083841444372108711928165480014294143729664, disc107_eightytwo_neg_82, disc107_eightytwo_neg_164, disc107_eightytwo_neg_180319906955264, disc107_eightytwo_neg_2926630860055278500997552034267543400541920722186054355964082740007147071864832, disc107_eightytwo_neg_5853261720110557001995104068535086801083841444372108711928165480014294143729664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightytwo_82, multiplicity107_eightytwo_164, not_quarticArith107_eightytwo, not_quarticArith107_eightytwo_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_eightytwo_1_1 : arithC 82 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_1_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_1_2 : arithC 82 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_1_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_1_41 : arithC 82 1 41 = 1 / 3280 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_1_41, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_1_82 : arithC 82 1 82 = 1 / 13120 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_1_82, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_2_1 : arithC 82 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_2_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_2_2 : arithC 82 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_2_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_2_41 : arithC 82 2 41 = 1 / 6560 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_2_41, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_2_82 : arithC 82 2 82 = 1 / 13120 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_2_82, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_41_1 : arithC 82 41 1 = 1 / 3280 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_41_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_41_2 : arithC 82 41 2 = 1 / 13120 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_41_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_41_41 : arithC 82 41 41 = 1 / 134480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_41_41, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_41_82 : arithC 82 41 82 = 1 / 537920 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_41_82, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_82_1 : arithC 82 82 1 = 1 / 6560 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_82_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_82_2 : arithC 82 82 2 = 1 / 13120 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_82_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_82_41 : arithC 82 82 41 = 1 / 268960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_82_41, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

theorem arithC_eightytwo_82_82 : arithC 82 82 82 = 1 / 537920 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightytwo_82_82, oddPartN_one_val, oddPartN_two_val, oddPart107_eightytwo_41, oddPart107_eightytwo_82, totient_two_val, totient_four_val, totient107_eightytwo_82, totient107_eightytwo_164]

/-- The base alternating sum over `{2, 41}` at `k = 82`: exact value `83969 / 268960`. -/
theorem deltaSumOver_eightytwo_two_41 : deltaSumOver 82 {2, 41} = 83969 / 268960 := by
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
  norm_num [arithC_eightytwo_1_1, arithC_eightytwo_1_2, arithC_eightytwo_1_41, arithC_eightytwo_1_82, arithC_eightytwo_2_1, arithC_eightytwo_2_2, arithC_eightytwo_2_41, arithC_eightytwo_2_82, arithC_eightytwo_41_1, arithC_eightytwo_41_2, arithC_eightytwo_41_41, arithC_eightytwo_41_82, arithC_eightytwo_82_1, arithC_eightytwo_82_2, arithC_eightytwo_82_41, arithC_eightytwo_82_82]

theorem primeSetUpTo_eightytwo_eq : primeSetUpTo 82 = insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))))))))))))) := by decide

/-- The base sum at `k = 82`, `yB = 82`: exact value `1009463495084548826561308848680864683841008679070556062773080792038421301 / 5455233863452863470503291360114134521195178863200105907651094773760000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_eightytwo_primeSetUpTo_82 :
    deltaSumOver 82 (primeSetUpTo 82) = 1009463495084548826561308848680864683841008679070556062773080792038421301 / 5455233863452863470503291360114134521195178863200105907651094773760000000 := by
  have hP107_eightytwo_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_79 : D2InvAtPrime (82 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_73 : D2InvAtPrime (82 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_71 : D2InvAtPrime (82 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_67 : D2InvAtPrime (82 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_61 : D2InvAtPrime (82 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_59 : D2InvAtPrime (82 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_53 : D2InvAtPrime (82 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_47 : ∀ q' ∈ (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_47 : (47 : ℕ) ∉ (insert 43 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_47 : D2InvAtPrime (82 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_43 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_43 : (43 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_43 : D2InvAtPrime (82 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_37 : D2InvAtPrime (82 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_31 : D2InvAtPrime (82 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_29 : D2InvAtPrime (82 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_23 : D2InvAtPrime (82 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_19 : D2InvAtPrime (82 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41}))))) : Finset ℕ) := by decide
  have hD2107_eightytwo_17 : D2InvAtPrime (82 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 41})))) : Finset ℕ) := by decide
  have hD2107_eightytwo_13 : D2InvAtPrime (82 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 41}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 41}))) : Finset ℕ) := by decide
  have hD2107_eightytwo_11 : D2InvAtPrime (82 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 41})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 41})) : Finset ℕ) := by decide
  have hD2107_eightytwo_7 : D2InvAtPrime (82 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_5 : ∀ q' ∈ (insert 3 ({2, 41}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm107_eightytwo_5 : (5 : ℕ) ∉ (insert 3 ({2, 41}) : Finset ℕ) := by decide
  have hD2107_eightytwo_5 : D2InvAtPrime (82 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightytwo_3 : ∀ q' ∈ ({2, 41} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm107_eightytwo_3 : (3 : ℕ) ∉ ({2, 41} : Finset ℕ) := by decide
  have hD2107_eightytwo_3 : D2InvAtPrime (82 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_eightytwo_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm107_eightytwo_79 hP107_eightytwo_79 hD2107_eightytwo_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm107_eightytwo_73 hP107_eightytwo_73 hD2107_eightytwo_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm107_eightytwo_71 hP107_eightytwo_71 hD2107_eightytwo_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm107_eightytwo_67 hP107_eightytwo_67 hD2107_eightytwo_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm107_eightytwo_61 hP107_eightytwo_61 hD2107_eightytwo_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm107_eightytwo_59 hP107_eightytwo_59 hD2107_eightytwo_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm107_eightytwo_53 hP107_eightytwo_53 hD2107_eightytwo_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm107_eightytwo_47 hP107_eightytwo_47 hD2107_eightytwo_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm107_eightytwo_43 hP107_eightytwo_43 hD2107_eightytwo_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm107_eightytwo_37 hP107_eightytwo_37 hD2107_eightytwo_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm107_eightytwo_31 hP107_eightytwo_31 hD2107_eightytwo_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm107_eightytwo_29 hP107_eightytwo_29 hD2107_eightytwo_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm107_eightytwo_23 hP107_eightytwo_23 hD2107_eightytwo_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm107_eightytwo_19 hP107_eightytwo_19 hD2107_eightytwo_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm107_eightytwo_17 hP107_eightytwo_17 hD2107_eightytwo_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm107_eightytwo_13 hP107_eightytwo_13 hD2107_eightytwo_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm107_eightytwo_11 hP107_eightytwo_11 hD2107_eightytwo_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm107_eightytwo_7 hP107_eightytwo_7 hD2107_eightytwo_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm107_eightytwo_5 hP107_eightytwo_5 hD2107_eightytwo_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm107_eightytwo_3 hP107_eightytwo_3 hD2107_eightytwo_3, deltaSumOver_eightytwo_two_41]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 82`** (`yB = 82`, value `1009463495084548826561308848680864683841008679070556062773080792038421301 / 5455233863452863470503291360114134521195178863200105907651094773760000000 > 0`). -/
theorem deltaBasePosFour_eightytwo : DeltaBasePosFour (82 : ℤ) := by
  refine ⟨82, by norm_num, ?_⟩
  rw [deltaSumOver_eightytwo_primeSetUpTo_82]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 41 (82 : ℚ) = 1`, witness prime `41` for `HrAll`. -/
theorem padicValRat_41_eightytwo : padicValRat 41 (82 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have h2 : padicValRat 41 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 41)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (41 ∣ 2) by norm_num)]
  have hrval : padicValRat 41 (41 : ℚ) = 1 := by
    have h := padicValRat.self (p := 41) (by norm_num : (1 : ℕ) < 41)
    simpa using h
  rw [show (82 : ℚ) = 2 * 41 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 82` discharged** (witness prime `41`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_eightytwo : HrAll (82 : ℤ) :=
  HrAll_of_val_mem ⟨41, by norm_num, by norm_num, Or.inl padicValRat_41_eightytwo⟩

/-- **Master-route corollary at `k = 82`: `(A 82).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 82`, `AbcConjecture`, and `HTADFour 82`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_eightytwo_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (82 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (82 : ℤ)) :
    (A (82 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨41, by norm_num⟩ hrAll_eightytwo deltaBasePosFour_eightytwo hU habc hhtad
/-! ## k = -26 (witness prime 13, base primes {2, 13}) -/
theorem squarefree107_neg_twentysix_nat_26 : Squarefree (26 : ℕ) := by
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

theorem sqfInt107_neg_twentysix_base_13 : sqfInt (13 : ℤ) = 13 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 13).squarefree)

theorem sqfInt107_neg_twentysix_base_26 : sqfInt (26 : ℤ) = 26 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree107_neg_twentysix_nat_26)

theorem sqfInt107_neg_twentysix_self : sqfInt (-26 : ℤ) = -26 := by
  rw [show (-26 : ℤ) = -(26 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_neg_twentysix_base_26]

theorem sqfInt107_neg_twentysix_four : sqfInt (-104 : ℤ) = -26 := by
  rw [show (-104 : ℤ) = (-26 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt107_neg_twentysix_self]

theorem sqfInt107_neg_twentysix_26 : sqfInt (26 : ℤ) = 26 := sqfInt107_neg_twentysix_base_26
theorem sqfInt107_neg_twentysix_neg_26 : sqfInt (-26 : ℤ) = -26 := by
  rw [show (-26 : ℤ) = -(26 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_neg_twentysix_26]

theorem sqfInt107_neg_twentysix_52 : sqfInt (52 : ℤ) = 13 := by
  rw [show (52 : ℤ) = (13 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_neg_twentysix_base_13]
theorem sqfInt107_neg_twentysix_neg_52 : sqfInt (-52 : ℤ) = -13 := by
  rw [show (-52 : ℤ) = -(52 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_neg_twentysix_52]

theorem sqfInt107_neg_twentysix_212992 : sqfInt (212992 : ℤ) = 13 := by
  rw [show (212992 : ℤ) = (13 : ℤ) * (128 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_neg_twentysix_base_13]
theorem sqfInt107_neg_twentysix_neg_212992 : sqfInt (-212992 : ℤ) = -13 := by
  rw [show (-212992 : ℤ) = -(212992 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_neg_twentysix_212992]

theorem sqfInt107_neg_twentysix_2481152873203736576 : sqfInt (2481152873203736576 : ℤ) = 26 := by
  rw [show (2481152873203736576 : ℤ) = (26 : ℤ) * (308915776 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_neg_twentysix_base_26]
theorem sqfInt107_neg_twentysix_neg_2481152873203736576 : sqfInt (-2481152873203736576 : ℤ) = -26 := by
  rw [show (-2481152873203736576 : ℤ) = -(2481152873203736576 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_neg_twentysix_2481152873203736576]

theorem sqfInt107_neg_twentysix_4962305746407473152 : sqfInt (4962305746407473152 : ℤ) = 13 := by
  rw [show (4962305746407473152 : ℤ) = (13 : ℤ) * (617831552 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_neg_twentysix_base_13]
theorem sqfInt107_neg_twentysix_neg_4962305746407473152 : sqfInt (-4962305746407473152 : ℤ) = -13 := by
  rw [show (-4962305746407473152 : ℤ) = -(4962305746407473152 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_neg_twentysix_4962305746407473152]

theorem disc107_neg_twentysix_26 : (quadDisc (sqfInt (26 : ℤ))).natAbs = 104 := by
  rw [sqfInt107_neg_twentysix_26]; norm_num [quadDisc]
theorem disc107_neg_twentysix_neg_26 : (quadDisc (sqfInt (-26 : ℤ))).natAbs = 104 := by
  rw [sqfInt107_neg_twentysix_neg_26]; norm_num [quadDisc]

theorem disc107_neg_twentysix_52 : (quadDisc (sqfInt (52 : ℤ))).natAbs = 13 := by
  rw [sqfInt107_neg_twentysix_52]; norm_num [quadDisc]
theorem disc107_neg_twentysix_neg_52 : (quadDisc (sqfInt (-52 : ℤ))).natAbs = 52 := by
  rw [sqfInt107_neg_twentysix_neg_52]; norm_num [quadDisc]

theorem disc107_neg_twentysix_212992 : (quadDisc (sqfInt (212992 : ℤ))).natAbs = 13 := by
  rw [sqfInt107_neg_twentysix_212992]; norm_num [quadDisc]
theorem disc107_neg_twentysix_neg_212992 : (quadDisc (sqfInt (-212992 : ℤ))).natAbs = 52 := by
  rw [sqfInt107_neg_twentysix_neg_212992]; norm_num [quadDisc]

theorem disc107_neg_twentysix_2481152873203736576 : (quadDisc (sqfInt (2481152873203736576 : ℤ))).natAbs = 104 := by
  rw [sqfInt107_neg_twentysix_2481152873203736576]; norm_num [quadDisc]
theorem disc107_neg_twentysix_neg_2481152873203736576 : (quadDisc (sqfInt (-2481152873203736576 : ℤ))).natAbs = 104 := by
  rw [sqfInt107_neg_twentysix_neg_2481152873203736576]; norm_num [quadDisc]

theorem disc107_neg_twentysix_4962305746407473152 : (quadDisc (sqfInt (4962305746407473152 : ℤ))).natAbs = 13 := by
  rw [sqfInt107_neg_twentysix_4962305746407473152]; norm_num [quadDisc]
theorem disc107_neg_twentysix_neg_4962305746407473152 : (quadDisc (sqfInt (-4962305746407473152 : ℤ))).natAbs = 52 := by
  rw [sqfInt107_neg_twentysix_neg_4962305746407473152]; norm_num [quadDisc]

theorem not_quarticArith107_neg_twentysix (l : ℕ) : ¬ quarticArith l (-26 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_neg_twentysix_self] at h <;> norm_num at h

theorem not_quarticArith107_neg_twentysix_four (l : ℕ) : ¬ quarticArith l (-104 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_neg_twentysix_four] at h <;> norm_num at h

theorem factorization107_neg_twentysix_13 : (13 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_neg_twentysix_26 : (26 : ℕ).factorization 2 = 1 := by
  rw [show (26 : ℕ) = 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]

theorem factorization107_neg_twentysix_52 : (52 : ℕ).factorization 2 = 2 := by
  rw [show (52 : ℕ) = 2 ^ 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]

theorem multiplicity107_neg_twentysix_26 : multiplicity 2 (26 : ℕ) = 1 := by
  rw [← Nat.factorization_def 26 Nat.prime_two]; exact factorization107_neg_twentysix_26

theorem multiplicity107_neg_twentysix_52 : multiplicity 2 (52 : ℕ) = 2 := by
  rw [← Nat.factorization_def 52 Nat.prime_two]; exact factorization107_neg_twentysix_52

theorem oddPart107_neg_twentysix_13 : oddPartN 13 = 13 := by
  unfold oddPartN; rw [factorization107_neg_twentysix_13]; norm_num
theorem oddPart107_neg_twentysix_26 : oddPartN 26 = 13 := by
  unfold oddPartN; rw [factorization107_neg_twentysix_26]; norm_num
theorem totient107_neg_twentysix_26 : (26 : ℕ).totient = 12 := by decide
theorem totient107_neg_twentysix_52 : (52 : ℕ).totient = 24 := by decide

theorem d2arith_neg_twentysix_1_1 : d2arith 1 1 (-26) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_1_2 : d2arith 1 2 (-26) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_1_13 : d2arith 1 13 (-26) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_1_26 : d2arith 1 26 (-26) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_2_1 : d2arith 2 1 (-26) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_2_2 : d2arith 2 2 (-26) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_2_13 : d2arith 2 13 (-26) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_2_26 : d2arith 2 26 (-26) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_13_1 : d2arith 13 1 (-26) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_13_2 : d2arith 13 2 (-26) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_13_13 : d2arith 13 13 (-26) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_13_26 : d2arith 13 26 (-26) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_26_1 : d2arith 26 1 (-26) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_26_2 : d2arith 26 2 (-26) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_26_13 : d2arith 26 13 (-26) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_twentysix_26_26 : d2arith 26 26 (-26) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_neg_twentysix_26, disc107_neg_twentysix_52, disc107_neg_twentysix_212992, disc107_neg_twentysix_2481152873203736576, disc107_neg_twentysix_4962305746407473152, disc107_neg_twentysix_neg_26, disc107_neg_twentysix_neg_52, disc107_neg_twentysix_neg_212992, disc107_neg_twentysix_neg_2481152873203736576, disc107_neg_twentysix_neg_4962305746407473152, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_neg_twentysix_26, multiplicity107_neg_twentysix_52, not_quarticArith107_neg_twentysix, not_quarticArith107_neg_twentysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_twentysix_1_1 : arithC (-26) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_1_2 : arithC (-26) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_1_13 : arithC (-26) 1 13 = 1 / 312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_1_13, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_1_26 : arithC (-26) 1 26 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_1_26, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_2_1 : arithC (-26) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_2_2 : arithC (-26) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_2_13 : arithC (-26) 2 13 = 1 / 624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_2_13, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_2_26 : arithC (-26) 2 26 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_2_26, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_13_1 : arithC (-26) 13 1 = 1 / 312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_13_1, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_13_2 : arithC (-26) 13 2 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_13_2, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_13_13 : arithC (-26) 13 13 = 1 / 4056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_13_13, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_13_26 : arithC (-26) 13 26 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_13_26, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_26_1 : arithC (-26) 26 1 = 1 / 624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_26_1, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_26_2 : arithC (-26) 26 2 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_26_2, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_26_13 : arithC (-26) 26 13 = 1 / 8112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_26_13, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

theorem arithC_neg_twentysix_26_26 : arithC (-26) 26 26 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_twentysix_26_26, oddPartN_one_val, oddPartN_two_val, oddPart107_neg_twentysix_13, oddPart107_neg_twentysix_26, totient_two_val, totient_four_val, totient107_neg_twentysix_26, totient107_neg_twentysix_52]

/-- The base alternating sum over `{2, 13}` at `k = -26`: exact value `1255 / 4056`. -/
theorem deltaSumOver_neg_twentysix_two_13 : deltaSumOver (-26) {2, 13} = 1255 / 4056 := by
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
  norm_num [arithC_neg_twentysix_1_1, arithC_neg_twentysix_1_2, arithC_neg_twentysix_1_13, arithC_neg_twentysix_1_26, arithC_neg_twentysix_2_1, arithC_neg_twentysix_2_2, arithC_neg_twentysix_2_13, arithC_neg_twentysix_2_26, arithC_neg_twentysix_13_1, arithC_neg_twentysix_13_2, arithC_neg_twentysix_13_13, arithC_neg_twentysix_13_26, arithC_neg_twentysix_26_1, arithC_neg_twentysix_26_2, arithC_neg_twentysix_26_13, arithC_neg_twentysix_26_26]

theorem primeSetUpTo_neg_twentysix_eq : primeSetUpTo 26 = insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))))) := by decide

/-- The base sum at `k = -26`, `yB = 26`: exact value `4119710758650518291 / 21934424716189286400 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_twentysix_primeSetUpTo_26 :
    deltaSumOver (-26) (primeSetUpTo 26) = 4119710758650518291 / 21934424716189286400 := by
  have hP107_neg_twentysix_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_neg_twentysix_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))))) : Finset ℕ) := by decide
  have hD2107_neg_twentysix_23 : D2InvAtPrime (-26 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_neg_twentysix_19 : ∀ q' ∈ (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_neg_twentysix_19 : (19 : ℕ) ∉ (insert 17 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13}))))) : Finset ℕ) := by decide
  have hD2107_neg_twentysix_19 : D2InvAtPrime (-26 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_neg_twentysix_17 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_neg_twentysix_17 : (17 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 13})))) : Finset ℕ) := by decide
  have hD2107_neg_twentysix_17 : D2InvAtPrime (-26 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_neg_twentysix_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 13}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_neg_twentysix_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 13}))) : Finset ℕ) := by decide
  have hD2107_neg_twentysix_11 : D2InvAtPrime (-26 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_neg_twentysix_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 13})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_neg_twentysix_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 13})) : Finset ℕ) := by decide
  have hD2107_neg_twentysix_7 : D2InvAtPrime (-26 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_neg_twentysix_5 : ∀ q' ∈ (insert 3 ({2, 13}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm107_neg_twentysix_5 : (5 : ℕ) ∉ (insert 3 ({2, 13}) : Finset ℕ) := by decide
  have hD2107_neg_twentysix_5 : D2InvAtPrime (-26 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_neg_twentysix_3 : ∀ q' ∈ ({2, 13} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm107_neg_twentysix_3 : (3 : ℕ) ∉ ({2, 13} : Finset ℕ) := by decide
  have hD2107_neg_twentysix_3 : D2InvAtPrime (-26 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_twentysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm107_neg_twentysix_23 hP107_neg_twentysix_23 hD2107_neg_twentysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm107_neg_twentysix_19 hP107_neg_twentysix_19 hD2107_neg_twentysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm107_neg_twentysix_17 hP107_neg_twentysix_17 hD2107_neg_twentysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm107_neg_twentysix_11 hP107_neg_twentysix_11 hD2107_neg_twentysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm107_neg_twentysix_7 hP107_neg_twentysix_7 hD2107_neg_twentysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm107_neg_twentysix_5 hP107_neg_twentysix_5 hD2107_neg_twentysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm107_neg_twentysix_3 hP107_neg_twentysix_3 hD2107_neg_twentysix_3, deltaSumOver_neg_twentysix_two_13]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -26`** (`yB = 26`, value `4119710758650518291 / 21934424716189286400 > 0`). -/
theorem deltaBasePosFour_neg_twentysix : DeltaBasePosFour (-26 : ℤ) := by
  refine ⟨26, by norm_num, ?_⟩
  rw [deltaSumOver_neg_twentysix_primeSetUpTo_26]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 13 (-26 : ℚ) = 1`, witness prime `13` for `HrAll`. -/
theorem padicValRat_13_neg_twentysix : padicValRat 13 (-26 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have h2 : padicValRat 13 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 13)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (13 ∣ 2) by norm_num)]
  have hrval : padicValRat 13 (13 : ℚ) = 1 := by
    have h := padicValRat.self (p := 13) (by norm_num : (1 : ℕ) < 13)
    simpa using h
  have hneg : padicValRat 13 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 13)]
    simp
  rw [show (-26 : ℚ) = ((-1) * 2) * 13 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), hneg, h2, hrval]
  norm_num

/-- **`HrAll -26` discharged** (witness prime `13`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_twentysix : HrAll (-26 : ℤ) :=
  HrAll_of_val_mem ⟨13, by norm_num, by norm_num, Or.inl padicValRat_13_neg_twentysix⟩

/-- **Master-route corollary at `k = -26`: `(A -26).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -26`, `AbcConjecture`, and `HTADFour -26`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_twentysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-26 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-26 : ℤ)) :
    (A (-26 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-13, by norm_num⟩ hrAll_neg_twentysix deltaBasePosFour_neg_twentysix hU habc hhtad
/-! ## k = 88 (witness prime 11, base primes {2, 11}) -/
theorem squarefree107_eightyeight_nat_22 : Squarefree (22 : ℕ) := by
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

theorem sqfInt107_eightyeight_base_11 : sqfInt (11 : ℤ) = 11 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 11).squarefree)

theorem sqfInt107_eightyeight_base_22 : sqfInt (22 : ℤ) = 22 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree107_eightyeight_nat_22)

theorem sqfInt107_eightyeight_self : sqfInt (88 : ℤ) = 22 := by
  rw [show (88 : ℤ) = (22 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyeight_base_22]

theorem sqfInt107_eightyeight_four : sqfInt (352 : ℤ) = 22 := by
  rw [show (352 : ℤ) = (88 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt107_eightyeight_self]

theorem sqfInt107_eightyeight_88 : sqfInt (88 : ℤ) = 22 := by
  rw [show (88 : ℤ) = (22 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyeight_base_22]
theorem sqfInt107_eightyeight_neg_88 : sqfInt (-88 : ℤ) = -22 := by
  rw [show (-88 : ℤ) = -(88 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyeight_88]

theorem sqfInt107_eightyeight_176 : sqfInt (176 : ℤ) = 11 := by
  rw [show (176 : ℤ) = (11 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyeight_base_11]
theorem sqfInt107_eightyeight_neg_176 : sqfInt (-176 : ℤ) = -11 := by
  rw [show (-176 : ℤ) = -(176 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyeight_176]

theorem sqfInt107_eightyeight_180224 : sqfInt (180224 : ℤ) = 11 := by
  rw [show (180224 : ℤ) = (11 : ℤ) * (128 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyeight_base_11]
theorem sqfInt107_eightyeight_neg_180224 : sqfInt (-180224 : ℤ) = -11 := by
  rw [show (-180224 : ℤ) = -(180224 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyeight_180224]

theorem sqfInt107_eightyeight_2450808588882738675712 : sqfInt (2450808588882738675712 : ℤ) = 22 := by
  rw [show (2450808588882738675712 : ℤ) = (22 : ℤ) * (10554638336 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyeight_base_22]
theorem sqfInt107_eightyeight_neg_2450808588882738675712 : sqfInt (-2450808588882738675712 : ℤ) = -22 := by
  rw [show (-2450808588882738675712 : ℤ) = -(2450808588882738675712 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyeight_2450808588882738675712]

theorem sqfInt107_eightyeight_4901617177765477351424 : sqfInt (4901617177765477351424 : ℤ) = 11 := by
  rw [show (4901617177765477351424 : ℤ) = (11 : ℤ) * (21109276672 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyeight_base_11]
theorem sqfInt107_eightyeight_neg_4901617177765477351424 : sqfInt (-4901617177765477351424 : ℤ) = -11 := by
  rw [show (-4901617177765477351424 : ℤ) = -(4901617177765477351424 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyeight_4901617177765477351424]

theorem disc107_eightyeight_88 : (quadDisc (sqfInt (88 : ℤ))).natAbs = 88 := by
  rw [sqfInt107_eightyeight_88]; norm_num [quadDisc]
theorem disc107_eightyeight_neg_88 : (quadDisc (sqfInt (-88 : ℤ))).natAbs = 88 := by
  rw [sqfInt107_eightyeight_neg_88]; norm_num [quadDisc]

theorem disc107_eightyeight_176 : (quadDisc (sqfInt (176 : ℤ))).natAbs = 44 := by
  rw [sqfInt107_eightyeight_176]; norm_num [quadDisc]
theorem disc107_eightyeight_neg_176 : (quadDisc (sqfInt (-176 : ℤ))).natAbs = 11 := by
  rw [sqfInt107_eightyeight_neg_176]; norm_num [quadDisc]

theorem disc107_eightyeight_180224 : (quadDisc (sqfInt (180224 : ℤ))).natAbs = 44 := by
  rw [sqfInt107_eightyeight_180224]; norm_num [quadDisc]
theorem disc107_eightyeight_neg_180224 : (quadDisc (sqfInt (-180224 : ℤ))).natAbs = 11 := by
  rw [sqfInt107_eightyeight_neg_180224]; norm_num [quadDisc]

theorem disc107_eightyeight_2450808588882738675712 : (quadDisc (sqfInt (2450808588882738675712 : ℤ))).natAbs = 88 := by
  rw [sqfInt107_eightyeight_2450808588882738675712]; norm_num [quadDisc]
theorem disc107_eightyeight_neg_2450808588882738675712 : (quadDisc (sqfInt (-2450808588882738675712 : ℤ))).natAbs = 88 := by
  rw [sqfInt107_eightyeight_neg_2450808588882738675712]; norm_num [quadDisc]

theorem disc107_eightyeight_4901617177765477351424 : (quadDisc (sqfInt (4901617177765477351424 : ℤ))).natAbs = 44 := by
  rw [sqfInt107_eightyeight_4901617177765477351424]; norm_num [quadDisc]
theorem disc107_eightyeight_neg_4901617177765477351424 : (quadDisc (sqfInt (-4901617177765477351424 : ℤ))).natAbs = 11 := by
  rw [sqfInt107_eightyeight_neg_4901617177765477351424]; norm_num [quadDisc]

theorem not_quarticArith107_eightyeight (l : ℕ) : ¬ quarticArith l (88 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_eightyeight_self] at h <;> norm_num at h

theorem not_quarticArith107_eightyeight_four (l : ℕ) : ¬ quarticArith l (352 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_eightyeight_four] at h <;> norm_num at h

theorem factorization107_eightyeight_11 : (11 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_eightyeight_22 : (22 : ℕ).factorization 2 = 1 := by
  rw [show (22 : ℕ) = 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem factorization107_eightyeight_44 : (44 : ℕ).factorization 2 = 2 := by
  rw [show (44 : ℕ) = 2 ^ 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem factorization107_eightyeight_88 : (88 : ℕ).factorization 2 = 3 := by
  rw [show (88 : ℕ) = 2 ^ 3 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem factorization107_eightyeight_176 : (176 : ℕ).factorization 2 = 4 := by
  rw [show (176 : ℕ) = 2 ^ 4 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem multiplicity107_eightyeight_22 : multiplicity 2 (22 : ℕ) = 1 := by
  rw [← Nat.factorization_def 22 Nat.prime_two]; exact factorization107_eightyeight_22

theorem multiplicity107_eightyeight_44 : multiplicity 2 (44 : ℕ) = 2 := by
  rw [← Nat.factorization_def 44 Nat.prime_two]; exact factorization107_eightyeight_44

theorem multiplicity107_eightyeight_88 : multiplicity 2 (88 : ℕ) = 3 := by
  rw [← Nat.factorization_def 88 Nat.prime_two]; exact factorization107_eightyeight_88

theorem multiplicity107_eightyeight_176 : multiplicity 2 (176 : ℕ) = 4 := by
  rw [← Nat.factorization_def 176 Nat.prime_two]; exact factorization107_eightyeight_176

theorem oddPart107_eightyeight_11 : oddPartN 11 = 11 := by
  unfold oddPartN; rw [factorization107_eightyeight_11]; norm_num
theorem oddPart107_eightyeight_22 : oddPartN 22 = 11 := by
  unfold oddPartN; rw [factorization107_eightyeight_22]; norm_num
theorem totient107_eightyeight_22 : (22 : ℕ).totient = 10 := by decide
theorem totient107_eightyeight_44 : (44 : ℕ).totient = 20 := by decide

theorem d2arith_eightyeight_1_1 : d2arith 1 1 88 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_1_2 : d2arith 1 2 88 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_1_11 : d2arith 1 11 88 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_1_22 : d2arith 1 22 88 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_2_1 : d2arith 2 1 88 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_2_2 : d2arith 2 2 88 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_2_11 : d2arith 2 11 88 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_2_22 : d2arith 2 22 88 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_11_1 : d2arith 11 1 88 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_11_2 : d2arith 11 2 88 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_11_11 : d2arith 11 11 88 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_11_22 : d2arith 11 22 88 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_22_1 : d2arith 22 1 88 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_22_2 : d2arith 22 2 88 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_22_11 : d2arith 22 11 88 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyeight_22_22 : d2arith 22 22 88 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyeight_88, disc107_eightyeight_176, disc107_eightyeight_180224, disc107_eightyeight_2450808588882738675712, disc107_eightyeight_4901617177765477351424, disc107_eightyeight_neg_88, disc107_eightyeight_neg_176, disc107_eightyeight_neg_180224, disc107_eightyeight_neg_2450808588882738675712, disc107_eightyeight_neg_4901617177765477351424, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyeight_22, multiplicity107_eightyeight_44, multiplicity107_eightyeight_88, multiplicity107_eightyeight_176, not_quarticArith107_eightyeight, not_quarticArith107_eightyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_eightyeight_1_1 : arithC 88 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_1_2 : arithC 88 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_1_11 : arithC 88 1 11 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_1_11, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_1_22 : arithC 88 1 22 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_1_22, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_2_1 : arithC 88 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_2_2 : arithC 88 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_2_11 : arithC 88 2 11 = 1 / 440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_2_11, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_2_22 : arithC 88 2 22 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_2_22, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_11_1 : arithC 88 11 1 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_11_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_11_2 : arithC 88 11 2 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_11_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_11_11 : arithC 88 11 11 = 1 / 2420 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_11_11, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_11_22 : arithC 88 11 22 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_11_22, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_22_1 : arithC 88 22 1 = 1 / 440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_22_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_22_2 : arithC 88 22 2 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_22_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_22_11 : arithC 88 22 11 = 1 / 4840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_22_11, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

theorem arithC_eightyeight_22_22 : arithC 88 22 22 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyeight_22_22, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyeight_11, oddPart107_eightyeight_22, totient_two_val, totient_four_val, totient107_eightyeight_22, totient107_eightyeight_44]

/-- The base alternating sum over `{2, 11}` at `k = 88`: exact value `2983 / 9680`. -/
theorem deltaSumOver_eightyeight_two_11 : deltaSumOver 88 {2, 11} = 2983 / 9680 := by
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
  norm_num [arithC_eightyeight_1_1, arithC_eightyeight_1_2, arithC_eightyeight_1_11, arithC_eightyeight_1_22, arithC_eightyeight_2_1, arithC_eightyeight_2_2, arithC_eightyeight_2_11, arithC_eightyeight_2_22, arithC_eightyeight_11_1, arithC_eightyeight_11_2, arithC_eightyeight_11_11, arithC_eightyeight_11_22, arithC_eightyeight_22_1, arithC_eightyeight_22_2, arithC_eightyeight_22_11, arithC_eightyeight_22_22]

theorem primeSetUpTo_eightyeight_eq : primeSetUpTo 88 = insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))))))))))))) := by decide

/-- The base sum at `k = 88`, `yB = 88`: exact value `862463221743968784942497913329387533383973165616760260473459564177326560933177 / 4646902575912733101022292819511353122783312268500585877903769934202142720000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_eightyeight_primeSetUpTo_88 :
    deltaSumOver 88 (primeSetUpTo 88) = 862463221743968784942497913329387533383973165616760260473459564177326560933177 / 4646902575912733101022292819511353122783312268500585877903769934202142720000000 := by
  have hP107_eightyeight_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_83 : D2InvAtPrime (88 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_79 : D2InvAtPrime (88 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_73 : D2InvAtPrime (88 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_71 : D2InvAtPrime (88 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_67 : D2InvAtPrime (88 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_61 : D2InvAtPrime (88 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_59 : D2InvAtPrime (88 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_53 : D2InvAtPrime (88 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_47 : D2InvAtPrime (88 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_43 : D2InvAtPrime (88 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_41 : D2InvAtPrime (88 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_37 : D2InvAtPrime (88 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_31 : D2InvAtPrime (88 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_29 : D2InvAtPrime (88 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_23 : D2InvAtPrime (88 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11}))))) : Finset ℕ) := by decide
  have hD2107_eightyeight_19 : D2InvAtPrime (88 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_17 : ∀ q' ∈ (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_17 : (17 : ℕ) ∉ (insert 13 (insert 7 (insert 5 (insert 3 ({2, 11})))) : Finset ℕ) := by decide
  have hD2107_eightyeight_17 : D2InvAtPrime (88 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_13 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 11}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_13 : (13 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 11}))) : Finset ℕ) := by decide
  have hD2107_eightyeight_13 : D2InvAtPrime (88 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 11})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 11})) : Finset ℕ) := by decide
  have hD2107_eightyeight_7 : D2InvAtPrime (88 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_5 : ∀ q' ∈ (insert 3 ({2, 11}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm107_eightyeight_5 : (5 : ℕ) ∉ (insert 3 ({2, 11}) : Finset ℕ) := by decide
  have hD2107_eightyeight_5 : D2InvAtPrime (88 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyeight_3 : ∀ q' ∈ ({2, 11} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm107_eightyeight_3 : (3 : ℕ) ∉ ({2, 11} : Finset ℕ) := by decide
  have hD2107_eightyeight_3 : D2InvAtPrime (88 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_eightyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm107_eightyeight_83 hP107_eightyeight_83 hD2107_eightyeight_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm107_eightyeight_79 hP107_eightyeight_79 hD2107_eightyeight_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm107_eightyeight_73 hP107_eightyeight_73 hD2107_eightyeight_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm107_eightyeight_71 hP107_eightyeight_71 hD2107_eightyeight_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm107_eightyeight_67 hP107_eightyeight_67 hD2107_eightyeight_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm107_eightyeight_61 hP107_eightyeight_61 hD2107_eightyeight_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm107_eightyeight_59 hP107_eightyeight_59 hD2107_eightyeight_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm107_eightyeight_53 hP107_eightyeight_53 hD2107_eightyeight_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm107_eightyeight_47 hP107_eightyeight_47 hD2107_eightyeight_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm107_eightyeight_43 hP107_eightyeight_43 hD2107_eightyeight_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm107_eightyeight_41 hP107_eightyeight_41 hD2107_eightyeight_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm107_eightyeight_37 hP107_eightyeight_37 hD2107_eightyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm107_eightyeight_31 hP107_eightyeight_31 hD2107_eightyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm107_eightyeight_29 hP107_eightyeight_29 hD2107_eightyeight_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm107_eightyeight_23 hP107_eightyeight_23 hD2107_eightyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm107_eightyeight_19 hP107_eightyeight_19 hD2107_eightyeight_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm107_eightyeight_17 hP107_eightyeight_17 hD2107_eightyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm107_eightyeight_13 hP107_eightyeight_13 hD2107_eightyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm107_eightyeight_7 hP107_eightyeight_7 hD2107_eightyeight_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm107_eightyeight_5 hP107_eightyeight_5 hD2107_eightyeight_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm107_eightyeight_3 hP107_eightyeight_3 hD2107_eightyeight_3, deltaSumOver_eightyeight_two_11]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 88`** (`yB = 88`, value `862463221743968784942497913329387533383973165616760260473459564177326560933177 / 4646902575912733101022292819511353122783312268500585877903769934202142720000000 > 0`). -/
theorem deltaBasePosFour_eightyeight : DeltaBasePosFour (88 : ℤ) := by
  refine ⟨88, by norm_num, ?_⟩
  rw [deltaSumOver_eightyeight_primeSetUpTo_88]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 11 (88 : ℚ) = 1`, witness prime `11` for `HrAll`. -/
theorem padicValRat_11_eightyeight : padicValRat 11 (88 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h2 : padicValRat 11 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 11)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (11 ∣ 2) by norm_num)]
  have hrval : padicValRat 11 (11 : ℚ) = 1 := by
    have h := padicValRat.self (p := 11) (by norm_num : (1 : ℕ) < 11)
    simpa using h
  rw [show (88 : ℚ) = 2 ^ 3 * 11 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 88` discharged** (witness prime `11`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_eightyeight : HrAll (88 : ℤ) :=
  HrAll_of_val_mem ⟨11, by norm_num, by norm_num, Or.inl padicValRat_11_eightyeight⟩

/-- **Master-route corollary at `k = 88`: `(A 88).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 88`, `AbcConjecture`, and `HTADFour 88`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_eightyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (88 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (88 : ℤ)) :
    (A (88 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨44, by norm_num⟩ hrAll_eightyeight deltaBasePosFour_eightyeight hU habc hhtad
/-! ## k = 78 (witness prime 3, base primes {2, 3, 13}) -/
theorem squarefree107_seventyeight_nat_39 : Squarefree (39 : ℕ) := by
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

theorem squarefree107_seventyeight_nat_78 : Squarefree (78 : ℕ) := by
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

theorem sqfInt107_seventyeight_base_39 : sqfInt (39 : ℤ) = 39 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree107_seventyeight_nat_39)

theorem sqfInt107_seventyeight_base_78 : sqfInt (78 : ℤ) = 78 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree107_seventyeight_nat_78)

theorem sqfInt107_seventyeight_self : sqfInt (78 : ℤ) = 78 := sqfInt107_seventyeight_base_78

theorem sqfInt107_seventyeight_four : sqfInt (312 : ℤ) = 78 := by
  rw [show (312 : ℤ) = (78 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt107_seventyeight_self]

theorem sqfInt107_seventyeight_78 : sqfInt (78 : ℤ) = 78 := sqfInt107_seventyeight_base_78
theorem sqfInt107_seventyeight_neg_78 : sqfInt (-78 : ℤ) = -78 := by
  rw [show (-78 : ℤ) = -(78 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_78]

theorem sqfInt107_seventyeight_156 : sqfInt (156 : ℤ) = 39 := by
  rw [show (156 : ℤ) = (39 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_39]
theorem sqfInt107_seventyeight_neg_156 : sqfInt (-156 : ℤ) = -39 := by
  rw [show (-156 : ℤ) = -(156 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_156]

theorem sqfInt107_seventyeight_624 : sqfInt (624 : ℤ) = 39 := by
  rw [show (624 : ℤ) = (39 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_39]
theorem sqfInt107_seventyeight_neg_624 : sqfInt (-624 : ℤ) = -39 := by
  rw [show (-624 : ℤ) = -(624 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_624]

theorem sqfInt107_seventyeight_474552 : sqfInt (474552 : ℤ) = 78 := by
  rw [show (474552 : ℤ) = (78 : ℤ) * (78 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_78]
theorem sqfInt107_seventyeight_neg_474552 : sqfInt (-474552 : ℤ) = -78 := by
  rw [show (-474552 : ℤ) = -(474552 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_474552]

theorem sqfInt107_seventyeight_638976 : sqfInt (638976 : ℤ) = 39 := by
  rw [show (638976 : ℤ) = (39 : ℤ) * (128 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_39]
theorem sqfInt107_seventyeight_neg_638976 : sqfInt (-638976 : ℤ) = -39 := by
  rw [show (-638976 : ℤ) = -(638976 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_638976]

theorem sqfInt107_seventyeight_949104 : sqfInt (949104 : ℤ) = 39 := by
  rw [show (949104 : ℤ) = (39 : ℤ) * (156 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_39]
theorem sqfInt107_seventyeight_neg_949104 : sqfInt (-949104 : ℤ) = -39 := by
  rw [show (-949104 : ℤ) = -(949104 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_949104]

theorem sqfInt107_seventyeight_3887529984 : sqfInt (3887529984 : ℤ) = 39 := by
  rw [show (3887529984 : ℤ) = (39 : ℤ) * (9984 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_39]
theorem sqfInt107_seventyeight_neg_3887529984 : sqfInt (-3887529984 : ℤ) = -39 := by
  rw [show (-3887529984 : ℤ) = -(3887529984 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_3887529984]

theorem sqfInt107_seventyeight_42880953483264 : sqfInt (42880953483264 : ℤ) = 39 := by
  rw [show (42880953483264 : ℤ) = (39 : ℤ) * (1048576 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_39]
theorem sqfInt107_seventyeight_neg_42880953483264 : sqfInt (-42880953483264 : ℤ) = -39 := by
  rw [show (-42880953483264 : ℤ) = -(42880953483264 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_42880953483264]

theorem sqfInt107_seventyeight_3955759092264800909058048 : sqfInt (3955759092264800909058048 : ℤ) = 78 := by
  rw [show (3955759092264800909058048 : ℤ) = (78 : ℤ) * (225199600704 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_78]
theorem sqfInt107_seventyeight_neg_3955759092264800909058048 : sqfInt (-3955759092264800909058048 : ℤ) = -78 := by
  rw [show (-3955759092264800909058048 : ℤ) = -(3955759092264800909058048 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_3955759092264800909058048]

theorem sqfInt107_seventyeight_7911518184529601818116096 : sqfInt (7911518184529601818116096 : ℤ) = 39 := by
  rw [show (7911518184529601818116096 : ℤ) = (39 : ℤ) * (450399201408 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_39]
theorem sqfInt107_seventyeight_neg_7911518184529601818116096 : sqfInt (-7911518184529601818116096 : ℤ) = -39 := by
  rw [show (-7911518184529601818116096 : ℤ) = -(7911518184529601818116096 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_7911518184529601818116096]

theorem sqfInt107_seventyeight_31646072738118407272464384 : sqfInt (31646072738118407272464384 : ℤ) = 39 := by
  rw [show (31646072738118407272464384 : ℤ) = (39 : ℤ) * (900798402816 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_39]
theorem sqfInt107_seventyeight_neg_31646072738118407272464384 : sqfInt (-31646072738118407272464384 : ℤ) = -39 := by
  rw [show (-31646072738118407272464384 : ℤ) = -(31646072738118407272464384 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_31646072738118407272464384]

theorem sqfInt107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592 : sqfInt (61899836932850326064910702353041763810861969268971513850220975415825006592 : ℤ) = 78 := by
  rw [show (61899836932850326064910702353041763810861969268971513850220975415825006592 : ℤ) = (78 : ℤ) * (890835368059250659753928626357665792 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_78]
theorem sqfInt107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592 : sqfInt (-61899836932850326064910702353041763810861969268971513850220975415825006592 : ℤ) = -78 := by
  rw [show (-61899836932850326064910702353041763810861969268971513850220975415825006592 : ℤ) = -(61899836932850326064910702353041763810861969268971513850220975415825006592 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592]

theorem sqfInt107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184 : sqfInt (123799673865700652129821404706083527621723938537943027700441950831650013184 : ℤ) = 39 := by
  rw [show (123799673865700652129821404706083527621723938537943027700441950831650013184 : ℤ) = (39 : ℤ) * (1781670736118501319507857252715331584 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_seventyeight_base_39]
theorem sqfInt107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184 : sqfInt (-123799673865700652129821404706083527621723938537943027700441950831650013184 : ℤ) = -39 := by
  rw [show (-123799673865700652129821404706083527621723938537943027700441950831650013184 : ℤ) = -(123799673865700652129821404706083527621723938537943027700441950831650013184 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184]

theorem disc107_seventyeight_78 : (quadDisc (sqfInt (78 : ℤ))).natAbs = 312 := by
  rw [sqfInt107_seventyeight_78]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_78 : (quadDisc (sqfInt (-78 : ℤ))).natAbs = 312 := by
  rw [sqfInt107_seventyeight_neg_78]; norm_num [quadDisc]

theorem disc107_seventyeight_156 : (quadDisc (sqfInt (156 : ℤ))).natAbs = 156 := by
  rw [sqfInt107_seventyeight_156]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_156 : (quadDisc (sqfInt (-156 : ℤ))).natAbs = 39 := by
  rw [sqfInt107_seventyeight_neg_156]; norm_num [quadDisc]

theorem disc107_seventyeight_624 : (quadDisc (sqfInt (624 : ℤ))).natAbs = 156 := by
  rw [sqfInt107_seventyeight_624]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_624 : (quadDisc (sqfInt (-624 : ℤ))).natAbs = 39 := by
  rw [sqfInt107_seventyeight_neg_624]; norm_num [quadDisc]

theorem disc107_seventyeight_474552 : (quadDisc (sqfInt (474552 : ℤ))).natAbs = 312 := by
  rw [sqfInt107_seventyeight_474552]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_474552 : (quadDisc (sqfInt (-474552 : ℤ))).natAbs = 312 := by
  rw [sqfInt107_seventyeight_neg_474552]; norm_num [quadDisc]

theorem disc107_seventyeight_638976 : (quadDisc (sqfInt (638976 : ℤ))).natAbs = 156 := by
  rw [sqfInt107_seventyeight_638976]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_638976 : (quadDisc (sqfInt (-638976 : ℤ))).natAbs = 39 := by
  rw [sqfInt107_seventyeight_neg_638976]; norm_num [quadDisc]

theorem disc107_seventyeight_949104 : (quadDisc (sqfInt (949104 : ℤ))).natAbs = 156 := by
  rw [sqfInt107_seventyeight_949104]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_949104 : (quadDisc (sqfInt (-949104 : ℤ))).natAbs = 39 := by
  rw [sqfInt107_seventyeight_neg_949104]; norm_num [quadDisc]

theorem disc107_seventyeight_3887529984 : (quadDisc (sqfInt (3887529984 : ℤ))).natAbs = 156 := by
  rw [sqfInt107_seventyeight_3887529984]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_3887529984 : (quadDisc (sqfInt (-3887529984 : ℤ))).natAbs = 39 := by
  rw [sqfInt107_seventyeight_neg_3887529984]; norm_num [quadDisc]

theorem disc107_seventyeight_42880953483264 : (quadDisc (sqfInt (42880953483264 : ℤ))).natAbs = 156 := by
  rw [sqfInt107_seventyeight_42880953483264]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_42880953483264 : (quadDisc (sqfInt (-42880953483264 : ℤ))).natAbs = 39 := by
  rw [sqfInt107_seventyeight_neg_42880953483264]; norm_num [quadDisc]

theorem disc107_seventyeight_3955759092264800909058048 : (quadDisc (sqfInt (3955759092264800909058048 : ℤ))).natAbs = 312 := by
  rw [sqfInt107_seventyeight_3955759092264800909058048]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_3955759092264800909058048 : (quadDisc (sqfInt (-3955759092264800909058048 : ℤ))).natAbs = 312 := by
  rw [sqfInt107_seventyeight_neg_3955759092264800909058048]; norm_num [quadDisc]

theorem disc107_seventyeight_7911518184529601818116096 : (quadDisc (sqfInt (7911518184529601818116096 : ℤ))).natAbs = 156 := by
  rw [sqfInt107_seventyeight_7911518184529601818116096]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_7911518184529601818116096 : (quadDisc (sqfInt (-7911518184529601818116096 : ℤ))).natAbs = 39 := by
  rw [sqfInt107_seventyeight_neg_7911518184529601818116096]; norm_num [quadDisc]

theorem disc107_seventyeight_31646072738118407272464384 : (quadDisc (sqfInt (31646072738118407272464384 : ℤ))).natAbs = 156 := by
  rw [sqfInt107_seventyeight_31646072738118407272464384]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_31646072738118407272464384 : (quadDisc (sqfInt (-31646072738118407272464384 : ℤ))).natAbs = 39 := by
  rw [sqfInt107_seventyeight_neg_31646072738118407272464384]; norm_num [quadDisc]

theorem disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592 : (quadDisc (sqfInt (61899836932850326064910702353041763810861969268971513850220975415825006592 : ℤ))).natAbs = 312 := by
  rw [sqfInt107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592 : (quadDisc (sqfInt (-61899836932850326064910702353041763810861969268971513850220975415825006592 : ℤ))).natAbs = 312 := by
  rw [sqfInt107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592]; norm_num [quadDisc]

theorem disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184 : (quadDisc (sqfInt (123799673865700652129821404706083527621723938537943027700441950831650013184 : ℤ))).natAbs = 156 := by
  rw [sqfInt107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184]; norm_num [quadDisc]
theorem disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184 : (quadDisc (sqfInt (-123799673865700652129821404706083527621723938537943027700441950831650013184 : ℤ))).natAbs = 39 := by
  rw [sqfInt107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184]; norm_num [quadDisc]

theorem not_quarticArith107_seventyeight (l : ℕ) : ¬ quarticArith l (78 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_seventyeight_self] at h <;> norm_num at h

theorem not_quarticArith107_seventyeight_four (l : ℕ) : ¬ quarticArith l (312 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_seventyeight_four] at h <;> norm_num at h

theorem factorization107_seventyeight_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_seventyeight_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization107_seventyeight_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization107_seventyeight_13 : (13 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_seventyeight_26 : (26 : ℕ).factorization 2 = 1 := by
  rw [show (26 : ℕ) = 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]

theorem factorization107_seventyeight_39 : (39 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_seventyeight_52 : (52 : ℕ).factorization 2 = 2 := by
  rw [show (52 : ℕ) = 2 ^ 2 * 13 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 13) by norm_num)]

theorem factorization107_seventyeight_78 : (78 : ℕ).factorization 2 = 1 := by
  rw [show (78 : ℕ) = 2 * 39 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 39) by norm_num)]

theorem factorization107_seventyeight_156 : (156 : ℕ).factorization 2 = 2 := by
  rw [show (156 : ℕ) = 2 ^ 2 * 39 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 39) by norm_num)]

theorem multiplicity107_seventyeight_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization107_seventyeight_6

theorem multiplicity107_seventyeight_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization107_seventyeight_12

theorem multiplicity107_seventyeight_26 : multiplicity 2 (26 : ℕ) = 1 := by
  rw [← Nat.factorization_def 26 Nat.prime_two]; exact factorization107_seventyeight_26

theorem multiplicity107_seventyeight_52 : multiplicity 2 (52 : ℕ) = 2 := by
  rw [← Nat.factorization_def 52 Nat.prime_two]; exact factorization107_seventyeight_52

theorem multiplicity107_seventyeight_78 : multiplicity 2 (78 : ℕ) = 1 := by
  rw [← Nat.factorization_def 78 Nat.prime_two]; exact factorization107_seventyeight_78

theorem multiplicity107_seventyeight_156 : multiplicity 2 (156 : ℕ) = 2 := by
  rw [← Nat.factorization_def 156 Nat.prime_two]; exact factorization107_seventyeight_156

theorem oddPart107_seventyeight_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization107_seventyeight_3]; norm_num
theorem oddPart107_seventyeight_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization107_seventyeight_6]; norm_num
theorem oddPart107_seventyeight_13 : oddPartN 13 = 13 := by
  unfold oddPartN; rw [factorization107_seventyeight_13]; norm_num
theorem oddPart107_seventyeight_26 : oddPartN 26 = 13 := by
  unfold oddPartN; rw [factorization107_seventyeight_26]; norm_num
theorem oddPart107_seventyeight_39 : oddPartN 39 = 39 := by
  unfold oddPartN; rw [factorization107_seventyeight_39]; norm_num
theorem oddPart107_seventyeight_78 : oddPartN 78 = 39 := by
  unfold oddPartN; rw [factorization107_seventyeight_78]; norm_num
theorem totient107_seventyeight_6 : (6 : ℕ).totient = 2 := by decide
theorem totient107_seventyeight_12 : (12 : ℕ).totient = 4 := by decide
theorem totient107_seventyeight_26 : (26 : ℕ).totient = 12 := by decide
theorem totient107_seventyeight_52 : (52 : ℕ).totient = 24 := by decide
theorem totient107_seventyeight_78 : (78 : ℕ).totient = 24 := by decide
theorem totient107_seventyeight_156 : (156 : ℕ).totient = 48 := by decide

theorem d2arith_seventyeight_1_1 : d2arith 1 1 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_1_2 : d2arith 1 2 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_1_3 : d2arith 1 3 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_1_6 : d2arith 1 6 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_1_13 : d2arith 1 13 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_1_26 : d2arith 1 26 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_1_39 : d2arith 1 39 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_1_78 : d2arith 1 78 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_2_1 : d2arith 2 1 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_2_2 : d2arith 2 2 78 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_2_3 : d2arith 2 3 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_2_6 : d2arith 2 6 78 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_2_13 : d2arith 2 13 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_2_26 : d2arith 2 26 78 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_2_39 : d2arith 2 39 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_2_78 : d2arith 2 78 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_3_1 : d2arith 3 1 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_3_2 : d2arith 3 2 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_3_3 : d2arith 3 3 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_3_6 : d2arith 3 6 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_3_13 : d2arith 3 13 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_3_26 : d2arith 3 26 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_3_39 : d2arith 3 39 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_3_78 : d2arith 3 78 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_6_1 : d2arith 6 1 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_6_2 : d2arith 6 2 78 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_6_3 : d2arith 6 3 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_6_6 : d2arith 6 6 78 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_6_13 : d2arith 6 13 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_6_26 : d2arith 6 26 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_6_39 : d2arith 6 39 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_6_78 : d2arith 6 78 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_13_1 : d2arith 13 1 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_13_2 : d2arith 13 2 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_13_3 : d2arith 13 3 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_13_6 : d2arith 13 6 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_13_13 : d2arith 13 13 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_13_26 : d2arith 13 26 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_13_39 : d2arith 13 39 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_13_78 : d2arith 13 78 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_26_1 : d2arith 26 1 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_26_2 : d2arith 26 2 78 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_26_3 : d2arith 26 3 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_26_6 : d2arith 26 6 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_26_13 : d2arith 26 13 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_26_26 : d2arith 26 26 78 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_26_39 : d2arith 26 39 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_26_78 : d2arith 26 78 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_39_1 : d2arith 39 1 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_39_2 : d2arith 39 2 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_39_3 : d2arith 39 3 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_39_6 : d2arith 39 6 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_39_13 : d2arith 39 13 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_39_26 : d2arith 39 26 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_39_39 : d2arith 39 39 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_39_78 : d2arith 39 78 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_78_1 : d2arith 78 1 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_78_2 : d2arith 78 2 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_78_3 : d2arith 78 3 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_78_6 : d2arith 78 6 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_78_13 : d2arith 78 13 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_78_26 : d2arith 78 26 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_78_39 : d2arith 78 39 78 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyeight_78_78 : d2arith 78 78 78 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_seventyeight_78, disc107_seventyeight_156, disc107_seventyeight_624, disc107_seventyeight_474552, disc107_seventyeight_638976, disc107_seventyeight_949104, disc107_seventyeight_3887529984, disc107_seventyeight_42880953483264, disc107_seventyeight_3955759092264800909058048, disc107_seventyeight_7911518184529601818116096, disc107_seventyeight_31646072738118407272464384, disc107_seventyeight_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_123799673865700652129821404706083527621723938537943027700441950831650013184, disc107_seventyeight_neg_78, disc107_seventyeight_neg_156, disc107_seventyeight_neg_624, disc107_seventyeight_neg_474552, disc107_seventyeight_neg_638976, disc107_seventyeight_neg_949104, disc107_seventyeight_neg_3887529984, disc107_seventyeight_neg_42880953483264, disc107_seventyeight_neg_3955759092264800909058048, disc107_seventyeight_neg_7911518184529601818116096, disc107_seventyeight_neg_31646072738118407272464384, disc107_seventyeight_neg_61899836932850326064910702353041763810861969268971513850220975415825006592, disc107_seventyeight_neg_123799673865700652129821404706083527621723938537943027700441950831650013184, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_seventyeight_6, multiplicity107_seventyeight_12, multiplicity107_seventyeight_26, multiplicity107_seventyeight_52, multiplicity107_seventyeight_78, multiplicity107_seventyeight_156, not_quarticArith107_seventyeight, not_quarticArith107_seventyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_seventyeight_1_1 : arithC 78 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_1_2 : arithC 78 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_1_3 : arithC 78 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_1_3, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_1_6 : arithC 78 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_1_6, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_1_13 : arithC 78 1 13 = 1 / 312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_1_13, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_1_26 : arithC 78 1 26 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_1_26, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_1_39 : arithC 78 1 39 = 1 / 1872 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_1_39, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_1_78 : arithC 78 1 78 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_1_78, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_2_1 : arithC 78 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_2_2 : arithC 78 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_2_3 : arithC 78 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_2_3, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_2_6 : arithC 78 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_2_6, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_2_13 : arithC 78 2 13 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_2_13, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_2_26 : arithC 78 2 26 = 1 / 2496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_2_26, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_2_39 : arithC 78 2 39 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_2_39, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_2_78 : arithC 78 2 78 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_2_78, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_3_1 : arithC 78 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_3_1, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_3_2 : arithC 78 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_3_2, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_3_3 : arithC 78 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_3_3, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_3_6 : arithC 78 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_3_6, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_3_13 : arithC 78 3 13 = 1 / 1872 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_3_13, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_3_26 : arithC 78 3 26 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_3_26, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_3_39 : arithC 78 3 39 = 1 / 5616 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_3_39, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_3_78 : arithC 78 3 78 = 1 / 22464 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_3_78, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_6_1 : arithC 78 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_6_1, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_6_2 : arithC 78 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_6_2, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_6_3 : arithC 78 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_6_3, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_6_6 : arithC 78 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_6_6, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_6_13 : arithC 78 6 13 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_6_13, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_6_26 : arithC 78 6 26 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_6_26, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_6_39 : arithC 78 6 39 = 1 / 11232 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_6_39, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_6_78 : arithC 78 6 78 = 1 / 22464 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_6_78, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_13_1 : arithC 78 13 1 = 1 / 312 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_13_1, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_13_2 : arithC 78 13 2 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_13_2, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_13_3 : arithC 78 13 3 = 1 / 1872 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_13_3, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_13_6 : arithC 78 13 6 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_13_6, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_13_13 : arithC 78 13 13 = 1 / 4056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_13_13, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_13_26 : arithC 78 13 26 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_13_26, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_13_39 : arithC 78 13 39 = 1 / 24336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_13_39, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_13_78 : arithC 78 13 78 = 1 / 97344 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_13_78, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_26_1 : arithC 78 26 1 = 1 / 1248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_26_1, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_26_2 : arithC 78 26 2 = 1 / 2496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_26_2, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_26_3 : arithC 78 26 3 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_26_3, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_26_6 : arithC 78 26 6 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_26_6, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_26_13 : arithC 78 26 13 = 1 / 16224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_26_13, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_26_26 : arithC 78 26 26 = 1 / 32448 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_26_26, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_26_39 : arithC 78 26 39 = 1 / 48672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_26_39, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_26_78 : arithC 78 26 78 = 1 / 97344 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_26_78, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_39_1 : arithC 78 39 1 = 1 / 1872 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_39_1, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_39_2 : arithC 78 39 2 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_39_2, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_39_3 : arithC 78 39 3 = 1 / 5616 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_39_3, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_39_6 : arithC 78 39 6 = 1 / 22464 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_39_6, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_39_13 : arithC 78 39 13 = 1 / 24336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_39_13, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_39_26 : arithC 78 39 26 = 1 / 97344 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_39_26, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_39_39 : arithC 78 39 39 = 1 / 73008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_39_39, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_39_78 : arithC 78 39 78 = 1 / 292032 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_39_78, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_78_1 : arithC 78 78 1 = 1 / 3744 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_78_1, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_78_2 : arithC 78 78 2 = 1 / 7488 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_78_2, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_78_3 : arithC 78 78 3 = 1 / 11232 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_78_3, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_78_6 : arithC 78 78 6 = 1 / 22464 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_78_6, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_78_13 : arithC 78 78 13 = 1 / 48672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_78_13, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_78_26 : arithC 78 78 26 = 1 / 97344 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_78_26, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_78_39 : arithC 78 78 39 = 1 / 146016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_78_39, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

theorem arithC_seventyeight_78_78 : arithC 78 78 78 = 1 / 292032 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyeight_78_78, oddPartN_one_val, oddPartN_two_val, oddPart107_seventyeight_3, oddPart107_seventyeight_6, oddPart107_seventyeight_13, oddPart107_seventyeight_26, oddPart107_seventyeight_39, oddPart107_seventyeight_78, totient_two_val, totient_four_val, totient107_seventyeight_6, totient107_seventyeight_12, totient107_seventyeight_26, totient107_seventyeight_52, totient107_seventyeight_78, totient107_seventyeight_156]

/-- The base alternating sum over `{2, 3, 13}` at `k = 78`: exact value `65035 / 292032`. -/
theorem deltaSumOver_seventyeight_two_3_13 : deltaSumOver 78 {2, 3, 13} = 65035 / 292032 := by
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
  norm_num [arithC_seventyeight_1_1, arithC_seventyeight_1_2, arithC_seventyeight_1_3, arithC_seventyeight_1_6, arithC_seventyeight_1_13, arithC_seventyeight_1_26, arithC_seventyeight_1_39, arithC_seventyeight_1_78, arithC_seventyeight_2_1, arithC_seventyeight_2_2, arithC_seventyeight_2_3, arithC_seventyeight_2_6, arithC_seventyeight_2_13, arithC_seventyeight_2_26, arithC_seventyeight_2_39, arithC_seventyeight_2_78, arithC_seventyeight_3_1, arithC_seventyeight_3_2, arithC_seventyeight_3_3, arithC_seventyeight_3_6, arithC_seventyeight_3_13, arithC_seventyeight_3_26, arithC_seventyeight_3_39, arithC_seventyeight_3_78, arithC_seventyeight_6_1, arithC_seventyeight_6_2, arithC_seventyeight_6_3, arithC_seventyeight_6_6, arithC_seventyeight_6_13, arithC_seventyeight_6_26, arithC_seventyeight_6_39, arithC_seventyeight_6_78, arithC_seventyeight_13_1, arithC_seventyeight_13_2, arithC_seventyeight_13_3, arithC_seventyeight_13_6, arithC_seventyeight_13_13, arithC_seventyeight_13_26, arithC_seventyeight_13_39, arithC_seventyeight_13_78, arithC_seventyeight_26_1, arithC_seventyeight_26_2, arithC_seventyeight_26_3, arithC_seventyeight_26_6, arithC_seventyeight_26_13, arithC_seventyeight_26_26, arithC_seventyeight_26_39, arithC_seventyeight_26_78, arithC_seventyeight_39_1, arithC_seventyeight_39_2, arithC_seventyeight_39_3, arithC_seventyeight_39_6, arithC_seventyeight_39_13, arithC_seventyeight_39_26, arithC_seventyeight_39_39, arithC_seventyeight_39_78, arithC_seventyeight_78_1, arithC_seventyeight_78_2, arithC_seventyeight_78_3, arithC_seventyeight_78_6, arithC_seventyeight_78_13, arithC_seventyeight_78_26, arithC_seventyeight_78_39, arithC_seventyeight_78_78]

theorem primeSetUpTo_seventyeight_eq : primeSetUpTo 78 = insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))))))))))))) := by decide

/-- The base sum at `k = 78`, `yB = 78`: exact value `10773662166191275404373800894272171015314590087425218713745572577199 / 58273074437353666298171140950853330355126623545373133660749824000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_seventyeight_primeSetUpTo_78 :
    deltaSumOver 78 (primeSetUpTo 78) = 10773662166191275404373800894272171015314590087425218713745572577199 / 58273074437353666298171140950853330355126623545373133660749824000000 := by
  have hP107_seventyeight_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_73 : D2InvAtPrime (78 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))))))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_71 : D2InvAtPrime (78 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))))))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_67 : D2InvAtPrime (78 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_61 : D2InvAtPrime (78 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_59 : D2InvAtPrime (78 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_53 : D2InvAtPrime (78 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_47 : D2InvAtPrime (78 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_43 : D2InvAtPrime (78 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_41 : D2InvAtPrime (78 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_37 : D2InvAtPrime (78 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_31 : D2InvAtPrime (78 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_29 : D2InvAtPrime (78 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13}))))) : Finset ℕ) := by decide
  have hD2107_seventyeight_23 : D2InvAtPrime (78 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_19 : ∀ q' ∈ (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_19 : (19 : ℕ) ∉ (insert 17 (insert 11 (insert 7 (insert 5 ({2, 3, 13})))) : Finset ℕ) := by decide
  have hD2107_seventyeight_19 : D2InvAtPrime (78 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_17 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 ({2, 3, 13}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_17 : (17 : ℕ) ∉ (insert 11 (insert 7 (insert 5 ({2, 3, 13}))) : Finset ℕ) := by decide
  have hD2107_seventyeight_17 : D2InvAtPrime (78 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_11 : ∀ q' ∈ (insert 7 (insert 5 ({2, 3, 13})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3, 13})) : Finset ℕ) := by decide
  have hD2107_seventyeight_11 : D2InvAtPrime (78 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_7 : ∀ q' ∈ (insert 5 ({2, 3, 13}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_7 : (7 : ℕ) ∉ (insert 5 ({2, 3, 13}) : Finset ℕ) := by decide
  have hD2107_seventyeight_7 : D2InvAtPrime (78 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_seventyeight_5 : ∀ q' ∈ ({2, 3, 13} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm107_seventyeight_5 : (5 : ℕ) ∉ ({2, 3, 13} : Finset ℕ) := by decide
  have hD2107_seventyeight_5 : D2InvAtPrime (78 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_seventyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm107_seventyeight_73 hP107_seventyeight_73 hD2107_seventyeight_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm107_seventyeight_71 hP107_seventyeight_71 hD2107_seventyeight_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm107_seventyeight_67 hP107_seventyeight_67 hD2107_seventyeight_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm107_seventyeight_61 hP107_seventyeight_61 hD2107_seventyeight_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm107_seventyeight_59 hP107_seventyeight_59 hD2107_seventyeight_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm107_seventyeight_53 hP107_seventyeight_53 hD2107_seventyeight_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm107_seventyeight_47 hP107_seventyeight_47 hD2107_seventyeight_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm107_seventyeight_43 hP107_seventyeight_43 hD2107_seventyeight_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm107_seventyeight_41 hP107_seventyeight_41 hD2107_seventyeight_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm107_seventyeight_37 hP107_seventyeight_37 hD2107_seventyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm107_seventyeight_31 hP107_seventyeight_31 hD2107_seventyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm107_seventyeight_29 hP107_seventyeight_29 hD2107_seventyeight_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm107_seventyeight_23 hP107_seventyeight_23 hD2107_seventyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm107_seventyeight_19 hP107_seventyeight_19 hD2107_seventyeight_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm107_seventyeight_17 hP107_seventyeight_17 hD2107_seventyeight_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm107_seventyeight_11 hP107_seventyeight_11 hD2107_seventyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm107_seventyeight_7 hP107_seventyeight_7 hD2107_seventyeight_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm107_seventyeight_5 hP107_seventyeight_5 hD2107_seventyeight_5, deltaSumOver_seventyeight_two_3_13]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 78`** (`yB = 78`, value `10773662166191275404373800894272171015314590087425218713745572577199 / 58273074437353666298171140950853330355126623545373133660749824000000 > 0`). -/
theorem deltaBasePosFour_seventyeight : DeltaBasePosFour (78 : ℤ) := by
  refine ⟨78, by norm_num, ?_⟩
  rw [deltaSumOver_seventyeight_primeSetUpTo_78]
  norm_num

/-- `padicValRat 3 (78 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_seventyeight : padicValRat 3 (78 : ℚ) = 1 := by
  have h13 : padicValRat 3 (13 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 13) by norm_num)]
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (78 : ℚ) = 2 * (3 * 13) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), h2, hrval, h13]
  norm_num

/-- **`HrAll 78` discharged** (witness prime `3`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_seventyeight : HrAll (78 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_seventyeight⟩

/-- **Master-route corollary at `k = 78`: `(A 78).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 78`, `AbcConjecture`, and `HTADFour 78`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_seventyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (78 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (78 : ℤ)) :
    (A (78 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨39, by norm_num⟩ hrAll_seventyeight deltaBasePosFour_seventyeight hU habc hhtad
/-! ## k = 84 (witness prime 3, base primes {2, 3, 7}) -/
theorem squarefree107_eightyfour_nat_21 : Squarefree (21 : ℕ) := by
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

theorem squarefree107_eightyfour_nat_42 : Squarefree (42 : ℕ) := by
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

theorem sqfInt107_eightyfour_base_21 : sqfInt (21 : ℤ) = 21 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree107_eightyfour_nat_21)

theorem sqfInt107_eightyfour_base_42 : sqfInt (42 : ℤ) = 42 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree107_eightyfour_nat_42)

theorem sqfInt107_eightyfour_self : sqfInt (84 : ℤ) = 21 := by
  rw [show (84 : ℤ) = (21 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_21]

theorem sqfInt107_eightyfour_four : sqfInt (336 : ℤ) = 21 := by
  rw [show (336 : ℤ) = (84 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt107_eightyfour_self]

theorem sqfInt107_eightyfour_84 : sqfInt (84 : ℤ) = 21 := by
  rw [show (84 : ℤ) = (21 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_21]
theorem sqfInt107_eightyfour_neg_84 : sqfInt (-84 : ℤ) = -21 := by
  rw [show (-84 : ℤ) = -(84 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_84]

theorem sqfInt107_eightyfour_168 : sqfInt (168 : ℤ) = 42 := by
  rw [show (168 : ℤ) = (42 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_42]
theorem sqfInt107_eightyfour_neg_168 : sqfInt (-168 : ℤ) = -42 := by
  rw [show (-168 : ℤ) = -(168 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_168]

theorem sqfInt107_eightyfour_672 : sqfInt (672 : ℤ) = 42 := by
  rw [show (672 : ℤ) = (42 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_42]
theorem sqfInt107_eightyfour_neg_672 : sqfInt (-672 : ℤ) = -42 := by
  rw [show (-672 : ℤ) = -(672 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_672]

theorem sqfInt107_eightyfour_10752 : sqfInt (10752 : ℤ) = 42 := by
  rw [show (10752 : ℤ) = (42 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_42]
theorem sqfInt107_eightyfour_neg_10752 : sqfInt (-10752 : ℤ) = -42 := by
  rw [show (-10752 : ℤ) = -(10752 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_10752]

theorem sqfInt107_eightyfour_592704 : sqfInt (592704 : ℤ) = 21 := by
  rw [show (592704 : ℤ) = (21 : ℤ) * (168 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_21]
theorem sqfInt107_eightyfour_neg_592704 : sqfInt (-592704 : ℤ) = -21 := by
  rw [show (-592704 : ℤ) = -(592704 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_592704]

theorem sqfInt107_eightyfour_1185408 : sqfInt (1185408 : ℤ) = 42 := by
  rw [show (1185408 : ℤ) = (42 : ℤ) * (168 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_42]
theorem sqfInt107_eightyfour_neg_1185408 : sqfInt (-1185408 : ℤ) = -42 := by
  rw [show (-1185408 : ℤ) = -(1185408 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_1185408]

theorem sqfInt107_eightyfour_75866112 : sqfInt (75866112 : ℤ) = 42 := by
  rw [show (75866112 : ℤ) = (42 : ℤ) * (1344 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_42]
theorem sqfInt107_eightyfour_neg_75866112 : sqfInt (-75866112 : ℤ) = -42 := by
  rw [show (-75866112 : ℤ) = -(75866112 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_75866112]

theorem sqfInt107_eightyfour_176160768 : sqfInt (176160768 : ℤ) = 42 := by
  rw [show (176160768 : ℤ) = (42 : ℤ) * (2048 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_42]
theorem sqfInt107_eightyfour_neg_176160768 : sqfInt (-176160768 : ℤ) = -42 := by
  rw [show (-176160768 : ℤ) = -(176160768 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_176160768]

theorem sqfInt107_eightyfour_29509034655744 : sqfInt (29509034655744 : ℤ) = 21 := by
  rw [show (29509034655744 : ℤ) = (21 : ℤ) * (1185408 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_21]
theorem sqfInt107_eightyfour_neg_29509034655744 : sqfInt (-29509034655744 : ℤ) = -21 := by
  rw [show (-29509034655744 : ℤ) = -(29509034655744 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_29509034655744]

theorem sqfInt107_eightyfour_59018069311488 : sqfInt (59018069311488 : ℤ) = 42 := by
  rw [show (59018069311488 : ℤ) = (42 : ℤ) * (1185408 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_42]
theorem sqfInt107_eightyfour_neg_59018069311488 : sqfInt (-59018069311488 : ℤ) = -42 := by
  rw [show (-59018069311488 : ℤ) = -(59018069311488 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_59018069311488]

theorem sqfInt107_eightyfour_236072277245952 : sqfInt (236072277245952 : ℤ) = 42 := by
  rw [show (236072277245952 : ℤ) = (42 : ℤ) * (2370816 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_42]
theorem sqfInt107_eightyfour_neg_236072277245952 : sqfInt (-236072277245952 : ℤ) = -42 := by
  rw [show (-236072277245952 : ℤ) = -(236072277245952 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_236072277245952]

theorem sqfInt107_eightyfour_25695969452033992329379379343259582070784 : sqfInt (25695969452033992329379379343259582070784 : ℤ) = 21 := by
  rw [show (25695969452033992329379379343259582070784 : ℤ) = (21 : ℤ) * (34980245753196183552 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_21]
theorem sqfInt107_eightyfour_neg_25695969452033992329379379343259582070784 : sqfInt (-25695969452033992329379379343259582070784 : ℤ) = -21 := by
  rw [show (-25695969452033992329379379343259582070784 : ℤ) = -(25695969452033992329379379343259582070784 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_25695969452033992329379379343259582070784]

theorem sqfInt107_eightyfour_51391938904067984658758758686519164141568 : sqfInt (51391938904067984658758758686519164141568 : ℤ) = 42 := by
  rw [show (51391938904067984658758758686519164141568 : ℤ) = (42 : ℤ) * (34980245753196183552 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_eightyfour_base_42]
theorem sqfInt107_eightyfour_neg_51391938904067984658758758686519164141568 : sqfInt (-51391938904067984658758758686519164141568 : ℤ) = -42 := by
  rw [show (-51391938904067984658758758686519164141568 : ℤ) = -(51391938904067984658758758686519164141568 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_eightyfour_51391938904067984658758758686519164141568]

theorem disc107_eightyfour_84 : (quadDisc (sqfInt (84 : ℤ))).natAbs = 21 := by
  rw [sqfInt107_eightyfour_84]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_84 : (quadDisc (sqfInt (-84 : ℤ))).natAbs = 84 := by
  rw [sqfInt107_eightyfour_neg_84]; norm_num [quadDisc]

theorem disc107_eightyfour_168 : (quadDisc (sqfInt (168 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_168]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_168 : (quadDisc (sqfInt (-168 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_neg_168]; norm_num [quadDisc]

theorem disc107_eightyfour_672 : (quadDisc (sqfInt (672 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_672]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_672 : (quadDisc (sqfInt (-672 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_neg_672]; norm_num [quadDisc]

theorem disc107_eightyfour_10752 : (quadDisc (sqfInt (10752 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_10752]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_10752 : (quadDisc (sqfInt (-10752 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_neg_10752]; norm_num [quadDisc]

theorem disc107_eightyfour_592704 : (quadDisc (sqfInt (592704 : ℤ))).natAbs = 21 := by
  rw [sqfInt107_eightyfour_592704]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_592704 : (quadDisc (sqfInt (-592704 : ℤ))).natAbs = 84 := by
  rw [sqfInt107_eightyfour_neg_592704]; norm_num [quadDisc]

theorem disc107_eightyfour_1185408 : (quadDisc (sqfInt (1185408 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_1185408]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_1185408 : (quadDisc (sqfInt (-1185408 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_neg_1185408]; norm_num [quadDisc]

theorem disc107_eightyfour_75866112 : (quadDisc (sqfInt (75866112 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_75866112]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_75866112 : (quadDisc (sqfInt (-75866112 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_neg_75866112]; norm_num [quadDisc]

theorem disc107_eightyfour_176160768 : (quadDisc (sqfInt (176160768 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_176160768]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_176160768 : (quadDisc (sqfInt (-176160768 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_neg_176160768]; norm_num [quadDisc]

theorem disc107_eightyfour_29509034655744 : (quadDisc (sqfInt (29509034655744 : ℤ))).natAbs = 21 := by
  rw [sqfInt107_eightyfour_29509034655744]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_29509034655744 : (quadDisc (sqfInt (-29509034655744 : ℤ))).natAbs = 84 := by
  rw [sqfInt107_eightyfour_neg_29509034655744]; norm_num [quadDisc]

theorem disc107_eightyfour_59018069311488 : (quadDisc (sqfInt (59018069311488 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_59018069311488]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_59018069311488 : (quadDisc (sqfInt (-59018069311488 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_neg_59018069311488]; norm_num [quadDisc]

theorem disc107_eightyfour_236072277245952 : (quadDisc (sqfInt (236072277245952 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_236072277245952]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_236072277245952 : (quadDisc (sqfInt (-236072277245952 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_neg_236072277245952]; norm_num [quadDisc]

theorem disc107_eightyfour_25695969452033992329379379343259582070784 : (quadDisc (sqfInt (25695969452033992329379379343259582070784 : ℤ))).natAbs = 21 := by
  rw [sqfInt107_eightyfour_25695969452033992329379379343259582070784]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_25695969452033992329379379343259582070784 : (quadDisc (sqfInt (-25695969452033992329379379343259582070784 : ℤ))).natAbs = 84 := by
  rw [sqfInt107_eightyfour_neg_25695969452033992329379379343259582070784]; norm_num [quadDisc]

theorem disc107_eightyfour_51391938904067984658758758686519164141568 : (quadDisc (sqfInt (51391938904067984658758758686519164141568 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_51391938904067984658758758686519164141568]; norm_num [quadDisc]
theorem disc107_eightyfour_neg_51391938904067984658758758686519164141568 : (quadDisc (sqfInt (-51391938904067984658758758686519164141568 : ℤ))).natAbs = 168 := by
  rw [sqfInt107_eightyfour_neg_51391938904067984658758758686519164141568]; norm_num [quadDisc]

theorem not_quarticArith107_eightyfour (l : ℕ) : ¬ quarticArith l (84 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_eightyfour_self] at h <;> norm_num at h

theorem not_quarticArith107_eightyfour_four (l : ℕ) : ¬ quarticArith l (336 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_eightyfour_four] at h <;> norm_num at h

theorem factorization107_eightyfour_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_eightyfour_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization107_eightyfour_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_eightyfour_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization107_eightyfour_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization107_eightyfour_21 : (21 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_eightyfour_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization107_eightyfour_42 : (42 : ℕ).factorization 2 = 1 := by
  rw [show (42 : ℕ) = 2 * 21 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 21) by norm_num)]

theorem factorization107_eightyfour_84 : (84 : ℕ).factorization 2 = 2 := by
  rw [show (84 : ℕ) = 2 ^ 2 * 21 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 21) by norm_num)]

theorem factorization107_eightyfour_168 : (168 : ℕ).factorization 2 = 3 := by
  rw [show (168 : ℕ) = 2 ^ 3 * 21 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 21) by norm_num)]

theorem multiplicity107_eightyfour_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization107_eightyfour_6

theorem multiplicity107_eightyfour_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization107_eightyfour_12

theorem multiplicity107_eightyfour_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization107_eightyfour_14

theorem multiplicity107_eightyfour_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization107_eightyfour_28

theorem multiplicity107_eightyfour_42 : multiplicity 2 (42 : ℕ) = 1 := by
  rw [← Nat.factorization_def 42 Nat.prime_two]; exact factorization107_eightyfour_42

theorem multiplicity107_eightyfour_84 : multiplicity 2 (84 : ℕ) = 2 := by
  rw [← Nat.factorization_def 84 Nat.prime_two]; exact factorization107_eightyfour_84

theorem multiplicity107_eightyfour_168 : multiplicity 2 (168 : ℕ) = 3 := by
  rw [← Nat.factorization_def 168 Nat.prime_two]; exact factorization107_eightyfour_168

theorem oddPart107_eightyfour_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization107_eightyfour_3]; norm_num
theorem oddPart107_eightyfour_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization107_eightyfour_6]; norm_num
theorem oddPart107_eightyfour_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization107_eightyfour_7]; norm_num
theorem oddPart107_eightyfour_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization107_eightyfour_14]; norm_num
theorem oddPart107_eightyfour_21 : oddPartN 21 = 21 := by
  unfold oddPartN; rw [factorization107_eightyfour_21]; norm_num
theorem oddPart107_eightyfour_42 : oddPartN 42 = 21 := by
  unfold oddPartN; rw [factorization107_eightyfour_42]; norm_num
theorem totient107_eightyfour_6 : (6 : ℕ).totient = 2 := by decide
theorem totient107_eightyfour_12 : (12 : ℕ).totient = 4 := by decide
theorem totient107_eightyfour_14 : (14 : ℕ).totient = 6 := by decide
theorem totient107_eightyfour_28 : (28 : ℕ).totient = 12 := by decide
theorem totient107_eightyfour_42 : (42 : ℕ).totient = 12 := by decide
theorem totient107_eightyfour_84 : (84 : ℕ).totient = 24 := by decide

theorem d2arith_eightyfour_1_1 : d2arith 1 1 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_1_2 : d2arith 1 2 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_1_3 : d2arith 1 3 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_1_6 : d2arith 1 6 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_1_7 : d2arith 1 7 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_1_14 : d2arith 1 14 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_1_21 : d2arith 1 21 84 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_1_42 : d2arith 1 42 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_2_1 : d2arith 2 1 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_2_2 : d2arith 2 2 84 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_2_3 : d2arith 2 3 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_2_6 : d2arith 2 6 84 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_2_7 : d2arith 2 7 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_2_14 : d2arith 2 14 84 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_2_21 : d2arith 2 21 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_2_42 : d2arith 2 42 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_3_1 : d2arith 3 1 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_3_2 : d2arith 3 2 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_3_3 : d2arith 3 3 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_3_6 : d2arith 3 6 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_3_7 : d2arith 3 7 84 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_3_14 : d2arith 3 14 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_3_21 : d2arith 3 21 84 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_3_42 : d2arith 3 42 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_6_1 : d2arith 6 1 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_6_2 : d2arith 6 2 84 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_6_3 : d2arith 6 3 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_6_6 : d2arith 6 6 84 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_6_7 : d2arith 6 7 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_6_14 : d2arith 6 14 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_6_21 : d2arith 6 21 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_6_42 : d2arith 6 42 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_7_1 : d2arith 7 1 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_7_2 : d2arith 7 2 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_7_3 : d2arith 7 3 84 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_7_6 : d2arith 7 6 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_7_7 : d2arith 7 7 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_7_14 : d2arith 7 14 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_7_21 : d2arith 7 21 84 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_7_42 : d2arith 7 42 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_14_1 : d2arith 14 1 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_14_2 : d2arith 14 2 84 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_14_3 : d2arith 14 3 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_14_6 : d2arith 14 6 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_14_7 : d2arith 14 7 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_14_14 : d2arith 14 14 84 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_14_21 : d2arith 14 21 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_14_42 : d2arith 14 42 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_21_1 : d2arith 21 1 84 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_21_2 : d2arith 21 2 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_21_3 : d2arith 21 3 84 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_21_6 : d2arith 21 6 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_21_7 : d2arith 21 7 84 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_21_14 : d2arith 21 14 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_21_21 : d2arith 21 21 84 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_21_42 : d2arith 21 42 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_42_1 : d2arith 42 1 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_42_2 : d2arith 42 2 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_42_3 : d2arith 42 3 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_42_6 : d2arith 42 6 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_42_7 : d2arith 42 7 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_42_14 : d2arith 42 14 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_42_21 : d2arith 42 21 84 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eightyfour_42_42 : d2arith 42 42 84 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_eightyfour_84, disc107_eightyfour_168, disc107_eightyfour_672, disc107_eightyfour_10752, disc107_eightyfour_592704, disc107_eightyfour_1185408, disc107_eightyfour_75866112, disc107_eightyfour_176160768, disc107_eightyfour_29509034655744, disc107_eightyfour_59018069311488, disc107_eightyfour_236072277245952, disc107_eightyfour_25695969452033992329379379343259582070784, disc107_eightyfour_51391938904067984658758758686519164141568, disc107_eightyfour_neg_84, disc107_eightyfour_neg_168, disc107_eightyfour_neg_672, disc107_eightyfour_neg_10752, disc107_eightyfour_neg_592704, disc107_eightyfour_neg_1185408, disc107_eightyfour_neg_75866112, disc107_eightyfour_neg_176160768, disc107_eightyfour_neg_29509034655744, disc107_eightyfour_neg_59018069311488, disc107_eightyfour_neg_236072277245952, disc107_eightyfour_neg_25695969452033992329379379343259582070784, disc107_eightyfour_neg_51391938904067984658758758686519164141568, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_eightyfour_6, multiplicity107_eightyfour_12, multiplicity107_eightyfour_14, multiplicity107_eightyfour_28, multiplicity107_eightyfour_42, multiplicity107_eightyfour_84, multiplicity107_eightyfour_168, not_quarticArith107_eightyfour, not_quarticArith107_eightyfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_eightyfour_1_1 : arithC 84 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_1_2 : arithC 84 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_1_3 : arithC 84 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_1_3, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_1_6 : arithC 84 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_1_6, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_1_7 : arithC 84 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_1_7, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_1_14 : arithC 84 1 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_1_14, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_1_21 : arithC 84 1 21 = 1 / 252 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_1_21, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_1_42 : arithC 84 1 42 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_1_42, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_2_1 : arithC 84 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_2_2 : arithC 84 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_2_3 : arithC 84 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_2_3, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_2_6 : arithC 84 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_2_6, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_2_7 : arithC 84 2 7 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_2_7, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_2_14 : arithC 84 2 14 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_2_14, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_2_21 : arithC 84 2 21 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_2_21, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_2_42 : arithC 84 2 42 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_2_42, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_3_1 : arithC 84 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_3_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_3_2 : arithC 84 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_3_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_3_3 : arithC 84 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_3_3, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_3_6 : arithC 84 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_3_6, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_3_7 : arithC 84 3 7 = 1 / 252 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_3_7, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_3_14 : arithC 84 3 14 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_3_14, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_3_21 : arithC 84 3 21 = 1 / 756 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_3_21, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_3_42 : arithC 84 3 42 = 1 / 3024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_3_42, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_6_1 : arithC 84 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_6_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_6_2 : arithC 84 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_6_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_6_3 : arithC 84 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_6_3, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_6_6 : arithC 84 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_6_6, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_6_7 : arithC 84 6 7 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_6_7, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_6_14 : arithC 84 6 14 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_6_14, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_6_21 : arithC 84 6 21 = 1 / 3024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_6_21, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_6_42 : arithC 84 6 42 = 1 / 6048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_6_42, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_7_1 : arithC 84 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_7_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_7_2 : arithC 84 7 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_7_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_7_3 : arithC 84 7 3 = 1 / 252 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_7_3, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_7_6 : arithC 84 7 6 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_7_6, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_7_7 : arithC 84 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_7_7, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_7_14 : arithC 84 7 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_7_14, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_7_21 : arithC 84 7 21 = 1 / 1764 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_7_21, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_7_42 : arithC 84 7 42 = 1 / 7056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_7_42, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_14_1 : arithC 84 14 1 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_14_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_14_2 : arithC 84 14 2 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_14_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_14_3 : arithC 84 14 3 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_14_3, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_14_6 : arithC 84 14 6 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_14_6, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_14_7 : arithC 84 14 7 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_14_7, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_14_14 : arithC 84 14 14 = 1 / 4704 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_14_14, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_14_21 : arithC 84 14 21 = 1 / 7056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_14_21, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_14_42 : arithC 84 14 42 = 1 / 14112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_14_42, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_21_1 : arithC 84 21 1 = 1 / 252 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_21_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_21_2 : arithC 84 21 2 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_21_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_21_3 : arithC 84 21 3 = 1 / 756 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_21_3, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_21_6 : arithC 84 21 6 = 1 / 3024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_21_6, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_21_7 : arithC 84 21 7 = 1 / 1764 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_21_7, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_21_14 : arithC 84 21 14 = 1 / 7056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_21_14, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_21_21 : arithC 84 21 21 = 1 / 5292 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_21_21, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_21_42 : arithC 84 21 42 = 1 / 21168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_21_42, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_42_1 : arithC 84 42 1 = 1 / 1008 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_42_1, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_42_2 : arithC 84 42 2 = 1 / 2016 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_42_2, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_42_3 : arithC 84 42 3 = 1 / 3024 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_42_3, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_42_6 : arithC 84 42 6 = 1 / 6048 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_42_6, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_42_7 : arithC 84 42 7 = 1 / 7056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_42_7, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_42_14 : arithC 84 42 14 = 1 / 14112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_42_14, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_42_21 : arithC 84 42 21 = 1 / 21168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_42_21, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

theorem arithC_eightyfour_42_42 : arithC 84 42 42 = 1 / 42336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightyfour_42_42, oddPartN_one_val, oddPartN_two_val, oddPart107_eightyfour_3, oddPart107_eightyfour_6, oddPart107_eightyfour_7, oddPart107_eightyfour_14, oddPart107_eightyfour_21, oddPart107_eightyfour_42, totient_two_val, totient_four_val, totient107_eightyfour_6, totient107_eightyfour_12, totient107_eightyfour_14, totient107_eightyfour_28, totient107_eightyfour_42, totient107_eightyfour_84]

/-- The base alternating sum over `{2, 3, 7}` at `k = 84`: exact value `9295 / 42336`. -/
theorem deltaSumOver_eightyfour_two_3_7 : deltaSumOver 84 {2, 3, 7} = 9295 / 42336 := by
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
  norm_num [arithC_eightyfour_1_1, arithC_eightyfour_1_2, arithC_eightyfour_1_3, arithC_eightyfour_1_6, arithC_eightyfour_1_7, arithC_eightyfour_1_14, arithC_eightyfour_1_21, arithC_eightyfour_1_42, arithC_eightyfour_2_1, arithC_eightyfour_2_2, arithC_eightyfour_2_3, arithC_eightyfour_2_6, arithC_eightyfour_2_7, arithC_eightyfour_2_14, arithC_eightyfour_2_21, arithC_eightyfour_2_42, arithC_eightyfour_3_1, arithC_eightyfour_3_2, arithC_eightyfour_3_3, arithC_eightyfour_3_6, arithC_eightyfour_3_7, arithC_eightyfour_3_14, arithC_eightyfour_3_21, arithC_eightyfour_3_42, arithC_eightyfour_6_1, arithC_eightyfour_6_2, arithC_eightyfour_6_3, arithC_eightyfour_6_6, arithC_eightyfour_6_7, arithC_eightyfour_6_14, arithC_eightyfour_6_21, arithC_eightyfour_6_42, arithC_eightyfour_7_1, arithC_eightyfour_7_2, arithC_eightyfour_7_3, arithC_eightyfour_7_6, arithC_eightyfour_7_7, arithC_eightyfour_7_14, arithC_eightyfour_7_21, arithC_eightyfour_7_42, arithC_eightyfour_14_1, arithC_eightyfour_14_2, arithC_eightyfour_14_3, arithC_eightyfour_14_6, arithC_eightyfour_14_7, arithC_eightyfour_14_14, arithC_eightyfour_14_21, arithC_eightyfour_14_42, arithC_eightyfour_21_1, arithC_eightyfour_21_2, arithC_eightyfour_21_3, arithC_eightyfour_21_6, arithC_eightyfour_21_7, arithC_eightyfour_21_14, arithC_eightyfour_21_21, arithC_eightyfour_21_42, arithC_eightyfour_42_1, arithC_eightyfour_42_2, arithC_eightyfour_42_3, arithC_eightyfour_42_6, arithC_eightyfour_42_7, arithC_eightyfour_42_14, arithC_eightyfour_42_21, arithC_eightyfour_42_42]

theorem primeSetUpTo_eightyfour_eq : primeSetUpTo 84 = insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))))))))))))) := by decide

/-- The base sum at `k = 84`, `yB = 84`: exact value `254142890102944311812962641913140919237292906431033011903687338991890774353 / 1350120788169461410190741854434065438227432267015997120271758219280384000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_eightyfour_primeSetUpTo_84 :
    deltaSumOver 84 (primeSetUpTo 84) = 254142890102944311812962641913140919237292906431033011903687338991890774353 / 1350120788169461410190741854434065438227432267015997120271758219280384000000 := by
  have hP107_eightyfour_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_83 : D2InvAtPrime (84 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_79 : D2InvAtPrime (84 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_73 : D2InvAtPrime (84 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_71 : D2InvAtPrime (84 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_67 : D2InvAtPrime (84 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_61 : D2InvAtPrime (84 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_59 : D2InvAtPrime (84 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_53 : D2InvAtPrime (84 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_47 : D2InvAtPrime (84 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_43 : D2InvAtPrime (84 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_41 : D2InvAtPrime (84 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_37 : D2InvAtPrime (84 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_31 : D2InvAtPrime (84 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_29 : D2InvAtPrime (84 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7}))))) : Finset ℕ) := by decide
  have hD2107_eightyfour_23 : D2InvAtPrime (84 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 5 ({2, 3, 7})))) : Finset ℕ) := by decide
  have hD2107_eightyfour_19 : D2InvAtPrime (84 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 5 ({2, 3, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 5 ({2, 3, 7}))) : Finset ℕ) := by decide
  have hD2107_eightyfour_17 : D2InvAtPrime (84 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_13 : ∀ q' ∈ (insert 11 (insert 5 ({2, 3, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_13 : (13 : ℕ) ∉ (insert 11 (insert 5 ({2, 3, 7})) : Finset ℕ) := by decide
  have hD2107_eightyfour_13 : D2InvAtPrime (84 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_11 : ∀ q' ∈ (insert 5 ({2, 3, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_11 : (11 : ℕ) ∉ (insert 5 ({2, 3, 7}) : Finset ℕ) := by decide
  have hD2107_eightyfour_11 : D2InvAtPrime (84 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_eightyfour_5 : ∀ q' ∈ ({2, 3, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm107_eightyfour_5 : (5 : ℕ) ∉ ({2, 3, 7} : Finset ℕ) := by decide
  have hD2107_eightyfour_5 : D2InvAtPrime (84 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_eightyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm107_eightyfour_83 hP107_eightyfour_83 hD2107_eightyfour_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm107_eightyfour_79 hP107_eightyfour_79 hD2107_eightyfour_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm107_eightyfour_73 hP107_eightyfour_73 hD2107_eightyfour_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm107_eightyfour_71 hP107_eightyfour_71 hD2107_eightyfour_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm107_eightyfour_67 hP107_eightyfour_67 hD2107_eightyfour_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm107_eightyfour_61 hP107_eightyfour_61 hD2107_eightyfour_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm107_eightyfour_59 hP107_eightyfour_59 hD2107_eightyfour_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm107_eightyfour_53 hP107_eightyfour_53 hD2107_eightyfour_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm107_eightyfour_47 hP107_eightyfour_47 hD2107_eightyfour_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm107_eightyfour_43 hP107_eightyfour_43 hD2107_eightyfour_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm107_eightyfour_41 hP107_eightyfour_41 hD2107_eightyfour_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm107_eightyfour_37 hP107_eightyfour_37 hD2107_eightyfour_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm107_eightyfour_31 hP107_eightyfour_31 hD2107_eightyfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm107_eightyfour_29 hP107_eightyfour_29 hD2107_eightyfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm107_eightyfour_23 hP107_eightyfour_23 hD2107_eightyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm107_eightyfour_19 hP107_eightyfour_19 hD2107_eightyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm107_eightyfour_17 hP107_eightyfour_17 hD2107_eightyfour_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm107_eightyfour_13 hP107_eightyfour_13 hD2107_eightyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm107_eightyfour_11 hP107_eightyfour_11 hD2107_eightyfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm107_eightyfour_5 hP107_eightyfour_5 hD2107_eightyfour_5, deltaSumOver_eightyfour_two_3_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 84`** (`yB = 84`, value `254142890102944311812962641913140919237292906431033011903687338991890774353 / 1350120788169461410190741854434065438227432267015997120271758219280384000000 > 0`). -/
theorem deltaBasePosFour_eightyfour : DeltaBasePosFour (84 : ℤ) := by
  refine ⟨84, by norm_num, ?_⟩
  rw [deltaSumOver_eightyfour_primeSetUpTo_84]
  norm_num

/-- `padicValRat 3 (84 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_eightyfour : padicValRat 3 (84 : ℚ) = 1 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have h7 : padicValRat 3 (7 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 7) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (84 : ℚ) = 2 ^ 2 * (3 * 7) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval, h7]
  norm_num

/-- **`HrAll 84` discharged** (witness prime `3`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_eightyfour : HrAll (84 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_eightyfour⟩

/-- **Master-route corollary at `k = 84`: `(A 84).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 84`, `AbcConjecture`, and `HTADFour 84`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_eightyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (84 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (84 : ℤ)) :
    (A (84 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨42, by norm_num⟩ hrAll_eightyfour deltaBasePosFour_eightyfour hU habc hhtad
/-! ## k = 90 (witness prime 3, base primes {2, 3, 5}) -/
theorem squarefree107_ninety_nat_10 : Squarefree (10 : ℕ) := by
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

theorem sqfInt107_ninety_base_5 : sqfInt (5 : ℤ) = 5 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 5).squarefree)

theorem sqfInt107_ninety_base_10 : sqfInt (10 : ℤ) = 10 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree107_ninety_nat_10)

theorem sqfInt107_ninety_self : sqfInt (90 : ℤ) = 10 := by
  rw [show (90 : ℤ) = (10 : ℤ) * (3 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_10]

theorem sqfInt107_ninety_four : sqfInt (360 : ℤ) = 10 := by
  rw [show (360 : ℤ) = (90 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt107_ninety_self]

theorem sqfInt107_ninety_90 : sqfInt (90 : ℤ) = 10 := by
  rw [show (90 : ℤ) = (10 : ℤ) * (3 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_10]
theorem sqfInt107_ninety_neg_90 : sqfInt (-90 : ℤ) = -10 := by
  rw [show (-90 : ℤ) = -(90 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_90]

theorem sqfInt107_ninety_180 : sqfInt (180 : ℤ) = 5 := by
  rw [show (180 : ℤ) = (5 : ℤ) * (6 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_5]
theorem sqfInt107_ninety_neg_180 : sqfInt (-180 : ℤ) = -5 := by
  rw [show (-180 : ℤ) = -(180 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_180]

theorem sqfInt107_ninety_720 : sqfInt (720 : ℤ) = 5 := by
  rw [show (720 : ℤ) = (5 : ℤ) * (12 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_5]
theorem sqfInt107_ninety_neg_720 : sqfInt (-720 : ℤ) = -5 := by
  rw [show (-720 : ℤ) = -(720 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_720]

theorem sqfInt107_ninety_2880 : sqfInt (2880 : ℤ) = 5 := by
  rw [show (2880 : ℤ) = (5 : ℤ) * (24 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_5]
theorem sqfInt107_ninety_neg_2880 : sqfInt (-2880 : ℤ) = -5 := by
  rw [show (-2880 : ℤ) = -(2880 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_2880]

theorem sqfInt107_ninety_729000 : sqfInt (729000 : ℤ) = 10 := by
  rw [show (729000 : ℤ) = (10 : ℤ) * (270 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_10]
theorem sqfInt107_ninety_neg_729000 : sqfInt (-729000 : ℤ) = -10 := by
  rw [show (-729000 : ℤ) = -(729000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_729000]

theorem sqfInt107_ninety_1458000 : sqfInt (1458000 : ℤ) = 5 := by
  rw [show (1458000 : ℤ) = (5 : ℤ) * (540 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_5]
theorem sqfInt107_ninety_neg_1458000 : sqfInt (-1458000 : ℤ) = -5 := by
  rw [show (-1458000 : ℤ) = -(1458000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_1458000]

theorem sqfInt107_ninety_2949120 : sqfInt (2949120 : ℤ) = 5 := by
  rw [show (2949120 : ℤ) = (5 : ℤ) * (768 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_5]
theorem sqfInt107_ninety_neg_2949120 : sqfInt (-2949120 : ℤ) = -5 := by
  rw [show (-2949120 : ℤ) = -(2949120 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_2949120]

theorem sqfInt107_ninety_23328000 : sqfInt (23328000 : ℤ) = 5 := by
  rw [show (23328000 : ℤ) = (5 : ℤ) * (2160 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_5]
theorem sqfInt107_ninety_neg_23328000 : sqfInt (-23328000 : ℤ) = -5 := by
  rw [show (-23328000 : ℤ) = -(23328000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_23328000]

theorem sqfInt107_ninety_5904900000 : sqfInt (5904900000 : ℤ) = 10 := by
  rw [show (5904900000 : ℤ) = (10 : ℤ) * (24300 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_10]
theorem sqfInt107_ninety_neg_5904900000 : sqfInt (-5904900000 : ℤ) = -10 := by
  rw [show (-5904900000 : ℤ) = -(5904900000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_5904900000]

theorem sqfInt107_ninety_11809800000 : sqfInt (11809800000 : ℤ) = 5 := by
  rw [show (11809800000 : ℤ) = (5 : ℤ) * (48600 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_5]
theorem sqfInt107_ninety_neg_11809800000 : sqfInt (-11809800000 : ℤ) = -5 := by
  rw [show (-11809800000 : ℤ) = -(11809800000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_11809800000]

theorem sqfInt107_ninety_47239200000 : sqfInt (47239200000 : ℤ) = 5 := by
  rw [show (47239200000 : ℤ) = (5 : ℤ) * (97200 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_5]
theorem sqfInt107_ninety_neg_47239200000 : sqfInt (-47239200000 : ℤ) = -5 := by
  rw [show (-47239200000 : ℤ) = -(47239200000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_47239200000]

theorem sqfInt107_ninety_205891132094649000000000000000 : sqfInt (205891132094649000000000000000 : ℤ) = 10 := by
  rw [show (205891132094649000000000000000 : ℤ) = (10 : ℤ) * (143489070000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_10]
theorem sqfInt107_ninety_neg_205891132094649000000000000000 : sqfInt (-205891132094649000000000000000 : ℤ) = -10 := by
  rw [show (-205891132094649000000000000000 : ℤ) = -(205891132094649000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_205891132094649000000000000000]

theorem sqfInt107_ninety_411782264189298000000000000000 : sqfInt (411782264189298000000000000000 : ℤ) = 5 := by
  rw [show (411782264189298000000000000000 : ℤ) = (5 : ℤ) * (286978140000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt107_ninety_base_5]
theorem sqfInt107_ninety_neg_411782264189298000000000000000 : sqfInt (-411782264189298000000000000000 : ℤ) = -5 := by
  rw [show (-411782264189298000000000000000 : ℤ) = -(411782264189298000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt107_ninety_411782264189298000000000000000]

theorem disc107_ninety_90 : (quadDisc (sqfInt (90 : ℤ))).natAbs = 40 := by
  rw [sqfInt107_ninety_90]; norm_num [quadDisc]
theorem disc107_ninety_neg_90 : (quadDisc (sqfInt (-90 : ℤ))).natAbs = 40 := by
  rw [sqfInt107_ninety_neg_90]; norm_num [quadDisc]

theorem disc107_ninety_180 : (quadDisc (sqfInt (180 : ℤ))).natAbs = 5 := by
  rw [sqfInt107_ninety_180]; norm_num [quadDisc]
theorem disc107_ninety_neg_180 : (quadDisc (sqfInt (-180 : ℤ))).natAbs = 20 := by
  rw [sqfInt107_ninety_neg_180]; norm_num [quadDisc]

theorem disc107_ninety_720 : (quadDisc (sqfInt (720 : ℤ))).natAbs = 5 := by
  rw [sqfInt107_ninety_720]; norm_num [quadDisc]
theorem disc107_ninety_neg_720 : (quadDisc (sqfInt (-720 : ℤ))).natAbs = 20 := by
  rw [sqfInt107_ninety_neg_720]; norm_num [quadDisc]

theorem disc107_ninety_2880 : (quadDisc (sqfInt (2880 : ℤ))).natAbs = 5 := by
  rw [sqfInt107_ninety_2880]; norm_num [quadDisc]
theorem disc107_ninety_neg_2880 : (quadDisc (sqfInt (-2880 : ℤ))).natAbs = 20 := by
  rw [sqfInt107_ninety_neg_2880]; norm_num [quadDisc]

theorem disc107_ninety_729000 : (quadDisc (sqfInt (729000 : ℤ))).natAbs = 40 := by
  rw [sqfInt107_ninety_729000]; norm_num [quadDisc]
theorem disc107_ninety_neg_729000 : (quadDisc (sqfInt (-729000 : ℤ))).natAbs = 40 := by
  rw [sqfInt107_ninety_neg_729000]; norm_num [quadDisc]

theorem disc107_ninety_1458000 : (quadDisc (sqfInt (1458000 : ℤ))).natAbs = 5 := by
  rw [sqfInt107_ninety_1458000]; norm_num [quadDisc]
theorem disc107_ninety_neg_1458000 : (quadDisc (sqfInt (-1458000 : ℤ))).natAbs = 20 := by
  rw [sqfInt107_ninety_neg_1458000]; norm_num [quadDisc]

theorem disc107_ninety_2949120 : (quadDisc (sqfInt (2949120 : ℤ))).natAbs = 5 := by
  rw [sqfInt107_ninety_2949120]; norm_num [quadDisc]
theorem disc107_ninety_neg_2949120 : (quadDisc (sqfInt (-2949120 : ℤ))).natAbs = 20 := by
  rw [sqfInt107_ninety_neg_2949120]; norm_num [quadDisc]

theorem disc107_ninety_23328000 : (quadDisc (sqfInt (23328000 : ℤ))).natAbs = 5 := by
  rw [sqfInt107_ninety_23328000]; norm_num [quadDisc]
theorem disc107_ninety_neg_23328000 : (quadDisc (sqfInt (-23328000 : ℤ))).natAbs = 20 := by
  rw [sqfInt107_ninety_neg_23328000]; norm_num [quadDisc]

theorem disc107_ninety_5904900000 : (quadDisc (sqfInt (5904900000 : ℤ))).natAbs = 40 := by
  rw [sqfInt107_ninety_5904900000]; norm_num [quadDisc]
theorem disc107_ninety_neg_5904900000 : (quadDisc (sqfInt (-5904900000 : ℤ))).natAbs = 40 := by
  rw [sqfInt107_ninety_neg_5904900000]; norm_num [quadDisc]

theorem disc107_ninety_11809800000 : (quadDisc (sqfInt (11809800000 : ℤ))).natAbs = 5 := by
  rw [sqfInt107_ninety_11809800000]; norm_num [quadDisc]
theorem disc107_ninety_neg_11809800000 : (quadDisc (sqfInt (-11809800000 : ℤ))).natAbs = 20 := by
  rw [sqfInt107_ninety_neg_11809800000]; norm_num [quadDisc]

theorem disc107_ninety_47239200000 : (quadDisc (sqfInt (47239200000 : ℤ))).natAbs = 5 := by
  rw [sqfInt107_ninety_47239200000]; norm_num [quadDisc]
theorem disc107_ninety_neg_47239200000 : (quadDisc (sqfInt (-47239200000 : ℤ))).natAbs = 20 := by
  rw [sqfInt107_ninety_neg_47239200000]; norm_num [quadDisc]

theorem disc107_ninety_205891132094649000000000000000 : (quadDisc (sqfInt (205891132094649000000000000000 : ℤ))).natAbs = 40 := by
  rw [sqfInt107_ninety_205891132094649000000000000000]; norm_num [quadDisc]
theorem disc107_ninety_neg_205891132094649000000000000000 : (quadDisc (sqfInt (-205891132094649000000000000000 : ℤ))).natAbs = 40 := by
  rw [sqfInt107_ninety_neg_205891132094649000000000000000]; norm_num [quadDisc]

theorem disc107_ninety_411782264189298000000000000000 : (quadDisc (sqfInt (411782264189298000000000000000 : ℤ))).natAbs = 5 := by
  rw [sqfInt107_ninety_411782264189298000000000000000]; norm_num [quadDisc]
theorem disc107_ninety_neg_411782264189298000000000000000 : (quadDisc (sqfInt (-411782264189298000000000000000 : ℤ))).natAbs = 20 := by
  rw [sqfInt107_ninety_neg_411782264189298000000000000000]; norm_num [quadDisc]

theorem not_quarticArith107_ninety (l : ℕ) : ¬ quarticArith l (90 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_ninety_self] at h <;> norm_num at h

theorem not_quarticArith107_ninety_four (l : ℕ) : ¬ quarticArith l (360 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt107_ninety_four] at h <;> norm_num at h

theorem factorization107_ninety_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_ninety_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_ninety_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization107_ninety_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization107_ninety_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization107_ninety_15 : (15 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization107_ninety_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization107_ninety_30 : (30 : ℕ).factorization 2 = 1 := by
  rw [show (30 : ℕ) = 2 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]

theorem factorization107_ninety_60 : (60 : ℕ).factorization 2 = 2 := by
  rw [show (60 : ℕ) = 2 ^ 2 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 15) by norm_num)]

theorem factorization107_ninety_90 : (90 : ℕ).factorization 2 = 1 := by
  rw [show (90 : ℕ) = 2 * 45 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 45) by norm_num)]

theorem factorization107_ninety_180 : (180 : ℕ).factorization 2 = 2 := by
  rw [show (180 : ℕ) = 2 ^ 2 * 45 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 45) by norm_num)]

theorem multiplicity107_ninety_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization107_ninety_6

theorem multiplicity107_ninety_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization107_ninety_10

theorem multiplicity107_ninety_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization107_ninety_12

theorem multiplicity107_ninety_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization107_ninety_20

theorem multiplicity107_ninety_30 : multiplicity 2 (30 : ℕ) = 1 := by
  rw [← Nat.factorization_def 30 Nat.prime_two]; exact factorization107_ninety_30

theorem multiplicity107_ninety_60 : multiplicity 2 (60 : ℕ) = 2 := by
  rw [← Nat.factorization_def 60 Nat.prime_two]; exact factorization107_ninety_60

theorem multiplicity107_ninety_90 : multiplicity 2 (90 : ℕ) = 1 := by
  rw [← Nat.factorization_def 90 Nat.prime_two]; exact factorization107_ninety_90

theorem multiplicity107_ninety_180 : multiplicity 2 (180 : ℕ) = 2 := by
  rw [← Nat.factorization_def 180 Nat.prime_two]; exact factorization107_ninety_180

theorem oddPart107_ninety_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization107_ninety_3]; norm_num
theorem oddPart107_ninety_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization107_ninety_5]; norm_num
theorem oddPart107_ninety_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization107_ninety_6]; norm_num
theorem oddPart107_ninety_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization107_ninety_10]; norm_num
theorem oddPart107_ninety_15 : oddPartN 15 = 15 := by
  unfold oddPartN; rw [factorization107_ninety_15]; norm_num
theorem oddPart107_ninety_30 : oddPartN 30 = 15 := by
  unfold oddPartN; rw [factorization107_ninety_30]; norm_num
theorem totient107_ninety_6 : (6 : ℕ).totient = 2 := by decide
theorem totient107_ninety_10 : (10 : ℕ).totient = 4 := by decide
theorem totient107_ninety_12 : (12 : ℕ).totient = 4 := by decide
theorem totient107_ninety_20 : (20 : ℕ).totient = 8 := by decide
theorem totient107_ninety_30 : (30 : ℕ).totient = 8 := by decide
theorem totient107_ninety_60 : (60 : ℕ).totient = 16 := by decide

theorem d2arith_ninety_1_1 : d2arith 1 1 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_1_2 : d2arith 1 2 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_1_3 : d2arith 1 3 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_1_5 : d2arith 1 5 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_1_6 : d2arith 1 6 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_1_10 : d2arith 1 10 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_1_15 : d2arith 1 15 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_1_30 : d2arith 1 30 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_2_1 : d2arith 2 1 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_2_2 : d2arith 2 2 90 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_2_3 : d2arith 2 3 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_2_5 : d2arith 2 5 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_2_6 : d2arith 2 6 90 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_2_10 : d2arith 2 10 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_2_15 : d2arith 2 15 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_2_30 : d2arith 2 30 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_3_1 : d2arith 3 1 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_3_2 : d2arith 3 2 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_3_3 : d2arith 3 3 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_3_5 : d2arith 3 5 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_3_6 : d2arith 3 6 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_3_10 : d2arith 3 10 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_3_15 : d2arith 3 15 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_3_30 : d2arith 3 30 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_5_1 : d2arith 5 1 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_5_2 : d2arith 5 2 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_5_3 : d2arith 5 3 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_5_5 : d2arith 5 5 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_5_6 : d2arith 5 6 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_5_10 : d2arith 5 10 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_5_15 : d2arith 5 15 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_5_30 : d2arith 5 30 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_6_1 : d2arith 6 1 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_6_2 : d2arith 6 2 90 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_6_3 : d2arith 6 3 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_6_5 : d2arith 6 5 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_6_6 : d2arith 6 6 90 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_6_10 : d2arith 6 10 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_6_15 : d2arith 6 15 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_6_30 : d2arith 6 30 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_10_1 : d2arith 10 1 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_10_2 : d2arith 10 2 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_10_3 : d2arith 10 3 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_10_5 : d2arith 10 5 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_10_6 : d2arith 10 6 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_10_10 : d2arith 10 10 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_10_15 : d2arith 10 15 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_10_30 : d2arith 10 30 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_15_1 : d2arith 15 1 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_15_2 : d2arith 15 2 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_15_3 : d2arith 15 3 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_15_5 : d2arith 15 5 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_15_6 : d2arith 15 6 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_15_10 : d2arith 15 10 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_15_15 : d2arith 15 15 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_15_30 : d2arith 15 30 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_30_1 : d2arith 30 1 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_30_2 : d2arith 30 2 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_30_3 : d2arith 30 3 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_30_5 : d2arith 30 5 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_30_6 : d2arith 30 6 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_30_10 : d2arith 30 10 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_30_15 : d2arith 30 15 90 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_ninety_30_30 : d2arith 30 30 90 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc107_ninety_90, disc107_ninety_180, disc107_ninety_720, disc107_ninety_2880, disc107_ninety_729000, disc107_ninety_1458000, disc107_ninety_2949120, disc107_ninety_23328000, disc107_ninety_5904900000, disc107_ninety_11809800000, disc107_ninety_47239200000, disc107_ninety_205891132094649000000000000000, disc107_ninety_411782264189298000000000000000, disc107_ninety_neg_90, disc107_ninety_neg_180, disc107_ninety_neg_720, disc107_ninety_neg_2880, disc107_ninety_neg_729000, disc107_ninety_neg_1458000, disc107_ninety_neg_2949120, disc107_ninety_neg_23328000, disc107_ninety_neg_5904900000, disc107_ninety_neg_11809800000, disc107_ninety_neg_47239200000, disc107_ninety_neg_205891132094649000000000000000, disc107_ninety_neg_411782264189298000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity107_ninety_6, multiplicity107_ninety_10, multiplicity107_ninety_12, multiplicity107_ninety_20, multiplicity107_ninety_30, multiplicity107_ninety_60, multiplicity107_ninety_90, multiplicity107_ninety_180, not_quarticArith107_ninety, not_quarticArith107_ninety_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_ninety_1_1 : arithC 90 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_1_1, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_1_2 : arithC 90 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_1_2, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_1_3 : arithC 90 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_1_3, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_1_5 : arithC 90 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_1_5, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_1_6 : arithC 90 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_1_6, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_1_10 : arithC 90 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_1_10, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_1_15 : arithC 90 1 15 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_1_15, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_1_30 : arithC 90 1 30 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_1_30, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_2_1 : arithC 90 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_2_1, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_2_2 : arithC 90 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_2_2, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_2_3 : arithC 90 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_2_3, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_2_5 : arithC 90 2 5 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_2_5, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_2_6 : arithC 90 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_2_6, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_2_10 : arithC 90 2 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_2_10, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_2_15 : arithC 90 2 15 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_2_15, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_2_30 : arithC 90 2 30 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_2_30, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_3_1 : arithC 90 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_3_1, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_3_2 : arithC 90 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_3_2, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_3_3 : arithC 90 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_3_3, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_3_5 : arithC 90 3 5 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_3_5, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_3_6 : arithC 90 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_3_6, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_3_10 : arithC 90 3 10 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_3_10, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_3_15 : arithC 90 3 15 = 1 / 720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_3_15, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_3_30 : arithC 90 3 30 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_3_30, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_5_1 : arithC 90 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_5_1, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_5_2 : arithC 90 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_5_2, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_5_3 : arithC 90 5 3 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_5_3, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_5_5 : arithC 90 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_5_5, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_5_6 : arithC 90 5 6 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_5_6, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_5_10 : arithC 90 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_5_10, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_5_15 : arithC 90 5 15 = 1 / 1200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_5_15, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_5_30 : arithC 90 5 30 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_5_30, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_6_1 : arithC 90 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_6_1, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_6_2 : arithC 90 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_6_2, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_6_3 : arithC 90 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_6_3, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_6_5 : arithC 90 6 5 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_6_5, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_6_6 : arithC 90 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_6_6, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_6_10 : arithC 90 6 10 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_6_10, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_6_15 : arithC 90 6 15 = 1 / 1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_6_15, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_6_30 : arithC 90 6 30 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_6_30, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_10_1 : arithC 90 10 1 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_10_1, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_10_2 : arithC 90 10 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_10_2, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_10_3 : arithC 90 10 3 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_10_3, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_10_5 : arithC 90 10 5 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_10_5, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_10_6 : arithC 90 10 6 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_10_6, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_10_10 : arithC 90 10 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_10_10, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_10_15 : arithC 90 10 15 = 1 / 2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_10_15, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_10_30 : arithC 90 10 30 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_10_30, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_15_1 : arithC 90 15 1 = 1 / 240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_15_1, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_15_2 : arithC 90 15 2 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_15_2, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_15_3 : arithC 90 15 3 = 1 / 720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_15_3, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_15_5 : arithC 90 15 5 = 1 / 1200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_15_5, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_15_6 : arithC 90 15 6 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_15_6, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_15_10 : arithC 90 15 10 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_15_10, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_15_15 : arithC 90 15 15 = 1 / 3600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_15_15, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_15_30 : arithC 90 15 30 = 1 / 14400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_15_30, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_30_1 : arithC 90 30 1 = 1 / 480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_30_1, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_30_2 : arithC 90 30 2 = 1 / 960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_30_2, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_30_3 : arithC 90 30 3 = 1 / 1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_30_3, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_30_5 : arithC 90 30 5 = 1 / 2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_30_5, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_30_6 : arithC 90 30 6 = 1 / 2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_30_6, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_30_10 : arithC 90 30 10 = 1 / 4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_30_10, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_30_15 : arithC 90 30 15 = 1 / 7200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_30_15, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

theorem arithC_ninety_30_30 : arithC 90 30 30 = 1 / 14400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ninety_30_30, oddPartN_one_val, oddPartN_two_val, oddPart107_ninety_3, oddPart107_ninety_5, oddPart107_ninety_6, oddPart107_ninety_10, oddPart107_ninety_15, oddPart107_ninety_30, totient_two_val, totient_four_val, totient107_ninety_6, totient107_ninety_10, totient107_ninety_12, totient107_ninety_20, totient107_ninety_30, totient107_ninety_60]

/-- The base alternating sum over `{2, 3, 5}` at `k = 90`: exact value `377 / 1800`. -/
theorem deltaSumOver_ninety_two_3_5 : deltaSumOver 90 {2, 3, 5} = 377 / 1800 := by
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
  norm_num [arithC_ninety_1_1, arithC_ninety_1_2, arithC_ninety_1_3, arithC_ninety_1_5, arithC_ninety_1_6, arithC_ninety_1_10, arithC_ninety_1_15, arithC_ninety_1_30, arithC_ninety_2_1, arithC_ninety_2_2, arithC_ninety_2_3, arithC_ninety_2_5, arithC_ninety_2_6, arithC_ninety_2_10, arithC_ninety_2_15, arithC_ninety_2_30, arithC_ninety_3_1, arithC_ninety_3_2, arithC_ninety_3_3, arithC_ninety_3_5, arithC_ninety_3_6, arithC_ninety_3_10, arithC_ninety_3_15, arithC_ninety_3_30, arithC_ninety_5_1, arithC_ninety_5_2, arithC_ninety_5_3, arithC_ninety_5_5, arithC_ninety_5_6, arithC_ninety_5_10, arithC_ninety_5_15, arithC_ninety_5_30, arithC_ninety_6_1, arithC_ninety_6_2, arithC_ninety_6_3, arithC_ninety_6_5, arithC_ninety_6_6, arithC_ninety_6_10, arithC_ninety_6_15, arithC_ninety_6_30, arithC_ninety_10_1, arithC_ninety_10_2, arithC_ninety_10_3, arithC_ninety_10_5, arithC_ninety_10_6, arithC_ninety_10_10, arithC_ninety_10_15, arithC_ninety_10_30, arithC_ninety_15_1, arithC_ninety_15_2, arithC_ninety_15_3, arithC_ninety_15_5, arithC_ninety_15_6, arithC_ninety_15_10, arithC_ninety_15_15, arithC_ninety_15_30, arithC_ninety_30_1, arithC_ninety_30_2, arithC_ninety_30_3, arithC_ninety_30_5, arithC_ninety_30_6, arithC_ninety_30_10, arithC_ninety_30_15, arithC_ninety_30_30]

theorem primeSetUpTo_ninety_eq : primeSetUpTo 90 = insert 89 (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))))) := by decide

/-- The base sum at `k = 90`, `yB = 90`: exact value `42068006425417601395090884255600449343936639175230443023475903964990392513758241 / 223105365229987373007693933397524157358644553350186085508686934387122503680000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_ninety_primeSetUpTo_90 :
    deltaSumOver 90 (primeSetUpTo 90) = 42068006425417601395090884255600449343936639175230443023475903964990392513758241 / 223105365229987373007693933397524157358644553350186085508686934387122503680000000 := by
  have hP107_ninety_89 : ∀ q' ∈ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_89 : (89 : ℕ) ∉ (insert 83 (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_89 : D2InvAtPrime (90 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_83 : ∀ q' ∈ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_83 : (83 : ℕ) ∉ (insert 79 (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_83 : D2InvAtPrime (90 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_79 : ∀ q' ∈ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_79 : (79 : ℕ) ∉ (insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_79 : D2InvAtPrime (90 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_73 : D2InvAtPrime (90 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_71 : D2InvAtPrime (90 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_67 : D2InvAtPrime (90 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_61 : D2InvAtPrime (90 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_59 : D2InvAtPrime (90 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_53 : D2InvAtPrime (90 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_47 : D2InvAtPrime (90 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_43 : D2InvAtPrime (90 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))))) : Finset ℕ) := by decide
  have hD2107_ninety_41 : D2InvAtPrime (90 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))))) : Finset ℕ) := by decide
  have hD2107_ninety_37 : D2InvAtPrime (90 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))) : Finset ℕ) := by decide
  have hD2107_ninety_31 : D2InvAtPrime (90 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))) : Finset ℕ) := by decide
  have hD2107_ninety_29 : D2InvAtPrime (90 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))) : Finset ℕ) := by decide
  have hD2107_ninety_23 : D2InvAtPrime (90 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))) : Finset ℕ) := by decide
  have hD2107_ninety_19 : D2InvAtPrime (90 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 ({2, 3, 5}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 ({2, 3, 5}))) : Finset ℕ) := by decide
  have hD2107_ninety_17 : D2InvAtPrime (90 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_13 : ∀ q' ∈ (insert 11 (insert 7 ({2, 3, 5})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_13 : (13 : ℕ) ∉ (insert 11 (insert 7 ({2, 3, 5})) : Finset ℕ) := by decide
  have hD2107_ninety_13 : D2InvAtPrime (90 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_11 : ∀ q' ∈ (insert 7 ({2, 3, 5}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_11 : (11 : ℕ) ∉ (insert 7 ({2, 3, 5}) : Finset ℕ) := by decide
  have hD2107_ninety_11 : D2InvAtPrime (90 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP107_ninety_7 : ∀ q' ∈ ({2, 3, 5} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm107_ninety_7 : (7 : ℕ) ∉ ({2, 3, 5} : Finset ℕ) := by decide
  have hD2107_ninety_7 : D2InvAtPrime (90 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_ninety_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm107_ninety_89 hP107_ninety_89 hD2107_ninety_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm107_ninety_83 hP107_ninety_83 hD2107_ninety_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm107_ninety_79 hP107_ninety_79 hD2107_ninety_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm107_ninety_73 hP107_ninety_73 hD2107_ninety_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm107_ninety_71 hP107_ninety_71 hD2107_ninety_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm107_ninety_67 hP107_ninety_67 hD2107_ninety_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm107_ninety_61 hP107_ninety_61 hD2107_ninety_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm107_ninety_59 hP107_ninety_59 hD2107_ninety_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm107_ninety_53 hP107_ninety_53 hD2107_ninety_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm107_ninety_47 hP107_ninety_47 hD2107_ninety_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm107_ninety_43 hP107_ninety_43 hD2107_ninety_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm107_ninety_41 hP107_ninety_41 hD2107_ninety_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm107_ninety_37 hP107_ninety_37 hD2107_ninety_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm107_ninety_31 hP107_ninety_31 hD2107_ninety_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm107_ninety_29 hP107_ninety_29 hD2107_ninety_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm107_ninety_23 hP107_ninety_23 hD2107_ninety_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm107_ninety_19 hP107_ninety_19 hD2107_ninety_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm107_ninety_17 hP107_ninety_17 hD2107_ninety_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm107_ninety_13 hP107_ninety_13 hD2107_ninety_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm107_ninety_11 hP107_ninety_11 hD2107_ninety_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm107_ninety_7 hP107_ninety_7 hD2107_ninety_7, deltaSumOver_ninety_two_3_5]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 90`** (`yB = 90`, value `42068006425417601395090884255600449343936639175230443023475903964990392513758241 / 223105365229987373007693933397524157358644553350186085508686934387122503680000000 > 0`). -/
theorem deltaBasePosFour_ninety : DeltaBasePosFour (90 : ℤ) := by
  refine ⟨90, by norm_num, ?_⟩
  rw [deltaSumOver_ninety_primeSetUpTo_90]
  norm_num

/-- `padicValRat 3 (90 : ℚ) = 2`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_ninety : padicValRat 3 (90 : ℚ) = 2 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have h5 : padicValRat 3 (5 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 5) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (90 : ℚ) = 2 * (3 ^ 2 * 5) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval, h5]
  norm_num

/-- **`HrAll 90` discharged** (witness prime `3`, valuation `2`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_ninety : HrAll (90 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inr padicValRat_3_ninety⟩

/-- **Master-route corollary at `k = 90`: `(A 90).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 90`, `AbcConjecture`, and `HTADFour 90`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_ninety_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (90 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (90 : ℤ)) :
    (A (90 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨45, by norm_num⟩ hrAll_ninety deltaBasePosFour_ninety hU habc hhtad

end ProofGen.Erdos479
