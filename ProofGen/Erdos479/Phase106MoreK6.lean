module

public import ProofGen.Erdos479.Phase105MoreK5
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 106 — Master corollaries at `k = 62, 66, 68, 70, 74, 76`

This file extends the Phase 105 master corollaries to the six values
`k ∈ {62, 66, 68, 70, 74, 76}` by exact replication of the
Phase 102-105 template (Phase 75/82 finite-check machinery,
Phase 73 `d2arith`, Phase 76/82 `sqfInt`/`quadDisc` values).  For each
`k` it discharges unconditionally:

- `HrAll k` via an odd prime witness `r₀` with
  `padicValRat r₀ (k : ℚ) = 1` (`r₀ = 31, 3, 17, 5, 37, 19`
  respectively for `k = 62, 66, 68, 70, 74, 76`), using Phase 82's
  generic criterion `HrAll_of_val_mem`;
- `DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational
  values of `deltaSumOver k (primeSetUpTo yB)` recorded in the
  `deltaSumOver_<k>_primeSetUpTo_<yB>` theorems: primes `∤ k` are
  factored out by Phase 75's `deltaSumOver_insert_prime` (with
  `d2InvAtPrime_of_not_dvd`), leaving the base alternating sum over
  `{2} ∪ {odd p ∣ k}`, whose `arithC` terms are evaluated from the
  `d2arith` values.  Every `quarticArith` condition is false since
  `sqfInt k = sqfInt (4k) ∉ {±1}` for all six values
  (`sqfInt = 62, 66, 17, 70, 74, 19` respectively).

The `d2arith`/`arithC` numeral values below were cross-checked
against a Python mirror of the Phase 73/75 definitions before
generation; the mirror reproduces the known base sums exactly
(`k = 12 → 5/18`, `k = 42 → 325/1512` over `{2, 3, 7}`, and
`k = 60 → 289/1440` over `{2, 3, 5}`, including the full
`primeSetUpTo 60` sum).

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

/-! ## k = 62 (witness prime 31, base primes {2, 31}) -/
theorem squarefree106_sixtytwo_nat_62 : Squarefree (62 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 62 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt106_sixtytwo_base_31 : sqfInt (31 : ℤ) = 31 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 31).squarefree)

theorem sqfInt106_sixtytwo_base_62 : sqfInt (62 : ℤ) = 62 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree106_sixtytwo_nat_62)

theorem sqfInt106_sixtytwo_self : sqfInt (62 : ℤ) = 62 := sqfInt106_sixtytwo_base_62

theorem sqfInt106_sixtytwo_four : sqfInt (248 : ℤ) = 62 := by
  rw [show (248 : ℤ) = (62 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt106_sixtytwo_self]

theorem sqfInt106_sixtytwo_62 : sqfInt (62 : ℤ) = 62 := sqfInt106_sixtytwo_base_62
theorem sqfInt106_sixtytwo_neg_62 : sqfInt (-62 : ℤ) = -62 := by
  rw [show (-62 : ℤ) = -(62 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtytwo_62]

theorem sqfInt106_sixtytwo_124 : sqfInt (124 : ℤ) = 31 := by
  rw [show (124 : ℤ) = (31 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtytwo_base_31]
theorem sqfInt106_sixtytwo_neg_124 : sqfInt (-124 : ℤ) = -31 := by
  rw [show (-124 : ℤ) = -(124 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtytwo_124]

theorem sqfInt106_sixtytwo_133143986176 : sqfInt (133143986176 : ℤ) = 31 := by
  rw [show (133143986176 : ℤ) = (31 : ℤ) * (65536 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtytwo_base_31]
theorem sqfInt106_sixtytwo_neg_133143986176 : sqfInt (-133143986176 : ℤ) = -31 := by
  rw [show (-133143986176 : ℤ) = -(133143986176 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtytwo_133143986176]

theorem sqfInt106_sixtytwo_36655772330592763634761960703670067260691176347075084288 : sqfInt (36655772330592763634761960703670067260691176347075084288 : ℤ) = 62 := by
  rw [show (36655772330592763634761960703670067260691176347075084288 : ℤ) = (62 : ℤ) * (768909704948766668552634368 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtytwo_base_62]
theorem sqfInt106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288 : sqfInt (-36655772330592763634761960703670067260691176347075084288 : ℤ) = -62 := by
  rw [show (-36655772330592763634761960703670067260691176347075084288 : ℤ) = -(36655772330592763634761960703670067260691176347075084288 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtytwo_36655772330592763634761960703670067260691176347075084288]

theorem sqfInt106_sixtytwo_73311544661185527269523921407340134521382352694150168576 : sqfInt (73311544661185527269523921407340134521382352694150168576 : ℤ) = 31 := by
  rw [show (73311544661185527269523921407340134521382352694150168576 : ℤ) = (31 : ℤ) * (1537819409897533337105268736 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtytwo_base_31]
theorem sqfInt106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576 : sqfInt (-73311544661185527269523921407340134521382352694150168576 : ℤ) = -31 := by
  rw [show (-73311544661185527269523921407340134521382352694150168576 : ℤ) = -(73311544661185527269523921407340134521382352694150168576 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtytwo_73311544661185527269523921407340134521382352694150168576]

theorem disc106_sixtytwo_62 : (quadDisc (sqfInt (62 : ℤ))).natAbs = 248 := by
  rw [sqfInt106_sixtytwo_62]; norm_num [quadDisc]
theorem disc106_sixtytwo_neg_62 : (quadDisc (sqfInt (-62 : ℤ))).natAbs = 248 := by
  rw [sqfInt106_sixtytwo_neg_62]; norm_num [quadDisc]

theorem disc106_sixtytwo_124 : (quadDisc (sqfInt (124 : ℤ))).natAbs = 124 := by
  rw [sqfInt106_sixtytwo_124]; norm_num [quadDisc]
theorem disc106_sixtytwo_neg_124 : (quadDisc (sqfInt (-124 : ℤ))).natAbs = 31 := by
  rw [sqfInt106_sixtytwo_neg_124]; norm_num [quadDisc]

theorem disc106_sixtytwo_133143986176 : (quadDisc (sqfInt (133143986176 : ℤ))).natAbs = 124 := by
  rw [sqfInt106_sixtytwo_133143986176]; norm_num [quadDisc]
theorem disc106_sixtytwo_neg_133143986176 : (quadDisc (sqfInt (-133143986176 : ℤ))).natAbs = 31 := by
  rw [sqfInt106_sixtytwo_neg_133143986176]; norm_num [quadDisc]

theorem disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288 : (quadDisc (sqfInt (36655772330592763634761960703670067260691176347075084288 : ℤ))).natAbs = 248 := by
  rw [sqfInt106_sixtytwo_36655772330592763634761960703670067260691176347075084288]; norm_num [quadDisc]
theorem disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288 : (quadDisc (sqfInt (-36655772330592763634761960703670067260691176347075084288 : ℤ))).natAbs = 248 := by
  rw [sqfInt106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288]; norm_num [quadDisc]

theorem disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576 : (quadDisc (sqfInt (73311544661185527269523921407340134521382352694150168576 : ℤ))).natAbs = 124 := by
  rw [sqfInt106_sixtytwo_73311544661185527269523921407340134521382352694150168576]; norm_num [quadDisc]
theorem disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576 : (quadDisc (sqfInt (-73311544661185527269523921407340134521382352694150168576 : ℤ))).natAbs = 31 := by
  rw [sqfInt106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576]; norm_num [quadDisc]

theorem not_quarticArith106_sixtytwo (l : ℕ) : ¬ quarticArith l (62 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_sixtytwo_self] at h <;> norm_num at h

theorem not_quarticArith106_sixtytwo_four (l : ℕ) : ¬ quarticArith l (248 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_sixtytwo_four] at h <;> norm_num at h

theorem factorization106_sixtytwo_31 : (31 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization106_sixtytwo_62 : (62 : ℕ).factorization 2 = 1 := by
  rw [show (62 : ℕ) = 2 * 31 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 31) by norm_num)]

theorem factorization106_sixtytwo_124 : (124 : ℕ).factorization 2 = 2 := by
  rw [show (124 : ℕ) = 2 ^ 2 * 31 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 31) by norm_num)]

theorem multiplicity106_sixtytwo_62 : multiplicity 2 (62 : ℕ) = 1 := by
  rw [← Nat.factorization_def 62 Nat.prime_two]; exact factorization106_sixtytwo_62

theorem multiplicity106_sixtytwo_124 : multiplicity 2 (124 : ℕ) = 2 := by
  rw [← Nat.factorization_def 124 Nat.prime_two]; exact factorization106_sixtytwo_124

theorem oddPart106_sixtytwo_31 : oddPartN 31 = 31 := by
  unfold oddPartN; rw [factorization106_sixtytwo_31]; norm_num
theorem oddPart106_sixtytwo_62 : oddPartN 62 = 31 := by
  unfold oddPartN; rw [factorization106_sixtytwo_62]; norm_num
theorem totient106_sixtytwo_62 : (62 : ℕ).totient = 30 := by decide
theorem totient106_sixtytwo_124 : (124 : ℕ).totient = 60 := by decide

theorem d2arith_sixtytwo_1_1 : d2arith 1 1 62 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_1_2 : d2arith 1 2 62 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_1_31 : d2arith 1 31 62 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_1_62 : d2arith 1 62 62 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_2_1 : d2arith 2 1 62 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_2_2 : d2arith 2 2 62 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_2_31 : d2arith 2 31 62 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_2_62 : d2arith 2 62 62 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_31_1 : d2arith 31 1 62 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_31_2 : d2arith 31 2 62 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_31_31 : d2arith 31 31 62 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_31_62 : d2arith 31 62 62 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_62_1 : d2arith 62 1 62 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_62_2 : d2arith 62 2 62 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_62_31 : d2arith 62 31 62 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtytwo_62_62 : d2arith 62 62 62 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtytwo_62, disc106_sixtytwo_124, disc106_sixtytwo_133143986176, disc106_sixtytwo_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_73311544661185527269523921407340134521382352694150168576, disc106_sixtytwo_neg_62, disc106_sixtytwo_neg_124, disc106_sixtytwo_neg_133143986176, disc106_sixtytwo_neg_36655772330592763634761960703670067260691176347075084288, disc106_sixtytwo_neg_73311544661185527269523921407340134521382352694150168576, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtytwo_62, multiplicity106_sixtytwo_124, not_quarticArith106_sixtytwo, not_quarticArith106_sixtytwo_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_sixtytwo_1_1 : arithC 62 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_1_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_1_2 : arithC 62 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_1_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_1_31 : arithC 62 1 31 = 1 / 1860 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_1_31, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_1_62 : arithC 62 1 62 = 1 / 7440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_1_62, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_2_1 : arithC 62 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_2_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_2_2 : arithC 62 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_2_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_2_31 : arithC 62 2 31 = 1 / 3720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_2_31, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_2_62 : arithC 62 2 62 = 1 / 7440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_2_62, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_31_1 : arithC 62 31 1 = 1 / 1860 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_31_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_31_2 : arithC 62 31 2 = 1 / 7440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_31_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_31_31 : arithC 62 31 31 = 1 / 57660 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_31_31, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_31_62 : arithC 62 31 62 = 1 / 230640 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_31_62, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_62_1 : arithC 62 62 1 = 1 / 3720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_62_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_62_2 : arithC 62 62 2 = 1 / 7440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_62_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_62_31 : arithC 62 62 31 = 1 / 115320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_62_31, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

theorem arithC_sixtytwo_62_62 : arithC 62 62 62 = 1 / 230640 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtytwo_62_62, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtytwo_31, oddPart106_sixtytwo_62, totient_two_val, totient_four_val, totient106_sixtytwo_62, totient106_sixtytwo_124]

/-- The base alternating sum over `{2, 31}` at `k = 62`: exact value `71953 / 230640`. -/
theorem deltaSumOver_sixtytwo_two_31 : deltaSumOver 62 {2, 31} = 71953 / 230640 := by
  have hpow : ({2, 31} : Finset ℕ).powerset = {∅, {2}, {31}, {2, 31}} := by decide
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
  norm_num [arithC_sixtytwo_1_1, arithC_sixtytwo_1_2, arithC_sixtytwo_1_31, arithC_sixtytwo_1_62, arithC_sixtytwo_2_1, arithC_sixtytwo_2_2, arithC_sixtytwo_2_31, arithC_sixtytwo_2_62, arithC_sixtytwo_31_1, arithC_sixtytwo_31_2, arithC_sixtytwo_31_31, arithC_sixtytwo_31_62, arithC_sixtytwo_62_1, arithC_sixtytwo_62_2, arithC_sixtytwo_62_31, arithC_sixtytwo_62_62]

theorem primeSetUpTo_sixtytwo_eq : primeSetUpTo 62 = insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))))))))))))) := by decide

/-- The base sum at `k = 62`, `yB = 62`: exact value `660512278583364350876339803485659380054652152535053333543 / 3563292293767559611567200038212223802113834644144128000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_sixtytwo_primeSetUpTo_62 :
    deltaSumOver 62 (primeSetUpTo 62) = 660512278583364350876339803485659380054652152535053333543 / 3563292293767559611567200038212223802113834644144128000000 := by
  have hP106_sixtytwo_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_61 : D2InvAtPrime (62 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_59 : D2InvAtPrime (62 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_53 : D2InvAtPrime (62 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_47 : D2InvAtPrime (62 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_43 : D2InvAtPrime (62 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_41 : ∀ q' ∈ (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_41 : (41 : ℕ) ∉ (insert 37 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_41 : D2InvAtPrime (62 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_37 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_37 : (37 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_37 : D2InvAtPrime (62 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_29 : D2InvAtPrime (62 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_23 : D2InvAtPrime (62 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_19 : D2InvAtPrime (62 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31}))))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_17 : D2InvAtPrime (62 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 31})))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_13 : D2InvAtPrime (62 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 31}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 31}))) : Finset ℕ) := by decide
  have hD2106_sixtytwo_11 : D2InvAtPrime (62 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 31})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 31})) : Finset ℕ) := by decide
  have hD2106_sixtytwo_7 : D2InvAtPrime (62 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_5 : ∀ q' ∈ (insert 3 ({2, 31}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm106_sixtytwo_5 : (5 : ℕ) ∉ (insert 3 ({2, 31}) : Finset ℕ) := by decide
  have hD2106_sixtytwo_5 : D2InvAtPrime (62 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtytwo_3 : ∀ q' ∈ ({2, 31} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm106_sixtytwo_3 : (3 : ℕ) ∉ ({2, 31} : Finset ℕ) := by decide
  have hD2106_sixtytwo_3 : D2InvAtPrime (62 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_sixtytwo_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm106_sixtytwo_61 hP106_sixtytwo_61 hD2106_sixtytwo_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm106_sixtytwo_59 hP106_sixtytwo_59 hD2106_sixtytwo_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm106_sixtytwo_53 hP106_sixtytwo_53 hD2106_sixtytwo_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm106_sixtytwo_47 hP106_sixtytwo_47 hD2106_sixtytwo_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm106_sixtytwo_43 hP106_sixtytwo_43 hD2106_sixtytwo_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm106_sixtytwo_41 hP106_sixtytwo_41 hD2106_sixtytwo_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm106_sixtytwo_37 hP106_sixtytwo_37 hD2106_sixtytwo_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm106_sixtytwo_29 hP106_sixtytwo_29 hD2106_sixtytwo_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm106_sixtytwo_23 hP106_sixtytwo_23 hD2106_sixtytwo_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm106_sixtytwo_19 hP106_sixtytwo_19 hD2106_sixtytwo_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm106_sixtytwo_17 hP106_sixtytwo_17 hD2106_sixtytwo_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm106_sixtytwo_13 hP106_sixtytwo_13 hD2106_sixtytwo_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm106_sixtytwo_11 hP106_sixtytwo_11 hD2106_sixtytwo_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm106_sixtytwo_7 hP106_sixtytwo_7 hD2106_sixtytwo_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm106_sixtytwo_5 hP106_sixtytwo_5 hD2106_sixtytwo_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm106_sixtytwo_3 hP106_sixtytwo_3 hD2106_sixtytwo_3, deltaSumOver_sixtytwo_two_31]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 62`** (`yB = 62`, value `660512278583364350876339803485659380054652152535053333543 / 3563292293767559611567200038212223802113834644144128000000 > 0`). -/
theorem deltaBasePosFour_sixtytwo : DeltaBasePosFour (62 : ℤ) := by
  refine ⟨62, by norm_num, ?_⟩
  rw [deltaSumOver_sixtytwo_primeSetUpTo_62]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 31 (62 : ℚ) = 1`, witness prime `31` for `HrAll`. -/
theorem padicValRat_31_sixtytwo : padicValRat 31 (62 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have h2 : padicValRat 31 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 31)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (31 ∣ 2) by norm_num)]
  have hrval : padicValRat 31 (31 : ℚ) = 1 := by
    have h := padicValRat.self (p := 31) (by norm_num : (1 : ℕ) < 31)
    simpa using h
  rw [show (62 : ℚ) = 2 * 31 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 62` discharged** (witness prime `31`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_sixtytwo : HrAll (62 : ℤ) :=
  HrAll_of_val_mem ⟨31, by norm_num, by norm_num, Or.inl padicValRat_31_sixtytwo⟩

/-- **Master-route corollary at `k = 62`: `(A 62).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 62`, `AbcConjecture`, and `HTADFour 62`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_sixtytwo_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (62 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (62 : ℤ)) :
    (A (62 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨31, by norm_num⟩ hrAll_sixtytwo deltaBasePosFour_sixtytwo hU habc hhtad
/-! ## k = 68 (witness prime 17, base primes {2, 17}) -/
theorem squarefree106_sixtyeight_nat_34 : Squarefree (34 : ℕ) := by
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

theorem sqfInt106_sixtyeight_base_17 : sqfInt (17 : ℤ) = 17 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 17).squarefree)

theorem sqfInt106_sixtyeight_base_34 : sqfInt (34 : ℤ) = 34 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree106_sixtyeight_nat_34)

theorem sqfInt106_sixtyeight_self : sqfInt (68 : ℤ) = 17 := by
  rw [show (68 : ℤ) = (17 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtyeight_base_17]

theorem sqfInt106_sixtyeight_four : sqfInt (272 : ℤ) = 17 := by
  rw [show (272 : ℤ) = (68 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt106_sixtyeight_self]

theorem sqfInt106_sixtyeight_68 : sqfInt (68 : ℤ) = 17 := by
  rw [show (68 : ℤ) = (17 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtyeight_base_17]
theorem sqfInt106_sixtyeight_neg_68 : sqfInt (-68 : ℤ) = -17 := by
  rw [show (-68 : ℤ) = -(68 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtyeight_68]

theorem sqfInt106_sixtyeight_136 : sqfInt (136 : ℤ) = 34 := by
  rw [show (136 : ℤ) = (34 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtyeight_base_34]
theorem sqfInt106_sixtyeight_neg_136 : sqfInt (-136 : ℤ) = -34 := by
  rw [show (-136 : ℤ) = -(136 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtyeight_136]

theorem sqfInt106_sixtyeight_8912896 : sqfInt (8912896 : ℤ) = 34 := by
  rw [show (8912896 : ℤ) = (34 : ℤ) * (512 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtyeight_base_34]
theorem sqfInt106_sixtyeight_neg_8912896 : sqfInt (-8912896 : ℤ) = -34 := by
  rw [show (-8912896 : ℤ) = -(8912896 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtyeight_8912896]

theorem sqfInt106_sixtyeight_14211879482945166685530717421568 : sqfInt (14211879482945166685530717421568 : ℤ) = 17 := by
  rw [show (14211879482945166685530717421568 : ℤ) = (17 : ℤ) * (914326479306752 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtyeight_base_17]
theorem sqfInt106_sixtyeight_neg_14211879482945166685530717421568 : sqfInt (-14211879482945166685530717421568 : ℤ) = -17 := by
  rw [show (-14211879482945166685530717421568 : ℤ) = -(14211879482945166685530717421568 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtyeight_14211879482945166685530717421568]

theorem sqfInt106_sixtyeight_28423758965890333371061434843136 : sqfInt (28423758965890333371061434843136 : ℤ) = 34 := by
  rw [show (28423758965890333371061434843136 : ℤ) = (34 : ℤ) * (914326479306752 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtyeight_base_34]
theorem sqfInt106_sixtyeight_neg_28423758965890333371061434843136 : sqfInt (-28423758965890333371061434843136 : ℤ) = -34 := by
  rw [show (-28423758965890333371061434843136 : ℤ) = -(28423758965890333371061434843136 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtyeight_28423758965890333371061434843136]

theorem disc106_sixtyeight_68 : (quadDisc (sqfInt (68 : ℤ))).natAbs = 17 := by
  rw [sqfInt106_sixtyeight_68]; norm_num [quadDisc]
theorem disc106_sixtyeight_neg_68 : (quadDisc (sqfInt (-68 : ℤ))).natAbs = 68 := by
  rw [sqfInt106_sixtyeight_neg_68]; norm_num [quadDisc]

theorem disc106_sixtyeight_136 : (quadDisc (sqfInt (136 : ℤ))).natAbs = 136 := by
  rw [sqfInt106_sixtyeight_136]; norm_num [quadDisc]
theorem disc106_sixtyeight_neg_136 : (quadDisc (sqfInt (-136 : ℤ))).natAbs = 136 := by
  rw [sqfInt106_sixtyeight_neg_136]; norm_num [quadDisc]

theorem disc106_sixtyeight_8912896 : (quadDisc (sqfInt (8912896 : ℤ))).natAbs = 136 := by
  rw [sqfInt106_sixtyeight_8912896]; norm_num [quadDisc]
theorem disc106_sixtyeight_neg_8912896 : (quadDisc (sqfInt (-8912896 : ℤ))).natAbs = 136 := by
  rw [sqfInt106_sixtyeight_neg_8912896]; norm_num [quadDisc]

theorem disc106_sixtyeight_14211879482945166685530717421568 : (quadDisc (sqfInt (14211879482945166685530717421568 : ℤ))).natAbs = 17 := by
  rw [sqfInt106_sixtyeight_14211879482945166685530717421568]; norm_num [quadDisc]
theorem disc106_sixtyeight_neg_14211879482945166685530717421568 : (quadDisc (sqfInt (-14211879482945166685530717421568 : ℤ))).natAbs = 68 := by
  rw [sqfInt106_sixtyeight_neg_14211879482945166685530717421568]; norm_num [quadDisc]

theorem disc106_sixtyeight_28423758965890333371061434843136 : (quadDisc (sqfInt (28423758965890333371061434843136 : ℤ))).natAbs = 136 := by
  rw [sqfInt106_sixtyeight_28423758965890333371061434843136]; norm_num [quadDisc]
theorem disc106_sixtyeight_neg_28423758965890333371061434843136 : (quadDisc (sqfInt (-28423758965890333371061434843136 : ℤ))).natAbs = 136 := by
  rw [sqfInt106_sixtyeight_neg_28423758965890333371061434843136]; norm_num [quadDisc]

theorem not_quarticArith106_sixtyeight (l : ℕ) : ¬ quarticArith l (68 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_sixtyeight_self] at h <;> norm_num at h

theorem not_quarticArith106_sixtyeight_four (l : ℕ) : ¬ quarticArith l (272 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_sixtyeight_four] at h <;> norm_num at h

theorem factorization106_sixtyeight_17 : (17 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization106_sixtyeight_34 : (34 : ℕ).factorization 2 = 1 := by
  rw [show (34 : ℕ) = 2 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]

theorem factorization106_sixtyeight_68 : (68 : ℕ).factorization 2 = 2 := by
  rw [show (68 : ℕ) = 2 ^ 2 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]

theorem factorization106_sixtyeight_136 : (136 : ℕ).factorization 2 = 3 := by
  rw [show (136 : ℕ) = 2 ^ 3 * 17 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 17) by norm_num)]

theorem multiplicity106_sixtyeight_34 : multiplicity 2 (34 : ℕ) = 1 := by
  rw [← Nat.factorization_def 34 Nat.prime_two]; exact factorization106_sixtyeight_34

theorem multiplicity106_sixtyeight_68 : multiplicity 2 (68 : ℕ) = 2 := by
  rw [← Nat.factorization_def 68 Nat.prime_two]; exact factorization106_sixtyeight_68

theorem multiplicity106_sixtyeight_136 : multiplicity 2 (136 : ℕ) = 3 := by
  rw [← Nat.factorization_def 136 Nat.prime_two]; exact factorization106_sixtyeight_136

theorem oddPart106_sixtyeight_17 : oddPartN 17 = 17 := by
  unfold oddPartN; rw [factorization106_sixtyeight_17]; norm_num
theorem oddPart106_sixtyeight_34 : oddPartN 34 = 17 := by
  unfold oddPartN; rw [factorization106_sixtyeight_34]; norm_num
theorem totient106_sixtyeight_34 : (34 : ℕ).totient = 16 := by decide
theorem totient106_sixtyeight_68 : (68 : ℕ).totient = 32 := by decide

theorem d2arith_sixtyeight_1_1 : d2arith 1 1 68 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_1_2 : d2arith 1 2 68 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_1_17 : d2arith 1 17 68 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_1_34 : d2arith 1 34 68 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_2_1 : d2arith 2 1 68 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_2_2 : d2arith 2 2 68 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_2_17 : d2arith 2 17 68 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_2_34 : d2arith 2 34 68 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_17_1 : d2arith 17 1 68 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_17_2 : d2arith 17 2 68 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_17_17 : d2arith 17 17 68 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_17_34 : d2arith 17 34 68 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_34_1 : d2arith 34 1 68 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_34_2 : d2arith 34 2 68 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_34_17 : d2arith 34 17 68 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtyeight_34_34 : d2arith 34 34 68 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtyeight_68, disc106_sixtyeight_136, disc106_sixtyeight_8912896, disc106_sixtyeight_14211879482945166685530717421568, disc106_sixtyeight_28423758965890333371061434843136, disc106_sixtyeight_neg_68, disc106_sixtyeight_neg_136, disc106_sixtyeight_neg_8912896, disc106_sixtyeight_neg_14211879482945166685530717421568, disc106_sixtyeight_neg_28423758965890333371061434843136, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtyeight_34, multiplicity106_sixtyeight_68, multiplicity106_sixtyeight_136, not_quarticArith106_sixtyeight, not_quarticArith106_sixtyeight_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_sixtyeight_1_1 : arithC 68 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_1_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_1_2 : arithC 68 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_1_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_1_17 : arithC 68 1 17 = 1 / 272 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_1_17, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_1_34 : arithC 68 1 34 = 1 / 1088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_1_34, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_2_1 : arithC 68 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_2_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_2_2 : arithC 68 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_2_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_2_17 : arithC 68 2 17 = 1 / 1088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_2_17, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_2_34 : arithC 68 2 34 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_2_34, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_17_1 : arithC 68 17 1 = 1 / 272 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_17_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_17_2 : arithC 68 17 2 = 1 / 1088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_17_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_17_17 : arithC 68 17 17 = 1 / 4624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_17_17, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_17_34 : arithC 68 17 34 = 1 / 18496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_17_34, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_34_1 : arithC 68 34 1 = 1 / 1088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_34_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_34_2 : arithC 68 34 2 = 1 / 2176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_34_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_34_17 : arithC 68 34 17 = 1 / 18496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_34_17, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

theorem arithC_sixtyeight_34_34 : arithC 68 34 34 = 1 / 36992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtyeight_34_34, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtyeight_17, oddPart106_sixtyeight_34, totient_two_val, totient_four_val, totient106_sixtyeight_34, totient106_sixtyeight_68]

/-- The base alternating sum over `{2, 17}` at `k = 68`: exact value `11395 / 36992`. -/
theorem deltaSumOver_sixtyeight_two_17 : deltaSumOver 68 {2, 17} = 11395 / 36992 := by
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
  norm_num [arithC_sixtyeight_1_1, arithC_sixtyeight_1_2, arithC_sixtyeight_1_17, arithC_sixtyeight_1_34, arithC_sixtyeight_2_1, arithC_sixtyeight_2_2, arithC_sixtyeight_2_17, arithC_sixtyeight_2_34, arithC_sixtyeight_17_1, arithC_sixtyeight_17_2, arithC_sixtyeight_17_17, arithC_sixtyeight_17_34, arithC_sixtyeight_34_1, arithC_sixtyeight_34_2, arithC_sixtyeight_34_17, arithC_sixtyeight_34_34]

theorem primeSetUpTo_sixtyeight_eq : primeSetUpTo 68 = insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))))))))))) := by decide

/-- The base sum at `k = 68`, `yB = 68`: exact value `7527194646915342836721914284093476611937241991138498503837 / 40936980437829952285869469184371928732924499039407308800000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_sixtyeight_primeSetUpTo_68 :
    deltaSumOver 68 (primeSetUpTo 68) = 7527194646915342836721914284093476611937241991138498503837 / 40936980437829952285869469184371928732924499039407308800000 := by
  have hP106_sixtyeight_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_67 : D2InvAtPrime (68 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_61 : D2InvAtPrime (68 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_59 : D2InvAtPrime (68 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_53 : D2InvAtPrime (68 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_47 : D2InvAtPrime (68 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_43 : D2InvAtPrime (68 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_41 : D2InvAtPrime (68 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_37 : D2InvAtPrime (68 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_31 : D2InvAtPrime (68 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_29 : D2InvAtPrime (68 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_23 : ∀ q' ∈ (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_23 : (23 : ℕ) ∉ (insert 19 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_23 : D2InvAtPrime (68 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_19 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_19 : (19 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17}))))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_19 : D2InvAtPrime (68 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 17})))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_13 : D2InvAtPrime (68 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 17}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 17}))) : Finset ℕ) := by decide
  have hD2106_sixtyeight_11 : D2InvAtPrime (68 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 17})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 17})) : Finset ℕ) := by decide
  have hD2106_sixtyeight_7 : D2InvAtPrime (68 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_5 : ∀ q' ∈ (insert 3 ({2, 17}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm106_sixtyeight_5 : (5 : ℕ) ∉ (insert 3 ({2, 17}) : Finset ℕ) := by decide
  have hD2106_sixtyeight_5 : D2InvAtPrime (68 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtyeight_3 : ∀ q' ∈ ({2, 17} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm106_sixtyeight_3 : (3 : ℕ) ∉ ({2, 17} : Finset ℕ) := by decide
  have hD2106_sixtyeight_3 : D2InvAtPrime (68 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_sixtyeight_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm106_sixtyeight_67 hP106_sixtyeight_67 hD2106_sixtyeight_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm106_sixtyeight_61 hP106_sixtyeight_61 hD2106_sixtyeight_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm106_sixtyeight_59 hP106_sixtyeight_59 hD2106_sixtyeight_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm106_sixtyeight_53 hP106_sixtyeight_53 hD2106_sixtyeight_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm106_sixtyeight_47 hP106_sixtyeight_47 hD2106_sixtyeight_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm106_sixtyeight_43 hP106_sixtyeight_43 hD2106_sixtyeight_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm106_sixtyeight_41 hP106_sixtyeight_41 hD2106_sixtyeight_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm106_sixtyeight_37 hP106_sixtyeight_37 hD2106_sixtyeight_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm106_sixtyeight_31 hP106_sixtyeight_31 hD2106_sixtyeight_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm106_sixtyeight_29 hP106_sixtyeight_29 hD2106_sixtyeight_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm106_sixtyeight_23 hP106_sixtyeight_23 hD2106_sixtyeight_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm106_sixtyeight_19 hP106_sixtyeight_19 hD2106_sixtyeight_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm106_sixtyeight_13 hP106_sixtyeight_13 hD2106_sixtyeight_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm106_sixtyeight_11 hP106_sixtyeight_11 hD2106_sixtyeight_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm106_sixtyeight_7 hP106_sixtyeight_7 hD2106_sixtyeight_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm106_sixtyeight_5 hP106_sixtyeight_5 hD2106_sixtyeight_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm106_sixtyeight_3 hP106_sixtyeight_3 hD2106_sixtyeight_3, deltaSumOver_sixtyeight_two_17]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 68`** (`yB = 68`, value `7527194646915342836721914284093476611937241991138498503837 / 40936980437829952285869469184371928732924499039407308800000 > 0`). -/
theorem deltaBasePosFour_sixtyeight : DeltaBasePosFour (68 : ℤ) := by
  refine ⟨68, by norm_num, ?_⟩
  rw [deltaSumOver_sixtyeight_primeSetUpTo_68]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 17 (68 : ℚ) = 1`, witness prime `17` for `HrAll`. -/
theorem padicValRat_17_sixtyeight : padicValRat 17 (68 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h2 : padicValRat 17 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 17)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (17 ∣ 2) by norm_num)]
  have hrval : padicValRat 17 (17 : ℚ) = 1 := by
    have h := padicValRat.self (p := 17) (by norm_num : (1 : ℕ) < 17)
    simpa using h
  rw [show (68 : ℚ) = 2 ^ 2 * 17 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 68` discharged** (witness prime `17`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_sixtyeight : HrAll (68 : ℤ) :=
  HrAll_of_val_mem ⟨17, by norm_num, by norm_num, Or.inl padicValRat_17_sixtyeight⟩

/-- **Master-route corollary at `k = 68`: `(A 68).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 68`, `AbcConjecture`, and `HTADFour 68`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_sixtyeight_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (68 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (68 : ℤ)) :
    (A (68 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨34, by norm_num⟩ hrAll_sixtyeight deltaBasePosFour_sixtyeight hU habc hhtad
/-! ## k = 74 (witness prime 37, base primes {2, 37}) -/
theorem squarefree106_seventyfour_nat_74 : Squarefree (74 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 74 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt106_seventyfour_base_37 : sqfInt (37 : ℤ) = 37 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 37).squarefree)

theorem sqfInt106_seventyfour_base_74 : sqfInt (74 : ℤ) = 74 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree106_seventyfour_nat_74)

theorem sqfInt106_seventyfour_self : sqfInt (74 : ℤ) = 74 := sqfInt106_seventyfour_base_74

theorem sqfInt106_seventyfour_four : sqfInt (296 : ℤ) = 74 := by
  rw [show (296 : ℤ) = (74 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt106_seventyfour_self]

theorem sqfInt106_seventyfour_74 : sqfInt (74 : ℤ) = 74 := sqfInt106_seventyfour_base_74
theorem sqfInt106_seventyfour_neg_74 : sqfInt (-74 : ℤ) = -74 := by
  rw [show (-74 : ℤ) = -(74 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventyfour_74]

theorem sqfInt106_seventyfour_148 : sqfInt (148 : ℤ) = 37 := by
  rw [show (148 : ℤ) = (37 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventyfour_base_37]
theorem sqfInt106_seventyfour_neg_148 : sqfInt (-148 : ℤ) = -37 := by
  rw [show (-148 : ℤ) = -(148 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventyfour_148]

theorem sqfInt106_seventyfour_10170482556928 : sqfInt (10170482556928 : ℤ) = 37 := by
  rw [show (10170482556928 : ℤ) = (37 : ℤ) * (524288 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventyfour_base_37]
theorem sqfInt106_seventyfour_neg_10170482556928 : sqfInt (-10170482556928 : ℤ) = -37 := by
  rw [show (-10170482556928 : ℤ) = -(10170482556928 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventyfour_10170482556928]

theorem sqfInt106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024 : sqfInt (1450686702077823552218804918452639043068687872886831874131454301569024 : ℤ) = 74 := by
  rw [show (1450686702077823552218804918452639043068687872886831874131454301569024 : ℤ) = (74 : ℤ) * (4427626266116305911795793508171776 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventyfour_base_74]
theorem sqfInt106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024 : sqfInt (-1450686702077823552218804918452639043068687872886831874131454301569024 : ℤ) = -74 := by
  rw [show (-1450686702077823552218804918452639043068687872886831874131454301569024 : ℤ) = -(1450686702077823552218804918452639043068687872886831874131454301569024 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024]

theorem sqfInt106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048 : sqfInt (2901373404155647104437609836905278086137375745773663748262908603138048 : ℤ) = 37 := by
  rw [show (2901373404155647104437609836905278086137375745773663748262908603138048 : ℤ) = (37 : ℤ) * (8855252532232611823591587016343552 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventyfour_base_37]
theorem sqfInt106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048 : sqfInt (-2901373404155647104437609836905278086137375745773663748262908603138048 : ℤ) = -37 := by
  rw [show (-2901373404155647104437609836905278086137375745773663748262908603138048 : ℤ) = -(2901373404155647104437609836905278086137375745773663748262908603138048 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048]

theorem disc106_seventyfour_74 : (quadDisc (sqfInt (74 : ℤ))).natAbs = 296 := by
  rw [sqfInt106_seventyfour_74]; norm_num [quadDisc]
theorem disc106_seventyfour_neg_74 : (quadDisc (sqfInt (-74 : ℤ))).natAbs = 296 := by
  rw [sqfInt106_seventyfour_neg_74]; norm_num [quadDisc]

theorem disc106_seventyfour_148 : (quadDisc (sqfInt (148 : ℤ))).natAbs = 37 := by
  rw [sqfInt106_seventyfour_148]; norm_num [quadDisc]
theorem disc106_seventyfour_neg_148 : (quadDisc (sqfInt (-148 : ℤ))).natAbs = 148 := by
  rw [sqfInt106_seventyfour_neg_148]; norm_num [quadDisc]

theorem disc106_seventyfour_10170482556928 : (quadDisc (sqfInt (10170482556928 : ℤ))).natAbs = 37 := by
  rw [sqfInt106_seventyfour_10170482556928]; norm_num [quadDisc]
theorem disc106_seventyfour_neg_10170482556928 : (quadDisc (sqfInt (-10170482556928 : ℤ))).natAbs = 148 := by
  rw [sqfInt106_seventyfour_neg_10170482556928]; norm_num [quadDisc]

theorem disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024 : (quadDisc (sqfInt (1450686702077823552218804918452639043068687872886831874131454301569024 : ℤ))).natAbs = 296 := by
  rw [sqfInt106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024]; norm_num [quadDisc]
theorem disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024 : (quadDisc (sqfInt (-1450686702077823552218804918452639043068687872886831874131454301569024 : ℤ))).natAbs = 296 := by
  rw [sqfInt106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024]; norm_num [quadDisc]

theorem disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048 : (quadDisc (sqfInt (2901373404155647104437609836905278086137375745773663748262908603138048 : ℤ))).natAbs = 37 := by
  rw [sqfInt106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048]; norm_num [quadDisc]
theorem disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048 : (quadDisc (sqfInt (-2901373404155647104437609836905278086137375745773663748262908603138048 : ℤ))).natAbs = 148 := by
  rw [sqfInt106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048]; norm_num [quadDisc]

theorem not_quarticArith106_seventyfour (l : ℕ) : ¬ quarticArith l (74 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_seventyfour_self] at h <;> norm_num at h

theorem not_quarticArith106_seventyfour_four (l : ℕ) : ¬ quarticArith l (296 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_seventyfour_four] at h <;> norm_num at h

theorem factorization106_seventyfour_37 : (37 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization106_seventyfour_74 : (74 : ℕ).factorization 2 = 1 := by
  rw [show (74 : ℕ) = 2 * 37 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 37) by norm_num)]

theorem factorization106_seventyfour_148 : (148 : ℕ).factorization 2 = 2 := by
  rw [show (148 : ℕ) = 2 ^ 2 * 37 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 37) by norm_num)]

theorem multiplicity106_seventyfour_74 : multiplicity 2 (74 : ℕ) = 1 := by
  rw [← Nat.factorization_def 74 Nat.prime_two]; exact factorization106_seventyfour_74

theorem multiplicity106_seventyfour_148 : multiplicity 2 (148 : ℕ) = 2 := by
  rw [← Nat.factorization_def 148 Nat.prime_two]; exact factorization106_seventyfour_148

theorem oddPart106_seventyfour_37 : oddPartN 37 = 37 := by
  unfold oddPartN; rw [factorization106_seventyfour_37]; norm_num
theorem oddPart106_seventyfour_74 : oddPartN 74 = 37 := by
  unfold oddPartN; rw [factorization106_seventyfour_74]; norm_num
theorem totient106_seventyfour_74 : (74 : ℕ).totient = 36 := by decide
theorem totient106_seventyfour_148 : (148 : ℕ).totient = 72 := by decide

theorem d2arith_seventyfour_1_1 : d2arith 1 1 74 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_1_2 : d2arith 1 2 74 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_1_37 : d2arith 1 37 74 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_1_74 : d2arith 1 74 74 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_2_1 : d2arith 2 1 74 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_2_2 : d2arith 2 2 74 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_2_37 : d2arith 2 37 74 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_2_74 : d2arith 2 74 74 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_37_1 : d2arith 37 1 74 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_37_2 : d2arith 37 2 74 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_37_37 : d2arith 37 37 74 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_37_74 : d2arith 37 74 74 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_74_1 : d2arith 74 1 74 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_74_2 : d2arith 74 2 74 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_74_37 : d2arith 74 37 74 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventyfour_74_74 : d2arith 74 74 74 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventyfour_74, disc106_seventyfour_148, disc106_seventyfour_10170482556928, disc106_seventyfour_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_2901373404155647104437609836905278086137375745773663748262908603138048, disc106_seventyfour_neg_74, disc106_seventyfour_neg_148, disc106_seventyfour_neg_10170482556928, disc106_seventyfour_neg_1450686702077823552218804918452639043068687872886831874131454301569024, disc106_seventyfour_neg_2901373404155647104437609836905278086137375745773663748262908603138048, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventyfour_74, multiplicity106_seventyfour_148, not_quarticArith106_seventyfour, not_quarticArith106_seventyfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_seventyfour_1_1 : arithC 74 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_1_2 : arithC 74 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_1_37 : arithC 74 1 37 = 1 / 2664 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_1_37, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_1_74 : arithC 74 1 74 = 1 / 10656 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_1_74, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_2_1 : arithC 74 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_2_2 : arithC 74 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_2_37 : arithC 74 2 37 = 1 / 5328 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_2_37, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_2_74 : arithC 74 2 74 = 1 / 10656 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_2_74, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_37_1 : arithC 74 37 1 = 1 / 2664 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_37_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_37_2 : arithC 74 37 2 = 1 / 10656 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_37_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_37_37 : arithC 74 37 37 = 1 / 98568 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_37_37, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_37_74 : arithC 74 37 74 = 1 / 394272 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_37_74, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_74_1 : arithC 74 74 1 = 1 / 5328 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_74_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_74_2 : arithC 74 74 2 = 1 / 10656 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_74_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_74_37 : arithC 74 74 37 = 1 / 197136 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_74_37, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

theorem arithC_seventyfour_74_74 : arithC 74 74 74 = 1 / 394272 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventyfour_74_74, oddPartN_one_val, oddPartN_two_val, oddPart106_seventyfour_37, oddPart106_seventyfour_74, totient_two_val, totient_four_val, totient106_seventyfour_74, totient106_seventyfour_148]

/-- The base alternating sum over `{2, 37}` at `k = 74`: exact value `15383 / 49284`. -/
theorem deltaSumOver_seventyfour_two_37 : deltaSumOver 74 {2, 37} = 15383 / 49284 := by
  have hpow : ({2, 37} : Finset ℕ).powerset = {∅, {2}, {37}, {2, 37}} := by decide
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
  norm_num [arithC_seventyfour_1_1, arithC_seventyfour_1_2, arithC_seventyfour_1_37, arithC_seventyfour_1_74, arithC_seventyfour_2_1, arithC_seventyfour_2_2, arithC_seventyfour_2_37, arithC_seventyfour_2_74, arithC_seventyfour_37_1, arithC_seventyfour_37_2, arithC_seventyfour_37_37, arithC_seventyfour_37_74, arithC_seventyfour_74_1, arithC_seventyfour_74_2, arithC_seventyfour_74_37, arithC_seventyfour_74_74]

theorem primeSetUpTo_seventyfour_eq : primeSetUpTo 74 = insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))))))))))))) := by decide

/-- The base sum at `k = 74`, `yB = 74`: exact value `6742009563209324314549604073973182791085299754145471666135596173219 / 36420671523346041436356963094283331471954139715858208537968640000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_seventyfour_primeSetUpTo_74 :
    deltaSumOver 74 (primeSetUpTo 74) = 6742009563209324314549604073973182791085299754145471666135596173219 / 36420671523346041436356963094283331471954139715858208537968640000000 := by
  have hP106_seventyfour_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_73 : D2InvAtPrime (74 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_71 : D2InvAtPrime (74 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_67 : D2InvAtPrime (74 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_61 : D2InvAtPrime (74 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_59 : D2InvAtPrime (74 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_53 : D2InvAtPrime (74 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_47 : D2InvAtPrime (74 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_43 : ∀ q' ∈ (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_43 : (43 : ℕ) ∉ (insert 41 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_43 : D2InvAtPrime (74 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_41 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_41 : (41 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_41 : D2InvAtPrime (74 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_31 : D2InvAtPrime (74 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_29 : D2InvAtPrime (74 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_23 : D2InvAtPrime (74 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_19 : D2InvAtPrime (74 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37}))))) : Finset ℕ) := by decide
  have hD2106_seventyfour_17 : D2InvAtPrime (74 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 37})))) : Finset ℕ) := by decide
  have hD2106_seventyfour_13 : D2InvAtPrime (74 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 37}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 37}))) : Finset ℕ) := by decide
  have hD2106_seventyfour_11 : D2InvAtPrime (74 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 37})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 37})) : Finset ℕ) := by decide
  have hD2106_seventyfour_7 : D2InvAtPrime (74 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_5 : ∀ q' ∈ (insert 3 ({2, 37}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm106_seventyfour_5 : (5 : ℕ) ∉ (insert 3 ({2, 37}) : Finset ℕ) := by decide
  have hD2106_seventyfour_5 : D2InvAtPrime (74 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventyfour_3 : ∀ q' ∈ ({2, 37} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm106_seventyfour_3 : (3 : ℕ) ∉ ({2, 37} : Finset ℕ) := by decide
  have hD2106_seventyfour_3 : D2InvAtPrime (74 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_seventyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm106_seventyfour_73 hP106_seventyfour_73 hD2106_seventyfour_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm106_seventyfour_71 hP106_seventyfour_71 hD2106_seventyfour_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm106_seventyfour_67 hP106_seventyfour_67 hD2106_seventyfour_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm106_seventyfour_61 hP106_seventyfour_61 hD2106_seventyfour_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm106_seventyfour_59 hP106_seventyfour_59 hD2106_seventyfour_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm106_seventyfour_53 hP106_seventyfour_53 hD2106_seventyfour_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm106_seventyfour_47 hP106_seventyfour_47 hD2106_seventyfour_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm106_seventyfour_43 hP106_seventyfour_43 hD2106_seventyfour_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm106_seventyfour_41 hP106_seventyfour_41 hD2106_seventyfour_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm106_seventyfour_31 hP106_seventyfour_31 hD2106_seventyfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm106_seventyfour_29 hP106_seventyfour_29 hD2106_seventyfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm106_seventyfour_23 hP106_seventyfour_23 hD2106_seventyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm106_seventyfour_19 hP106_seventyfour_19 hD2106_seventyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm106_seventyfour_17 hP106_seventyfour_17 hD2106_seventyfour_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm106_seventyfour_13 hP106_seventyfour_13 hD2106_seventyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm106_seventyfour_11 hP106_seventyfour_11 hD2106_seventyfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm106_seventyfour_7 hP106_seventyfour_7 hD2106_seventyfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm106_seventyfour_5 hP106_seventyfour_5 hD2106_seventyfour_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm106_seventyfour_3 hP106_seventyfour_3 hD2106_seventyfour_3, deltaSumOver_seventyfour_two_37]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 74`** (`yB = 74`, value `6742009563209324314549604073973182791085299754145471666135596173219 / 36420671523346041436356963094283331471954139715858208537968640000000 > 0`). -/
theorem deltaBasePosFour_seventyfour : DeltaBasePosFour (74 : ℤ) := by
  refine ⟨74, by norm_num, ?_⟩
  rw [deltaSumOver_seventyfour_primeSetUpTo_74]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 37 (74 : ℚ) = 1`, witness prime `37` for `HrAll`. -/
theorem padicValRat_37_seventyfour : padicValRat 37 (74 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have h2 : padicValRat 37 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 37)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (37 ∣ 2) by norm_num)]
  have hrval : padicValRat 37 (37 : ℚ) = 1 := by
    have h := padicValRat.self (p := 37) (by norm_num : (1 : ℕ) < 37)
    simpa using h
  rw [show (74 : ℚ) = 2 * 37 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, hrval]
  norm_num

/-- **`HrAll 74` discharged** (witness prime `37`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_seventyfour : HrAll (74 : ℤ) :=
  HrAll_of_val_mem ⟨37, by norm_num, by norm_num, Or.inl padicValRat_37_seventyfour⟩

/-- **Master-route corollary at `k = 74`: `(A 74).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 74`, `AbcConjecture`, and `HTADFour 74`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_seventyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (74 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (74 : ℤ)) :
    (A (74 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨37, by norm_num⟩ hrAll_seventyfour deltaBasePosFour_seventyfour hU habc hhtad
/-! ## k = 76 (witness prime 19, base primes {2, 19}) -/
theorem squarefree106_seventysix_nat_38 : Squarefree (38 : ℕ) := by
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

theorem sqfInt106_seventysix_base_19 : sqfInt (19 : ℤ) = 19 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 19).squarefree)

theorem sqfInt106_seventysix_base_38 : sqfInt (38 : ℤ) = 38 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree106_seventysix_nat_38)

theorem sqfInt106_seventysix_self : sqfInt (76 : ℤ) = 19 := by
  rw [show (76 : ℤ) = (19 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventysix_base_19]

theorem sqfInt106_seventysix_four : sqfInt (304 : ℤ) = 19 := by
  rw [show (304 : ℤ) = (76 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt106_seventysix_self]

theorem sqfInt106_seventysix_76 : sqfInt (76 : ℤ) = 19 := by
  rw [show (76 : ℤ) = (19 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventysix_base_19]
theorem sqfInt106_seventysix_neg_76 : sqfInt (-76 : ℤ) = -19 := by
  rw [show (-76 : ℤ) = -(76 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventysix_76]

theorem sqfInt106_seventysix_152 : sqfInt (152 : ℤ) = 38 := by
  rw [show (152 : ℤ) = (38 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventysix_base_38]
theorem sqfInt106_seventysix_neg_152 : sqfInt (-152 : ℤ) = -38 := by
  rw [show (-152 : ℤ) = -(152 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventysix_152]

theorem sqfInt106_seventysix_39845888 : sqfInt (39845888 : ℤ) = 38 := by
  rw [show (39845888 : ℤ) = (38 : ℤ) * (1024 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventysix_base_38]
theorem sqfInt106_seventysix_neg_39845888 : sqfInt (-39845888 : ℤ) = -38 := by
  rw [show (-39845888 : ℤ) = -(39845888 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventysix_39845888]

theorem sqfInt106_seventysix_543823854004776201625079750041010176 : sqfInt (543823854004776201625079750041010176 : ℤ) = 19 := by
  rw [show (543823854004776201625079750041010176 : ℤ) = (19 : ℤ) * (169181287693156352 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventysix_base_19]
theorem sqfInt106_seventysix_neg_543823854004776201625079750041010176 : sqfInt (-543823854004776201625079750041010176 : ℤ) = -19 := by
  rw [show (-543823854004776201625079750041010176 : ℤ) = -(543823854004776201625079750041010176 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventysix_543823854004776201625079750041010176]

theorem sqfInt106_seventysix_1087647708009552403250159500082020352 : sqfInt (1087647708009552403250159500082020352 : ℤ) = 38 := by
  rw [show (1087647708009552403250159500082020352 : ℤ) = (38 : ℤ) * (169181287693156352 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventysix_base_38]
theorem sqfInt106_seventysix_neg_1087647708009552403250159500082020352 : sqfInt (-1087647708009552403250159500082020352 : ℤ) = -38 := by
  rw [show (-1087647708009552403250159500082020352 : ℤ) = -(1087647708009552403250159500082020352 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventysix_1087647708009552403250159500082020352]

theorem disc106_seventysix_76 : (quadDisc (sqfInt (76 : ℤ))).natAbs = 76 := by
  rw [sqfInt106_seventysix_76]; norm_num [quadDisc]
theorem disc106_seventysix_neg_76 : (quadDisc (sqfInt (-76 : ℤ))).natAbs = 19 := by
  rw [sqfInt106_seventysix_neg_76]; norm_num [quadDisc]

theorem disc106_seventysix_152 : (quadDisc (sqfInt (152 : ℤ))).natAbs = 152 := by
  rw [sqfInt106_seventysix_152]; norm_num [quadDisc]
theorem disc106_seventysix_neg_152 : (quadDisc (sqfInt (-152 : ℤ))).natAbs = 152 := by
  rw [sqfInt106_seventysix_neg_152]; norm_num [quadDisc]

theorem disc106_seventysix_39845888 : (quadDisc (sqfInt (39845888 : ℤ))).natAbs = 152 := by
  rw [sqfInt106_seventysix_39845888]; norm_num [quadDisc]
theorem disc106_seventysix_neg_39845888 : (quadDisc (sqfInt (-39845888 : ℤ))).natAbs = 152 := by
  rw [sqfInt106_seventysix_neg_39845888]; norm_num [quadDisc]

theorem disc106_seventysix_543823854004776201625079750041010176 : (quadDisc (sqfInt (543823854004776201625079750041010176 : ℤ))).natAbs = 76 := by
  rw [sqfInt106_seventysix_543823854004776201625079750041010176]; norm_num [quadDisc]
theorem disc106_seventysix_neg_543823854004776201625079750041010176 : (quadDisc (sqfInt (-543823854004776201625079750041010176 : ℤ))).natAbs = 19 := by
  rw [sqfInt106_seventysix_neg_543823854004776201625079750041010176]; norm_num [quadDisc]

theorem disc106_seventysix_1087647708009552403250159500082020352 : (quadDisc (sqfInt (1087647708009552403250159500082020352 : ℤ))).natAbs = 152 := by
  rw [sqfInt106_seventysix_1087647708009552403250159500082020352]; norm_num [quadDisc]
theorem disc106_seventysix_neg_1087647708009552403250159500082020352 : (quadDisc (sqfInt (-1087647708009552403250159500082020352 : ℤ))).natAbs = 152 := by
  rw [sqfInt106_seventysix_neg_1087647708009552403250159500082020352]; norm_num [quadDisc]

theorem not_quarticArith106_seventysix (l : ℕ) : ¬ quarticArith l (76 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_seventysix_self] at h <;> norm_num at h

theorem not_quarticArith106_seventysix_four (l : ℕ) : ¬ quarticArith l (304 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_seventysix_four] at h <;> norm_num at h

theorem factorization106_seventysix_19 : (19 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization106_seventysix_38 : (38 : ℕ).factorization 2 = 1 := by
  rw [show (38 : ℕ) = 2 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]

theorem factorization106_seventysix_76 : (76 : ℕ).factorization 2 = 2 := by
  rw [show (76 : ℕ) = 2 ^ 2 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]

theorem factorization106_seventysix_152 : (152 : ℕ).factorization 2 = 3 := by
  rw [show (152 : ℕ) = 2 ^ 3 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]

theorem multiplicity106_seventysix_38 : multiplicity 2 (38 : ℕ) = 1 := by
  rw [← Nat.factorization_def 38 Nat.prime_two]; exact factorization106_seventysix_38

theorem multiplicity106_seventysix_76 : multiplicity 2 (76 : ℕ) = 2 := by
  rw [← Nat.factorization_def 76 Nat.prime_two]; exact factorization106_seventysix_76

theorem multiplicity106_seventysix_152 : multiplicity 2 (152 : ℕ) = 3 := by
  rw [← Nat.factorization_def 152 Nat.prime_two]; exact factorization106_seventysix_152

theorem oddPart106_seventysix_19 : oddPartN 19 = 19 := by
  unfold oddPartN; rw [factorization106_seventysix_19]; norm_num
theorem oddPart106_seventysix_38 : oddPartN 38 = 19 := by
  unfold oddPartN; rw [factorization106_seventysix_38]; norm_num
theorem totient106_seventysix_38 : (38 : ℕ).totient = 18 := by decide
theorem totient106_seventysix_76 : (76 : ℕ).totient = 36 := by decide

theorem d2arith_seventysix_1_1 : d2arith 1 1 76 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_1_2 : d2arith 1 2 76 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_1_19 : d2arith 1 19 76 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_1_38 : d2arith 1 38 76 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_2_1 : d2arith 2 1 76 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_2_2 : d2arith 2 2 76 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_2_19 : d2arith 2 19 76 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_2_38 : d2arith 2 38 76 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_19_1 : d2arith 19 1 76 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_19_2 : d2arith 19 2 76 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_19_19 : d2arith 19 19 76 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_19_38 : d2arith 19 38 76 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_38_1 : d2arith 38 1 76 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_38_2 : d2arith 38 2 76 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_38_19 : d2arith 38 19 76 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventysix_38_38 : d2arith 38 38 76 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventysix_76, disc106_seventysix_152, disc106_seventysix_39845888, disc106_seventysix_543823854004776201625079750041010176, disc106_seventysix_1087647708009552403250159500082020352, disc106_seventysix_neg_76, disc106_seventysix_neg_152, disc106_seventysix_neg_39845888, disc106_seventysix_neg_543823854004776201625079750041010176, disc106_seventysix_neg_1087647708009552403250159500082020352, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventysix_38, multiplicity106_seventysix_76, multiplicity106_seventysix_152, not_quarticArith106_seventysix, not_quarticArith106_seventysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_seventysix_1_1 : arithC 76 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_1_2 : arithC 76 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_1_19 : arithC 76 1 19 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_1_19, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_1_38 : arithC 76 1 38 = 1 / 1368 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_1_38, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_2_1 : arithC 76 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_2_2 : arithC 76 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_2_19 : arithC 76 2 19 = 1 / 1368 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_2_19, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_2_38 : arithC 76 2 38 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_2_38, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_19_1 : arithC 76 19 1 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_19_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_19_2 : arithC 76 19 2 = 1 / 1368 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_19_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_19_19 : arithC 76 19 19 = 1 / 12996 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_19_19, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_19_38 : arithC 76 19 38 = 1 / 25992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_19_38, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_38_1 : arithC 76 38 1 = 1 / 1368 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_38_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_38_2 : arithC 76 38 2 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_38_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_38_19 : arithC 76 38 19 = 1 / 25992 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_38_19, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

theorem arithC_seventysix_38_38 : arithC 76 38 38 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventysix_38_38, oddPartN_one_val, oddPartN_two_val, oddPart106_seventysix_19, oddPart106_seventysix_38, totient_two_val, totient_four_val, totient106_seventysix_38, totient106_seventysix_76]

/-- The base alternating sum over `{2, 19}` at `k = 76`: exact value `1013 / 3249`. -/
theorem deltaSumOver_seventysix_two_19 : deltaSumOver 76 {2, 19} = 1013 / 3249 := by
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
  norm_num [arithC_seventysix_1_1, arithC_seventysix_1_2, arithC_seventysix_1_19, arithC_seventysix_1_38, arithC_seventysix_2_1, arithC_seventysix_2_2, arithC_seventysix_2_19, arithC_seventysix_2_38, arithC_seventysix_19_1, arithC_seventysix_19_2, arithC_seventysix_19_19, arithC_seventysix_19_38, arithC_seventysix_38_1, arithC_seventysix_38_2, arithC_seventysix_38_19, arithC_seventysix_38_38]

theorem primeSetUpTo_seventysix_eq : primeSetUpTo 76 = insert 73 (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))))))))))))) := by decide

/-- The base sum at `k = 76`, `yB = 76`: exact value `1680647398172259495288322641094265518931567660213667898340862830511823 / 9050536873551491296934705328929407870780603719390764821685207040000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_seventysix_primeSetUpTo_76 :
    deltaSumOver 76 (primeSetUpTo 76) = 1680647398172259495288322641094265518931567660213667898340862830511823 / 9050536873551491296934705328929407870780603719390764821685207040000000 := by
  have hP106_seventysix_73 : ∀ q' ∈ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_73 : (73 : ℕ) ∉ (insert 71 (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_73 : D2InvAtPrime (76 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_71 : ∀ q' ∈ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_71 : (71 : ℕ) ∉ (insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_71 : D2InvAtPrime (76 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_67 : D2InvAtPrime (76 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_61 : D2InvAtPrime (76 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_59 : D2InvAtPrime (76 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_53 : D2InvAtPrime (76 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_47 : D2InvAtPrime (76 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_43 : D2InvAtPrime (76 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_41 : D2InvAtPrime (76 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_37 : D2InvAtPrime (76 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_31 : D2InvAtPrime (76 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_29 : ∀ q' ∈ (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_29 : (29 : ℕ) ∉ (insert 23 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))))) : Finset ℕ) := by decide
  have hD2106_seventysix_29 : D2InvAtPrime (76 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_23 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_23 : (23 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))))) : Finset ℕ) := by decide
  have hD2106_seventysix_23 : D2InvAtPrime (76 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19}))))) : Finset ℕ) := by decide
  have hD2106_seventysix_17 : D2InvAtPrime (76 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_13 : ∀ q' ∈ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 (insert 3 ({2, 19})))) : Finset ℕ) := by decide
  have hD2106_seventysix_13 : D2InvAtPrime (76 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_11 : ∀ q' ∈ (insert 7 (insert 5 (insert 3 ({2, 19}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_11 : (11 : ℕ) ∉ (insert 7 (insert 5 (insert 3 ({2, 19}))) : Finset ℕ) := by decide
  have hD2106_seventysix_11 : D2InvAtPrime (76 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_7 : ∀ q' ∈ (insert 5 (insert 3 ({2, 19})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_7 : (7 : ℕ) ∉ (insert 5 (insert 3 ({2, 19})) : Finset ℕ) := by decide
  have hD2106_seventysix_7 : D2InvAtPrime (76 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_5 : ∀ q' ∈ (insert 3 ({2, 19}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm106_seventysix_5 : (5 : ℕ) ∉ (insert 3 ({2, 19}) : Finset ℕ) := by decide
  have hD2106_seventysix_5 : D2InvAtPrime (76 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventysix_3 : ∀ q' ∈ ({2, 19} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm106_seventysix_3 : (3 : ℕ) ∉ ({2, 19} : Finset ℕ) := by decide
  have hD2106_seventysix_3 : D2InvAtPrime (76 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_seventysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm106_seventysix_73 hP106_seventysix_73 hD2106_seventysix_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm106_seventysix_71 hP106_seventysix_71 hD2106_seventysix_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm106_seventysix_67 hP106_seventysix_67 hD2106_seventysix_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm106_seventysix_61 hP106_seventysix_61 hD2106_seventysix_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm106_seventysix_59 hP106_seventysix_59 hD2106_seventysix_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm106_seventysix_53 hP106_seventysix_53 hD2106_seventysix_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm106_seventysix_47 hP106_seventysix_47 hD2106_seventysix_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm106_seventysix_43 hP106_seventysix_43 hD2106_seventysix_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm106_seventysix_41 hP106_seventysix_41 hD2106_seventysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm106_seventysix_37 hP106_seventysix_37 hD2106_seventysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm106_seventysix_31 hP106_seventysix_31 hD2106_seventysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm106_seventysix_29 hP106_seventysix_29 hD2106_seventysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm106_seventysix_23 hP106_seventysix_23 hD2106_seventysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm106_seventysix_17 hP106_seventysix_17 hD2106_seventysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm106_seventysix_13 hP106_seventysix_13 hD2106_seventysix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm106_seventysix_11 hP106_seventysix_11 hD2106_seventysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm106_seventysix_7 hP106_seventysix_7 hD2106_seventysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm106_seventysix_5 hP106_seventysix_5 hD2106_seventysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm106_seventysix_3 hP106_seventysix_3 hD2106_seventysix_3, deltaSumOver_seventysix_two_19]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 76`** (`yB = 76`, value `1680647398172259495288322641094265518931567660213667898340862830511823 / 9050536873551491296934705328929407870780603719390764821685207040000000 > 0`). -/
theorem deltaBasePosFour_seventysix : DeltaBasePosFour (76 : ℤ) := by
  refine ⟨76, by norm_num, ?_⟩
  rw [deltaSumOver_seventysix_primeSetUpTo_76]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 19 (76 : ℚ) = 1`, witness prime `19` for `HrAll`. -/
theorem padicValRat_19_seventysix : padicValRat 19 (76 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have h2 : padicValRat 19 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 19)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (19 ∣ 2) by norm_num)]
  have hrval : padicValRat 19 (19 : ℚ) = 1 := by
    have h := padicValRat.self (p := 19) (by norm_num : (1 : ℕ) < 19)
    simpa using h
  rw [show (76 : ℚ) = 2 ^ 2 * 19 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h2, hrval]
  norm_num

/-- **`HrAll 76` discharged** (witness prime `19`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_seventysix : HrAll (76 : ℤ) :=
  HrAll_of_val_mem ⟨19, by norm_num, by norm_num, Or.inl padicValRat_19_seventysix⟩

/-- **Master-route corollary at `k = 76`: `(A 76).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 76`, `AbcConjecture`, and `HTADFour 76`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_seventysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (76 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (76 : ℤ)) :
    (A (76 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨38, by norm_num⟩ hrAll_seventysix deltaBasePosFour_seventysix hU habc hhtad
/-! ## k = 66 (witness prime 3, base primes {2, 3, 11}) -/
theorem squarefree106_sixtysix_nat_33 : Squarefree (33 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 33 := Nat.le_of_dvd (by norm_num) hx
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

theorem squarefree106_sixtysix_nat_66 : Squarefree (66 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 66 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt106_sixtysix_base_33 : sqfInt (33 : ℤ) = 33 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree106_sixtysix_nat_33)

theorem sqfInt106_sixtysix_base_66 : sqfInt (66 : ℤ) = 66 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree106_sixtysix_nat_66)

theorem sqfInt106_sixtysix_self : sqfInt (66 : ℤ) = 66 := sqfInt106_sixtysix_base_66

theorem sqfInt106_sixtysix_four : sqfInt (264 : ℤ) = 66 := by
  rw [show (264 : ℤ) = (66 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt106_sixtysix_self]

theorem sqfInt106_sixtysix_66 : sqfInt (66 : ℤ) = 66 := sqfInt106_sixtysix_base_66
theorem sqfInt106_sixtysix_neg_66 : sqfInt (-66 : ℤ) = -66 := by
  rw [show (-66 : ℤ) = -(66 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_66]

theorem sqfInt106_sixtysix_132 : sqfInt (132 : ℤ) = 33 := by
  rw [show (132 : ℤ) = (33 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_33]
theorem sqfInt106_sixtysix_neg_132 : sqfInt (-132 : ℤ) = -33 := by
  rw [show (-132 : ℤ) = -(132 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_132]

theorem sqfInt106_sixtysix_528 : sqfInt (528 : ℤ) = 33 := by
  rw [show (528 : ℤ) = (33 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_33]
theorem sqfInt106_sixtysix_neg_528 : sqfInt (-528 : ℤ) = -33 := by
  rw [show (-528 : ℤ) = -(528 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_528]

theorem sqfInt106_sixtysix_135168 : sqfInt (135168 : ℤ) = 33 := by
  rw [show (135168 : ℤ) = (33 : ℤ) * (64 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_33]
theorem sqfInt106_sixtysix_neg_135168 : sqfInt (-135168 : ℤ) = -33 := by
  rw [show (-135168 : ℤ) = -(135168 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_135168]

theorem sqfInt106_sixtysix_287496 : sqfInt (287496 : ℤ) = 66 := by
  rw [show (287496 : ℤ) = (66 : ℤ) * (66 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_66]
theorem sqfInt106_sixtysix_neg_287496 : sqfInt (-287496 : ℤ) = -66 := by
  rw [show (-287496 : ℤ) = -(287496 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_287496]

theorem sqfInt106_sixtysix_574992 : sqfInt (574992 : ℤ) = 33 := by
  rw [show (574992 : ℤ) = (33 : ℤ) * (132 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_33]
theorem sqfInt106_sixtysix_neg_574992 : sqfInt (-574992 : ℤ) = -33 := by
  rw [show (-574992 : ℤ) = -(574992 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_574992]

theorem sqfInt106_sixtysix_588791808 : sqfInt (588791808 : ℤ) = 33 := by
  rw [show (588791808 : ℤ) = (33 : ℤ) * (4224 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_33]
theorem sqfInt106_sixtysix_neg_588791808 : sqfInt (-588791808 : ℤ) = -33 := by
  rw [show (-588791808 : ℤ) = -(588791808 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_588791808]

theorem sqfInt106_sixtysix_566935683072 : sqfInt (566935683072 : ℤ) = 33 := by
  rw [show (566935683072 : ℤ) = (33 : ℤ) * (131072 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_33]
theorem sqfInt106_sixtysix_neg_566935683072 : sqfInt (-566935683072 : ℤ) = -33 := by
  rw [show (-566935683072 : ℤ) = -(566935683072 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_566935683072]

theorem sqfInt106_sixtysix_103510234140112521216 : sqfInt (103510234140112521216 : ℤ) = 66 := by
  rw [show (103510234140112521216 : ℤ) = (66 : ℤ) * (1252332576 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_66]
theorem sqfInt106_sixtysix_neg_103510234140112521216 : sqfInt (-103510234140112521216 : ℤ) = -66 := by
  rw [show (-103510234140112521216 : ℤ) = -(103510234140112521216 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_103510234140112521216]

theorem sqfInt106_sixtysix_207020468280225042432 : sqfInt (207020468280225042432 : ℤ) = 33 := by
  rw [show (207020468280225042432 : ℤ) = (33 : ℤ) * (2504665152 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_33]
theorem sqfInt106_sixtysix_neg_207020468280225042432 : sqfInt (-207020468280225042432 : ℤ) = -33 := by
  rw [show (-207020468280225042432 : ℤ) = -(207020468280225042432 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_207020468280225042432]

theorem sqfInt106_sixtysix_828081873120900169728 : sqfInt (828081873120900169728 : ℤ) = 33 := by
  rw [show (828081873120900169728 : ℤ) = (33 : ℤ) * (5009330304 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_33]
theorem sqfInt106_sixtysix_neg_828081873120900169728 : sqfInt (-828081873120900169728 : ℤ) = -33 := by
  rw [show (-828081873120900169728 : ℤ) = -(828081873120900169728 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_828081873120900169728]

theorem sqfInt106_sixtysix_1109046799524365168868992763533482393744965848272116117405696 : sqfInt (1109046799524365168868992763533482393744965848272116117405696 : ℤ) = 66 := by
  rw [show (1109046799524365168868992763533482393744965848272116117405696 : ℤ) = (66 : ℤ) * (129629238163050258624287932416 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_66]
theorem sqfInt106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696 : sqfInt (-1109046799524365168868992763533482393744965848272116117405696 : ℤ) = -66 := by
  rw [show (-1109046799524365168868992763533482393744965848272116117405696 : ℤ) = -(1109046799524365168868992763533482393744965848272116117405696 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_1109046799524365168868992763533482393744965848272116117405696]

theorem sqfInt106_sixtysix_2218093599048730337737985527066964787489931696544232234811392 : sqfInt (2218093599048730337737985527066964787489931696544232234811392 : ℤ) = 33 := by
  rw [show (2218093599048730337737985527066964787489931696544232234811392 : ℤ) = (33 : ℤ) * (259258476326100517248575864832 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_sixtysix_base_33]
theorem sqfInt106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392 : sqfInt (-2218093599048730337737985527066964787489931696544232234811392 : ℤ) = -33 := by
  rw [show (-2218093599048730337737985527066964787489931696544232234811392 : ℤ) = -(2218093599048730337737985527066964787489931696544232234811392 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_sixtysix_2218093599048730337737985527066964787489931696544232234811392]

theorem disc106_sixtysix_66 : (quadDisc (sqfInt (66 : ℤ))).natAbs = 264 := by
  rw [sqfInt106_sixtysix_66]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_66 : (quadDisc (sqfInt (-66 : ℤ))).natAbs = 264 := by
  rw [sqfInt106_sixtysix_neg_66]; norm_num [quadDisc]

theorem disc106_sixtysix_132 : (quadDisc (sqfInt (132 : ℤ))).natAbs = 33 := by
  rw [sqfInt106_sixtysix_132]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_132 : (quadDisc (sqfInt (-132 : ℤ))).natAbs = 132 := by
  rw [sqfInt106_sixtysix_neg_132]; norm_num [quadDisc]

theorem disc106_sixtysix_528 : (quadDisc (sqfInt (528 : ℤ))).natAbs = 33 := by
  rw [sqfInt106_sixtysix_528]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_528 : (quadDisc (sqfInt (-528 : ℤ))).natAbs = 132 := by
  rw [sqfInt106_sixtysix_neg_528]; norm_num [quadDisc]

theorem disc106_sixtysix_135168 : (quadDisc (sqfInt (135168 : ℤ))).natAbs = 33 := by
  rw [sqfInt106_sixtysix_135168]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_135168 : (quadDisc (sqfInt (-135168 : ℤ))).natAbs = 132 := by
  rw [sqfInt106_sixtysix_neg_135168]; norm_num [quadDisc]

theorem disc106_sixtysix_287496 : (quadDisc (sqfInt (287496 : ℤ))).natAbs = 264 := by
  rw [sqfInt106_sixtysix_287496]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_287496 : (quadDisc (sqfInt (-287496 : ℤ))).natAbs = 264 := by
  rw [sqfInt106_sixtysix_neg_287496]; norm_num [quadDisc]

theorem disc106_sixtysix_574992 : (quadDisc (sqfInt (574992 : ℤ))).natAbs = 33 := by
  rw [sqfInt106_sixtysix_574992]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_574992 : (quadDisc (sqfInt (-574992 : ℤ))).natAbs = 132 := by
  rw [sqfInt106_sixtysix_neg_574992]; norm_num [quadDisc]

theorem disc106_sixtysix_588791808 : (quadDisc (sqfInt (588791808 : ℤ))).natAbs = 33 := by
  rw [sqfInt106_sixtysix_588791808]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_588791808 : (quadDisc (sqfInt (-588791808 : ℤ))).natAbs = 132 := by
  rw [sqfInt106_sixtysix_neg_588791808]; norm_num [quadDisc]

theorem disc106_sixtysix_566935683072 : (quadDisc (sqfInt (566935683072 : ℤ))).natAbs = 33 := by
  rw [sqfInt106_sixtysix_566935683072]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_566935683072 : (quadDisc (sqfInt (-566935683072 : ℤ))).natAbs = 132 := by
  rw [sqfInt106_sixtysix_neg_566935683072]; norm_num [quadDisc]

theorem disc106_sixtysix_103510234140112521216 : (quadDisc (sqfInt (103510234140112521216 : ℤ))).natAbs = 264 := by
  rw [sqfInt106_sixtysix_103510234140112521216]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_103510234140112521216 : (quadDisc (sqfInt (-103510234140112521216 : ℤ))).natAbs = 264 := by
  rw [sqfInt106_sixtysix_neg_103510234140112521216]; norm_num [quadDisc]

theorem disc106_sixtysix_207020468280225042432 : (quadDisc (sqfInt (207020468280225042432 : ℤ))).natAbs = 33 := by
  rw [sqfInt106_sixtysix_207020468280225042432]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_207020468280225042432 : (quadDisc (sqfInt (-207020468280225042432 : ℤ))).natAbs = 132 := by
  rw [sqfInt106_sixtysix_neg_207020468280225042432]; norm_num [quadDisc]

theorem disc106_sixtysix_828081873120900169728 : (quadDisc (sqfInt (828081873120900169728 : ℤ))).natAbs = 33 := by
  rw [sqfInt106_sixtysix_828081873120900169728]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_828081873120900169728 : (quadDisc (sqfInt (-828081873120900169728 : ℤ))).natAbs = 132 := by
  rw [sqfInt106_sixtysix_neg_828081873120900169728]; norm_num [quadDisc]

theorem disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696 : (quadDisc (sqfInt (1109046799524365168868992763533482393744965848272116117405696 : ℤ))).natAbs = 264 := by
  rw [sqfInt106_sixtysix_1109046799524365168868992763533482393744965848272116117405696]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696 : (quadDisc (sqfInt (-1109046799524365168868992763533482393744965848272116117405696 : ℤ))).natAbs = 264 := by
  rw [sqfInt106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696]; norm_num [quadDisc]

theorem disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392 : (quadDisc (sqfInt (2218093599048730337737985527066964787489931696544232234811392 : ℤ))).natAbs = 33 := by
  rw [sqfInt106_sixtysix_2218093599048730337737985527066964787489931696544232234811392]; norm_num [quadDisc]
theorem disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392 : (quadDisc (sqfInt (-2218093599048730337737985527066964787489931696544232234811392 : ℤ))).natAbs = 132 := by
  rw [sqfInt106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392]; norm_num [quadDisc]

theorem not_quarticArith106_sixtysix (l : ℕ) : ¬ quarticArith l (66 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_sixtysix_self] at h <;> norm_num at h

theorem not_quarticArith106_sixtysix_four (l : ℕ) : ¬ quarticArith l (264 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_sixtysix_four] at h <;> norm_num at h

theorem factorization106_sixtysix_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization106_sixtysix_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization106_sixtysix_11 : (11 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization106_sixtysix_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization106_sixtysix_22 : (22 : ℕ).factorization 2 = 1 := by
  rw [show (22 : ℕ) = 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem factorization106_sixtysix_33 : (33 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization106_sixtysix_44 : (44 : ℕ).factorization 2 = 2 := by
  rw [show (44 : ℕ) = 2 ^ 2 * 11 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 11) by norm_num)]

theorem factorization106_sixtysix_66 : (66 : ℕ).factorization 2 = 1 := by
  rw [show (66 : ℕ) = 2 * 33 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 33) by norm_num)]

theorem factorization106_sixtysix_132 : (132 : ℕ).factorization 2 = 2 := by
  rw [show (132 : ℕ) = 2 ^ 2 * 33 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 33) by norm_num)]

theorem multiplicity106_sixtysix_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization106_sixtysix_6

theorem multiplicity106_sixtysix_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization106_sixtysix_12

theorem multiplicity106_sixtysix_22 : multiplicity 2 (22 : ℕ) = 1 := by
  rw [← Nat.factorization_def 22 Nat.prime_two]; exact factorization106_sixtysix_22

theorem multiplicity106_sixtysix_44 : multiplicity 2 (44 : ℕ) = 2 := by
  rw [← Nat.factorization_def 44 Nat.prime_two]; exact factorization106_sixtysix_44

theorem multiplicity106_sixtysix_66 : multiplicity 2 (66 : ℕ) = 1 := by
  rw [← Nat.factorization_def 66 Nat.prime_two]; exact factorization106_sixtysix_66

theorem multiplicity106_sixtysix_132 : multiplicity 2 (132 : ℕ) = 2 := by
  rw [← Nat.factorization_def 132 Nat.prime_two]; exact factorization106_sixtysix_132

theorem oddPart106_sixtysix_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization106_sixtysix_3]; norm_num
theorem oddPart106_sixtysix_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization106_sixtysix_6]; norm_num
theorem oddPart106_sixtysix_11 : oddPartN 11 = 11 := by
  unfold oddPartN; rw [factorization106_sixtysix_11]; norm_num
theorem oddPart106_sixtysix_22 : oddPartN 22 = 11 := by
  unfold oddPartN; rw [factorization106_sixtysix_22]; norm_num
theorem oddPart106_sixtysix_33 : oddPartN 33 = 33 := by
  unfold oddPartN; rw [factorization106_sixtysix_33]; norm_num
theorem oddPart106_sixtysix_66 : oddPartN 66 = 33 := by
  unfold oddPartN; rw [factorization106_sixtysix_66]; norm_num
theorem totient106_sixtysix_6 : (6 : ℕ).totient = 2 := by decide
theorem totient106_sixtysix_12 : (12 : ℕ).totient = 4 := by decide
theorem totient106_sixtysix_22 : (22 : ℕ).totient = 10 := by decide
theorem totient106_sixtysix_44 : (44 : ℕ).totient = 20 := by decide
theorem totient106_sixtysix_66 : (66 : ℕ).totient = 20 := by decide
theorem totient106_sixtysix_132 : (132 : ℕ).totient = 40 := by decide

theorem d2arith_sixtysix_1_1 : d2arith 1 1 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_1_2 : d2arith 1 2 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_1_3 : d2arith 1 3 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_1_6 : d2arith 1 6 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_1_11 : d2arith 1 11 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_1_22 : d2arith 1 22 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_1_33 : d2arith 1 33 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_1_66 : d2arith 1 66 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_2_1 : d2arith 2 1 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_2_2 : d2arith 2 2 66 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_2_3 : d2arith 2 3 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_2_6 : d2arith 2 6 66 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_2_11 : d2arith 2 11 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_2_22 : d2arith 2 22 66 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_2_33 : d2arith 2 33 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_2_66 : d2arith 2 66 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_3_1 : d2arith 3 1 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_3_2 : d2arith 3 2 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_3_3 : d2arith 3 3 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_3_6 : d2arith 3 6 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_3_11 : d2arith 3 11 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_3_22 : d2arith 3 22 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_3_33 : d2arith 3 33 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_3_66 : d2arith 3 66 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_6_1 : d2arith 6 1 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_6_2 : d2arith 6 2 66 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_6_3 : d2arith 6 3 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_6_6 : d2arith 6 6 66 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_6_11 : d2arith 6 11 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_6_22 : d2arith 6 22 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_6_33 : d2arith 6 33 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_6_66 : d2arith 6 66 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_11_1 : d2arith 11 1 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_11_2 : d2arith 11 2 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_11_3 : d2arith 11 3 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_11_6 : d2arith 11 6 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_11_11 : d2arith 11 11 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_11_22 : d2arith 11 22 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_11_33 : d2arith 11 33 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_11_66 : d2arith 11 66 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_22_1 : d2arith 22 1 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_22_2 : d2arith 22 2 66 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_22_3 : d2arith 22 3 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_22_6 : d2arith 22 6 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_22_11 : d2arith 22 11 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_22_22 : d2arith 22 22 66 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_22_33 : d2arith 22 33 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_22_66 : d2arith 22 66 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_33_1 : d2arith 33 1 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_33_2 : d2arith 33 2 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_33_3 : d2arith 33 3 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_33_6 : d2arith 33 6 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_33_11 : d2arith 33 11 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_33_22 : d2arith 33 22 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_33_33 : d2arith 33 33 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_33_66 : d2arith 33 66 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_66_1 : d2arith 66 1 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_66_2 : d2arith 66 2 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_66_3 : d2arith 66 3 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_66_6 : d2arith 66 6 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_66_11 : d2arith 66 11 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_66_22 : d2arith 66 22 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_66_33 : d2arith 66 33 66 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_sixtysix_66_66 : d2arith 66 66 66 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_sixtysix_66, disc106_sixtysix_132, disc106_sixtysix_528, disc106_sixtysix_135168, disc106_sixtysix_287496, disc106_sixtysix_574992, disc106_sixtysix_588791808, disc106_sixtysix_566935683072, disc106_sixtysix_103510234140112521216, disc106_sixtysix_207020468280225042432, disc106_sixtysix_828081873120900169728, disc106_sixtysix_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_2218093599048730337737985527066964787489931696544232234811392, disc106_sixtysix_neg_66, disc106_sixtysix_neg_132, disc106_sixtysix_neg_528, disc106_sixtysix_neg_135168, disc106_sixtysix_neg_287496, disc106_sixtysix_neg_574992, disc106_sixtysix_neg_588791808, disc106_sixtysix_neg_566935683072, disc106_sixtysix_neg_103510234140112521216, disc106_sixtysix_neg_207020468280225042432, disc106_sixtysix_neg_828081873120900169728, disc106_sixtysix_neg_1109046799524365168868992763533482393744965848272116117405696, disc106_sixtysix_neg_2218093599048730337737985527066964787489931696544232234811392, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_sixtysix_6, multiplicity106_sixtysix_12, multiplicity106_sixtysix_22, multiplicity106_sixtysix_44, multiplicity106_sixtysix_66, multiplicity106_sixtysix_132, not_quarticArith106_sixtysix, not_quarticArith106_sixtysix_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_sixtysix_1_1 : arithC 66 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_1_2 : arithC 66 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_1_3 : arithC 66 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_1_3, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_1_6 : arithC 66 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_1_6, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_1_11 : arithC 66 1 11 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_1_11, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_1_22 : arithC 66 1 22 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_1_22, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_1_33 : arithC 66 1 33 = 1 / 1320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_1_33, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_1_66 : arithC 66 1 66 = 1 / 5280 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_1_66, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_2_1 : arithC 66 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_2_2 : arithC 66 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_2_3 : arithC 66 2 3 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_2_3, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_2_6 : arithC 66 2 6 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_2_6, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_2_11 : arithC 66 2 11 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_2_11, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_2_22 : arithC 66 2 22 = 1 / 1760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_2_22, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_2_33 : arithC 66 2 33 = 1 / 2640 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_2_33, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_2_66 : arithC 66 2 66 = 1 / 5280 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_2_66, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_3_1 : arithC 66 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_3_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_3_2 : arithC 66 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_3_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_3_3 : arithC 66 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_3_3, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_3_6 : arithC 66 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_3_6, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_3_11 : arithC 66 3 11 = 1 / 1320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_3_11, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_3_22 : arithC 66 3 22 = 1 / 5280 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_3_22, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_3_33 : arithC 66 3 33 = 1 / 3960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_3_33, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_3_66 : arithC 66 3 66 = 1 / 15840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_3_66, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_6_1 : arithC 66 6 1 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_6_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_6_2 : arithC 66 6 2 = 1 / 96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_6_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_6_3 : arithC 66 6 3 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_6_3, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_6_6 : arithC 66 6 6 = 1 / 288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_6_6, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_6_11 : arithC 66 6 11 = 1 / 2640 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_6_11, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_6_22 : arithC 66 6 22 = 1 / 5280 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_6_22, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_6_33 : arithC 66 6 33 = 1 / 7920 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_6_33, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_6_66 : arithC 66 6 66 = 1 / 15840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_6_66, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_11_1 : arithC 66 11 1 = 1 / 220 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_11_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_11_2 : arithC 66 11 2 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_11_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_11_3 : arithC 66 11 3 = 1 / 1320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_11_3, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_11_6 : arithC 66 11 6 = 1 / 5280 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_11_6, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_11_11 : arithC 66 11 11 = 1 / 2420 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_11_11, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_11_22 : arithC 66 11 22 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_11_22, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_11_33 : arithC 66 11 33 = 1 / 14520 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_11_33, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_11_66 : arithC 66 11 66 = 1 / 58080 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_11_66, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_22_1 : arithC 66 22 1 = 1 / 880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_22_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_22_2 : arithC 66 22 2 = 1 / 1760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_22_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_22_3 : arithC 66 22 3 = 1 / 2640 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_22_3, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_22_6 : arithC 66 22 6 = 1 / 5280 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_22_6, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_22_11 : arithC 66 22 11 = 1 / 9680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_22_11, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_22_22 : arithC 66 22 22 = 1 / 19360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_22_22, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_22_33 : arithC 66 22 33 = 1 / 29040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_22_33, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_22_66 : arithC 66 22 66 = 1 / 58080 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_22_66, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_33_1 : arithC 66 33 1 = 1 / 1320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_33_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_33_2 : arithC 66 33 2 = 1 / 5280 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_33_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_33_3 : arithC 66 33 3 = 1 / 3960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_33_3, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_33_6 : arithC 66 33 6 = 1 / 15840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_33_6, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_33_11 : arithC 66 33 11 = 1 / 14520 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_33_11, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_33_22 : arithC 66 33 22 = 1 / 58080 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_33_22, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_33_33 : arithC 66 33 33 = 1 / 43560 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_33_33, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_33_66 : arithC 66 33 66 = 1 / 174240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_33_66, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_66_1 : arithC 66 66 1 = 1 / 2640 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_66_1, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_66_2 : arithC 66 66 2 = 1 / 5280 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_66_2, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_66_3 : arithC 66 66 3 = 1 / 7920 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_66_3, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_66_6 : arithC 66 66 6 = 1 / 15840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_66_6, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_66_11 : arithC 66 66 11 = 1 / 29040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_66_11, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_66_22 : arithC 66 66 22 = 1 / 58080 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_66_22, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_66_33 : arithC 66 66 33 = 1 / 87120 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_66_33, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

theorem arithC_sixtysix_66_66 : arithC 66 66 66 = 1 / 174240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_sixtysix_66_66, oddPartN_one_val, oddPartN_two_val, oddPart106_sixtysix_3, oddPart106_sixtysix_6, oddPart106_sixtysix_11, oddPart106_sixtysix_22, oddPart106_sixtysix_33, oddPart106_sixtysix_66, totient_two_val, totient_four_val, totient106_sixtysix_6, totient106_sixtysix_12, totient106_sixtysix_22, totient106_sixtysix_44, totient106_sixtysix_66, totient106_sixtysix_132]

/-- The base alternating sum over `{2, 3, 11}` at `k = 66`: exact value `3859 / 17424`. -/
theorem deltaSumOver_sixtysix_two_3_11 : deltaSumOver 66 {2, 3, 11} = 3859 / 17424 := by
  have hpow : ({2, 3, 11} : Finset ℕ).powerset = {∅, {2}, {3}, {11}, {2, 3}, {2, 11}, {3, 11}, {2, 3, 11}} := by decide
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
  norm_num [arithC_sixtysix_1_1, arithC_sixtysix_1_2, arithC_sixtysix_1_3, arithC_sixtysix_1_6, arithC_sixtysix_1_11, arithC_sixtysix_1_22, arithC_sixtysix_1_33, arithC_sixtysix_1_66, arithC_sixtysix_2_1, arithC_sixtysix_2_2, arithC_sixtysix_2_3, arithC_sixtysix_2_6, arithC_sixtysix_2_11, arithC_sixtysix_2_22, arithC_sixtysix_2_33, arithC_sixtysix_2_66, arithC_sixtysix_3_1, arithC_sixtysix_3_2, arithC_sixtysix_3_3, arithC_sixtysix_3_6, arithC_sixtysix_3_11, arithC_sixtysix_3_22, arithC_sixtysix_3_33, arithC_sixtysix_3_66, arithC_sixtysix_6_1, arithC_sixtysix_6_2, arithC_sixtysix_6_3, arithC_sixtysix_6_6, arithC_sixtysix_6_11, arithC_sixtysix_6_22, arithC_sixtysix_6_33, arithC_sixtysix_6_66, arithC_sixtysix_11_1, arithC_sixtysix_11_2, arithC_sixtysix_11_3, arithC_sixtysix_11_6, arithC_sixtysix_11_11, arithC_sixtysix_11_22, arithC_sixtysix_11_33, arithC_sixtysix_11_66, arithC_sixtysix_22_1, arithC_sixtysix_22_2, arithC_sixtysix_22_3, arithC_sixtysix_22_6, arithC_sixtysix_22_11, arithC_sixtysix_22_22, arithC_sixtysix_22_33, arithC_sixtysix_22_66, arithC_sixtysix_33_1, arithC_sixtysix_33_2, arithC_sixtysix_33_3, arithC_sixtysix_33_6, arithC_sixtysix_33_11, arithC_sixtysix_33_22, arithC_sixtysix_33_33, arithC_sixtysix_33_66, arithC_sixtysix_66_1, arithC_sixtysix_66_2, arithC_sixtysix_66_3, arithC_sixtysix_66_6, arithC_sixtysix_66_11, arithC_sixtysix_66_22, arithC_sixtysix_66_33, arithC_sixtysix_66_66]

theorem primeSetUpTo_sixtysix_eq : primeSetUpTo 66 = insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))))))))))))) := by decide

/-- The base sum at `k = 66`, `yB = 66`: exact value `87617904319680925541874881600428960979623597432832473503739 / 473519624755899642264203623901484399491491990857999974400000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_sixtysix_primeSetUpTo_66 :
    deltaSumOver 66 (primeSetUpTo 66) = 87617904319680925541874881600428960979623597432832473503739 / 473519624755899642264203623901484399491491990857999974400000 := by
  have hP106_sixtysix_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtysix_61 : D2InvAtPrime (66 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtysix_59 : D2InvAtPrime (66 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtysix_53 : D2InvAtPrime (66 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))))))))) : Finset ℕ) := by decide
  have hD2106_sixtysix_47 : D2InvAtPrime (66 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))))))))) : Finset ℕ) := by decide
  have hD2106_sixtysix_43 : D2InvAtPrime (66 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))))))) : Finset ℕ) := by decide
  have hD2106_sixtysix_41 : D2InvAtPrime (66 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))))))) : Finset ℕ) := by decide
  have hD2106_sixtysix_37 : D2InvAtPrime (66 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))))) : Finset ℕ) := by decide
  have hD2106_sixtysix_31 : D2InvAtPrime (66 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))))) : Finset ℕ) := by decide
  have hD2106_sixtysix_29 : D2InvAtPrime (66 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11}))))) : Finset ℕ) := by decide
  have hD2106_sixtysix_23 : D2InvAtPrime (66 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 7 (insert 5 ({2, 3, 11})))) : Finset ℕ) := by decide
  have hD2106_sixtysix_19 : D2InvAtPrime (66 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_17 : ∀ q' ∈ (insert 13 (insert 7 (insert 5 ({2, 3, 11}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_17 : (17 : ℕ) ∉ (insert 13 (insert 7 (insert 5 ({2, 3, 11}))) : Finset ℕ) := by decide
  have hD2106_sixtysix_17 : D2InvAtPrime (66 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_13 : ∀ q' ∈ (insert 7 (insert 5 ({2, 3, 11})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_13 : (13 : ℕ) ∉ (insert 7 (insert 5 ({2, 3, 11})) : Finset ℕ) := by decide
  have hD2106_sixtysix_13 : D2InvAtPrime (66 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_7 : ∀ q' ∈ (insert 5 ({2, 3, 11}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_7 : (7 : ℕ) ∉ (insert 5 ({2, 3, 11}) : Finset ℕ) := by decide
  have hD2106_sixtysix_7 : D2InvAtPrime (66 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_sixtysix_5 : ∀ q' ∈ ({2, 3, 11} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm106_sixtysix_5 : (5 : ℕ) ∉ ({2, 3, 11} : Finset ℕ) := by decide
  have hD2106_sixtysix_5 : D2InvAtPrime (66 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_sixtysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm106_sixtysix_61 hP106_sixtysix_61 hD2106_sixtysix_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm106_sixtysix_59 hP106_sixtysix_59 hD2106_sixtysix_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm106_sixtysix_53 hP106_sixtysix_53 hD2106_sixtysix_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm106_sixtysix_47 hP106_sixtysix_47 hD2106_sixtysix_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm106_sixtysix_43 hP106_sixtysix_43 hD2106_sixtysix_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm106_sixtysix_41 hP106_sixtysix_41 hD2106_sixtysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm106_sixtysix_37 hP106_sixtysix_37 hD2106_sixtysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm106_sixtysix_31 hP106_sixtysix_31 hD2106_sixtysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm106_sixtysix_29 hP106_sixtysix_29 hD2106_sixtysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm106_sixtysix_23 hP106_sixtysix_23 hD2106_sixtysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm106_sixtysix_19 hP106_sixtysix_19 hD2106_sixtysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm106_sixtysix_17 hP106_sixtysix_17 hD2106_sixtysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm106_sixtysix_13 hP106_sixtysix_13 hD2106_sixtysix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm106_sixtysix_7 hP106_sixtysix_7 hD2106_sixtysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm106_sixtysix_5 hP106_sixtysix_5 hD2106_sixtysix_5, deltaSumOver_sixtysix_two_3_11]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 66`** (`yB = 66`, value `87617904319680925541874881600428960979623597432832473503739 / 473519624755899642264203623901484399491491990857999974400000 > 0`). -/
theorem deltaBasePosFour_sixtysix : DeltaBasePosFour (66 : ℤ) := by
  refine ⟨66, by norm_num, ?_⟩
  rw [deltaSumOver_sixtysix_primeSetUpTo_66]
  norm_num

/-- `padicValRat 3 (66 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_sixtysix : padicValRat 3 (66 : ℚ) = 1 := by
  have h11 : padicValRat 3 (11 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 11) by norm_num)]
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (66 : ℚ) = 2 * (3 * 11) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), h2, hrval, h11]
  norm_num

/-- **`HrAll 66` discharged** (witness prime `3`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_sixtysix : HrAll (66 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_sixtysix⟩

/-- **Master-route corollary at `k = 66`: `(A 66).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 66`, `AbcConjecture`, and `HTADFour 66`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_sixtysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (66 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (66 : ℤ)) :
    (A (66 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨33, by norm_num⟩ hrAll_sixtysix deltaBasePosFour_sixtysix hU habc hhtad
/-! ## k = 70 (witness prime 5, base primes {2, 5, 7}) -/
theorem squarefree106_seventy_nat_35 : Squarefree (35 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 35 := Nat.le_of_dvd (by norm_num) hx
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

theorem squarefree106_seventy_nat_70 : Squarefree (70 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 70 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt106_seventy_base_35 : sqfInt (35 : ℤ) = 35 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree106_seventy_nat_35)

theorem sqfInt106_seventy_base_70 : sqfInt (70 : ℤ) = 70 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree106_seventy_nat_70)

theorem sqfInt106_seventy_self : sqfInt (70 : ℤ) = 70 := sqfInt106_seventy_base_70

theorem sqfInt106_seventy_four : sqfInt (280 : ℤ) = 70 := by
  rw [show (280 : ℤ) = (70 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt106_seventy_self]

theorem sqfInt106_seventy_70 : sqfInt (70 : ℤ) = 70 := sqfInt106_seventy_base_70
theorem sqfInt106_seventy_neg_70 : sqfInt (-70 : ℤ) = -70 := by
  rw [show (-70 : ℤ) = -(70 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_70]

theorem sqfInt106_seventy_140 : sqfInt (140 : ℤ) = 35 := by
  rw [show (140 : ℤ) = (35 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_35]
theorem sqfInt106_seventy_neg_140 : sqfInt (-140 : ℤ) = -35 := by
  rw [show (-140 : ℤ) = -(140 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_140]

theorem sqfInt106_seventy_2240 : sqfInt (2240 : ℤ) = 35 := by
  rw [show (2240 : ℤ) = (35 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_35]
theorem sqfInt106_seventy_neg_2240 : sqfInt (-2240 : ℤ) = -35 := by
  rw [show (-2240 : ℤ) = -(2240 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_2240]

theorem sqfInt106_seventy_8960 : sqfInt (8960 : ℤ) = 35 := by
  rw [show (8960 : ℤ) = (35 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_35]
theorem sqfInt106_seventy_neg_8960 : sqfInt (-8960 : ℤ) = -35 := by
  rw [show (-8960 : ℤ) = -(8960 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_8960]

theorem sqfInt106_seventy_1680700000 : sqfInt (1680700000 : ℤ) = 70 := by
  rw [show (1680700000 : ℤ) = (70 : ℤ) * (4900 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_70]
theorem sqfInt106_seventy_neg_1680700000 : sqfInt (-1680700000 : ℤ) = -70 := by
  rw [show (-1680700000 : ℤ) = -(1680700000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_1680700000]

theorem sqfInt106_seventy_3361400000 : sqfInt (3361400000 : ℤ) = 35 := by
  rw [show (3361400000 : ℤ) = (35 : ℤ) * (9800 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_35]
theorem sqfInt106_seventy_neg_3361400000 : sqfInt (-3361400000 : ℤ) = -35 := by
  rw [show (-3361400000 : ℤ) = -(3361400000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_3361400000]

theorem sqfInt106_seventy_215129600000 : sqfInt (215129600000 : ℤ) = 35 := by
  rw [show (215129600000 : ℤ) = (35 : ℤ) * (78400 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_35]
theorem sqfInt106_seventy_neg_215129600000 : sqfInt (-215129600000 : ℤ) = -35 := by
  rw [show (-215129600000 : ℤ) = -(215129600000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_215129600000]

theorem sqfInt106_seventy_2405181685760 : sqfInt (2405181685760 : ℤ) = 35 := by
  rw [show (2405181685760 : ℤ) = (35 : ℤ) * (262144 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_35]
theorem sqfInt106_seventy_neg_2405181685760 : sqfInt (-2405181685760 : ℤ) = -35 := by
  rw [show (-2405181685760 : ℤ) = -(2405181685760 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_2405181685760]

theorem sqfInt106_seventy_8235430000000 : sqfInt (8235430000000 : ℤ) = 70 := by
  rw [show (8235430000000 : ℤ) = (70 : ℤ) * (343000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_70]
theorem sqfInt106_seventy_neg_8235430000000 : sqfInt (-8235430000000 : ℤ) = -70 := by
  rw [show (-8235430000000 : ℤ) = -(8235430000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_8235430000000]

theorem sqfInt106_seventy_16470860000000 : sqfInt (16470860000000 : ℤ) = 35 := by
  rw [show (16470860000000 : ℤ) = (35 : ℤ) * (686000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_35]
theorem sqfInt106_seventy_neg_16470860000000 : sqfInt (-16470860000000 : ℤ) = -35 := by
  rw [show (-16470860000000 : ℤ) = -(16470860000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_16470860000000]

theorem sqfInt106_seventy_263533760000000 : sqfInt (263533760000000 : ℤ) = 35 := by
  rw [show (263533760000000 : ℤ) = (35 : ℤ) * (2744000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_35]
theorem sqfInt106_seventy_neg_263533760000000 : sqfInt (-263533760000000 : ℤ) = -35 := by
  rw [show (-263533760000000 : ℤ) = -(263533760000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_263533760000000]

theorem sqfInt106_seventy_37881869226566478168271762594300000000000000000000000000000000000 : sqfInt (37881869226566478168271762594300000000000000000000000000000000000 : ℤ) = 70 := by
  rw [show (37881869226566478168271762594300000000000000000000000000000000000 : ℤ) = (70 : ℤ) * (23263051398720700000000000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_70]
theorem sqfInt106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000 : sqfInt (-37881869226566478168271762594300000000000000000000000000000000000 : ℤ) = -70 := by
  rw [show (-37881869226566478168271762594300000000000000000000000000000000000 : ℤ) = -(37881869226566478168271762594300000000000000000000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_37881869226566478168271762594300000000000000000000000000000000000]

theorem sqfInt106_seventy_75763738453132956336543525188600000000000000000000000000000000000 : sqfInt (75763738453132956336543525188600000000000000000000000000000000000 : ℤ) = 35 := by
  rw [show (75763738453132956336543525188600000000000000000000000000000000000 : ℤ) = (35 : ℤ) * (46526102797441400000000000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt106_seventy_base_35]
theorem sqfInt106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000 : sqfInt (-75763738453132956336543525188600000000000000000000000000000000000 : ℤ) = -35 := by
  rw [show (-75763738453132956336543525188600000000000000000000000000000000000 : ℤ) = -(75763738453132956336543525188600000000000000000000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt106_seventy_75763738453132956336543525188600000000000000000000000000000000000]

theorem disc106_seventy_70 : (quadDisc (sqfInt (70 : ℤ))).natAbs = 280 := by
  rw [sqfInt106_seventy_70]; norm_num [quadDisc]
theorem disc106_seventy_neg_70 : (quadDisc (sqfInt (-70 : ℤ))).natAbs = 280 := by
  rw [sqfInt106_seventy_neg_70]; norm_num [quadDisc]

theorem disc106_seventy_140 : (quadDisc (sqfInt (140 : ℤ))).natAbs = 140 := by
  rw [sqfInt106_seventy_140]; norm_num [quadDisc]
theorem disc106_seventy_neg_140 : (quadDisc (sqfInt (-140 : ℤ))).natAbs = 35 := by
  rw [sqfInt106_seventy_neg_140]; norm_num [quadDisc]

theorem disc106_seventy_2240 : (quadDisc (sqfInt (2240 : ℤ))).natAbs = 140 := by
  rw [sqfInt106_seventy_2240]; norm_num [quadDisc]
theorem disc106_seventy_neg_2240 : (quadDisc (sqfInt (-2240 : ℤ))).natAbs = 35 := by
  rw [sqfInt106_seventy_neg_2240]; norm_num [quadDisc]

theorem disc106_seventy_8960 : (quadDisc (sqfInt (8960 : ℤ))).natAbs = 140 := by
  rw [sqfInt106_seventy_8960]; norm_num [quadDisc]
theorem disc106_seventy_neg_8960 : (quadDisc (sqfInt (-8960 : ℤ))).natAbs = 35 := by
  rw [sqfInt106_seventy_neg_8960]; norm_num [quadDisc]

theorem disc106_seventy_1680700000 : (quadDisc (sqfInt (1680700000 : ℤ))).natAbs = 280 := by
  rw [sqfInt106_seventy_1680700000]; norm_num [quadDisc]
theorem disc106_seventy_neg_1680700000 : (quadDisc (sqfInt (-1680700000 : ℤ))).natAbs = 280 := by
  rw [sqfInt106_seventy_neg_1680700000]; norm_num [quadDisc]

theorem disc106_seventy_3361400000 : (quadDisc (sqfInt (3361400000 : ℤ))).natAbs = 140 := by
  rw [sqfInt106_seventy_3361400000]; norm_num [quadDisc]
theorem disc106_seventy_neg_3361400000 : (quadDisc (sqfInt (-3361400000 : ℤ))).natAbs = 35 := by
  rw [sqfInt106_seventy_neg_3361400000]; norm_num [quadDisc]

theorem disc106_seventy_215129600000 : (quadDisc (sqfInt (215129600000 : ℤ))).natAbs = 140 := by
  rw [sqfInt106_seventy_215129600000]; norm_num [quadDisc]
theorem disc106_seventy_neg_215129600000 : (quadDisc (sqfInt (-215129600000 : ℤ))).natAbs = 35 := by
  rw [sqfInt106_seventy_neg_215129600000]; norm_num [quadDisc]

theorem disc106_seventy_2405181685760 : (quadDisc (sqfInt (2405181685760 : ℤ))).natAbs = 140 := by
  rw [sqfInt106_seventy_2405181685760]; norm_num [quadDisc]
theorem disc106_seventy_neg_2405181685760 : (quadDisc (sqfInt (-2405181685760 : ℤ))).natAbs = 35 := by
  rw [sqfInt106_seventy_neg_2405181685760]; norm_num [quadDisc]

theorem disc106_seventy_8235430000000 : (quadDisc (sqfInt (8235430000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt106_seventy_8235430000000]; norm_num [quadDisc]
theorem disc106_seventy_neg_8235430000000 : (quadDisc (sqfInt (-8235430000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt106_seventy_neg_8235430000000]; norm_num [quadDisc]

theorem disc106_seventy_16470860000000 : (quadDisc (sqfInt (16470860000000 : ℤ))).natAbs = 140 := by
  rw [sqfInt106_seventy_16470860000000]; norm_num [quadDisc]
theorem disc106_seventy_neg_16470860000000 : (quadDisc (sqfInt (-16470860000000 : ℤ))).natAbs = 35 := by
  rw [sqfInt106_seventy_neg_16470860000000]; norm_num [quadDisc]

theorem disc106_seventy_263533760000000 : (quadDisc (sqfInt (263533760000000 : ℤ))).natAbs = 140 := by
  rw [sqfInt106_seventy_263533760000000]; norm_num [quadDisc]
theorem disc106_seventy_neg_263533760000000 : (quadDisc (sqfInt (-263533760000000 : ℤ))).natAbs = 35 := by
  rw [sqfInt106_seventy_neg_263533760000000]; norm_num [quadDisc]

theorem disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000 : (quadDisc (sqfInt (37881869226566478168271762594300000000000000000000000000000000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt106_seventy_37881869226566478168271762594300000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000 : (quadDisc (sqfInt (-37881869226566478168271762594300000000000000000000000000000000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000]; norm_num [quadDisc]

theorem disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000 : (quadDisc (sqfInt (75763738453132956336543525188600000000000000000000000000000000000 : ℤ))).natAbs = 140 := by
  rw [sqfInt106_seventy_75763738453132956336543525188600000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000 : (quadDisc (sqfInt (-75763738453132956336543525188600000000000000000000000000000000000 : ℤ))).natAbs = 35 := by
  rw [sqfInt106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000]; norm_num [quadDisc]

theorem not_quarticArith106_seventy (l : ℕ) : ¬ quarticArith l (70 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_seventy_self] at h <;> norm_num at h

theorem not_quarticArith106_seventy_four (l : ℕ) : ¬ quarticArith l (280 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt106_seventy_four] at h <;> norm_num at h

theorem factorization106_seventy_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization106_seventy_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization106_seventy_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization106_seventy_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization106_seventy_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization106_seventy_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem factorization106_seventy_35 : (35 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization106_seventy_70 : (70 : ℕ).factorization 2 = 1 := by
  rw [show (70 : ℕ) = 2 * 35 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 35) by norm_num)]

theorem factorization106_seventy_140 : (140 : ℕ).factorization 2 = 2 := by
  rw [show (140 : ℕ) = 2 ^ 2 * 35 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 35) by norm_num)]

theorem multiplicity106_seventy_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization106_seventy_10

theorem multiplicity106_seventy_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization106_seventy_14

theorem multiplicity106_seventy_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization106_seventy_20

theorem multiplicity106_seventy_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization106_seventy_28

theorem multiplicity106_seventy_70 : multiplicity 2 (70 : ℕ) = 1 := by
  rw [← Nat.factorization_def 70 Nat.prime_two]; exact factorization106_seventy_70

theorem multiplicity106_seventy_140 : multiplicity 2 (140 : ℕ) = 2 := by
  rw [← Nat.factorization_def 140 Nat.prime_two]; exact factorization106_seventy_140

theorem oddPart106_seventy_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization106_seventy_5]; norm_num
theorem oddPart106_seventy_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization106_seventy_7]; norm_num
theorem oddPart106_seventy_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization106_seventy_10]; norm_num
theorem oddPart106_seventy_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization106_seventy_14]; norm_num
theorem oddPart106_seventy_35 : oddPartN 35 = 35 := by
  unfold oddPartN; rw [factorization106_seventy_35]; norm_num
theorem oddPart106_seventy_70 : oddPartN 70 = 35 := by
  unfold oddPartN; rw [factorization106_seventy_70]; norm_num
theorem totient106_seventy_10 : (10 : ℕ).totient = 4 := by decide
theorem totient106_seventy_14 : (14 : ℕ).totient = 6 := by decide
theorem totient106_seventy_20 : (20 : ℕ).totient = 8 := by decide
theorem totient106_seventy_28 : (28 : ℕ).totient = 12 := by decide
theorem totient106_seventy_70 : (70 : ℕ).totient = 24 := by decide
theorem totient106_seventy_140 : (140 : ℕ).totient = 48 := by decide

theorem d2arith_seventy_1_1 : d2arith 1 1 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_1_2 : d2arith 1 2 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_1_5 : d2arith 1 5 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_1_7 : d2arith 1 7 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_1_10 : d2arith 1 10 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_1_14 : d2arith 1 14 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_1_35 : d2arith 1 35 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_1_70 : d2arith 1 70 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_2_1 : d2arith 2 1 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_2_2 : d2arith 2 2 70 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_2_5 : d2arith 2 5 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_2_7 : d2arith 2 7 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_2_10 : d2arith 2 10 70 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_2_14 : d2arith 2 14 70 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_2_35 : d2arith 2 35 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_2_70 : d2arith 2 70 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_5_1 : d2arith 5 1 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_5_2 : d2arith 5 2 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_5_5 : d2arith 5 5 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_5_7 : d2arith 5 7 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_5_10 : d2arith 5 10 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_5_14 : d2arith 5 14 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_5_35 : d2arith 5 35 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_5_70 : d2arith 5 70 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_7_1 : d2arith 7 1 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_7_2 : d2arith 7 2 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_7_5 : d2arith 7 5 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_7_7 : d2arith 7 7 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_7_10 : d2arith 7 10 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_7_14 : d2arith 7 14 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_7_35 : d2arith 7 35 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_7_70 : d2arith 7 70 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_10_1 : d2arith 10 1 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_10_2 : d2arith 10 2 70 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_10_5 : d2arith 10 5 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_10_7 : d2arith 10 7 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_10_10 : d2arith 10 10 70 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_10_14 : d2arith 10 14 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_10_35 : d2arith 10 35 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_10_70 : d2arith 10 70 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_14_1 : d2arith 14 1 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_14_2 : d2arith 14 2 70 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_14_5 : d2arith 14 5 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_14_7 : d2arith 14 7 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_14_10 : d2arith 14 10 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_14_14 : d2arith 14 14 70 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_14_35 : d2arith 14 35 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_14_70 : d2arith 14 70 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_35_1 : d2arith 35 1 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_35_2 : d2arith 35 2 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_35_5 : d2arith 35 5 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_35_7 : d2arith 35 7 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_35_10 : d2arith 35 10 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_35_14 : d2arith 35 14 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_35_35 : d2arith 35 35 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_35_70 : d2arith 35 70 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_70_1 : d2arith 70 1 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_70_2 : d2arith 70 2 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_70_5 : d2arith 70 5 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_70_7 : d2arith 70 7 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_70_10 : d2arith 70 10 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_70_14 : d2arith 70 14 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_70_35 : d2arith 70 35 70 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem d2arith_seventy_70_70 : d2arith 70 70 70 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc106_seventy_70, disc106_seventy_140, disc106_seventy_2240, disc106_seventy_8960, disc106_seventy_1680700000, disc106_seventy_3361400000, disc106_seventy_215129600000, disc106_seventy_2405181685760, disc106_seventy_8235430000000, disc106_seventy_16470860000000, disc106_seventy_263533760000000, disc106_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc106_seventy_neg_70, disc106_seventy_neg_140, disc106_seventy_neg_2240, disc106_seventy_neg_8960, disc106_seventy_neg_1680700000, disc106_seventy_neg_3361400000, disc106_seventy_neg_215129600000, disc106_seventy_neg_2405181685760, disc106_seventy_neg_8235430000000, disc106_seventy_neg_16470860000000, disc106_seventy_neg_263533760000000, disc106_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc106_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity106_seventy_10, multiplicity106_seventy_14, multiplicity106_seventy_20, multiplicity106_seventy_28, multiplicity106_seventy_70, multiplicity106_seventy_140, not_quarticArith106_seventy, not_quarticArith106_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_seventy_1_1 : arithC 70 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_1_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_1_2 : arithC 70 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_1_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_1_5 : arithC 70 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_1_5, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_1_7 : arithC 70 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_1_7, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_1_10 : arithC 70 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_1_10, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_1_14 : arithC 70 1 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_1_14, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_1_35 : arithC 70 1 35 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_1_35, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_1_70 : arithC 70 1 70 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_1_70, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_2_1 : arithC 70 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_2_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_2_2 : arithC 70 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_2_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_2_5 : arithC 70 2 5 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_2_5, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_2_7 : arithC 70 2 7 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_2_7, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_2_10 : arithC 70 2 10 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_2_10, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_2_14 : arithC 70 2 14 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_2_14, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_2_35 : arithC 70 2 35 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_2_35, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_2_70 : arithC 70 2 70 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_2_70, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_5_1 : arithC 70 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_5_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_5_2 : arithC 70 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_5_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_5_5 : arithC 70 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_5_5, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_5_7 : arithC 70 5 7 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_5_7, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_5_10 : arithC 70 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_5_10, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_5_14 : arithC 70 5 14 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_5_14, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_5_35 : arithC 70 5 35 = 1 / 8400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_5_35, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_5_70 : arithC 70 5 70 = 1 / 33600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_5_70, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_7_1 : arithC 70 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_7_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_7_2 : arithC 70 7 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_7_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_7_5 : arithC 70 7 5 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_7_5, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_7_7 : arithC 70 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_7_7, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_7_10 : arithC 70 7 10 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_7_10, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_7_14 : arithC 70 7 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_7_14, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_7_35 : arithC 70 7 35 = 1 / 11760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_7_35, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_7_70 : arithC 70 7 70 = 1 / 47040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_7_70, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_10_1 : arithC 70 10 1 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_10_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_10_2 : arithC 70 10 2 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_10_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_10_5 : arithC 70 10 5 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_10_5, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_10_7 : arithC 70 10 7 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_10_7, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_10_10 : arithC 70 10 10 = 1 / 1600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_10_10, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_10_14 : arithC 70 10 14 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_10_14, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_10_35 : arithC 70 10 35 = 1 / 16800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_10_35, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_10_70 : arithC 70 10 70 = 1 / 33600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_10_70, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_14_1 : arithC 70 14 1 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_14_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_14_2 : arithC 70 14 2 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_14_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_14_5 : arithC 70 14 5 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_14_5, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_14_7 : arithC 70 14 7 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_14_7, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_14_10 : arithC 70 14 10 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_14_10, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_14_14 : arithC 70 14 14 = 1 / 4704 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_14_14, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_14_35 : arithC 70 14 35 = 1 / 23520 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_14_35, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_14_70 : arithC 70 14 70 = 1 / 47040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_14_70, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_35_1 : arithC 70 35 1 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_35_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_35_2 : arithC 70 35 2 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_35_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_35_5 : arithC 70 35 5 = 1 / 8400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_35_5, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_35_7 : arithC 70 35 7 = 1 / 11760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_35_7, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_35_10 : arithC 70 35 10 = 1 / 33600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_35_10, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_35_14 : arithC 70 35 14 = 1 / 47040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_35_14, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_35_35 : arithC 70 35 35 = 1 / 58800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_35_35, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_35_70 : arithC 70 35 70 = 1 / 235200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_35_70, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_70_1 : arithC 70 70 1 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_70_1, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_70_2 : arithC 70 70 2 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_70_2, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_70_5 : arithC 70 70 5 = 1 / 16800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_70_5, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_70_7 : arithC 70 70 7 = 1 / 23520 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_70_7, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_70_10 : arithC 70 70 10 = 1 / 33600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_70_10, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_70_14 : arithC 70 70 14 = 1 / 47040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_70_14, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_70_35 : arithC 70 70 35 = 1 / 117600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_70_35, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

theorem arithC_seventy_70_70 : arithC 70 70 70 = 1 / 235200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_seventy_70_70, oddPartN_one_val, oddPartN_two_val, oddPart106_seventy_5, oddPart106_seventy_7, oddPart106_seventy_10, oddPart106_seventy_14, oddPart106_seventy_35, oddPart106_seventy_70, totient_two_val, totient_four_val, totient106_seventy_10, totient106_seventy_14, totient106_seventy_20, totient106_seventy_28, totient106_seventy_70, totient106_seventy_140]

/-- The base alternating sum over `{2, 5, 7}` at `k = 70`: exact value `63869 / 235200`. -/
theorem deltaSumOver_seventy_two_5_7 : deltaSumOver 70 {2, 5, 7} = 63869 / 235200 := by
  have hpow : ({2, 5, 7} : Finset ℕ).powerset = {∅, {2}, {5}, {7}, {2, 5}, {2, 7}, {5, 7}, {2, 5, 7}} := by decide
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
  norm_num [arithC_seventy_1_1, arithC_seventy_1_2, arithC_seventy_1_5, arithC_seventy_1_7, arithC_seventy_1_10, arithC_seventy_1_14, arithC_seventy_1_35, arithC_seventy_1_70, arithC_seventy_2_1, arithC_seventy_2_2, arithC_seventy_2_5, arithC_seventy_2_7, arithC_seventy_2_10, arithC_seventy_2_14, arithC_seventy_2_35, arithC_seventy_2_70, arithC_seventy_5_1, arithC_seventy_5_2, arithC_seventy_5_5, arithC_seventy_5_7, arithC_seventy_5_10, arithC_seventy_5_14, arithC_seventy_5_35, arithC_seventy_5_70, arithC_seventy_7_1, arithC_seventy_7_2, arithC_seventy_7_5, arithC_seventy_7_7, arithC_seventy_7_10, arithC_seventy_7_14, arithC_seventy_7_35, arithC_seventy_7_70, arithC_seventy_10_1, arithC_seventy_10_2, arithC_seventy_10_5, arithC_seventy_10_7, arithC_seventy_10_10, arithC_seventy_10_14, arithC_seventy_10_35, arithC_seventy_10_70, arithC_seventy_14_1, arithC_seventy_14_2, arithC_seventy_14_5, arithC_seventy_14_7, arithC_seventy_14_10, arithC_seventy_14_14, arithC_seventy_14_35, arithC_seventy_14_70, arithC_seventy_35_1, arithC_seventy_35_2, arithC_seventy_35_5, arithC_seventy_35_7, arithC_seventy_35_10, arithC_seventy_35_14, arithC_seventy_35_35, arithC_seventy_35_70, arithC_seventy_70_1, arithC_seventy_70_2, arithC_seventy_70_5, arithC_seventy_70_7, arithC_seventy_70_10, arithC_seventy_70_14, arithC_seventy_70_35, arithC_seventy_70_70]

theorem primeSetUpTo_seventy_eq : primeSetUpTo 70 = insert 67 (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))))))))))))) := by decide

/-- The base sum at `k = 70`, `yB = 70`: exact value `2090658222803564990667741082315457541394540660791410650281019 / 11298748251292408803053211797548189949417725487468249088000000 > 0` (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_seventy_primeSetUpTo_70 :
    deltaSumOver 70 (primeSetUpTo 70) = 2090658222803564990667741082315457541394540660791410650281019 / 11298748251292408803053211797548189949417725487468249088000000 := by
  have hP106_seventy_67 : ∀ q' ∈ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_67 : (67 : ℕ) ∉ (insert 61 (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventy_67 : D2InvAtPrime (70 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_61 : ∀ q' ∈ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_61 : (61 : ℕ) ∉ (insert 59 (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventy_61 : D2InvAtPrime (70 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_59 : ∀ q' ∈ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_59 : (59 : ℕ) ∉ (insert 53 (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))))))))))) : Finset ℕ) := by decide
  have hD2106_seventy_59 : D2InvAtPrime (70 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_53 : ∀ q' ∈ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_53 : (53 : ℕ) ∉ (insert 47 (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))))))))) : Finset ℕ) := by decide
  have hD2106_seventy_53 : D2InvAtPrime (70 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_47 : ∀ q' ∈ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_47 : (47 : ℕ) ∉ (insert 43 (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))))))))) : Finset ℕ) := by decide
  have hD2106_seventy_47 : D2InvAtPrime (70 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_43 : ∀ q' ∈ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_43 : (43 : ℕ) ∉ (insert 41 (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))))))) : Finset ℕ) := by decide
  have hD2106_seventy_43 : D2InvAtPrime (70 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_41 : ∀ q' ∈ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_41 : (41 : ℕ) ∉ (insert 37 (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))))))) : Finset ℕ) := by decide
  have hD2106_seventy_41 : D2InvAtPrime (70 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_37 : ∀ q' ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_37 : (37 : ℕ) ∉ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))))) : Finset ℕ) := by decide
  have hD2106_seventy_37 : D2InvAtPrime (70 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_31 : ∀ q' ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))))) : Finset ℕ) := by decide
  have hD2106_seventy_31 : D2InvAtPrime (70 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_29 : ∀ q' ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))))) : Finset ℕ) := by decide
  have hD2106_seventy_29 : D2InvAtPrime (70 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_23 : ∀ q' ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7}))))) : Finset ℕ) := by decide
  have hD2106_seventy_23 : D2InvAtPrime (70 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_19 : ∀ q' ∈ (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 3 ({2, 5, 7})))) : Finset ℕ) := by decide
  have hD2106_seventy_19 : D2InvAtPrime (70 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_17 : ∀ q' ∈ (insert 13 (insert 11 (insert 3 ({2, 5, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 3 ({2, 5, 7}))) : Finset ℕ) := by decide
  have hD2106_seventy_17 : D2InvAtPrime (70 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_13 : ∀ q' ∈ (insert 11 (insert 3 ({2, 5, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_13 : (13 : ℕ) ∉ (insert 11 (insert 3 ({2, 5, 7})) : Finset ℕ) := by decide
  have hD2106_seventy_13 : D2InvAtPrime (70 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_11 : ∀ q' ∈ (insert 3 ({2, 5, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_11 : (11 : ℕ) ∉ (insert 3 ({2, 5, 7}) : Finset ℕ) := by decide
  have hD2106_seventy_11 : D2InvAtPrime (70 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP106_seventy_3 : ∀ q' ∈ ({2, 5, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm106_seventy_3 : (3 : ℕ) ∉ ({2, 5, 7} : Finset ℕ) := by decide
  have hD2106_seventy_3 : D2InvAtPrime (70 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_seventy_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm106_seventy_67 hP106_seventy_67 hD2106_seventy_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm106_seventy_61 hP106_seventy_61 hD2106_seventy_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm106_seventy_59 hP106_seventy_59 hD2106_seventy_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm106_seventy_53 hP106_seventy_53 hD2106_seventy_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm106_seventy_47 hP106_seventy_47 hD2106_seventy_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm106_seventy_43 hP106_seventy_43 hD2106_seventy_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm106_seventy_41 hP106_seventy_41 hD2106_seventy_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm106_seventy_37 hP106_seventy_37 hD2106_seventy_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm106_seventy_31 hP106_seventy_31 hD2106_seventy_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm106_seventy_29 hP106_seventy_29 hD2106_seventy_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm106_seventy_23 hP106_seventy_23 hD2106_seventy_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm106_seventy_19 hP106_seventy_19 hD2106_seventy_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm106_seventy_17 hP106_seventy_17 hD2106_seventy_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm106_seventy_13 hP106_seventy_13 hD2106_seventy_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm106_seventy_11 hP106_seventy_11 hD2106_seventy_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm106_seventy_3 hP106_seventy_3 hD2106_seventy_3, deltaSumOver_seventy_two_5_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 70`** (`yB = 70`, value `2090658222803564990667741082315457541394540660791410650281019 / 11298748251292408803053211797548189949417725487468249088000000 > 0`). -/
theorem deltaBasePosFour_seventy : DeltaBasePosFour (70 : ℤ) := by
  refine ⟨70, by norm_num, ?_⟩
  rw [deltaSumOver_seventy_primeSetUpTo_70]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 5 (70 : ℚ) = 1`, witness prime `5` for `HrAll`. -/
theorem padicValRat_5_seventy : padicValRat 5 (70 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h7 : padicValRat 5 (7 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 7) by norm_num)]
  have h2 : padicValRat 5 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 2) by norm_num)]
  have hrval : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  rw [show (70 : ℚ) = 2 * (5 * 7) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), h2, hrval, h7]
  norm_num

/-- **`HrAll 70` discharged** (witness prime `5`, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_seventy : HrAll (70 : ℤ) :=
  HrAll_of_val_mem ⟨5, by norm_num, by norm_num, Or.inl padicValRat_5_seventy⟩

/-- **Master-route corollary at `k = 70`: `(A 70).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 70`, `AbcConjecture`, and `HTADFour 70`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_seventy_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (70 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (70 : ℤ)) :
    (A (70 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨35, by norm_num⟩ hrAll_seventy deltaBasePosFour_seventy hU habc hhtad

end ProofGen.Erdos479
