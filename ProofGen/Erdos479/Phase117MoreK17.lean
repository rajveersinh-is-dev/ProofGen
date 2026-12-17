module

public import ProofGen.Erdos479.Phase116MoreK16
public import ProofGen.Erdos479.Phase100MasterReduction

/-!
# Erdős Problem 479: Phase 117 — Master corollaries at `k = 188, 192, 194, 190, -70, 196`

This file extends the Phase 116 master corollaries by exact replication of the
Phase 102-116 template (Phase 75/82 finite-check machinery, Phase 73 `d2arith`,
Phase 76/82 `sqfInt`/`quadDisc` values).  For each `k` it discharges
unconditionally `HrAll k` via an odd prime witness `r₀` with
`padicValRat r₀ (k : ℚ) ∈ {1, 2}` (Phase 82's `HrAll_of_val_mem`), and
`DeltaBasePosFour k` at `yB = k.natAbs`, with the exact rational values of
`deltaSumOver k (primeSetUpTo yB)` recorded below: primes `∤ k` are factored
out by Phase 75's `deltaSumOver_insert_prime` (with `d2InvAtPrime_of_not_dvd`),
leaving the base alternating sum over `{2} ∪ {odd p ∣ k}`, whose `arithC` terms
are evaluated from the `d2arith` values.  The `sqfInt k` values are
(`188 → 47`, `192 → 3`, `194 → 194`, `190 → 190`, `-70 → -70`, `196 → 1`).  For `k = 196` (`sqfInt 196 = 1`) the taken
quartic branch of Phase 108/112 is replicated, with per-lcm
`quarticArith`/`not_quarticArith` lemmas at the lcm values of the base pairs.
Other `sqfInt k ∉ {±1}` here.
The exact base sums are `188 → 126971 / 406456` over `{2, 47}`, `192 → 5 / 18` over `{2, 3}`, `194 → 1128887 / 3613056` over `{2, 97}`, `190 → 1469711 / 5198400` over `{2, 5, 19}`, `-70 → 63869 / 235200` over `{2, 5, 7}`, `196 → 29 / 49` over `{2, 7}`; each resulting full
`deltaSumOver k (primeSetUpTo k.natAbs)` value is recorded in its theorem.

Slug note: Phase 116 already uses the flat slug `hundredeightyeight` for
`k = 178`, so the `k = 188` block below uses the disambiguated flat slug
`hundredeightyeight188` (instead of a duplicate `hundredeightyeight`) to
avoid duplicate declarations in the shared namespace; all other slugs are
as specified for this phase.

The `d2arith`/`arithC` numeral values below were cross-checked against a Python
mirror of the Phase 73/75 definitions before generation; the mirror reproduces
the known base sums exactly (`k = 12 → 5/18`, `k = 60 → 289/1440` over `{2, 3, 5}`,
`k = 180 → 533/2880` over `{2, 3, 5}`, `k = 182 → 1406945/4769856` over `{2, 7, 13}`,
`k = 178 → 871133/2788192` over `{2, 89}`, and the other Phase 115/116 base sums),
and the `padicValRat` valuations and `sqfInt` values were verified by direct
factorization (witnesses `188`: `47` valuation `1`, `192`: `3` valuation `1`, `194`: `97` valuation `1`, `190`: `5` valuation `1`, `-70`: `7` valuation `1`, `196`: `7` valuation `2`).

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
/-! ## k = 188 (witness prime 47, base primes {2, 47}) -/

theorem squarefree117_hundredeightyeight188_nat_94 : Squarefree (94 : ℕ) := by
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

theorem sqfInt117_hundredeightyeight188_base_47 : sqfInt (47 : ℤ) = 47 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 47).squarefree)
theorem sqfInt117_hundredeightyeight188_base_94 : sqfInt (94 : ℤ) = 94 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree117_hundredeightyeight188_nat_94)
theorem sqfInt117_hundredeightyeight188_self : sqfInt (188 : ℤ) = 47 := by
  rw [show (188 : ℤ) = (47 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredeightyeight188_base_47]
theorem sqfInt117_hundredeightyeight188_four : sqfInt (752 : ℤ) = 47 := by
  rw [show (752 : ℤ) = (188 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt117_hundredeightyeight188_self]
theorem sqfInt117_hundredeightyeight188_188 : sqfInt (188 : ℤ) = 47 := by
  rw [show (188 : ℤ) = (47 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredeightyeight188_base_47]
theorem sqfInt117_hundredeightyeight188_neg_188 : sqfInt (-188 : ℤ) = -47 := by
  rw [show (-188 : ℤ) = -(188 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredeightyeight188_188]
theorem sqfInt117_hundredeightyeight188_376 : sqfInt (376 : ℤ) = 94 := by
  rw [show (376 : ℤ) = (94 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredeightyeight188_base_94]
theorem sqfInt117_hundredeightyeight188_neg_376 : sqfInt (-376 : ℤ) = -94 := by
  rw [show (-376 : ℤ) = -(376 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredeightyeight188_376]
theorem sqfInt117_hundredeightyeight188_26458647810801664 : sqfInt (26458647810801664 : ℤ) = 94 := by
  rw [show (26458647810801664 : ℤ) = (94 : ℤ) * (16777216 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredeightyeight188_base_94]
theorem sqfInt117_hundredeightyeight188_neg_26458647810801664 : sqfInt (-26458647810801664 : ℤ) = -94 := by
  rw [show (-26458647810801664 : ℤ) = -(26458647810801664 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredeightyeight188_26458647810801664]
theorem sqfInt117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : sqfInt (76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : ℤ) = 47 := by
  rw [show (76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : ℤ) = (47 : ℤ) * (40425977386819339091148760997714605303029384865644544 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredeightyeight188_base_47]
theorem sqfInt117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : sqfInt (-76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : ℤ) = -47 := by
  rw [show (-76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : ℤ) = -(76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992]
theorem sqfInt117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : sqfInt (153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : ℤ) = 94 := by
  rw [show (153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : ℤ) = (94 : ℤ) * (40425977386819339091148760997714605303029384865644544 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredeightyeight188_base_94]
theorem sqfInt117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : sqfInt (-153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : ℤ) = -94 := by
  rw [show (-153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : ℤ) = -(153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984]

theorem disc117_hundredeightyeight188_188 : (quadDisc (sqfInt (188 : ℤ))).natAbs = 188 := by
  rw [sqfInt117_hundredeightyeight188_188]; norm_num [quadDisc]
theorem disc117_hundredeightyeight188_376 : (quadDisc (sqfInt (376 : ℤ))).natAbs = 376 := by
  rw [sqfInt117_hundredeightyeight188_376]; norm_num [quadDisc]
theorem disc117_hundredeightyeight188_26458647810801664 : (quadDisc (sqfInt (26458647810801664 : ℤ))).natAbs = 376 := by
  rw [sqfInt117_hundredeightyeight188_26458647810801664]; norm_num [quadDisc]
theorem disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : (quadDisc (sqfInt (76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : ℤ))).natAbs = 188 := by
  rw [sqfInt117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992]; norm_num [quadDisc]
theorem disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : (quadDisc (sqfInt (153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : ℤ))).natAbs = 376 := by
  rw [sqfInt117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984]; norm_num [quadDisc]
theorem disc117_hundredeightyeight188_neg_188 : (quadDisc (sqfInt (-188 : ℤ))).natAbs = 47 := by
  rw [sqfInt117_hundredeightyeight188_neg_188]; norm_num [quadDisc]
theorem disc117_hundredeightyeight188_neg_376 : (quadDisc (sqfInt (-376 : ℤ))).natAbs = 376 := by
  rw [sqfInt117_hundredeightyeight188_neg_376]; norm_num [quadDisc]
theorem disc117_hundredeightyeight188_neg_26458647810801664 : (quadDisc (sqfInt (-26458647810801664 : ℤ))).natAbs = 376 := by
  rw [sqfInt117_hundredeightyeight188_neg_26458647810801664]; norm_num [quadDisc]
theorem disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : (quadDisc (sqfInt (-76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992 : ℤ))).natAbs = 47 := by
  rw [sqfInt117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992]; norm_num [quadDisc]
theorem disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : (quadDisc (sqfInt (-153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984 : ℤ))).natAbs = 376 := by
  rw [sqfInt117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984]; norm_num [quadDisc]

theorem not_quarticArith117_hundredeightyeight188 (l : ℕ) : ¬ quarticArith l (188 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt117_hundredeightyeight188_self] at h <;> norm_num at h
theorem not_quarticArith117_hundredeightyeight188_four (l : ℕ) : ¬ quarticArith l (752 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt117_hundredeightyeight188_four] at h <;> norm_num at h

theorem factorization117_hundredeightyeight188_47 : (47 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization117_hundredeightyeight188_94 : (94 : ℕ).factorization 2 = 1 := by
  rw [show (94 : ℕ) = 2 * 47 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 47) by norm_num)]
theorem factorization117_hundredeightyeight188_188 : (188 : ℕ).factorization 2 = 2 := by
  rw [show (188 : ℕ) = 2 ^ 2 * 47 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 47) by norm_num)]
theorem factorization117_hundredeightyeight188_376 : (376 : ℕ).factorization 2 = 3 := by
  rw [show (376 : ℕ) = 2 ^ 3 * 47 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 47) by norm_num)]

theorem multiplicity117_hundredeightyeight188_94 : multiplicity 2 (94 : ℕ) = 1 := by
  rw [← Nat.factorization_def 94 Nat.prime_two]; exact factorization117_hundredeightyeight188_94
theorem multiplicity117_hundredeightyeight188_188 : multiplicity 2 (188 : ℕ) = 2 := by
  rw [← Nat.factorization_def 188 Nat.prime_two]; exact factorization117_hundredeightyeight188_188
theorem multiplicity117_hundredeightyeight188_376 : multiplicity 2 (376 : ℕ) = 3 := by
  rw [← Nat.factorization_def 376 Nat.prime_two]; exact factorization117_hundredeightyeight188_376

theorem oddPart117_hundredeightyeight188_47 : oddPartN 47 = 47 := by
  unfold oddPartN; rw [factorization117_hundredeightyeight188_47]; norm_num
theorem oddPart117_hundredeightyeight188_94 : oddPartN 94 = 47 := by
  unfold oddPartN; rw [factorization117_hundredeightyeight188_94]; norm_num
theorem totient117_hundredeightyeight188_94 : (94 : ℕ).totient = 46 := by decide
theorem totient117_hundredeightyeight188_188 : (188 : ℕ).totient = 92 := by decide

theorem d2arith_hundredeightyeight188_1_1 : d2arith 1 1 (188) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_1_2 : d2arith 1 2 (188) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_1_47 : d2arith 1 47 (188) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_1_94 : d2arith 1 94 (188) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_2_1 : d2arith 2 1 (188) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_2_2 : d2arith 2 2 (188) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_2_47 : d2arith 2 47 (188) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_2_94 : d2arith 2 94 (188) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_47_1 : d2arith 47 1 (188) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_47_2 : d2arith 47 2 (188) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_47_47 : d2arith 47 47 (188) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_47_94 : d2arith 47 94 (188) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_94_1 : d2arith 94 1 (188) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_94_2 : d2arith 94 2 (188) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_94_47 : d2arith 94 47 (188) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredeightyeight188_94_94 : d2arith 94 94 (188) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredeightyeight188_188, disc117_hundredeightyeight188_376, disc117_hundredeightyeight188_26458647810801664, disc117_hundredeightyeight188_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, disc117_hundredeightyeight188_neg_188, disc117_hundredeightyeight188_neg_376, disc117_hundredeightyeight188_neg_26458647810801664, disc117_hundredeightyeight188_neg_76810203440942542326446638734095137027313620902112545927033478195698605548446623338714642759406622177492992, disc117_hundredeightyeight188_neg_153620406881885084652893277468190274054627241804225091854066956391397211096893246677429285518813244354985984, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredeightyeight188_94, multiplicity117_hundredeightyeight188_188, multiplicity117_hundredeightyeight188_376, not_quarticArith117_hundredeightyeight188, not_quarticArith117_hundredeightyeight188_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredeightyeight188_1_1 : arithC (188) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_1_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_1_2 : arithC (188) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_1_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_1_47 : arithC (188) 1 47 = 1 / 4324 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_1_47, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_1_94 : arithC (188) 1 94 = 1 / 8648 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_1_94, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_2_1 : arithC (188) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_2_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_2_2 : arithC (188) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_2_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_2_47 : arithC (188) 2 47 = 1 / 8648 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_2_47, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_2_94 : arithC (188) 2 94 = 1 / 17296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_2_94, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_47_1 : arithC (188) 47 1 = 1 / 4324 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_47_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_47_2 : arithC (188) 47 2 = 1 / 8648 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_47_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_47_47 : arithC (188) 47 47 = 1 / 203228 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_47_47, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_47_94 : arithC (188) 47 94 = 1 / 406456 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_47_94, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_94_1 : arithC (188) 94 1 = 1 / 8648 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_94_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_94_2 : arithC (188) 94 2 = 1 / 17296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_94_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_94_47 : arithC (188) 94 47 = 1 / 406456 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_94_47, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]
theorem arithC_hundredeightyeight188_94_94 : arithC (188) 94 94 = 1 / 812912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredeightyeight188_94_94, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredeightyeight188_47, oddPart117_hundredeightyeight188_94, totient_two_val, totient_four_val, totient117_hundredeightyeight188_94, totient117_hundredeightyeight188_188]

theorem deltaSumOver_hundredeightyeight188_2_47 : deltaSumOver (188) {2, 47} = 126971 / 406456 := by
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
  norm_num [arithC_hundredeightyeight188_1_1, arithC_hundredeightyeight188_1_2, arithC_hundredeightyeight188_1_47, arithC_hundredeightyeight188_1_94, arithC_hundredeightyeight188_2_1, arithC_hundredeightyeight188_2_2, arithC_hundredeightyeight188_2_47, arithC_hundredeightyeight188_2_94, arithC_hundredeightyeight188_47_1, arithC_hundredeightyeight188_47_2, arithC_hundredeightyeight188_47_47, arithC_hundredeightyeight188_47_94, arithC_hundredeightyeight188_94_1, arithC_hundredeightyeight188_94_2, arithC_hundredeightyeight188_94_47, arithC_hundredeightyeight188_94_94]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredeightyeight188_eq : primeSetUpTo 188 = insert 3 (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))))))))))))) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- The base sum at `k = 188`, `yB = 188`: exact value `81806205044682188724130809263680875222538670673714402516337746123601466986135017850201210764945806447968229310556117333801448594527966935687327037894655643426746453030509 / 443146329608268297770824416995154020692562636643019344159772269494558602131543578187169492657140250171834785708764973973600302370542902655142331177848295915520000000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredeightyeight188_primeSetUpTo_188 :
    deltaSumOver (188) (primeSetUpTo 188) = 81806205044682188724130809263680875222538670673714402516337746123601466986135017850201210764945806447968229310556117333801448594527966935687327037894655643426746453030509 / 443146329608268297770824416995154020692562636643019344159772269494558602131543578187169492657140250171834785708764973973600302370542902655142331177848295915520000000000000 := by
  have hP117_hundredeightyeight188_3 : ∀ q' ∈ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_3 : (3 : ℕ) ∉ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_3 : D2InvAtPrime (188 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_5 : D2InvAtPrime (188 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_7 : D2InvAtPrime (188 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_11 : D2InvAtPrime (188 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_13 : D2InvAtPrime (188 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_17 : D2InvAtPrime (188 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_19 : D2InvAtPrime (188 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_23 : D2InvAtPrime (188 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_29 : D2InvAtPrime (188 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_31 : D2InvAtPrime (188 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_37 : D2InvAtPrime (188 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_41 : ∀ q' ∈ (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_41 : (41 : ℕ) ∉ (insert 43 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_41 : D2InvAtPrime (188 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_43 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_43 : (43 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_43 : D2InvAtPrime (188 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_53 : D2InvAtPrime (188 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_59 : D2InvAtPrime (188 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_61 : D2InvAtPrime (188 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_67 : D2InvAtPrime (188 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_71 : D2InvAtPrime (188 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_73 : D2InvAtPrime (188 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_79 : D2InvAtPrime (188 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_83 : D2InvAtPrime (188 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_89 : D2InvAtPrime (188 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_97 : D2InvAtPrime (188 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_101 : D2InvAtPrime (188 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_103 : D2InvAtPrime (188 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_107 : D2InvAtPrime (188 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_109 : D2InvAtPrime (188 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_113 : D2InvAtPrime (188 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_127 : D2InvAtPrime (188 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_131 : D2InvAtPrime (188 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_137 : D2InvAtPrime (188 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_139 : ∀ q' ∈ (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_139 : (139 : ℕ) ∉ (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_139 : D2InvAtPrime (188 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_149 : ∀ q' ∈ (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_149 : (149 : ℕ) ∉ (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_149 : D2InvAtPrime (188 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_151 : ∀ q' ∈ (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_151 : (151 : ℕ) ∉ (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_151 : D2InvAtPrime (188 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_157 : ∀ q' ∈ (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_157 : (157 : ℕ) ∉ (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47}))))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_157 : D2InvAtPrime (188 : ℤ) 157 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_163 : ∀ q' ∈ (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_163 : (163 : ℕ) ∉ (insert 167 (insert 173 (insert 179 (insert 181 ({2, 47})))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_163 : D2InvAtPrime (188 : ℤ) 163 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_167 : ∀ q' ∈ (insert 173 (insert 179 (insert 181 ({2, 47}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_167 : (167 : ℕ) ∉ (insert 173 (insert 179 (insert 181 ({2, 47}))) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_167 : D2InvAtPrime (188 : ℤ) 167 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_173 : ∀ q' ∈ (insert 179 (insert 181 ({2, 47})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_173 : (173 : ℕ) ∉ (insert 179 (insert 181 ({2, 47})) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_173 : D2InvAtPrime (188 : ℤ) 173 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_179 : ∀ q' ∈ (insert 181 ({2, 47}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_179 : (179 : ℕ) ∉ (insert 181 ({2, 47}) : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_179 : D2InvAtPrime (188 : ℤ) 179 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredeightyeight188_181 : ∀ q' ∈ ({2, 47} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm117_hundredeightyeight188_181 : (181 : ℕ) ∉ ({2, 47} : Finset ℕ) := by decide
  have hD2117_hundredeightyeight188_181 : D2InvAtPrime (188 : ℤ) 181 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredeightyeight188_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm117_hundredeightyeight188_3 hP117_hundredeightyeight188_3 hD2117_hundredeightyeight188_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm117_hundredeightyeight188_5 hP117_hundredeightyeight188_5 hD2117_hundredeightyeight188_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm117_hundredeightyeight188_7 hP117_hundredeightyeight188_7 hD2117_hundredeightyeight188_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm117_hundredeightyeight188_11 hP117_hundredeightyeight188_11 hD2117_hundredeightyeight188_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm117_hundredeightyeight188_13 hP117_hundredeightyeight188_13 hD2117_hundredeightyeight188_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm117_hundredeightyeight188_17 hP117_hundredeightyeight188_17 hD2117_hundredeightyeight188_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm117_hundredeightyeight188_19 hP117_hundredeightyeight188_19 hD2117_hundredeightyeight188_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm117_hundredeightyeight188_23 hP117_hundredeightyeight188_23 hD2117_hundredeightyeight188_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm117_hundredeightyeight188_29 hP117_hundredeightyeight188_29 hD2117_hundredeightyeight188_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm117_hundredeightyeight188_31 hP117_hundredeightyeight188_31 hD2117_hundredeightyeight188_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm117_hundredeightyeight188_37 hP117_hundredeightyeight188_37 hD2117_hundredeightyeight188_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm117_hundredeightyeight188_41 hP117_hundredeightyeight188_41 hD2117_hundredeightyeight188_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm117_hundredeightyeight188_43 hP117_hundredeightyeight188_43 hD2117_hundredeightyeight188_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm117_hundredeightyeight188_53 hP117_hundredeightyeight188_53 hD2117_hundredeightyeight188_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm117_hundredeightyeight188_59 hP117_hundredeightyeight188_59 hD2117_hundredeightyeight188_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm117_hundredeightyeight188_61 hP117_hundredeightyeight188_61 hD2117_hundredeightyeight188_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm117_hundredeightyeight188_67 hP117_hundredeightyeight188_67 hD2117_hundredeightyeight188_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm117_hundredeightyeight188_71 hP117_hundredeightyeight188_71 hD2117_hundredeightyeight188_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm117_hundredeightyeight188_73 hP117_hundredeightyeight188_73 hD2117_hundredeightyeight188_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm117_hundredeightyeight188_79 hP117_hundredeightyeight188_79 hD2117_hundredeightyeight188_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm117_hundredeightyeight188_83 hP117_hundredeightyeight188_83 hD2117_hundredeightyeight188_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm117_hundredeightyeight188_89 hP117_hundredeightyeight188_89 hD2117_hundredeightyeight188_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm117_hundredeightyeight188_97 hP117_hundredeightyeight188_97 hD2117_hundredeightyeight188_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm117_hundredeightyeight188_101 hP117_hundredeightyeight188_101 hD2117_hundredeightyeight188_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm117_hundredeightyeight188_103 hP117_hundredeightyeight188_103 hD2117_hundredeightyeight188_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm117_hundredeightyeight188_107 hP117_hundredeightyeight188_107 hD2117_hundredeightyeight188_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm117_hundredeightyeight188_109 hP117_hundredeightyeight188_109 hD2117_hundredeightyeight188_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm117_hundredeightyeight188_113 hP117_hundredeightyeight188_113 hD2117_hundredeightyeight188_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm117_hundredeightyeight188_127 hP117_hundredeightyeight188_127 hD2117_hundredeightyeight188_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm117_hundredeightyeight188_131 hP117_hundredeightyeight188_131 hD2117_hundredeightyeight188_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm117_hundredeightyeight188_137 hP117_hundredeightyeight188_137 hD2117_hundredeightyeight188_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm117_hundredeightyeight188_139 hP117_hundredeightyeight188_139 hD2117_hundredeightyeight188_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm117_hundredeightyeight188_149 hP117_hundredeightyeight188_149 hD2117_hundredeightyeight188_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm117_hundredeightyeight188_151 hP117_hundredeightyeight188_151 hD2117_hundredeightyeight188_151, deltaSumOver_insert_prime (by norm_num : Nat.Prime 157) (by norm_num) hnm117_hundredeightyeight188_157 hP117_hundredeightyeight188_157 hD2117_hundredeightyeight188_157, deltaSumOver_insert_prime (by norm_num : Nat.Prime 163) (by norm_num) hnm117_hundredeightyeight188_163 hP117_hundredeightyeight188_163 hD2117_hundredeightyeight188_163, deltaSumOver_insert_prime (by norm_num : Nat.Prime 167) (by norm_num) hnm117_hundredeightyeight188_167 hP117_hundredeightyeight188_167 hD2117_hundredeightyeight188_167, deltaSumOver_insert_prime (by norm_num : Nat.Prime 173) (by norm_num) hnm117_hundredeightyeight188_173 hP117_hundredeightyeight188_173 hD2117_hundredeightyeight188_173, deltaSumOver_insert_prime (by norm_num : Nat.Prime 179) (by norm_num) hnm117_hundredeightyeight188_179 hP117_hundredeightyeight188_179 hD2117_hundredeightyeight188_179, deltaSumOver_insert_prime (by norm_num : Nat.Prime 181) (by norm_num) hnm117_hundredeightyeight188_181 hP117_hundredeightyeight188_181 hD2117_hundredeightyeight188_181, deltaSumOver_hundredeightyeight188_2_47]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 188`** (`yB = 188`, value `81806205044682188724130809263680875222538670673714402516337746123601466986135017850201210764945806447968229310556117333801448594527966935687327037894655643426746453030509 / 443146329608268297770824416995154020692562636643019344159772269494558602131543578187169492657140250171834785708764973973600302370542902655142331177848295915520000000000000` > 0). -/
theorem deltaBasePosFour_hundredeightyeight188 : DeltaBasePosFour (188 : ℤ) := by
  refine ⟨188, by norm_num, ?_⟩
  rw [deltaSumOver_hundredeightyeight188_primeSetUpTo_188]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 47 (188 : ℚ) = 1`, witness prime `47` for `HrAll`. -/
theorem padicValRat_47_hundredeightyeight188 : padicValRat 47 (188 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  have hc : padicValRat 47 (4 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 47)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (47 ∣ 4) by norm_num)]
  have hrval : padicValRat 47 (47 : ℚ) = 1 := by
    have h := padicValRat.self (p := 47) (by norm_num : (1 : ℕ) < 47)
    simpa using h
  rw [show (188 : ℚ) = (4) * 47 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), hc, hrval]
  norm_num

/-- **`HrAll 188` discharged** (witness prime 47, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredeightyeight188 : HrAll (188 : ℤ) :=
  HrAll_of_val_mem ⟨47, by norm_num, by norm_num, Or.inl padicValRat_47_hundredeightyeight188⟩

/-- **Master-route corollary at `k = 188`: `(A 188).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 188`, `AbcConjecture`, and `HTADFour 188`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredeightyeight188_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (188 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (188 : ℤ)) :
    (A (188 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨94, by norm_num⟩ hrAll_hundredeightyeight188 deltaBasePosFour_hundredeightyeight188 hU habc hhtad

/-! ## k = 192 (witness prime 3, base primes {2, 3}) -/

theorem squarefree117_hundredninetytwo_nat_6 : Squarefree (6 : ℕ) := by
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

theorem sqfInt117_hundredninetytwo_base_3 : sqfInt (3 : ℤ) = 3 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 3).squarefree)
theorem sqfInt117_hundredninetytwo_base_6 : sqfInt (6 : ℤ) = 6 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree117_hundredninetytwo_nat_6)
theorem sqfInt117_hundredninetytwo_self : sqfInt (192 : ℤ) = 3 := by
  rw [show (192 : ℤ) = (3 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetytwo_base_3]
theorem sqfInt117_hundredninetytwo_four : sqfInt (768 : ℤ) = 3 := by
  rw [show (768 : ℤ) = (192 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt117_hundredninetytwo_self]
theorem sqfInt117_hundredninetytwo_192 : sqfInt (192 : ℤ) = 3 := by
  rw [show (192 : ℤ) = (3 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetytwo_base_3]
theorem sqfInt117_hundredninetytwo_neg_192 : sqfInt (-192 : ℤ) = -3 := by
  rw [show (-192 : ℤ) = -(192 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetytwo_192]
theorem sqfInt117_hundredninetytwo_384 : sqfInt (384 : ℤ) = 6 := by
  rw [show (384 : ℤ) = (6 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetytwo_base_6]
theorem sqfInt117_hundredninetytwo_neg_384 : sqfInt (-384 : ℤ) = -6 := by
  rw [show (-384 : ℤ) = -(384 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetytwo_384]
theorem sqfInt117_hundredninetytwo_1536 : sqfInt (1536 : ℤ) = 6 := by
  rw [show (1536 : ℤ) = (6 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetytwo_base_6]
theorem sqfInt117_hundredninetytwo_neg_1536 : sqfInt (-1536 : ℤ) = -6 := by
  rw [show (-1536 : ℤ) = -(1536 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetytwo_1536]
theorem sqfInt117_hundredninetytwo_7077888 : sqfInt (7077888 : ℤ) = 3 := by
  rw [show (7077888 : ℤ) = (3 : ℤ) * (1536 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetytwo_base_3]
theorem sqfInt117_hundredninetytwo_neg_7077888 : sqfInt (-7077888 : ℤ) = -3 := by
  rw [show (-7077888 : ℤ) = -(7077888 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetytwo_7077888]
theorem sqfInt117_hundredninetytwo_14155776 : sqfInt (14155776 : ℤ) = 6 := by
  rw [show (14155776 : ℤ) = (6 : ℤ) * (1536 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetytwo_base_6]
theorem sqfInt117_hundredninetytwo_neg_14155776 : sqfInt (-14155776 : ℤ) = -6 := by
  rw [show (-14155776 : ℤ) = -(14155776 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetytwo_14155776]

theorem disc117_hundredninetytwo_192 : (quadDisc (sqfInt (192 : ℤ))).natAbs = 12 := by
  rw [sqfInt117_hundredninetytwo_192]; norm_num [quadDisc]
theorem disc117_hundredninetytwo_384 : (quadDisc (sqfInt (384 : ℤ))).natAbs = 24 := by
  rw [sqfInt117_hundredninetytwo_384]; norm_num [quadDisc]
theorem disc117_hundredninetytwo_1536 : (quadDisc (sqfInt (1536 : ℤ))).natAbs = 24 := by
  rw [sqfInt117_hundredninetytwo_1536]; norm_num [quadDisc]
theorem disc117_hundredninetytwo_7077888 : (quadDisc (sqfInt (7077888 : ℤ))).natAbs = 12 := by
  rw [sqfInt117_hundredninetytwo_7077888]; norm_num [quadDisc]
theorem disc117_hundredninetytwo_14155776 : (quadDisc (sqfInt (14155776 : ℤ))).natAbs = 24 := by
  rw [sqfInt117_hundredninetytwo_14155776]; norm_num [quadDisc]
theorem disc117_hundredninetytwo_neg_192 : (quadDisc (sqfInt (-192 : ℤ))).natAbs = 3 := by
  rw [sqfInt117_hundredninetytwo_neg_192]; norm_num [quadDisc]
theorem disc117_hundredninetytwo_neg_384 : (quadDisc (sqfInt (-384 : ℤ))).natAbs = 24 := by
  rw [sqfInt117_hundredninetytwo_neg_384]; norm_num [quadDisc]
theorem disc117_hundredninetytwo_neg_1536 : (quadDisc (sqfInt (-1536 : ℤ))).natAbs = 24 := by
  rw [sqfInt117_hundredninetytwo_neg_1536]; norm_num [quadDisc]
theorem disc117_hundredninetytwo_neg_7077888 : (quadDisc (sqfInt (-7077888 : ℤ))).natAbs = 3 := by
  rw [sqfInt117_hundredninetytwo_neg_7077888]; norm_num [quadDisc]
theorem disc117_hundredninetytwo_neg_14155776 : (quadDisc (sqfInt (-14155776 : ℤ))).natAbs = 24 := by
  rw [sqfInt117_hundredninetytwo_neg_14155776]; norm_num [quadDisc]

theorem not_quarticArith117_hundredninetytwo (l : ℕ) : ¬ quarticArith l (192 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt117_hundredninetytwo_self] at h <;> norm_num at h
theorem not_quarticArith117_hundredninetytwo_four (l : ℕ) : ¬ quarticArith l (768 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt117_hundredninetytwo_four] at h <;> norm_num at h

theorem factorization117_hundredninetytwo_3 : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization117_hundredninetytwo_6 : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization117_hundredninetytwo_12 : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization117_hundredninetytwo_192 : (192 : ℕ).factorization 2 = 6 := by
  rw [show (192 : ℕ) = 2 ^ 6 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]
theorem factorization117_hundredninetytwo_384 : (384 : ℕ).factorization 2 = 7 := by
  rw [show (384 : ℕ) = 2 ^ 7 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem multiplicity117_hundredninetytwo_6 : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization117_hundredninetytwo_6
theorem multiplicity117_hundredninetytwo_12 : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization117_hundredninetytwo_12
theorem multiplicity117_hundredninetytwo_192 : multiplicity 2 (192 : ℕ) = 6 := by
  rw [← Nat.factorization_def 192 Nat.prime_two]; exact factorization117_hundredninetytwo_192
theorem multiplicity117_hundredninetytwo_384 : multiplicity 2 (384 : ℕ) = 7 := by
  rw [← Nat.factorization_def 384 Nat.prime_two]; exact factorization117_hundredninetytwo_384

theorem oddPart117_hundredninetytwo_3 : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization117_hundredninetytwo_3]; norm_num
theorem oddPart117_hundredninetytwo_6 : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization117_hundredninetytwo_6]; norm_num
theorem totient117_hundredninetytwo_6 : (6 : ℕ).totient = 2 := by decide
theorem totient117_hundredninetytwo_12 : (12 : ℕ).totient = 4 := by decide

theorem d2arith_hundredninetytwo_1_1 : d2arith 1 1 (192) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_1_2 : d2arith 1 2 (192) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_1_3 : d2arith 1 3 (192) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_1_6 : d2arith 1 6 (192) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_2_1 : d2arith 2 1 (192) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_2_2 : d2arith 2 2 (192) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_2_3 : d2arith 2 3 (192) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_2_6 : d2arith 2 6 (192) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_3_1 : d2arith 3 1 (192) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_3_2 : d2arith 3 2 (192) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_3_3 : d2arith 3 3 (192) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_3_6 : d2arith 3 6 (192) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_6_1 : d2arith 6 1 (192) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_6_2 : d2arith 6 2 (192) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_6_3 : d2arith 6 3 (192) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetytwo_6_6 : d2arith 6 6 (192) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetytwo_192, disc117_hundredninetytwo_384, disc117_hundredninetytwo_1536, disc117_hundredninetytwo_7077888, disc117_hundredninetytwo_14155776, disc117_hundredninetytwo_neg_192, disc117_hundredninetytwo_neg_384, disc117_hundredninetytwo_neg_1536, disc117_hundredninetytwo_neg_7077888, disc117_hundredninetytwo_neg_14155776, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetytwo_6, multiplicity117_hundredninetytwo_12, multiplicity117_hundredninetytwo_192, multiplicity117_hundredninetytwo_384, not_quarticArith117_hundredninetytwo, not_quarticArith117_hundredninetytwo_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredninetytwo_1_1 : arithC (192) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_1_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_1_2 : arithC (192) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_1_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_1_3 : arithC (192) 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_1_3, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_1_6 : arithC (192) 1 6 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_1_6, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_2_1 : arithC (192) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_2_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_2_2 : arithC (192) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_2_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_2_3 : arithC (192) 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_2_3, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_2_6 : arithC (192) 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_2_6, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_3_1 : arithC (192) 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_3_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_3_2 : arithC (192) 3 2 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_3_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_3_3 : arithC (192) 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_3_3, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_3_6 : arithC (192) 3 6 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_3_6, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_6_1 : arithC (192) 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_6_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_6_2 : arithC (192) 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_6_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_6_3 : arithC (192) 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_6_3, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]
theorem arithC_hundredninetytwo_6_6 : arithC (192) 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetytwo_6_6, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetytwo_3, oddPart117_hundredninetytwo_6, totient_two_val, totient_four_val, totient117_hundredninetytwo_6, totient117_hundredninetytwo_12]

theorem deltaSumOver_hundredninetytwo_2_3 : deltaSumOver (192) {2, 3} = 5 / 18 := by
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
  norm_num [arithC_hundredninetytwo_1_1, arithC_hundredninetytwo_1_2, arithC_hundredninetytwo_1_3, arithC_hundredninetytwo_1_6, arithC_hundredninetytwo_2_1, arithC_hundredninetytwo_2_2, arithC_hundredninetytwo_2_3, arithC_hundredninetytwo_2_6, arithC_hundredninetytwo_3_1, arithC_hundredninetytwo_3_2, arithC_hundredninetytwo_3_3, arithC_hundredninetytwo_3_6, arithC_hundredninetytwo_6_1, arithC_hundredninetytwo_6_2, arithC_hundredninetytwo_6_3, arithC_hundredninetytwo_6_6]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredninetytwo_eq : primeSetUpTo 192 = insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))))))))))))) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- The base sum at `k = 192`, `yB = 192`: exact value `34873111938702176685797307431764367862544865099905564850528663081301516860018066886112404369637287718313835014150107495206957324317237138432456952841505386638584782477829547587 / 153581001879172739824285732785802031374411086700052892595780195552594427461427992120538237485438767931927695765693822647543669992407868501741350145141294991293808640000000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredninetytwo_primeSetUpTo_192 :
    deltaSumOver (192) (primeSetUpTo 192) = 34873111938702176685797307431764367862544865099905564850528663081301516860018066886112404369637287718313835014150107495206957324317237138432456952841505386638584782477829547587 / 153581001879172739824285732785802031374411086700052892595780195552594427461427992120538237485438767931927695765693822647543669992407868501741350145141294991293808640000000000000 := by
  have hP117_hundredninetytwo_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_5 : D2InvAtPrime (192 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_7 : D2InvAtPrime (192 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_11 : D2InvAtPrime (192 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_13 : D2InvAtPrime (192 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_17 : D2InvAtPrime (192 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_19 : D2InvAtPrime (192 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_23 : D2InvAtPrime (192 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_29 : D2InvAtPrime (192 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_31 : D2InvAtPrime (192 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_37 : D2InvAtPrime (192 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_41 : D2InvAtPrime (192 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_43 : D2InvAtPrime (192 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_47 : D2InvAtPrime (192 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_53 : D2InvAtPrime (192 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_59 : D2InvAtPrime (192 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_61 : D2InvAtPrime (192 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_67 : D2InvAtPrime (192 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_71 : D2InvAtPrime (192 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_73 : D2InvAtPrime (192 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_79 : D2InvAtPrime (192 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_83 : D2InvAtPrime (192 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_89 : D2InvAtPrime (192 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_97 : D2InvAtPrime (192 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_101 : D2InvAtPrime (192 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_103 : D2InvAtPrime (192 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_107 : D2InvAtPrime (192 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_109 : D2InvAtPrime (192 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_113 : D2InvAtPrime (192 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_127 : D2InvAtPrime (192 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_131 : D2InvAtPrime (192 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_137 : D2InvAtPrime (192 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_139 : ∀ q' ∈ (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_139 : (139 : ℕ) ∉ (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_139 : D2InvAtPrime (192 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_149 : ∀ q' ∈ (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_149 : (149 : ℕ) ∉ (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_149 : D2InvAtPrime (192 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_151 : ∀ q' ∈ (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_151 : (151 : ℕ) ∉ (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_151 : D2InvAtPrime (192 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_157 : ∀ q' ∈ (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_157 : (157 : ℕ) ∉ (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_157 : D2InvAtPrime (192 : ℤ) 157 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_163 : ∀ q' ∈ (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_163 : (163 : ℕ) ∉ (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3}))))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_163 : D2InvAtPrime (192 : ℤ) 163 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_167 : ∀ q' ∈ (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_167 : (167 : ℕ) ∉ (insert 173 (insert 179 (insert 181 (insert 191 ({2, 3})))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_167 : D2InvAtPrime (192 : ℤ) 167 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_173 : ∀ q' ∈ (insert 179 (insert 181 (insert 191 ({2, 3}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_173 : (173 : ℕ) ∉ (insert 179 (insert 181 (insert 191 ({2, 3}))) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_173 : D2InvAtPrime (192 : ℤ) 173 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_179 : ∀ q' ∈ (insert 181 (insert 191 ({2, 3})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_179 : (179 : ℕ) ∉ (insert 181 (insert 191 ({2, 3})) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_179 : D2InvAtPrime (192 : ℤ) 179 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_181 : ∀ q' ∈ (insert 191 ({2, 3}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_181 : (181 : ℕ) ∉ (insert 191 ({2, 3}) : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_181 : D2InvAtPrime (192 : ℤ) 181 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetytwo_191 : ∀ q' ∈ ({2, 3} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm117_hundredninetytwo_191 : (191 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hD2117_hundredninetytwo_191 : D2InvAtPrime (192 : ℤ) 191 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredninetytwo_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm117_hundredninetytwo_5 hP117_hundredninetytwo_5 hD2117_hundredninetytwo_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm117_hundredninetytwo_7 hP117_hundredninetytwo_7 hD2117_hundredninetytwo_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm117_hundredninetytwo_11 hP117_hundredninetytwo_11 hD2117_hundredninetytwo_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm117_hundredninetytwo_13 hP117_hundredninetytwo_13 hD2117_hundredninetytwo_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm117_hundredninetytwo_17 hP117_hundredninetytwo_17 hD2117_hundredninetytwo_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm117_hundredninetytwo_19 hP117_hundredninetytwo_19 hD2117_hundredninetytwo_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm117_hundredninetytwo_23 hP117_hundredninetytwo_23 hD2117_hundredninetytwo_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm117_hundredninetytwo_29 hP117_hundredninetytwo_29 hD2117_hundredninetytwo_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm117_hundredninetytwo_31 hP117_hundredninetytwo_31 hD2117_hundredninetytwo_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm117_hundredninetytwo_37 hP117_hundredninetytwo_37 hD2117_hundredninetytwo_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm117_hundredninetytwo_41 hP117_hundredninetytwo_41 hD2117_hundredninetytwo_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm117_hundredninetytwo_43 hP117_hundredninetytwo_43 hD2117_hundredninetytwo_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm117_hundredninetytwo_47 hP117_hundredninetytwo_47 hD2117_hundredninetytwo_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm117_hundredninetytwo_53 hP117_hundredninetytwo_53 hD2117_hundredninetytwo_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm117_hundredninetytwo_59 hP117_hundredninetytwo_59 hD2117_hundredninetytwo_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm117_hundredninetytwo_61 hP117_hundredninetytwo_61 hD2117_hundredninetytwo_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm117_hundredninetytwo_67 hP117_hundredninetytwo_67 hD2117_hundredninetytwo_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm117_hundredninetytwo_71 hP117_hundredninetytwo_71 hD2117_hundredninetytwo_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm117_hundredninetytwo_73 hP117_hundredninetytwo_73 hD2117_hundredninetytwo_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm117_hundredninetytwo_79 hP117_hundredninetytwo_79 hD2117_hundredninetytwo_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm117_hundredninetytwo_83 hP117_hundredninetytwo_83 hD2117_hundredninetytwo_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm117_hundredninetytwo_89 hP117_hundredninetytwo_89 hD2117_hundredninetytwo_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm117_hundredninetytwo_97 hP117_hundredninetytwo_97 hD2117_hundredninetytwo_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm117_hundredninetytwo_101 hP117_hundredninetytwo_101 hD2117_hundredninetytwo_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm117_hundredninetytwo_103 hP117_hundredninetytwo_103 hD2117_hundredninetytwo_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm117_hundredninetytwo_107 hP117_hundredninetytwo_107 hD2117_hundredninetytwo_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm117_hundredninetytwo_109 hP117_hundredninetytwo_109 hD2117_hundredninetytwo_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm117_hundredninetytwo_113 hP117_hundredninetytwo_113 hD2117_hundredninetytwo_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm117_hundredninetytwo_127 hP117_hundredninetytwo_127 hD2117_hundredninetytwo_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm117_hundredninetytwo_131 hP117_hundredninetytwo_131 hD2117_hundredninetytwo_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm117_hundredninetytwo_137 hP117_hundredninetytwo_137 hD2117_hundredninetytwo_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm117_hundredninetytwo_139 hP117_hundredninetytwo_139 hD2117_hundredninetytwo_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm117_hundredninetytwo_149 hP117_hundredninetytwo_149 hD2117_hundredninetytwo_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm117_hundredninetytwo_151 hP117_hundredninetytwo_151 hD2117_hundredninetytwo_151, deltaSumOver_insert_prime (by norm_num : Nat.Prime 157) (by norm_num) hnm117_hundredninetytwo_157 hP117_hundredninetytwo_157 hD2117_hundredninetytwo_157, deltaSumOver_insert_prime (by norm_num : Nat.Prime 163) (by norm_num) hnm117_hundredninetytwo_163 hP117_hundredninetytwo_163 hD2117_hundredninetytwo_163, deltaSumOver_insert_prime (by norm_num : Nat.Prime 167) (by norm_num) hnm117_hundredninetytwo_167 hP117_hundredninetytwo_167 hD2117_hundredninetytwo_167, deltaSumOver_insert_prime (by norm_num : Nat.Prime 173) (by norm_num) hnm117_hundredninetytwo_173 hP117_hundredninetytwo_173 hD2117_hundredninetytwo_173, deltaSumOver_insert_prime (by norm_num : Nat.Prime 179) (by norm_num) hnm117_hundredninetytwo_179 hP117_hundredninetytwo_179 hD2117_hundredninetytwo_179, deltaSumOver_insert_prime (by norm_num : Nat.Prime 181) (by norm_num) hnm117_hundredninetytwo_181 hP117_hundredninetytwo_181 hD2117_hundredninetytwo_181, deltaSumOver_insert_prime (by norm_num : Nat.Prime 191) (by norm_num) hnm117_hundredninetytwo_191 hP117_hundredninetytwo_191 hD2117_hundredninetytwo_191, deltaSumOver_hundredninetytwo_2_3]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 192`** (`yB = 192`, value `34873111938702176685797307431764367862544865099905564850528663081301516860018066886112404369637287718313835014150107495206957324317237138432456952841505386638584782477829547587 / 153581001879172739824285732785802031374411086700052892595780195552594427461427992120538237485438767931927695765693822647543669992407868501741350145141294991293808640000000000000` > 0). -/
theorem deltaBasePosFour_hundredninetytwo : DeltaBasePosFour (192 : ℤ) := by
  refine ⟨192, by norm_num, ?_⟩
  rw [deltaSumOver_hundredninetytwo_primeSetUpTo_192]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 3 (192 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_3_hundredninetytwo : padicValRat 3 (192 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hc : padicValRat 3 (64 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 64) by norm_num)]
  have hrval : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (192 : ℚ) = (64) * 3 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), hc, hrval]
  norm_num

/-- **`HrAll 192` discharged** (witness prime 3, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredninetytwo : HrAll (192 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_3_hundredninetytwo⟩

/-- **Master-route corollary at `k = 192`: `(A 192).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 192`, `AbcConjecture`, and `HTADFour 192`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredninetytwo_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (192 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (192 : ℤ)) :
    (A (192 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨96, by norm_num⟩ hrAll_hundredninetytwo deltaBasePosFour_hundredninetytwo hU habc hhtad

/-! ## k = 194 (witness prime 97, base primes {2, 97}) -/

theorem squarefree117_hundredninetyfour_nat_194 : Squarefree (194 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 194 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 14 := by
    by_contra h
    have hb : 14 ≤ x := by omega
    have hbb : 14 * 14 ≤ x * x := Nat.mul_le_mul hb hb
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
  · norm_num at hx

theorem sqfInt117_hundredninetyfour_base_97 : sqfInt (97 : ℤ) = 97 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 97).squarefree)
theorem sqfInt117_hundredninetyfour_base_194 : sqfInt (194 : ℤ) = 194 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree117_hundredninetyfour_nat_194)
theorem sqfInt117_hundredninetyfour_self : sqfInt (194 : ℤ) = 194 := sqfInt117_hundredninetyfour_base_194
theorem sqfInt117_hundredninetyfour_four : sqfInt (776 : ℤ) = 194 := by
  rw [show (776 : ℤ) = (194 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt117_hundredninetyfour_self]
theorem sqfInt117_hundredninetyfour_194 : sqfInt (194 : ℤ) = 194 := sqfInt117_hundredninetyfour_base_194
theorem sqfInt117_hundredninetyfour_neg_194 : sqfInt (-194 : ℤ) = -194 := by
  rw [show (-194 : ℤ) = -(194 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetyfour_194]
theorem sqfInt117_hundredninetyfour_388 : sqfInt (388 : ℤ) = 97 := by
  rw [show (388 : ℤ) = (97 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetyfour_base_97]
theorem sqfInt117_hundredninetyfour_neg_388 : sqfInt (-388 : ℤ) = -97 := by
  rw [show (-388 : ℤ) = -(388 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetyfour_388]
theorem sqfInt117_hundredninetyfour_30740527055534562986295052730368 : sqfInt (30740527055534562986295052730368 : ℤ) = 97 := by
  rw [show (30740527055534562986295052730368 : ℤ) = (97 : ℤ) * (562949953421312 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetyfour_base_97]
theorem sqfInt117_hundredninetyfour_neg_30740527055534562986295052730368 : sqfInt (-30740527055534562986295052730368 : ℤ) = -97 := by
  rw [show (-30740527055534562986295052730368 : ℤ) = -(30740527055534562986295052730368 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetyfour_30740527055534562986295052730368]
theorem sqfInt117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : sqfInt (825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : ℤ) = 194 := by
  rw [show (825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : ℤ) = (194 : ℤ) * (65235355986089927243241358472418574267173521066910261588722339476610018795650473522731781956863948763447689216 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetyfour_base_194]
theorem sqfInt117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : sqfInt (-825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : ℤ) = -194 := by
  rw [show (-825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : ℤ) = -(825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264]
theorem sqfInt117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : sqfInt (1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : ℤ) = 97 := by
  rw [show (1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : ℤ) = (97 : ℤ) * (130470711972179854486482716944837148534347042133820523177444678953220037591300947045463563913727897526895378432 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetyfour_base_97]
theorem sqfInt117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : sqfInt (-1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : ℤ) = -97 := by
  rw [show (-1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : ℤ) = -(1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528]

theorem disc117_hundredninetyfour_194 : (quadDisc (sqfInt (194 : ℤ))).natAbs = 776 := by
  rw [sqfInt117_hundredninetyfour_194]; norm_num [quadDisc]
theorem disc117_hundredninetyfour_388 : (quadDisc (sqfInt (388 : ℤ))).natAbs = 97 := by
  rw [sqfInt117_hundredninetyfour_388]; norm_num [quadDisc]
theorem disc117_hundredninetyfour_30740527055534562986295052730368 : (quadDisc (sqfInt (30740527055534562986295052730368 : ℤ))).natAbs = 97 := by
  rw [sqfInt117_hundredninetyfour_30740527055534562986295052730368]; norm_num [quadDisc]
theorem disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : (quadDisc (sqfInt (825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : ℤ))).natAbs = 776 := by
  rw [sqfInt117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264]; norm_num [quadDisc]
theorem disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : (quadDisc (sqfInt (1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : ℤ))).natAbs = 97 := by
  rw [sqfInt117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528]; norm_num [quadDisc]
theorem disc117_hundredninetyfour_neg_194 : (quadDisc (sqfInt (-194 : ℤ))).natAbs = 776 := by
  rw [sqfInt117_hundredninetyfour_neg_194]; norm_num [quadDisc]
theorem disc117_hundredninetyfour_neg_388 : (quadDisc (sqfInt (-388 : ℤ))).natAbs = 388 := by
  rw [sqfInt117_hundredninetyfour_neg_388]; norm_num [quadDisc]
theorem disc117_hundredninetyfour_neg_30740527055534562986295052730368 : (quadDisc (sqfInt (-30740527055534562986295052730368 : ℤ))).natAbs = 388 := by
  rw [sqfInt117_hundredninetyfour_neg_30740527055534562986295052730368]; norm_num [quadDisc]
theorem disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : (quadDisc (sqfInt (-825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264 : ℤ))).natAbs = 776 := by
  rw [sqfInt117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264]; norm_num [quadDisc]
theorem disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : (quadDisc (sqfInt (-1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528 : ℤ))).natAbs = 388 := by
  rw [sqfInt117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528]; norm_num [quadDisc]

theorem not_quarticArith117_hundredninetyfour (l : ℕ) : ¬ quarticArith l (194 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt117_hundredninetyfour_self] at h <;> norm_num at h
theorem not_quarticArith117_hundredninetyfour_four (l : ℕ) : ¬ quarticArith l (776 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt117_hundredninetyfour_four] at h <;> norm_num at h

theorem factorization117_hundredninetyfour_97 : (97 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization117_hundredninetyfour_194 : (194 : ℕ).factorization 2 = 1 := by
  rw [show (194 : ℕ) = 2 * 97 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 97) by norm_num)]
theorem factorization117_hundredninetyfour_388 : (388 : ℕ).factorization 2 = 2 := by
  rw [show (388 : ℕ) = 2 ^ 2 * 97 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 97) by norm_num)]

theorem multiplicity117_hundredninetyfour_194 : multiplicity 2 (194 : ℕ) = 1 := by
  rw [← Nat.factorization_def 194 Nat.prime_two]; exact factorization117_hundredninetyfour_194
theorem multiplicity117_hundredninetyfour_388 : multiplicity 2 (388 : ℕ) = 2 := by
  rw [← Nat.factorization_def 388 Nat.prime_two]; exact factorization117_hundredninetyfour_388

theorem oddPart117_hundredninetyfour_97 : oddPartN 97 = 97 := by
  unfold oddPartN; rw [factorization117_hundredninetyfour_97]; norm_num
theorem oddPart117_hundredninetyfour_194 : oddPartN 194 = 97 := by
  unfold oddPartN; rw [factorization117_hundredninetyfour_194]; norm_num
theorem totient117_hundredninetyfour_194 : (194 : ℕ).totient = 96 := by decide
set_option maxRecDepth 8192 in
theorem totient117_hundredninetyfour_388 : (388 : ℕ).totient = 192 := by decide

theorem d2arith_hundredninetyfour_1_1 : d2arith 1 1 (194) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_1_2 : d2arith 1 2 (194) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_1_97 : d2arith 1 97 (194) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_1_194 : d2arith 1 194 (194) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_2_1 : d2arith 2 1 (194) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_2_2 : d2arith 2 2 (194) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_2_97 : d2arith 2 97 (194) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_2_194 : d2arith 2 194 (194) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_97_1 : d2arith 97 1 (194) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_97_2 : d2arith 97 2 (194) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_97_97 : d2arith 97 97 (194) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_97_194 : d2arith 97 194 (194) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_194_1 : d2arith 194 1 (194) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_194_2 : d2arith 194 2 (194) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_194_97 : d2arith 194 97 (194) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetyfour_194_194 : d2arith 194 194 (194) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetyfour_194, disc117_hundredninetyfour_388, disc117_hundredninetyfour_30740527055534562986295052730368, disc117_hundredninetyfour_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, disc117_hundredninetyfour_neg_194, disc117_hundredninetyfour_neg_388, disc117_hundredninetyfour_neg_30740527055534562986295052730368, disc117_hundredninetyfour_neg_825596424102584507307593146257348523778338790985382446972428233772655509337179069502566346299191872411482209145104125689371478902115647468865045459193182657402896067091777142341653311728681435601241064489078818523802763264, disc117_hundredninetyfour_neg_1651192848205169014615186292514697047556677581970764893944856467545311018674358139005132692598383744822964418290208251378742957804231294937730090918386365314805792134183554284683306623457362871202482128978157637047605526528, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetyfour_194, multiplicity117_hundredninetyfour_388, not_quarticArith117_hundredninetyfour, not_quarticArith117_hundredninetyfour_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredninetyfour_1_1 : arithC (194) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_1_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_1_2 : arithC (194) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_1_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_1_97 : arithC (194) 1 97 = 1 / 18624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_1_97, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_1_194 : arithC (194) 1 194 = 1 / 74496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_1_194, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_2_1 : arithC (194) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_2_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_2_2 : arithC (194) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_2_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_2_97 : arithC (194) 2 97 = 1 / 37248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_2_97, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_2_194 : arithC (194) 2 194 = 1 / 74496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_2_194, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_97_1 : arithC (194) 97 1 = 1 / 18624 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_97_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_97_2 : arithC (194) 97 2 = 1 / 74496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_97_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_97_97 : arithC (194) 97 97 = 1 / 1806528 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_97_97, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_97_194 : arithC (194) 97 194 = 1 / 7226112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_97_194, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_194_1 : arithC (194) 194 1 = 1 / 37248 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_194_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_194_2 : arithC (194) 194 2 = 1 / 74496 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_194_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_194_97 : arithC (194) 194 97 = 1 / 3613056 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_194_97, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]
theorem arithC_hundredninetyfour_194_194 : arithC (194) 194 194 = 1 / 7226112 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetyfour_194_194, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetyfour_97, oddPart117_hundredninetyfour_194, totient_two_val, totient_four_val, totient117_hundredninetyfour_194, totient117_hundredninetyfour_388]

theorem deltaSumOver_hundredninetyfour_2_97 : deltaSumOver (194) {2, 97} = 1128887 / 3613056 := by
  have hpow : ({2, 97} : Finset ℕ).powerset = {∅, {2}, {97}, {2, 97}} := by decide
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
  norm_num [arithC_hundredninetyfour_1_1, arithC_hundredninetyfour_1_2, arithC_hundredninetyfour_1_97, arithC_hundredninetyfour_1_194, arithC_hundredninetyfour_2_1, arithC_hundredninetyfour_2_2, arithC_hundredninetyfour_2_97, arithC_hundredninetyfour_2_194, arithC_hundredninetyfour_97_1, arithC_hundredninetyfour_97_2, arithC_hundredninetyfour_97_97, arithC_hundredninetyfour_97_194, arithC_hundredninetyfour_194_1, arithC_hundredninetyfour_194_2, arithC_hundredninetyfour_194_97, arithC_hundredninetyfour_194_194]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredninetyfour_eq : primeSetUpTo 194 = insert 3 (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))))))))))))) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- The base sum at `k = 194`, `yB = 194`: exact value `4052799312059800190802292702082299373214688065590890847509383817834508537697819535931978012916831242193130477770822970835191479836558260476335710106148068469605947419643010459804098561 / 21967636757749652681144905960467225087995284103002637553792831375892184941481208109432046623085217280114078999973104127225679988021250664274036037976453492981899819640422400000000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredninetyfour_primeSetUpTo_194 :
    deltaSumOver (194) (primeSetUpTo 194) = 4052799312059800190802292702082299373214688065590890847509383817834508537697819535931978012916831242193130477770822970835191479836558260476335710106148068469605947419643010459804098561 / 21967636757749652681144905960467225087995284103002637553792831375892184941481208109432046623085217280114078999973104127225679988021250664274036037976453492981899819640422400000000000000 := by
  have hP117_hundredninetyfour_3 : ∀ q' ∈ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_3 : (3 : ℕ) ∉ (insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_3 : D2InvAtPrime (194 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_5 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_5 : (5 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_5 : D2InvAtPrime (194 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_7 : D2InvAtPrime (194 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_11 : D2InvAtPrime (194 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_13 : D2InvAtPrime (194 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_17 : D2InvAtPrime (194 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_19 : D2InvAtPrime (194 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_23 : D2InvAtPrime (194 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_29 : D2InvAtPrime (194 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_31 : D2InvAtPrime (194 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_37 : D2InvAtPrime (194 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_41 : D2InvAtPrime (194 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_43 : D2InvAtPrime (194 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_47 : D2InvAtPrime (194 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_53 : D2InvAtPrime (194 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_59 : D2InvAtPrime (194 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_61 : D2InvAtPrime (194 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_67 : D2InvAtPrime (194 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_71 : D2InvAtPrime (194 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_73 : D2InvAtPrime (194 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_79 : D2InvAtPrime (194 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_83 : ∀ q' ∈ (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_83 : (83 : ℕ) ∉ (insert 89 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_83 : D2InvAtPrime (194 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_89 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_89 : (89 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_89 : D2InvAtPrime (194 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_101 : D2InvAtPrime (194 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_103 : D2InvAtPrime (194 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_107 : D2InvAtPrime (194 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_109 : D2InvAtPrime (194 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_113 : D2InvAtPrime (194 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_127 : D2InvAtPrime (194 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_131 : D2InvAtPrime (194 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_137 : D2InvAtPrime (194 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_139 : ∀ q' ∈ (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_139 : (139 : ℕ) ∉ (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_139 : D2InvAtPrime (194 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_149 : ∀ q' ∈ (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_149 : (149 : ℕ) ∉ (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_149 : D2InvAtPrime (194 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_151 : ∀ q' ∈ (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_151 : (151 : ℕ) ∉ (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_151 : D2InvAtPrime (194 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_157 : ∀ q' ∈ (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_157 : (157 : ℕ) ∉ (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_157 : D2InvAtPrime (194 : ℤ) 157 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_163 : ∀ q' ∈ (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_163 : (163 : ℕ) ∉ (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_163 : D2InvAtPrime (194 : ℤ) 163 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_167 : ∀ q' ∈ (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_167 : (167 : ℕ) ∉ (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97}))))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_167 : D2InvAtPrime (194 : ℤ) 167 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_173 : ∀ q' ∈ (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_173 : (173 : ℕ) ∉ (insert 179 (insert 181 (insert 191 (insert 193 ({2, 97})))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_173 : D2InvAtPrime (194 : ℤ) 173 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_179 : ∀ q' ∈ (insert 181 (insert 191 (insert 193 ({2, 97}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_179 : (179 : ℕ) ∉ (insert 181 (insert 191 (insert 193 ({2, 97}))) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_179 : D2InvAtPrime (194 : ℤ) 179 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_181 : ∀ q' ∈ (insert 191 (insert 193 ({2, 97})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_181 : (181 : ℕ) ∉ (insert 191 (insert 193 ({2, 97})) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_181 : D2InvAtPrime (194 : ℤ) 181 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_191 : ∀ q' ∈ (insert 193 ({2, 97}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_191 : (191 : ℕ) ∉ (insert 193 ({2, 97}) : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_191 : D2InvAtPrime (194 : ℤ) 191 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetyfour_193 : ∀ q' ∈ ({2, 97} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm117_hundredninetyfour_193 : (193 : ℕ) ∉ ({2, 97} : Finset ℕ) := by decide
  have hD2117_hundredninetyfour_193 : D2InvAtPrime (194 : ℤ) 193 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredninetyfour_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm117_hundredninetyfour_3 hP117_hundredninetyfour_3 hD2117_hundredninetyfour_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm117_hundredninetyfour_5 hP117_hundredninetyfour_5 hD2117_hundredninetyfour_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm117_hundredninetyfour_7 hP117_hundredninetyfour_7 hD2117_hundredninetyfour_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm117_hundredninetyfour_11 hP117_hundredninetyfour_11 hD2117_hundredninetyfour_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm117_hundredninetyfour_13 hP117_hundredninetyfour_13 hD2117_hundredninetyfour_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm117_hundredninetyfour_17 hP117_hundredninetyfour_17 hD2117_hundredninetyfour_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm117_hundredninetyfour_19 hP117_hundredninetyfour_19 hD2117_hundredninetyfour_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm117_hundredninetyfour_23 hP117_hundredninetyfour_23 hD2117_hundredninetyfour_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm117_hundredninetyfour_29 hP117_hundredninetyfour_29 hD2117_hundredninetyfour_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm117_hundredninetyfour_31 hP117_hundredninetyfour_31 hD2117_hundredninetyfour_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm117_hundredninetyfour_37 hP117_hundredninetyfour_37 hD2117_hundredninetyfour_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm117_hundredninetyfour_41 hP117_hundredninetyfour_41 hD2117_hundredninetyfour_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm117_hundredninetyfour_43 hP117_hundredninetyfour_43 hD2117_hundredninetyfour_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm117_hundredninetyfour_47 hP117_hundredninetyfour_47 hD2117_hundredninetyfour_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm117_hundredninetyfour_53 hP117_hundredninetyfour_53 hD2117_hundredninetyfour_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm117_hundredninetyfour_59 hP117_hundredninetyfour_59 hD2117_hundredninetyfour_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm117_hundredninetyfour_61 hP117_hundredninetyfour_61 hD2117_hundredninetyfour_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm117_hundredninetyfour_67 hP117_hundredninetyfour_67 hD2117_hundredninetyfour_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm117_hundredninetyfour_71 hP117_hundredninetyfour_71 hD2117_hundredninetyfour_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm117_hundredninetyfour_73 hP117_hundredninetyfour_73 hD2117_hundredninetyfour_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm117_hundredninetyfour_79 hP117_hundredninetyfour_79 hD2117_hundredninetyfour_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm117_hundredninetyfour_83 hP117_hundredninetyfour_83 hD2117_hundredninetyfour_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm117_hundredninetyfour_89 hP117_hundredninetyfour_89 hD2117_hundredninetyfour_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm117_hundredninetyfour_101 hP117_hundredninetyfour_101 hD2117_hundredninetyfour_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm117_hundredninetyfour_103 hP117_hundredninetyfour_103 hD2117_hundredninetyfour_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm117_hundredninetyfour_107 hP117_hundredninetyfour_107 hD2117_hundredninetyfour_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm117_hundredninetyfour_109 hP117_hundredninetyfour_109 hD2117_hundredninetyfour_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm117_hundredninetyfour_113 hP117_hundredninetyfour_113 hD2117_hundredninetyfour_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm117_hundredninetyfour_127 hP117_hundredninetyfour_127 hD2117_hundredninetyfour_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm117_hundredninetyfour_131 hP117_hundredninetyfour_131 hD2117_hundredninetyfour_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm117_hundredninetyfour_137 hP117_hundredninetyfour_137 hD2117_hundredninetyfour_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm117_hundredninetyfour_139 hP117_hundredninetyfour_139 hD2117_hundredninetyfour_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm117_hundredninetyfour_149 hP117_hundredninetyfour_149 hD2117_hundredninetyfour_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm117_hundredninetyfour_151 hP117_hundredninetyfour_151 hD2117_hundredninetyfour_151, deltaSumOver_insert_prime (by norm_num : Nat.Prime 157) (by norm_num) hnm117_hundredninetyfour_157 hP117_hundredninetyfour_157 hD2117_hundredninetyfour_157, deltaSumOver_insert_prime (by norm_num : Nat.Prime 163) (by norm_num) hnm117_hundredninetyfour_163 hP117_hundredninetyfour_163 hD2117_hundredninetyfour_163, deltaSumOver_insert_prime (by norm_num : Nat.Prime 167) (by norm_num) hnm117_hundredninetyfour_167 hP117_hundredninetyfour_167 hD2117_hundredninetyfour_167, deltaSumOver_insert_prime (by norm_num : Nat.Prime 173) (by norm_num) hnm117_hundredninetyfour_173 hP117_hundredninetyfour_173 hD2117_hundredninetyfour_173, deltaSumOver_insert_prime (by norm_num : Nat.Prime 179) (by norm_num) hnm117_hundredninetyfour_179 hP117_hundredninetyfour_179 hD2117_hundredninetyfour_179, deltaSumOver_insert_prime (by norm_num : Nat.Prime 181) (by norm_num) hnm117_hundredninetyfour_181 hP117_hundredninetyfour_181 hD2117_hundredninetyfour_181, deltaSumOver_insert_prime (by norm_num : Nat.Prime 191) (by norm_num) hnm117_hundredninetyfour_191 hP117_hundredninetyfour_191 hD2117_hundredninetyfour_191, deltaSumOver_insert_prime (by norm_num : Nat.Prime 193) (by norm_num) hnm117_hundredninetyfour_193 hP117_hundredninetyfour_193 hD2117_hundredninetyfour_193, deltaSumOver_hundredninetyfour_2_97]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 194`** (`yB = 194`, value `4052799312059800190802292702082299373214688065590890847509383817834508537697819535931978012916831242193130477770822970835191479836558260476335710106148068469605947419643010459804098561 / 21967636757749652681144905960467225087995284103002637553792831375892184941481208109432046623085217280114078999973104127225679988021250664274036037976453492981899819640422400000000000000` > 0). -/
theorem deltaBasePosFour_hundredninetyfour : DeltaBasePosFour (194 : ℤ) := by
  refine ⟨194, by norm_num, ?_⟩
  rw [deltaSumOver_hundredninetyfour_primeSetUpTo_194]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 97 (194 : ℚ) = 1`, witness prime `97` for `HrAll`. -/
theorem padicValRat_97_hundredninetyfour : padicValRat 97 (194 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  have hc : padicValRat 97 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 97)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (97 ∣ 2) by norm_num)]
  have hrval : padicValRat 97 (97 : ℚ) = 1 := by
    have h := padicValRat.self (p := 97) (by norm_num : (1 : ℕ) < 97)
    simpa using h
  rw [show (194 : ℚ) = (2) * 97 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), hc, hrval]
  norm_num

/-- **`HrAll 194` discharged** (witness prime 97, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredninetyfour : HrAll (194 : ℤ) :=
  HrAll_of_val_mem ⟨97, by norm_num, by norm_num, Or.inl padicValRat_97_hundredninetyfour⟩

/-- **Master-route corollary at `k = 194`: `(A 194).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 194`, `AbcConjecture`, and `HTADFour 194`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredninetyfour_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (194 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (194 : ℤ)) :
    (A (194 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨97, by norm_num⟩ hrAll_hundredninetyfour deltaBasePosFour_hundredninetyfour hU habc hhtad

/-! ## k = 190 (witness prime 5, base primes {2, 5, 19}) -/

theorem squarefree117_hundredninety_nat_95 : Squarefree (95 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 95 := Nat.le_of_dvd (by norm_num) hx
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

theorem squarefree117_hundredninety_nat_190 : Squarefree (190 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 190 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 14 := by
    by_contra h
    have hb : 14 ≤ x := by omega
    have hbb : 14 * 14 ≤ x * x := Nat.mul_le_mul hb hb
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
  · norm_num at hx

theorem sqfInt117_hundredninety_base_95 : sqfInt (95 : ℤ) = 95 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree117_hundredninety_nat_95)
theorem sqfInt117_hundredninety_base_190 : sqfInt (190 : ℤ) = 190 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree117_hundredninety_nat_190)
theorem sqfInt117_hundredninety_self : sqfInt (190 : ℤ) = 190 := sqfInt117_hundredninety_base_190
theorem sqfInt117_hundredninety_four : sqfInt (760 : ℤ) = 190 := by
  rw [show (760 : ℤ) = (190 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt117_hundredninety_self]
theorem sqfInt117_hundredninety_190 : sqfInt (190 : ℤ) = 190 := sqfInt117_hundredninety_base_190
theorem sqfInt117_hundredninety_neg_190 : sqfInt (-190 : ℤ) = -190 := by
  rw [show (-190 : ℤ) = -(190 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_190]
theorem sqfInt117_hundredninety_380 : sqfInt (380 : ℤ) = 95 := by
  rw [show (380 : ℤ) = (95 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_95]
theorem sqfInt117_hundredninety_neg_380 : sqfInt (-380 : ℤ) = -95 := by
  rw [show (-380 : ℤ) = -(380 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_380]
theorem sqfInt117_hundredninety_6080 : sqfInt (6080 : ℤ) = 95 := by
  rw [show (6080 : ℤ) = (95 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_95]
theorem sqfInt117_hundredninety_neg_6080 : sqfInt (-6080 : ℤ) = -95 := by
  rw [show (-6080 : ℤ) = -(6080 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_6080]
theorem sqfInt117_hundredninety_99614720 : sqfInt (99614720 : ℤ) = 95 := by
  rw [show (99614720 : ℤ) = (95 : ℤ) * (1024 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_95]
theorem sqfInt117_hundredninety_neg_99614720 : sqfInt (-99614720 : ℤ) = -95 := by
  rw [show (-99614720 : ℤ) = -(99614720 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_99614720]
theorem sqfInt117_hundredninety_247609900000 : sqfInt (247609900000 : ℤ) = 190 := by
  rw [show (247609900000 : ℤ) = (190 : ℤ) * (36100 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_190]
theorem sqfInt117_hundredninety_neg_247609900000 : sqfInt (-247609900000 : ℤ) = -190 := by
  rw [show (-247609900000 : ℤ) = -(247609900000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_247609900000]
theorem sqfInt117_hundredninety_495219800000 : sqfInt (495219800000 : ℤ) = 95 := by
  rw [show (495219800000 : ℤ) = (95 : ℤ) * (72200 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_95]
theorem sqfInt117_hundredninety_neg_495219800000 : sqfInt (-495219800000 : ℤ) = -95 := by
  rw [show (-495219800000 : ℤ) = -(495219800000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_495219800000]
theorem sqfInt117_hundredninety_129818899251200000 : sqfInt (129818899251200000 : ℤ) = 95 := by
  rw [show (129818899251200000 : ℤ) = (95 : ℤ) * (36966400 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_95]
theorem sqfInt117_hundredninety_neg_129818899251200000 : sqfInt (-129818899251200000 : ℤ) = -95 := by
  rw [show (-129818899251200000 : ℤ) = -(129818899251200000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_129818899251200000]
theorem sqfInt117_hundredninety_7526675438855112071386675281920 : sqfInt (7526675438855112071386675281920 : ℤ) = 95 := by
  rw [show (7526675438855112071386675281920 : ℤ) = (95 : ℤ) * (281474976710656 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_95]
theorem sqfInt117_hundredninety_neg_7526675438855112071386675281920 : sqfInt (-7526675438855112071386675281920 : ℤ) = -95 := by
  rw [show (-7526675438855112071386675281920 : ℤ) = -(7526675438855112071386675281920 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_7526675438855112071386675281920]
theorem sqfInt117_hundredninety_19784196556603135891239790000000000000000000 : sqfInt (19784196556603135891239790000000000000000000 : ℤ) = 190 := by
  rw [show (19784196556603135891239790000000000000000000 : ℤ) = (190 : ℤ) * (322687697779000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_190]
theorem sqfInt117_hundredninety_neg_19784196556603135891239790000000000000000000 : sqfInt (-19784196556603135891239790000000000000000000 : ℤ) = -190 := by
  rw [show (-19784196556603135891239790000000000000000000 : ℤ) = -(19784196556603135891239790000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_19784196556603135891239790000000000000000000]
theorem sqfInt117_hundredninety_39568393113206271782479580000000000000000000 : sqfInt (39568393113206271782479580000000000000000000 : ℤ) = 95 := by
  rw [show (39568393113206271782479580000000000000000000 : ℤ) = (95 : ℤ) * (645375395558000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_95]
theorem sqfInt117_hundredninety_neg_39568393113206271782479580000000000000000000 : sqfInt (-39568393113206271782479580000000000000000000 : ℤ) = -95 := by
  rw [show (-39568393113206271782479580000000000000000000 : ℤ) = -(39568393113206271782479580000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_39568393113206271782479580000000000000000000]
theorem sqfInt117_hundredninety_633094289811300348519673280000000000000000000 : sqfInt (633094289811300348519673280000000000000000000 : ℤ) = 95 := by
  rw [show (633094289811300348519673280000000000000000000 : ℤ) = (95 : ℤ) * (2581501582232000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_95]
theorem sqfInt117_hundredninety_neg_633094289811300348519673280000000000000000000 : sqfInt (-633094289811300348519673280000000000000000000 : ℤ) = -95 := by
  rw [show (-633094289811300348519673280000000000000000000 : ℤ) = -(633094289811300348519673280000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_633094289811300348519673280000000000000000000]
theorem sqfInt117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : sqfInt (3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = 190 := by
  rw [show (3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = (190 : ℤ) * (126304622388190033921038609136539032116937502000452224368853900000000000000000000000000000000000000000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_190]
theorem sqfInt117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : sqfInt (-3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = -190 := by
  rw [show (-3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = -(3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
theorem sqfInt117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : sqfInt (6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = 95 := by
  rw [show (6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = (95 : ℤ) * (252609244776380067842077218273078064233875004000904448737707800000000000000000000000000000000000000000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninety_base_95]
theorem sqfInt117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : sqfInt (-6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = -95 := by
  rw [show (-6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = -(6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem disc117_hundredninety_190 : (quadDisc (sqfInt (190 : ℤ))).natAbs = 760 := by
  rw [sqfInt117_hundredninety_190]; norm_num [quadDisc]
theorem disc117_hundredninety_380 : (quadDisc (sqfInt (380 : ℤ))).natAbs = 380 := by
  rw [sqfInt117_hundredninety_380]; norm_num [quadDisc]
theorem disc117_hundredninety_6080 : (quadDisc (sqfInt (6080 : ℤ))).natAbs = 380 := by
  rw [sqfInt117_hundredninety_6080]; norm_num [quadDisc]
theorem disc117_hundredninety_99614720 : (quadDisc (sqfInt (99614720 : ℤ))).natAbs = 380 := by
  rw [sqfInt117_hundredninety_99614720]; norm_num [quadDisc]
theorem disc117_hundredninety_247609900000 : (quadDisc (sqfInt (247609900000 : ℤ))).natAbs = 760 := by
  rw [sqfInt117_hundredninety_247609900000]; norm_num [quadDisc]
theorem disc117_hundredninety_495219800000 : (quadDisc (sqfInt (495219800000 : ℤ))).natAbs = 380 := by
  rw [sqfInt117_hundredninety_495219800000]; norm_num [quadDisc]
theorem disc117_hundredninety_129818899251200000 : (quadDisc (sqfInt (129818899251200000 : ℤ))).natAbs = 380 := by
  rw [sqfInt117_hundredninety_129818899251200000]; norm_num [quadDisc]
theorem disc117_hundredninety_7526675438855112071386675281920 : (quadDisc (sqfInt (7526675438855112071386675281920 : ℤ))).natAbs = 380 := by
  rw [sqfInt117_hundredninety_7526675438855112071386675281920]; norm_num [quadDisc]
theorem disc117_hundredninety_19784196556603135891239790000000000000000000 : (quadDisc (sqfInt (19784196556603135891239790000000000000000000 : ℤ))).natAbs = 760 := by
  rw [sqfInt117_hundredninety_19784196556603135891239790000000000000000000]; norm_num [quadDisc]
theorem disc117_hundredninety_39568393113206271782479580000000000000000000 : (quadDisc (sqfInt (39568393113206271782479580000000000000000000 : ℤ))).natAbs = 380 := by
  rw [sqfInt117_hundredninety_39568393113206271782479580000000000000000000]; norm_num [quadDisc]
theorem disc117_hundredninety_633094289811300348519673280000000000000000000 : (quadDisc (sqfInt (633094289811300348519673280000000000000000000 : ℤ))).natAbs = 380 := by
  rw [sqfInt117_hundredninety_633094289811300348519673280000000000000000000]; norm_num [quadDisc]
theorem disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : (quadDisc (sqfInt (3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ))).natAbs = 760 := by
  rw [sqfInt117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : (quadDisc (sqfInt (6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ))).natAbs = 380 := by
  rw [sqfInt117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_190 : (quadDisc (sqfInt (-190 : ℤ))).natAbs = 760 := by
  rw [sqfInt117_hundredninety_neg_190]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_380 : (quadDisc (sqfInt (-380 : ℤ))).natAbs = 95 := by
  rw [sqfInt117_hundredninety_neg_380]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_6080 : (quadDisc (sqfInt (-6080 : ℤ))).natAbs = 95 := by
  rw [sqfInt117_hundredninety_neg_6080]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_99614720 : (quadDisc (sqfInt (-99614720 : ℤ))).natAbs = 95 := by
  rw [sqfInt117_hundredninety_neg_99614720]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_247609900000 : (quadDisc (sqfInt (-247609900000 : ℤ))).natAbs = 760 := by
  rw [sqfInt117_hundredninety_neg_247609900000]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_495219800000 : (quadDisc (sqfInt (-495219800000 : ℤ))).natAbs = 95 := by
  rw [sqfInt117_hundredninety_neg_495219800000]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_129818899251200000 : (quadDisc (sqfInt (-129818899251200000 : ℤ))).natAbs = 95 := by
  rw [sqfInt117_hundredninety_neg_129818899251200000]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_7526675438855112071386675281920 : (quadDisc (sqfInt (-7526675438855112071386675281920 : ℤ))).natAbs = 95 := by
  rw [sqfInt117_hundredninety_neg_7526675438855112071386675281920]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_19784196556603135891239790000000000000000000 : (quadDisc (sqfInt (-19784196556603135891239790000000000000000000 : ℤ))).natAbs = 760 := by
  rw [sqfInt117_hundredninety_neg_19784196556603135891239790000000000000000000]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_39568393113206271782479580000000000000000000 : (quadDisc (sqfInt (-39568393113206271782479580000000000000000000 : ℤ))).natAbs = 95 := by
  rw [sqfInt117_hundredninety_neg_39568393113206271782479580000000000000000000]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_633094289811300348519673280000000000000000000 : (quadDisc (sqfInt (-633094289811300348519673280000000000000000000 : ℤ))).natAbs = 95 := by
  rw [sqfInt117_hundredninety_neg_633094289811300348519673280000000000000000000]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : (quadDisc (sqfInt (-3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ))).natAbs = 760 := by
  rw [sqfInt117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : (quadDisc (sqfInt (-6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ))).natAbs = 95 := by
  rw [sqfInt117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]; norm_num [quadDisc]

theorem not_quarticArith117_hundredninety (l : ℕ) : ¬ quarticArith l (190 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt117_hundredninety_self] at h <;> norm_num at h
theorem not_quarticArith117_hundredninety_four (l : ℕ) : ¬ quarticArith l (760 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt117_hundredninety_four] at h <;> norm_num at h

theorem factorization117_hundredninety_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization117_hundredninety_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization117_hundredninety_19 : (19 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization117_hundredninety_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization117_hundredninety_38 : (38 : ℕ).factorization 2 = 1 := by
  rw [show (38 : ℕ) = 2 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]
theorem factorization117_hundredninety_76 : (76 : ℕ).factorization 2 = 2 := by
  rw [show (76 : ℕ) = 2 ^ 2 * 19 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]
theorem factorization117_hundredninety_95 : (95 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization117_hundredninety_190 : (190 : ℕ).factorization 2 = 1 := by
  rw [show (190 : ℕ) = 2 * 95 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 95) by norm_num)]
theorem factorization117_hundredninety_380 : (380 : ℕ).factorization 2 = 2 := by
  rw [show (380 : ℕ) = 2 ^ 2 * 95 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 95) by norm_num)]

theorem multiplicity117_hundredninety_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization117_hundredninety_10
theorem multiplicity117_hundredninety_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization117_hundredninety_20
theorem multiplicity117_hundredninety_38 : multiplicity 2 (38 : ℕ) = 1 := by
  rw [← Nat.factorization_def 38 Nat.prime_two]; exact factorization117_hundredninety_38
theorem multiplicity117_hundredninety_76 : multiplicity 2 (76 : ℕ) = 2 := by
  rw [← Nat.factorization_def 76 Nat.prime_two]; exact factorization117_hundredninety_76
theorem multiplicity117_hundredninety_190 : multiplicity 2 (190 : ℕ) = 1 := by
  rw [← Nat.factorization_def 190 Nat.prime_two]; exact factorization117_hundredninety_190
theorem multiplicity117_hundredninety_380 : multiplicity 2 (380 : ℕ) = 2 := by
  rw [← Nat.factorization_def 380 Nat.prime_two]; exact factorization117_hundredninety_380

theorem oddPart117_hundredninety_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization117_hundredninety_5]; norm_num
theorem oddPart117_hundredninety_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization117_hundredninety_10]; norm_num
theorem oddPart117_hundredninety_19 : oddPartN 19 = 19 := by
  unfold oddPartN; rw [factorization117_hundredninety_19]; norm_num
theorem oddPart117_hundredninety_38 : oddPartN 38 = 19 := by
  unfold oddPartN; rw [factorization117_hundredninety_38]; norm_num
theorem oddPart117_hundredninety_95 : oddPartN 95 = 95 := by
  unfold oddPartN; rw [factorization117_hundredninety_95]; norm_num
theorem oddPart117_hundredninety_190 : oddPartN 190 = 95 := by
  unfold oddPartN; rw [factorization117_hundredninety_190]; norm_num
theorem totient117_hundredninety_10 : (10 : ℕ).totient = 4 := by decide
theorem totient117_hundredninety_20 : (20 : ℕ).totient = 8 := by decide
theorem totient117_hundredninety_38 : (38 : ℕ).totient = 18 := by decide
theorem totient117_hundredninety_76 : (76 : ℕ).totient = 36 := by decide
theorem totient117_hundredninety_190 : (190 : ℕ).totient = 72 := by decide
set_option maxRecDepth 8192 in
theorem totient117_hundredninety_380 : (380 : ℕ).totient = 144 := by decide

theorem d2arith_hundredninety_1_1 : d2arith 1 1 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_1_2 : d2arith 1 2 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_1_5 : d2arith 1 5 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_1_10 : d2arith 1 10 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_1_19 : d2arith 1 19 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_1_38 : d2arith 1 38 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_1_95 : d2arith 1 95 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_1_190 : d2arith 1 190 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_2_1 : d2arith 2 1 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_2_2 : d2arith 2 2 (190) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_2_5 : d2arith 2 5 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_2_10 : d2arith 2 10 (190) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_2_19 : d2arith 2 19 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_2_38 : d2arith 2 38 (190) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_2_95 : d2arith 2 95 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_2_190 : d2arith 2 190 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_5_1 : d2arith 5 1 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_5_2 : d2arith 5 2 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_5_5 : d2arith 5 5 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_5_10 : d2arith 5 10 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_5_19 : d2arith 5 19 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_5_38 : d2arith 5 38 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_5_95 : d2arith 5 95 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_5_190 : d2arith 5 190 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_10_1 : d2arith 10 1 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_10_2 : d2arith 10 2 (190) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_10_5 : d2arith 10 5 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_10_10 : d2arith 10 10 (190) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_10_19 : d2arith 10 19 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_10_38 : d2arith 10 38 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_10_95 : d2arith 10 95 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_10_190 : d2arith 10 190 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_19_1 : d2arith 19 1 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_19_2 : d2arith 19 2 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_19_5 : d2arith 19 5 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_19_10 : d2arith 19 10 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_19_19 : d2arith 19 19 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_19_38 : d2arith 19 38 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_19_95 : d2arith 19 95 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_19_190 : d2arith 19 190 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_38_1 : d2arith 38 1 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_38_2 : d2arith 38 2 (190) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_38_5 : d2arith 38 5 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_38_10 : d2arith 38 10 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_38_19 : d2arith 38 19 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_38_38 : d2arith 38 38 (190) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_38_95 : d2arith 38 95 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_38_190 : d2arith 38 190 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_95_1 : d2arith 95 1 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_95_2 : d2arith 95 2 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_95_5 : d2arith 95 5 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_95_10 : d2arith 95 10 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_95_19 : d2arith 95 19 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_95_38 : d2arith 95 38 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_95_95 : d2arith 95 95 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_95_190 : d2arith 95 190 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_190_1 : d2arith 190 1 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_190_2 : d2arith 190 2 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_190_5 : d2arith 190 5 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_190_10 : d2arith 190 10 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_190_19 : d2arith 190 19 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_190_38 : d2arith 190 38 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_190_95 : d2arith 190 95 (190) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninety_190_190 : d2arith 190 190 (190) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninety_190, disc117_hundredninety_380, disc117_hundredninety_6080, disc117_hundredninety_99614720, disc117_hundredninety_247609900000, disc117_hundredninety_495219800000, disc117_hundredninety_129818899251200000, disc117_hundredninety_7526675438855112071386675281920, disc117_hundredninety_19784196556603135891239790000000000000000000, disc117_hundredninety_39568393113206271782479580000000000000000000, disc117_hundredninety_633094289811300348519673280000000000000000000, disc117_hundredninety_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_190, disc117_hundredninety_neg_380, disc117_hundredninety_neg_6080, disc117_hundredninety_neg_99614720, disc117_hundredninety_neg_247609900000, disc117_hundredninety_neg_495219800000, disc117_hundredninety_neg_129818899251200000, disc117_hundredninety_neg_7526675438855112071386675281920, disc117_hundredninety_neg_19784196556603135891239790000000000000000000, disc117_hundredninety_neg_39568393113206271782479580000000000000000000, disc117_hundredninety_neg_633094289811300348519673280000000000000000000, disc117_hundredninety_neg_3031042950958422278085690025037847498789181669832649574929470668745534039494303599042280448515637490511123208558075913589900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, disc117_hundredninety_neg_6062085901916844556171380050075694997578363339665299149858941337491068078988607198084560897031274981022246417116151827179800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninety_10, multiplicity117_hundredninety_20, multiplicity117_hundredninety_38, multiplicity117_hundredninety_76, multiplicity117_hundredninety_190, multiplicity117_hundredninety_380, not_quarticArith117_hundredninety, not_quarticArith117_hundredninety_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredninety_1_1 : arithC (190) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_1_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_1_2 : arithC (190) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_1_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_1_5 : arithC (190) 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_1_5, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_1_10 : arithC (190) 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_1_10, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_1_19 : arithC (190) 1 19 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_1_19, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_1_38 : arithC (190) 1 38 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_1_38, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_1_95 : arithC (190) 1 95 = 1 / 13680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_1_95, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_1_190 : arithC (190) 1 190 = 1 / 54720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_1_190, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_2_1 : arithC (190) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_2_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_2_2 : arithC (190) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_2_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_2_5 : arithC (190) 2 5 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_2_5, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_2_10 : arithC (190) 2 10 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_2_10, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_2_19 : arithC (190) 2 19 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_2_19, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_2_38 : arithC (190) 2 38 = 1 / 5472 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_2_38, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_2_95 : arithC (190) 2 95 = 1 / 27360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_2_95, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_2_190 : arithC (190) 2 190 = 1 / 54720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_2_190, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_5_1 : arithC (190) 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_5_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_5_2 : arithC (190) 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_5_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_5_5 : arithC (190) 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_5_5, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_5_10 : arithC (190) 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_5_10, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_5_19 : arithC (190) 5 19 = 1 / 13680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_5_19, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_5_38 : arithC (190) 5 38 = 1 / 54720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_5_38, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_5_95 : arithC (190) 5 95 = 1 / 68400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_5_95, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_5_190 : arithC (190) 5 190 = 1 / 273600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_5_190, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_10_1 : arithC (190) 10 1 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_10_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_10_2 : arithC (190) 10 2 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_10_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_10_5 : arithC (190) 10 5 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_10_5, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_10_10 : arithC (190) 10 10 = 1 / 1600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_10_10, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_10_19 : arithC (190) 10 19 = 1 / 27360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_10_19, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_10_38 : arithC (190) 10 38 = 1 / 54720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_10_38, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_10_95 : arithC (190) 10 95 = 1 / 136800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_10_95, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_10_190 : arithC (190) 10 190 = 1 / 273600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_10_190, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_19_1 : arithC (190) 19 1 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_19_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_19_2 : arithC (190) 19 2 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_19_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_19_5 : arithC (190) 19 5 = 1 / 13680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_19_5, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_19_10 : arithC (190) 19 10 = 1 / 54720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_19_10, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_19_19 : arithC (190) 19 19 = 1 / 12996 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_19_19, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_19_38 : arithC (190) 19 38 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_19_38, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_19_95 : arithC (190) 19 95 = 1 / 259920 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_19_95, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_19_190 : arithC (190) 19 190 = 1 / 1039680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_19_190, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_38_1 : arithC (190) 38 1 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_38_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_38_2 : arithC (190) 38 2 = 1 / 5472 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_38_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_38_5 : arithC (190) 38 5 = 1 / 27360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_38_5, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_38_10 : arithC (190) 38 10 = 1 / 54720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_38_10, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_38_19 : arithC (190) 38 19 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_38_19, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_38_38 : arithC (190) 38 38 = 1 / 103968 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_38_38, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_38_95 : arithC (190) 38 95 = 1 / 519840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_38_95, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_38_190 : arithC (190) 38 190 = 1 / 1039680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_38_190, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_95_1 : arithC (190) 95 1 = 1 / 13680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_95_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_95_2 : arithC (190) 95 2 = 1 / 54720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_95_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_95_5 : arithC (190) 95 5 = 1 / 68400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_95_5, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_95_10 : arithC (190) 95 10 = 1 / 273600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_95_10, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_95_19 : arithC (190) 95 19 = 1 / 259920 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_95_19, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_95_38 : arithC (190) 95 38 = 1 / 1039680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_95_38, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_95_95 : arithC (190) 95 95 = 1 / 1299600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_95_95, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_95_190 : arithC (190) 95 190 = 1 / 5198400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_95_190, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_190_1 : arithC (190) 190 1 = 1 / 27360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_190_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_190_2 : arithC (190) 190 2 = 1 / 54720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_190_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_190_5 : arithC (190) 190 5 = 1 / 136800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_190_5, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_190_10 : arithC (190) 190 10 = 1 / 273600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_190_10, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_190_19 : arithC (190) 190 19 = 1 / 519840 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_190_19, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_190_38 : arithC (190) 190 38 = 1 / 1039680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_190_38, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_190_95 : arithC (190) 190 95 = 1 / 2599200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_190_95, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]
theorem arithC_hundredninety_190_190 : arithC (190) 190 190 = 1 / 5198400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninety_190_190, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninety_5, oddPart117_hundredninety_10, oddPart117_hundredninety_19, oddPart117_hundredninety_38, oddPart117_hundredninety_95, oddPart117_hundredninety_190, totient_two_val, totient_four_val, totient117_hundredninety_10, totient117_hundredninety_20, totient117_hundredninety_38, totient117_hundredninety_76, totient117_hundredninety_190, totient117_hundredninety_380]

theorem deltaSumOver_hundredninety_2_5_19 : deltaSumOver (190) {2, 5, 19} = 1469711 / 5198400 := by
  have hpow : ({2, 5, 19} : Finset ℕ).powerset = {∅, {2}, {5}, {19}, {2, 5}, {2, 19}, {5, 19}, {2, 5, 19}} := by decide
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
  norm_num [arithC_hundredninety_1_1, arithC_hundredninety_1_2, arithC_hundredninety_1_5, arithC_hundredninety_1_10, arithC_hundredninety_1_19, arithC_hundredninety_1_38, arithC_hundredninety_1_95, arithC_hundredninety_1_190, arithC_hundredninety_2_1, arithC_hundredninety_2_2, arithC_hundredninety_2_5, arithC_hundredninety_2_10, arithC_hundredninety_2_19, arithC_hundredninety_2_38, arithC_hundredninety_2_95, arithC_hundredninety_2_190, arithC_hundredninety_5_1, arithC_hundredninety_5_2, arithC_hundredninety_5_5, arithC_hundredninety_5_10, arithC_hundredninety_5_19, arithC_hundredninety_5_38, arithC_hundredninety_5_95, arithC_hundredninety_5_190, arithC_hundredninety_10_1, arithC_hundredninety_10_2, arithC_hundredninety_10_5, arithC_hundredninety_10_10, arithC_hundredninety_10_19, arithC_hundredninety_10_38, arithC_hundredninety_10_95, arithC_hundredninety_10_190, arithC_hundredninety_19_1, arithC_hundredninety_19_2, arithC_hundredninety_19_5, arithC_hundredninety_19_10, arithC_hundredninety_19_19, arithC_hundredninety_19_38, arithC_hundredninety_19_95, arithC_hundredninety_19_190, arithC_hundredninety_38_1, arithC_hundredninety_38_2, arithC_hundredninety_38_5, arithC_hundredninety_38_10, arithC_hundredninety_38_19, arithC_hundredninety_38_38, arithC_hundredninety_38_95, arithC_hundredninety_38_190, arithC_hundredninety_95_1, arithC_hundredninety_95_2, arithC_hundredninety_95_5, arithC_hundredninety_95_10, arithC_hundredninety_95_19, arithC_hundredninety_95_38, arithC_hundredninety_95_95, arithC_hundredninety_95_190, arithC_hundredninety_190_1, arithC_hundredninety_190_2, arithC_hundredninety_190_5, arithC_hundredninety_190_10, arithC_hundredninety_190_19, arithC_hundredninety_190_38, arithC_hundredninety_190_95, arithC_hundredninety_190_190]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredninety_eq : primeSetUpTo 190 = insert 3 (insert 7 (insert 11 (insert 13 (insert 17 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))))))))))))) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- The base sum at `k = 190`, `yB = 190`: exact value `81261492272145281213206049722604952177227083103093517083535890718698497484283183013294721517322342339596063304227578397582139862644597858699898156872929939501555564926910103 / 440487451630618687984199470493183096568407260823161228094813635877591250518754316718046475701197408670803776994512384129758700556319645239211477190781206140026880000000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredninety_primeSetUpTo_190 :
    deltaSumOver (190) (primeSetUpTo 190) = 81261492272145281213206049722604952177227083103093517083535890718698497484283183013294721517322342339596063304227578397582139862644597858699898156872929939501555564926910103 / 440487451630618687984199470493183096568407260823161228094813635877591250518754316718046475701197408670803776994512384129758700556319645239211477190781206140026880000000000000 := by
  have hP117_hundredninety_3 : ∀ q' ∈ (insert 7 (insert 11 (insert 13 (insert 17 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_3 : (3 : ℕ) ∉ (insert 7 (insert 11 (insert 13 (insert 17 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_3 : D2InvAtPrime (190 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_7 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_7 : (7 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_7 : D2InvAtPrime (190 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_11 : D2InvAtPrime (190 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_13 : ∀ q' ∈ (insert 17 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_13 : (13 : ℕ) ∉ (insert 17 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_13 : D2InvAtPrime (190 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_17 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_17 : (17 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_17 : D2InvAtPrime (190 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_23 : D2InvAtPrime (190 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_29 : D2InvAtPrime (190 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_31 : D2InvAtPrime (190 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_37 : D2InvAtPrime (190 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_41 : D2InvAtPrime (190 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_43 : D2InvAtPrime (190 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_47 : D2InvAtPrime (190 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_53 : D2InvAtPrime (190 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_59 : D2InvAtPrime (190 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_61 : D2InvAtPrime (190 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_67 : D2InvAtPrime (190 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_71 : D2InvAtPrime (190 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_73 : D2InvAtPrime (190 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_79 : D2InvAtPrime (190 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_83 : D2InvAtPrime (190 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_89 : D2InvAtPrime (190 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_97 : D2InvAtPrime (190 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_101 : D2InvAtPrime (190 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_103 : D2InvAtPrime (190 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_107 : D2InvAtPrime (190 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_109 : D2InvAtPrime (190 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_113 : D2InvAtPrime (190 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_127 : D2InvAtPrime (190 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_131 : D2InvAtPrime (190 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_137 : D2InvAtPrime (190 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_139 : ∀ q' ∈ (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_139 : (139 : ℕ) ∉ (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_139 : D2InvAtPrime (190 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_149 : ∀ q' ∈ (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_149 : (149 : ℕ) ∉ (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_149 : D2InvAtPrime (190 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_151 : ∀ q' ∈ (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_151 : (151 : ℕ) ∉ (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_151 : D2InvAtPrime (190 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_157 : ∀ q' ∈ (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_157 : (157 : ℕ) ∉ (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19}))))) : Finset ℕ) := by decide
  have hD2117_hundredninety_157 : D2InvAtPrime (190 : ℤ) 157 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_163 : ∀ q' ∈ (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_163 : (163 : ℕ) ∉ (insert 167 (insert 173 (insert 179 (insert 181 ({2, 5, 19})))) : Finset ℕ) := by decide
  have hD2117_hundredninety_163 : D2InvAtPrime (190 : ℤ) 163 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_167 : ∀ q' ∈ (insert 173 (insert 179 (insert 181 ({2, 5, 19}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_167 : (167 : ℕ) ∉ (insert 173 (insert 179 (insert 181 ({2, 5, 19}))) : Finset ℕ) := by decide
  have hD2117_hundredninety_167 : D2InvAtPrime (190 : ℤ) 167 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_173 : ∀ q' ∈ (insert 179 (insert 181 ({2, 5, 19})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_173 : (173 : ℕ) ∉ (insert 179 (insert 181 ({2, 5, 19})) : Finset ℕ) := by decide
  have hD2117_hundredninety_173 : D2InvAtPrime (190 : ℤ) 173 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_179 : ∀ q' ∈ (insert 181 ({2, 5, 19}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_179 : (179 : ℕ) ∉ (insert 181 ({2, 5, 19}) : Finset ℕ) := by decide
  have hD2117_hundredninety_179 : D2InvAtPrime (190 : ℤ) 179 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninety_181 : ∀ q' ∈ ({2, 5, 19} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninety_181 : (181 : ℕ) ∉ ({2, 5, 19} : Finset ℕ) := by decide
  have hD2117_hundredninety_181 : D2InvAtPrime (190 : ℤ) 181 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredninety_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm117_hundredninety_3 hP117_hundredninety_3 hD2117_hundredninety_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm117_hundredninety_7 hP117_hundredninety_7 hD2117_hundredninety_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm117_hundredninety_11 hP117_hundredninety_11 hD2117_hundredninety_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm117_hundredninety_13 hP117_hundredninety_13 hD2117_hundredninety_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm117_hundredninety_17 hP117_hundredninety_17 hD2117_hundredninety_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm117_hundredninety_23 hP117_hundredninety_23 hD2117_hundredninety_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm117_hundredninety_29 hP117_hundredninety_29 hD2117_hundredninety_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm117_hundredninety_31 hP117_hundredninety_31 hD2117_hundredninety_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm117_hundredninety_37 hP117_hundredninety_37 hD2117_hundredninety_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm117_hundredninety_41 hP117_hundredninety_41 hD2117_hundredninety_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm117_hundredninety_43 hP117_hundredninety_43 hD2117_hundredninety_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm117_hundredninety_47 hP117_hundredninety_47 hD2117_hundredninety_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm117_hundredninety_53 hP117_hundredninety_53 hD2117_hundredninety_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm117_hundredninety_59 hP117_hundredninety_59 hD2117_hundredninety_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm117_hundredninety_61 hP117_hundredninety_61 hD2117_hundredninety_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm117_hundredninety_67 hP117_hundredninety_67 hD2117_hundredninety_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm117_hundredninety_71 hP117_hundredninety_71 hD2117_hundredninety_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm117_hundredninety_73 hP117_hundredninety_73 hD2117_hundredninety_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm117_hundredninety_79 hP117_hundredninety_79 hD2117_hundredninety_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm117_hundredninety_83 hP117_hundredninety_83 hD2117_hundredninety_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm117_hundredninety_89 hP117_hundredninety_89 hD2117_hundredninety_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm117_hundredninety_97 hP117_hundredninety_97 hD2117_hundredninety_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm117_hundredninety_101 hP117_hundredninety_101 hD2117_hundredninety_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm117_hundredninety_103 hP117_hundredninety_103 hD2117_hundredninety_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm117_hundredninety_107 hP117_hundredninety_107 hD2117_hundredninety_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm117_hundredninety_109 hP117_hundredninety_109 hD2117_hundredninety_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm117_hundredninety_113 hP117_hundredninety_113 hD2117_hundredninety_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm117_hundredninety_127 hP117_hundredninety_127 hD2117_hundredninety_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm117_hundredninety_131 hP117_hundredninety_131 hD2117_hundredninety_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm117_hundredninety_137 hP117_hundredninety_137 hD2117_hundredninety_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm117_hundredninety_139 hP117_hundredninety_139 hD2117_hundredninety_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm117_hundredninety_149 hP117_hundredninety_149 hD2117_hundredninety_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm117_hundredninety_151 hP117_hundredninety_151 hD2117_hundredninety_151, deltaSumOver_insert_prime (by norm_num : Nat.Prime 157) (by norm_num) hnm117_hundredninety_157 hP117_hundredninety_157 hD2117_hundredninety_157, deltaSumOver_insert_prime (by norm_num : Nat.Prime 163) (by norm_num) hnm117_hundredninety_163 hP117_hundredninety_163 hD2117_hundredninety_163, deltaSumOver_insert_prime (by norm_num : Nat.Prime 167) (by norm_num) hnm117_hundredninety_167 hP117_hundredninety_167 hD2117_hundredninety_167, deltaSumOver_insert_prime (by norm_num : Nat.Prime 173) (by norm_num) hnm117_hundredninety_173 hP117_hundredninety_173 hD2117_hundredninety_173, deltaSumOver_insert_prime (by norm_num : Nat.Prime 179) (by norm_num) hnm117_hundredninety_179 hP117_hundredninety_179 hD2117_hundredninety_179, deltaSumOver_insert_prime (by norm_num : Nat.Prime 181) (by norm_num) hnm117_hundredninety_181 hP117_hundredninety_181 hD2117_hundredninety_181, deltaSumOver_hundredninety_2_5_19]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 190`** (`yB = 190`, value `81261492272145281213206049722604952177227083103093517083535890718698497484283183013294721517322342339596063304227578397582139862644597858699898156872929939501555564926910103 / 440487451630618687984199470493183096568407260823161228094813635877591250518754316718046475701197408670803776994512384129758700556319645239211477190781206140026880000000000000` > 0). -/
theorem deltaBasePosFour_hundredninety : DeltaBasePosFour (190 : ℤ) := by
  refine ⟨190, by norm_num, ?_⟩
  rw [deltaSumOver_hundredninety_primeSetUpTo_190]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 5 (190 : ℚ) = 1`, witness prime `5` for `HrAll`. -/
theorem padicValRat_5_hundredninety : padicValRat 5 (190 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hc : padicValRat 5 (38 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 38) by norm_num)]
  have hrval : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  rw [show (190 : ℚ) = (38) * 5 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), hc, hrval]
  norm_num

/-- **`HrAll 190` discharged** (witness prime 5, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredninety : HrAll (190 : ℤ) :=
  HrAll_of_val_mem ⟨5, by norm_num, by norm_num, Or.inl padicValRat_5_hundredninety⟩

/-- **Master-route corollary at `k = 190`: `(A 190).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 190`, `AbcConjecture`, and `HTADFour 190`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredninety_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (190 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (190 : ℤ)) :
    (A (190 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨95, by norm_num⟩ hrAll_hundredninety deltaBasePosFour_hundredninety hU habc hhtad

/-! ## k = -70 (witness prime 7, base primes {2, 5, 7}) -/

theorem squarefree117_neg_seventy_nat_35 : Squarefree (35 : ℕ) := by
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

theorem squarefree117_neg_seventy_nat_70 : Squarefree (70 : ℕ) := by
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

theorem sqfInt117_neg_seventy_base_35 : sqfInt (35 : ℤ) = 35 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree117_neg_seventy_nat_35)
theorem sqfInt117_neg_seventy_base_70 : sqfInt (70 : ℤ) = 70 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree117_neg_seventy_nat_70)
theorem sqfInt117_neg_seventy_self : sqfInt (-70 : ℤ) = -70 := by
  rw [show (-70 : ℤ) = -(70 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_base_70]
theorem sqfInt117_neg_seventy_four : sqfInt (-280 : ℤ) = -70 := by
  rw [show (-280 : ℤ) = (-70 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt117_neg_seventy_self]
theorem sqfInt117_neg_seventy_70 : sqfInt (70 : ℤ) = 70 := sqfInt117_neg_seventy_base_70
theorem sqfInt117_neg_seventy_neg_70 : sqfInt (-70 : ℤ) = -70 := by
  rw [show (-70 : ℤ) = -(70 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_70]
theorem sqfInt117_neg_seventy_140 : sqfInt (140 : ℤ) = 35 := by
  rw [show (140 : ℤ) = (35 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_35]
theorem sqfInt117_neg_seventy_neg_140 : sqfInt (-140 : ℤ) = -35 := by
  rw [show (-140 : ℤ) = -(140 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_140]
theorem sqfInt117_neg_seventy_2240 : sqfInt (2240 : ℤ) = 35 := by
  rw [show (2240 : ℤ) = (35 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_35]
theorem sqfInt117_neg_seventy_neg_2240 : sqfInt (-2240 : ℤ) = -35 := by
  rw [show (-2240 : ℤ) = -(2240 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_2240]
theorem sqfInt117_neg_seventy_8960 : sqfInt (8960 : ℤ) = 35 := by
  rw [show (8960 : ℤ) = (35 : ℤ) * (16 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_35]
theorem sqfInt117_neg_seventy_neg_8960 : sqfInt (-8960 : ℤ) = -35 := by
  rw [show (-8960 : ℤ) = -(8960 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_8960]
theorem sqfInt117_neg_seventy_1680700000 : sqfInt (1680700000 : ℤ) = 70 := by
  rw [show (1680700000 : ℤ) = (70 : ℤ) * (4900 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_70]
theorem sqfInt117_neg_seventy_neg_1680700000 : sqfInt (-1680700000 : ℤ) = -70 := by
  rw [show (-1680700000 : ℤ) = -(1680700000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_1680700000]
theorem sqfInt117_neg_seventy_3361400000 : sqfInt (3361400000 : ℤ) = 35 := by
  rw [show (3361400000 : ℤ) = (35 : ℤ) * (9800 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_35]
theorem sqfInt117_neg_seventy_neg_3361400000 : sqfInt (-3361400000 : ℤ) = -35 := by
  rw [show (-3361400000 : ℤ) = -(3361400000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_3361400000]
theorem sqfInt117_neg_seventy_215129600000 : sqfInt (215129600000 : ℤ) = 35 := by
  rw [show (215129600000 : ℤ) = (35 : ℤ) * (78400 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_35]
theorem sqfInt117_neg_seventy_neg_215129600000 : sqfInt (-215129600000 : ℤ) = -35 := by
  rw [show (-215129600000 : ℤ) = -(215129600000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_215129600000]
theorem sqfInt117_neg_seventy_2405181685760 : sqfInt (2405181685760 : ℤ) = 35 := by
  rw [show (2405181685760 : ℤ) = (35 : ℤ) * (262144 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_35]
theorem sqfInt117_neg_seventy_neg_2405181685760 : sqfInt (-2405181685760 : ℤ) = -35 := by
  rw [show (-2405181685760 : ℤ) = -(2405181685760 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_2405181685760]
theorem sqfInt117_neg_seventy_8235430000000 : sqfInt (8235430000000 : ℤ) = 70 := by
  rw [show (8235430000000 : ℤ) = (70 : ℤ) * (343000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_70]
theorem sqfInt117_neg_seventy_neg_8235430000000 : sqfInt (-8235430000000 : ℤ) = -70 := by
  rw [show (-8235430000000 : ℤ) = -(8235430000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_8235430000000]
theorem sqfInt117_neg_seventy_16470860000000 : sqfInt (16470860000000 : ℤ) = 35 := by
  rw [show (16470860000000 : ℤ) = (35 : ℤ) * (686000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_35]
theorem sqfInt117_neg_seventy_neg_16470860000000 : sqfInt (-16470860000000 : ℤ) = -35 := by
  rw [show (-16470860000000 : ℤ) = -(16470860000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_16470860000000]
theorem sqfInt117_neg_seventy_263533760000000 : sqfInt (263533760000000 : ℤ) = 35 := by
  rw [show (263533760000000 : ℤ) = (35 : ℤ) * (2744000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_35]
theorem sqfInt117_neg_seventy_neg_263533760000000 : sqfInt (-263533760000000 : ℤ) = -35 := by
  rw [show (-263533760000000 : ℤ) = -(263533760000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_263533760000000]
theorem sqfInt117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000 : sqfInt (37881869226566478168271762594300000000000000000000000000000000000 : ℤ) = 70 := by
  rw [show (37881869226566478168271762594300000000000000000000000000000000000 : ℤ) = (70 : ℤ) * (23263051398720700000000000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_70]
theorem sqfInt117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000 : sqfInt (-37881869226566478168271762594300000000000000000000000000000000000 : ℤ) = -70 := by
  rw [show (-37881869226566478168271762594300000000000000000000000000000000000 : ℤ) = -(37881869226566478168271762594300000000000000000000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000]
theorem sqfInt117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000 : sqfInt (75763738453132956336543525188600000000000000000000000000000000000 : ℤ) = 35 := by
  rw [show (75763738453132956336543525188600000000000000000000000000000000000 : ℤ) = (35 : ℤ) * (46526102797441400000000000000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_neg_seventy_base_35]
theorem sqfInt117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000 : sqfInt (-75763738453132956336543525188600000000000000000000000000000000000 : ℤ) = -35 := by
  rw [show (-75763738453132956336543525188600000000000000000000000000000000000 : ℤ) = -(75763738453132956336543525188600000000000000000000000000000000000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000]

theorem disc117_neg_seventy_70 : (quadDisc (sqfInt (70 : ℤ))).natAbs = 280 := by
  rw [sqfInt117_neg_seventy_70]; norm_num [quadDisc]
theorem disc117_neg_seventy_140 : (quadDisc (sqfInt (140 : ℤ))).natAbs = 140 := by
  rw [sqfInt117_neg_seventy_140]; norm_num [quadDisc]
theorem disc117_neg_seventy_2240 : (quadDisc (sqfInt (2240 : ℤ))).natAbs = 140 := by
  rw [sqfInt117_neg_seventy_2240]; norm_num [quadDisc]
theorem disc117_neg_seventy_8960 : (quadDisc (sqfInt (8960 : ℤ))).natAbs = 140 := by
  rw [sqfInt117_neg_seventy_8960]; norm_num [quadDisc]
theorem disc117_neg_seventy_1680700000 : (quadDisc (sqfInt (1680700000 : ℤ))).natAbs = 280 := by
  rw [sqfInt117_neg_seventy_1680700000]; norm_num [quadDisc]
theorem disc117_neg_seventy_3361400000 : (quadDisc (sqfInt (3361400000 : ℤ))).natAbs = 140 := by
  rw [sqfInt117_neg_seventy_3361400000]; norm_num [quadDisc]
theorem disc117_neg_seventy_215129600000 : (quadDisc (sqfInt (215129600000 : ℤ))).natAbs = 140 := by
  rw [sqfInt117_neg_seventy_215129600000]; norm_num [quadDisc]
theorem disc117_neg_seventy_2405181685760 : (quadDisc (sqfInt (2405181685760 : ℤ))).natAbs = 140 := by
  rw [sqfInt117_neg_seventy_2405181685760]; norm_num [quadDisc]
theorem disc117_neg_seventy_8235430000000 : (quadDisc (sqfInt (8235430000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt117_neg_seventy_8235430000000]; norm_num [quadDisc]
theorem disc117_neg_seventy_16470860000000 : (quadDisc (sqfInt (16470860000000 : ℤ))).natAbs = 140 := by
  rw [sqfInt117_neg_seventy_16470860000000]; norm_num [quadDisc]
theorem disc117_neg_seventy_263533760000000 : (quadDisc (sqfInt (263533760000000 : ℤ))).natAbs = 140 := by
  rw [sqfInt117_neg_seventy_263533760000000]; norm_num [quadDisc]
theorem disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000 : (quadDisc (sqfInt (37881869226566478168271762594300000000000000000000000000000000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000 : (quadDisc (sqfInt (75763738453132956336543525188600000000000000000000000000000000000 : ℤ))).natAbs = 140 := by
  rw [sqfInt117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_70 : (quadDisc (sqfInt (-70 : ℤ))).natAbs = 280 := by
  rw [sqfInt117_neg_seventy_neg_70]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_140 : (quadDisc (sqfInt (-140 : ℤ))).natAbs = 35 := by
  rw [sqfInt117_neg_seventy_neg_140]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_2240 : (quadDisc (sqfInt (-2240 : ℤ))).natAbs = 35 := by
  rw [sqfInt117_neg_seventy_neg_2240]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_8960 : (quadDisc (sqfInt (-8960 : ℤ))).natAbs = 35 := by
  rw [sqfInt117_neg_seventy_neg_8960]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_1680700000 : (quadDisc (sqfInt (-1680700000 : ℤ))).natAbs = 280 := by
  rw [sqfInt117_neg_seventy_neg_1680700000]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_3361400000 : (quadDisc (sqfInt (-3361400000 : ℤ))).natAbs = 35 := by
  rw [sqfInt117_neg_seventy_neg_3361400000]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_215129600000 : (quadDisc (sqfInt (-215129600000 : ℤ))).natAbs = 35 := by
  rw [sqfInt117_neg_seventy_neg_215129600000]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_2405181685760 : (quadDisc (sqfInt (-2405181685760 : ℤ))).natAbs = 35 := by
  rw [sqfInt117_neg_seventy_neg_2405181685760]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_8235430000000 : (quadDisc (sqfInt (-8235430000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt117_neg_seventy_neg_8235430000000]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_16470860000000 : (quadDisc (sqfInt (-16470860000000 : ℤ))).natAbs = 35 := by
  rw [sqfInt117_neg_seventy_neg_16470860000000]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_263533760000000 : (quadDisc (sqfInt (-263533760000000 : ℤ))).natAbs = 35 := by
  rw [sqfInt117_neg_seventy_neg_263533760000000]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000 : (quadDisc (sqfInt (-37881869226566478168271762594300000000000000000000000000000000000 : ℤ))).natAbs = 280 := by
  rw [sqfInt117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000]; norm_num [quadDisc]
theorem disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000 : (quadDisc (sqfInt (-75763738453132956336543525188600000000000000000000000000000000000 : ℤ))).natAbs = 35 := by
  rw [sqfInt117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000]; norm_num [quadDisc]

theorem not_quarticArith117_neg_seventy (l : ℕ) : ¬ quarticArith l (-70 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt117_neg_seventy_self] at h <;> norm_num at h
theorem not_quarticArith117_neg_seventy_four (l : ℕ) : ¬ quarticArith l (-280 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt117_neg_seventy_four] at h <;> norm_num at h

theorem factorization117_neg_seventy_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization117_neg_seventy_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization117_neg_seventy_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization117_neg_seventy_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem factorization117_neg_seventy_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem factorization117_neg_seventy_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem factorization117_neg_seventy_35 : (35 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization117_neg_seventy_70 : (70 : ℕ).factorization 2 = 1 := by
  rw [show (70 : ℕ) = 2 * 35 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 35) by norm_num)]
theorem factorization117_neg_seventy_140 : (140 : ℕ).factorization 2 = 2 := by
  rw [show (140 : ℕ) = 2 ^ 2 * 35 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 35) by norm_num)]

theorem multiplicity117_neg_seventy_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization117_neg_seventy_10
theorem multiplicity117_neg_seventy_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization117_neg_seventy_14
theorem multiplicity117_neg_seventy_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization117_neg_seventy_20
theorem multiplicity117_neg_seventy_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization117_neg_seventy_28
theorem multiplicity117_neg_seventy_70 : multiplicity 2 (70 : ℕ) = 1 := by
  rw [← Nat.factorization_def 70 Nat.prime_two]; exact factorization117_neg_seventy_70
theorem multiplicity117_neg_seventy_140 : multiplicity 2 (140 : ℕ) = 2 := by
  rw [← Nat.factorization_def 140 Nat.prime_two]; exact factorization117_neg_seventy_140

theorem oddPart117_neg_seventy_5 : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization117_neg_seventy_5]; norm_num
theorem oddPart117_neg_seventy_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization117_neg_seventy_7]; norm_num
theorem oddPart117_neg_seventy_10 : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization117_neg_seventy_10]; norm_num
theorem oddPart117_neg_seventy_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization117_neg_seventy_14]; norm_num
theorem oddPart117_neg_seventy_35 : oddPartN 35 = 35 := by
  unfold oddPartN; rw [factorization117_neg_seventy_35]; norm_num
theorem oddPart117_neg_seventy_70 : oddPartN 70 = 35 := by
  unfold oddPartN; rw [factorization117_neg_seventy_70]; norm_num
theorem totient117_neg_seventy_10 : (10 : ℕ).totient = 4 := by decide
theorem totient117_neg_seventy_14 : (14 : ℕ).totient = 6 := by decide
theorem totient117_neg_seventy_20 : (20 : ℕ).totient = 8 := by decide
theorem totient117_neg_seventy_28 : (28 : ℕ).totient = 12 := by decide
theorem totient117_neg_seventy_70 : (70 : ℕ).totient = 24 := by decide
theorem totient117_neg_seventy_140 : (140 : ℕ).totient = 48 := by decide

theorem d2arith_neg_seventy_1_1 : d2arith 1 1 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_1_2 : d2arith 1 2 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_1_5 : d2arith 1 5 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_1_7 : d2arith 1 7 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_1_10 : d2arith 1 10 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_1_14 : d2arith 1 14 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_1_35 : d2arith 1 35 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_1_70 : d2arith 1 70 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_2_1 : d2arith 2 1 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_2_2 : d2arith 2 2 (-70) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_2_5 : d2arith 2 5 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_2_7 : d2arith 2 7 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_2_10 : d2arith 2 10 (-70) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_2_14 : d2arith 2 14 (-70) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_2_35 : d2arith 2 35 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_2_70 : d2arith 2 70 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_5_1 : d2arith 5 1 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_5_2 : d2arith 5 2 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_5_5 : d2arith 5 5 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_5_7 : d2arith 5 7 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_5_10 : d2arith 5 10 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_5_14 : d2arith 5 14 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_5_35 : d2arith 5 35 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_5_70 : d2arith 5 70 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_7_1 : d2arith 7 1 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_7_2 : d2arith 7 2 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_7_5 : d2arith 7 5 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_7_7 : d2arith 7 7 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_7_10 : d2arith 7 10 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_7_14 : d2arith 7 14 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_7_35 : d2arith 7 35 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_7_70 : d2arith 7 70 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_10_1 : d2arith 10 1 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_10_2 : d2arith 10 2 (-70) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_10_5 : d2arith 10 5 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_10_7 : d2arith 10 7 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_10_10 : d2arith 10 10 (-70) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_10_14 : d2arith 10 14 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_10_35 : d2arith 10 35 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_10_70 : d2arith 10 70 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_14_1 : d2arith 14 1 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_14_2 : d2arith 14 2 (-70) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_14_5 : d2arith 14 5 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_14_7 : d2arith 14 7 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_14_10 : d2arith 14 10 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_14_14 : d2arith 14 14 (-70) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_14_35 : d2arith 14 35 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_14_70 : d2arith 14 70 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_35_1 : d2arith 35 1 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_35_2 : d2arith 35 2 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_35_5 : d2arith 35 5 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_35_7 : d2arith 35 7 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_35_10 : d2arith 35 10 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_35_14 : d2arith 35 14 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_35_35 : d2arith 35 35 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_35_70 : d2arith 35 70 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_70_1 : d2arith 70 1 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_70_2 : d2arith 70 2 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_70_5 : d2arith 70 5 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_70_7 : d2arith 70 7 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_70_10 : d2arith 70 10 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_70_14 : d2arith 70 14 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_70_35 : d2arith 70 35 (-70) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]
theorem d2arith_neg_seventy_70_70 : d2arith 70 70 (-70) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_neg_seventy_70, disc117_neg_seventy_140, disc117_neg_seventy_2240, disc117_neg_seventy_8960, disc117_neg_seventy_1680700000, disc117_neg_seventy_3361400000, disc117_neg_seventy_215129600000, disc117_neg_seventy_2405181685760, disc117_neg_seventy_8235430000000, disc117_neg_seventy_16470860000000, disc117_neg_seventy_263533760000000, disc117_neg_seventy_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_75763738453132956336543525188600000000000000000000000000000000000, disc117_neg_seventy_neg_70, disc117_neg_seventy_neg_140, disc117_neg_seventy_neg_2240, disc117_neg_seventy_neg_8960, disc117_neg_seventy_neg_1680700000, disc117_neg_seventy_neg_3361400000, disc117_neg_seventy_neg_215129600000, disc117_neg_seventy_neg_2405181685760, disc117_neg_seventy_neg_8235430000000, disc117_neg_seventy_neg_16470860000000, disc117_neg_seventy_neg_263533760000000, disc117_neg_seventy_neg_37881869226566478168271762594300000000000000000000000000000000000, disc117_neg_seventy_neg_75763738453132956336543525188600000000000000000000000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_neg_seventy_10, multiplicity117_neg_seventy_14, multiplicity117_neg_seventy_20, multiplicity117_neg_seventy_28, multiplicity117_neg_seventy_70, multiplicity117_neg_seventy_140, not_quarticArith117_neg_seventy, not_quarticArith117_neg_seventy_four, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_seventy_1_1 : arithC (-70) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_1_1, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_1_2 : arithC (-70) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_1_2, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_1_5 : arithC (-70) 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_1_5, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_1_7 : arithC (-70) 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_1_7, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_1_10 : arithC (-70) 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_1_10, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_1_14 : arithC (-70) 1 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_1_14, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_1_35 : arithC (-70) 1 35 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_1_35, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_1_70 : arithC (-70) 1 70 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_1_70, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_2_1 : arithC (-70) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_2_1, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_2_2 : arithC (-70) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_2_2, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_2_5 : arithC (-70) 2 5 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_2_5, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_2_7 : arithC (-70) 2 7 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_2_7, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_2_10 : arithC (-70) 2 10 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_2_10, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_2_14 : arithC (-70) 2 14 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_2_14, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_2_35 : arithC (-70) 2 35 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_2_35, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_2_70 : arithC (-70) 2 70 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_2_70, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_5_1 : arithC (-70) 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_5_1, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_5_2 : arithC (-70) 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_5_2, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_5_5 : arithC (-70) 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_5_5, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_5_7 : arithC (-70) 5 7 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_5_7, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_5_10 : arithC (-70) 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_5_10, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_5_14 : arithC (-70) 5 14 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_5_14, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_5_35 : arithC (-70) 5 35 = 1 / 8400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_5_35, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_5_70 : arithC (-70) 5 70 = 1 / 33600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_5_70, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_7_1 : arithC (-70) 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_7_1, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_7_2 : arithC (-70) 7 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_7_2, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_7_5 : arithC (-70) 7 5 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_7_5, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_7_7 : arithC (-70) 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_7_7, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_7_10 : arithC (-70) 7 10 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_7_10, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_7_14 : arithC (-70) 7 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_7_14, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_7_35 : arithC (-70) 7 35 = 1 / 11760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_7_35, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_7_70 : arithC (-70) 7 70 = 1 / 47040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_7_70, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_10_1 : arithC (-70) 10 1 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_10_1, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_10_2 : arithC (-70) 10 2 = 1 / 320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_10_2, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_10_5 : arithC (-70) 10 5 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_10_5, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_10_7 : arithC (-70) 10 7 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_10_7, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_10_10 : arithC (-70) 10 10 = 1 / 1600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_10_10, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_10_14 : arithC (-70) 10 14 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_10_14, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_10_35 : arithC (-70) 10 35 = 1 / 16800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_10_35, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_10_70 : arithC (-70) 10 70 = 1 / 33600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_10_70, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_14_1 : arithC (-70) 14 1 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_14_1, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_14_2 : arithC (-70) 14 2 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_14_2, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_14_5 : arithC (-70) 14 5 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_14_5, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_14_7 : arithC (-70) 14 7 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_14_7, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_14_10 : arithC (-70) 14 10 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_14_10, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_14_14 : arithC (-70) 14 14 = 1 / 4704 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_14_14, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_14_35 : arithC (-70) 14 35 = 1 / 23520 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_14_35, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_14_70 : arithC (-70) 14 70 = 1 / 47040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_14_70, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_35_1 : arithC (-70) 35 1 = 1 / 1680 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_35_1, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_35_2 : arithC (-70) 35 2 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_35_2, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_35_5 : arithC (-70) 35 5 = 1 / 8400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_35_5, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_35_7 : arithC (-70) 35 7 = 1 / 11760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_35_7, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_35_10 : arithC (-70) 35 10 = 1 / 33600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_35_10, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_35_14 : arithC (-70) 35 14 = 1 / 47040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_35_14, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_35_35 : arithC (-70) 35 35 = 1 / 58800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_35_35, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_35_70 : arithC (-70) 35 70 = 1 / 235200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_35_70, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_70_1 : arithC (-70) 70 1 = 1 / 3360 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_70_1, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_70_2 : arithC (-70) 70 2 = 1 / 6720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_70_2, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_70_5 : arithC (-70) 70 5 = 1 / 16800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_70_5, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_70_7 : arithC (-70) 70 7 = 1 / 23520 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_70_7, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_70_10 : arithC (-70) 70 10 = 1 / 33600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_70_10, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_70_14 : arithC (-70) 70 14 = 1 / 47040 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_70_14, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_70_35 : arithC (-70) 70 35 = 1 / 117600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_70_35, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]
theorem arithC_neg_seventy_70_70 : arithC (-70) 70 70 = 1 / 235200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_seventy_70_70, oddPartN_one_val, oddPartN_two_val, oddPart117_neg_seventy_5, oddPart117_neg_seventy_7, oddPart117_neg_seventy_10, oddPart117_neg_seventy_14, oddPart117_neg_seventy_35, oddPart117_neg_seventy_70, totient_two_val, totient_four_val, totient117_neg_seventy_10, totient117_neg_seventy_14, totient117_neg_seventy_20, totient117_neg_seventy_28, totient117_neg_seventy_70, totient117_neg_seventy_140]

theorem deltaSumOver_neg_seventy_2_5_7 : deltaSumOver (-70) {2, 5, 7} = 63869 / 235200 := by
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
  norm_num [arithC_neg_seventy_1_1, arithC_neg_seventy_1_2, arithC_neg_seventy_1_5, arithC_neg_seventy_1_7, arithC_neg_seventy_1_10, arithC_neg_seventy_1_14, arithC_neg_seventy_1_35, arithC_neg_seventy_1_70, arithC_neg_seventy_2_1, arithC_neg_seventy_2_2, arithC_neg_seventy_2_5, arithC_neg_seventy_2_7, arithC_neg_seventy_2_10, arithC_neg_seventy_2_14, arithC_neg_seventy_2_35, arithC_neg_seventy_2_70, arithC_neg_seventy_5_1, arithC_neg_seventy_5_2, arithC_neg_seventy_5_5, arithC_neg_seventy_5_7, arithC_neg_seventy_5_10, arithC_neg_seventy_5_14, arithC_neg_seventy_5_35, arithC_neg_seventy_5_70, arithC_neg_seventy_7_1, arithC_neg_seventy_7_2, arithC_neg_seventy_7_5, arithC_neg_seventy_7_7, arithC_neg_seventy_7_10, arithC_neg_seventy_7_14, arithC_neg_seventy_7_35, arithC_neg_seventy_7_70, arithC_neg_seventy_10_1, arithC_neg_seventy_10_2, arithC_neg_seventy_10_5, arithC_neg_seventy_10_7, arithC_neg_seventy_10_10, arithC_neg_seventy_10_14, arithC_neg_seventy_10_35, arithC_neg_seventy_10_70, arithC_neg_seventy_14_1, arithC_neg_seventy_14_2, arithC_neg_seventy_14_5, arithC_neg_seventy_14_7, arithC_neg_seventy_14_10, arithC_neg_seventy_14_14, arithC_neg_seventy_14_35, arithC_neg_seventy_14_70, arithC_neg_seventy_35_1, arithC_neg_seventy_35_2, arithC_neg_seventy_35_5, arithC_neg_seventy_35_7, arithC_neg_seventy_35_10, arithC_neg_seventy_35_14, arithC_neg_seventy_35_35, arithC_neg_seventy_35_70, arithC_neg_seventy_70_1, arithC_neg_seventy_70_2, arithC_neg_seventy_70_5, arithC_neg_seventy_70_7, arithC_neg_seventy_70_10, arithC_neg_seventy_70_14, arithC_neg_seventy_70_35, arithC_neg_seventy_70_70]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_neg_seventy_eq : primeSetUpTo 70 = insert 3 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))))))))))))) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- The base sum at `k = -70`, `yB = 70`: exact value `2090658222803564990667741082315457541394540660791410650281019 / 11298748251292408803053211797548189949417725487468249088000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_neg_seventy_primeSetUpTo_70 :
    deltaSumOver (-70) (primeSetUpTo 70) = 2090658222803564990667741082315457541394540660791410650281019 / 11298748251292408803053211797548189949417725487468249088000000 := by
  have hP117_neg_seventy_3 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_3 : (3 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))))))))))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_3 : D2InvAtPrime (-70 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))))))))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_11 : D2InvAtPrime (-70 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))))))))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_13 : D2InvAtPrime (-70 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))))))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_17 : D2InvAtPrime (-70 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))))))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_19 : D2InvAtPrime (-70 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_23 : D2InvAtPrime (-70 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_29 : D2InvAtPrime (-70 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_31 : D2InvAtPrime (-70 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_37 : D2InvAtPrime (-70 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_41 : D2InvAtPrime (-70 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7}))))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_43 : D2InvAtPrime (-70 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 ({2, 5, 7})))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_47 : D2InvAtPrime (-70 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 ({2, 5, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 ({2, 5, 7}))) : Finset ℕ) := by decide
  have hD2117_neg_seventy_53 : D2InvAtPrime (-70 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_59 : ∀ q' ∈ (insert 61 (insert 67 ({2, 5, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_59 : (59 : ℕ) ∉ (insert 61 (insert 67 ({2, 5, 7})) : Finset ℕ) := by decide
  have hD2117_neg_seventy_59 : D2InvAtPrime (-70 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_61 : ∀ q' ∈ (insert 67 ({2, 5, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_61 : (61 : ℕ) ∉ (insert 67 ({2, 5, 7}) : Finset ℕ) := by decide
  have hD2117_neg_seventy_61 : D2InvAtPrime (-70 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_neg_seventy_67 : ∀ q' ∈ ({2, 5, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm117_neg_seventy_67 : (67 : ℕ) ∉ ({2, 5, 7} : Finset ℕ) := by decide
  have hD2117_neg_seventy_67 : D2InvAtPrime (-70 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_seventy_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm117_neg_seventy_3 hP117_neg_seventy_3 hD2117_neg_seventy_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm117_neg_seventy_11 hP117_neg_seventy_11 hD2117_neg_seventy_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm117_neg_seventy_13 hP117_neg_seventy_13 hD2117_neg_seventy_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm117_neg_seventy_17 hP117_neg_seventy_17 hD2117_neg_seventy_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm117_neg_seventy_19 hP117_neg_seventy_19 hD2117_neg_seventy_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm117_neg_seventy_23 hP117_neg_seventy_23 hD2117_neg_seventy_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm117_neg_seventy_29 hP117_neg_seventy_29 hD2117_neg_seventy_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm117_neg_seventy_31 hP117_neg_seventy_31 hD2117_neg_seventy_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm117_neg_seventy_37 hP117_neg_seventy_37 hD2117_neg_seventy_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm117_neg_seventy_41 hP117_neg_seventy_41 hD2117_neg_seventy_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm117_neg_seventy_43 hP117_neg_seventy_43 hD2117_neg_seventy_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm117_neg_seventy_47 hP117_neg_seventy_47 hD2117_neg_seventy_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm117_neg_seventy_53 hP117_neg_seventy_53 hD2117_neg_seventy_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm117_neg_seventy_59 hP117_neg_seventy_59 hD2117_neg_seventy_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm117_neg_seventy_61 hP117_neg_seventy_61 hD2117_neg_seventy_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm117_neg_seventy_67 hP117_neg_seventy_67 hD2117_neg_seventy_67, deltaSumOver_neg_seventy_2_5_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = -70`** (`yB = 70`, value `2090658222803564990667741082315457541394540660791410650281019 / 11298748251292408803053211797548189949417725487468249088000000` > 0). -/
theorem deltaBasePosFour_neg_seventy : DeltaBasePosFour (-70 : ℤ) := by
  refine ⟨70, by norm_num, ?_⟩
  rw [deltaSumOver_neg_seventy_primeSetUpTo_70]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 7 (-70 : ℚ) = 1`, witness prime `7` for `HrAll`. -/
theorem padicValRat_7_neg_seventy : padicValRat 7 (-70 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hneg : padicValRat 7 (-1 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 7)]
    simp
  have hc : padicValRat 7 (10 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 7)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (7 ∣ 10) by norm_num)]
  have hrval : padicValRat 7 (7 : ℚ) = 1 := by
    have h := padicValRat.self (p := 7) (by norm_num : (1 : ℕ) < 7)
    simpa using h
  rw [show (-70 : ℚ) = ((-1) * 10) * 7 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.mul (by norm_num) (by norm_num), hneg, hc, hrval]
  norm_num

/-- **`HrAll -70` discharged** (witness prime 7, valuation `1`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_neg_seventy : HrAll (-70 : ℤ) :=
  HrAll_of_val_mem ⟨7, by norm_num, by norm_num, Or.inl padicValRat_7_neg_seventy⟩

/-- **Master-route corollary at `k = -70`: `(A -70).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour -70`, `AbcConjecture`, and `HTADFour -70`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_neg_seventy_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (-70 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (-70 : ℤ)) :
    (A (-70 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨-35, by norm_num⟩ hrAll_neg_seventy deltaBasePosFour_neg_seventy hU habc hhtad

/-! ## k = 196 (witness prime 7, base primes {2, 7}) -/

theorem squarefree117_hundredninetysix_nat_14 : Squarefree (14 : ℕ) := by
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

theorem sqfInt117_hundredninetysix_base_1 : sqfInt (1 : ℤ) = 1 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simp)
theorem sqfInt117_hundredninetysix_base_2 : sqfInt (2 : ℤ) = 2 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using Nat.prime_two.squarefree)
theorem sqfInt117_hundredninetysix_base_7 : sqfInt (7 : ℤ) = 7 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 7).squarefree)
theorem sqfInt117_hundredninetysix_base_14 : sqfInt (14 : ℤ) = 14 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree117_hundredninetysix_nat_14)
theorem sqfInt117_hundredninetysix_self : sqfInt (196 : ℤ) = 1 := by
  rw [show (196 : ℤ) = (1 : ℤ) * (14 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetysix_base_1]
theorem sqfInt117_hundredninetysix_four : sqfInt (784 : ℤ) = 1 := by
  rw [show (784 : ℤ) = (196 : ℤ) * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt117_hundredninetysix_self]
theorem sqfInt117_hundredninetysix_196 : sqfInt (196 : ℤ) = 1 := by
  rw [show (196 : ℤ) = (1 : ℤ) * (14 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetysix_base_1]
theorem sqfInt117_hundredninetysix_neg_196 : sqfInt (-196 : ℤ) = -1 := by
  rw [show (-196 : ℤ) = -(196 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetysix_196]
theorem sqfInt117_hundredninetysix_392 : sqfInt (392 : ℤ) = 2 := by
  rw [show (392 : ℤ) = (2 : ℤ) * (14 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetysix_base_2]
theorem sqfInt117_hundredninetysix_neg_392 : sqfInt (-392 : ℤ) = -2 := by
  rw [show (-392 : ℤ) = -(392 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetysix_392]
theorem sqfInt117_hundredninetysix_25088 : sqfInt (25088 : ℤ) = 2 := by
  rw [show (25088 : ℤ) = (2 : ℤ) * (112 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetysix_base_2]
theorem sqfInt117_hundredninetysix_neg_25088 : sqfInt (-25088 : ℤ) = -2 := by
  rw [show (-25088 : ℤ) = -(25088 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetysix_25088]
theorem sqfInt117_hundredninetysix_11112006825558016 : sqfInt (11112006825558016 : ℤ) = 1 := by
  rw [show (11112006825558016 : ℤ) = (1 : ℤ) * (105413504 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetysix_base_1]
theorem sqfInt117_hundredninetysix_neg_11112006825558016 : sqfInt (-11112006825558016 : ℤ) = -1 := by
  rw [show (-11112006825558016 : ℤ) = -(11112006825558016 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetysix_11112006825558016]
theorem sqfInt117_hundredninetysix_22224013651116032 : sqfInt (22224013651116032 : ℤ) = 2 := by
  rw [show (22224013651116032 : ℤ) = (2 : ℤ) * (105413504 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetysix_base_2]
theorem sqfInt117_hundredninetysix_neg_22224013651116032 : sqfInt (-22224013651116032 : ℤ) = -2 := by
  rw [show (-22224013651116032 : ℤ) = -(22224013651116032 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetysix_22224013651116032]
theorem sqfInt117_hundredninetysix_14 : sqfInt (14 : ℤ) = 14 := sqfInt117_hundredninetysix_base_14
theorem sqfInt117_hundredninetysix_neg_14 : sqfInt (-14 : ℤ) = -14 := by
  rw [show (-14 : ℤ) = -(14 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetysix_14]
theorem sqfInt117_hundredninetysix_28 : sqfInt (28 : ℤ) = 7 := by
  rw [show (28 : ℤ) = (7 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt117_hundredninetysix_base_7]
theorem sqfInt117_hundredninetysix_neg_28 : sqfInt (-28 : ℤ) = -7 := by
  rw [show (-28 : ℤ) = -(28 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt117_hundredninetysix_28]

theorem disc117_hundredninetysix_196 : (quadDisc (sqfInt (196 : ℤ))).natAbs = 1 := by
  rw [sqfInt117_hundredninetysix_196]; norm_num [quadDisc]
theorem disc117_hundredninetysix_392 : (quadDisc (sqfInt (392 : ℤ))).natAbs = 8 := by
  rw [sqfInt117_hundredninetysix_392]; norm_num [quadDisc]
theorem disc117_hundredninetysix_25088 : (quadDisc (sqfInt (25088 : ℤ))).natAbs = 8 := by
  rw [sqfInt117_hundredninetysix_25088]; norm_num [quadDisc]
theorem disc117_hundredninetysix_11112006825558016 : (quadDisc (sqfInt (11112006825558016 : ℤ))).natAbs = 1 := by
  rw [sqfInt117_hundredninetysix_11112006825558016]; norm_num [quadDisc]
theorem disc117_hundredninetysix_22224013651116032 : (quadDisc (sqfInt (22224013651116032 : ℤ))).natAbs = 8 := by
  rw [sqfInt117_hundredninetysix_22224013651116032]; norm_num [quadDisc]
theorem disc117_hundredninetysix_neg_196 : (quadDisc (sqfInt (-196 : ℤ))).natAbs = 4 := by
  rw [sqfInt117_hundredninetysix_neg_196]; norm_num [quadDisc]
theorem disc117_hundredninetysix_neg_392 : (quadDisc (sqfInt (-392 : ℤ))).natAbs = 8 := by
  rw [sqfInt117_hundredninetysix_neg_392]; norm_num [quadDisc]
theorem disc117_hundredninetysix_neg_25088 : (quadDisc (sqfInt (-25088 : ℤ))).natAbs = 8 := by
  rw [sqfInt117_hundredninetysix_neg_25088]; norm_num [quadDisc]
theorem disc117_hundredninetysix_neg_11112006825558016 : (quadDisc (sqfInt (-11112006825558016 : ℤ))).natAbs = 4 := by
  rw [sqfInt117_hundredninetysix_neg_11112006825558016]; norm_num [quadDisc]
theorem disc117_hundredninetysix_neg_22224013651116032 : (quadDisc (sqfInt (-22224013651116032 : ℤ))).natAbs = 8 := by
  rw [sqfInt117_hundredninetysix_neg_22224013651116032]; norm_num [quadDisc]
theorem disc117_hundredninetysix_14 : (quadDisc (sqfInt (14 : ℤ))).natAbs = 56 := by
  rw [sqfInt117_hundredninetysix_14]; norm_num [quadDisc]
theorem disc117_hundredninetysix_neg_14 : (quadDisc (sqfInt (-14 : ℤ))).natAbs = 56 := by
  rw [sqfInt117_hundredninetysix_neg_14]; norm_num [quadDisc]
theorem disc117_hundredninetysix_28 : (quadDisc (sqfInt (28 : ℤ))).natAbs = 28 := by
  rw [sqfInt117_hundredninetysix_28]; norm_num [quadDisc]
theorem disc117_hundredninetysix_neg_28 : (quadDisc (sqfInt (-28 : ℤ))).natAbs = 7 := by
  rw [sqfInt117_hundredninetysix_neg_28]; norm_num [quadDisc]

theorem not_quarticArith117_hundredninetysix_196_at_1 : ¬ quarticArith 1 (196 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt117_hundredninetysix_self] at ht
    have ht2 : t ^ 2 = 14 ^ 2 := by
      have h : t ^ 2 = 196 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 14 ∨ t = -14 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc117_hundredninetysix_14, disc117_hundredninetysix_neg_14] at hd
  · rw [sqfInt117_hundredninetysix_self] at h2
    norm_num at h2
theorem not_quarticArith117_hundredninetysix_196_at_2 : ¬ quarticArith 2 (196 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt117_hundredninetysix_self] at ht
    have ht2 : t ^ 2 = 14 ^ 2 := by
      have h : t ^ 2 = 196 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 14 ∨ t = -14 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc117_hundredninetysix_14, disc117_hundredninetysix_neg_14] at hd
  · rw [sqfInt117_hundredninetysix_self] at h2
    norm_num at h2
theorem not_quarticArith117_hundredninetysix_196_at_7 : ¬ quarticArith 7 (196 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt117_hundredninetysix_self] at ht
    have ht2 : t ^ 2 = 14 ^ 2 := by
      have h : t ^ 2 = 196 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 14 ∨ t = -14 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc117_hundredninetysix_14, disc117_hundredninetysix_neg_14] at hd
  · rw [sqfInt117_hundredninetysix_self] at h2
    norm_num at h2
theorem not_quarticArith117_hundredninetysix_196_at_14 : ¬ quarticArith 14 (196 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt117_hundredninetysix_self] at ht
    have ht2 : t ^ 2 = 14 ^ 2 := by
      have h : t ^ 2 = 196 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 14 ∨ t = -14 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc117_hundredninetysix_14, disc117_hundredninetysix_neg_14] at hd
  · rw [sqfInt117_hundredninetysix_self] at h2
    norm_num at h2
theorem not_quarticArith117_hundredninetysix_784_at_1 : ¬ quarticArith 1 (784 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt117_hundredninetysix_four] at ht
    have ht2 : t ^ 2 = 28 ^ 2 := by
      have h : t ^ 2 = 784 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 28 ∨ t = -28 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc117_hundredninetysix_28, disc117_hundredninetysix_neg_28] at hd
  · rw [sqfInt117_hundredninetysix_four] at h2
    norm_num at h2
theorem not_quarticArith117_hundredninetysix_784_at_2 : ¬ quarticArith 2 (784 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt117_hundredninetysix_four] at ht
    have ht2 : t ^ 2 = 28 ^ 2 := by
      have h : t ^ 2 = 784 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 28 ∨ t = -28 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [disc117_hundredninetysix_28, disc117_hundredninetysix_neg_28] at hd
  · rw [sqfInt117_hundredninetysix_four] at h2
    norm_num at h2
theorem quarticArith117_hundredninetysix_784_at_7 : quarticArith 7 (784 : ℤ) := by
  refine ⟨28, ?_, Or.inl ⟨sqfInt117_hundredninetysix_four, Or.inr ?_⟩⟩
  · rw [sqfInt117_hundredninetysix_four]; norm_num
  · norm_num [disc117_hundredninetysix_neg_28]
theorem quarticArith117_hundredninetysix_784_at_14 : quarticArith 14 (784 : ℤ) := by
  refine ⟨28, ?_, Or.inl ⟨sqfInt117_hundredninetysix_four, Or.inr ?_⟩⟩
  · rw [sqfInt117_hundredninetysix_four]; norm_num
  · norm_num [disc117_hundredninetysix_neg_28]

theorem factorization117_hundredninetysix_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem factorization117_hundredninetysix_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem factorization117_hundredninetysix_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem factorization117_hundredninetysix_196 : (196 : ℕ).factorization 2 = 2 := by
  rw [show (196 : ℕ) = 2 ^ 2 * 49 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 49) by norm_num)]
theorem factorization117_hundredninetysix_392 : (392 : ℕ).factorization 2 = 3 := by
  rw [show (392 : ℕ) = 2 ^ 3 * 49 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 49) by norm_num)]

theorem multiplicity117_hundredninetysix_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact factorization117_hundredninetysix_14
theorem multiplicity117_hundredninetysix_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact factorization117_hundredninetysix_28
theorem multiplicity117_hundredninetysix_196 : multiplicity 2 (196 : ℕ) = 2 := by
  rw [← Nat.factorization_def 196 Nat.prime_two]; exact factorization117_hundredninetysix_196
theorem multiplicity117_hundredninetysix_392 : multiplicity 2 (392 : ℕ) = 3 := by
  rw [← Nat.factorization_def 392 Nat.prime_two]; exact factorization117_hundredninetysix_392

theorem oddPart117_hundredninetysix_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [factorization117_hundredninetysix_7]; norm_num
theorem oddPart117_hundredninetysix_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [factorization117_hundredninetysix_14]; norm_num
theorem totient117_hundredninetysix_14 : (14 : ℕ).totient = 6 := by decide
theorem totient117_hundredninetysix_28 : (28 : ℕ).totient = 12 := by decide

theorem d2arith_hundredninetysix_1_1 : d2arith 1 1 (196) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_1_2 : d2arith 1 2 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_1_7 : d2arith 1 7 (196) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_1_14 : d2arith 1 14 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_2_1 : d2arith 2 1 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_2_2 : d2arith 2 2 (196) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_2_7 : d2arith 2 7 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_2_14 : d2arith 2 14 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_7_1 : d2arith 7 1 (196) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_7_2 : d2arith 7 2 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_7_7 : d2arith 7 7 (196) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_7_14 : d2arith 7 14 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_14_1 : d2arith 14 1 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_14_2 : d2arith 14 2 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_14_7 : d2arith 14 7 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]
theorem d2arith_hundredninetysix_14_14 : d2arith 14 14 (196) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc117_hundredninetysix_196, disc117_hundredninetysix_392, disc117_hundredninetysix_25088, disc117_hundredninetysix_11112006825558016, disc117_hundredninetysix_22224013651116032, disc117_hundredninetysix_neg_196, disc117_hundredninetysix_neg_392, disc117_hundredninetysix_neg_25088, disc117_hundredninetysix_neg_11112006825558016, disc117_hundredninetysix_neg_22224013651116032, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity117_hundredninetysix_14, multiplicity117_hundredninetysix_28, multiplicity117_hundredninetysix_196, multiplicity117_hundredninetysix_392, not_quarticArith117_hundredninetysix_196_at_1, not_quarticArith117_hundredninetysix_196_at_2, not_quarticArith117_hundredninetysix_196_at_7, not_quarticArith117_hundredninetysix_196_at_14, not_quarticArith117_hundredninetysix_784_at_1, not_quarticArith117_hundredninetysix_784_at_2, quarticArith117_hundredninetysix_784_at_7, quarticArith117_hundredninetysix_784_at_14, Nat.odd_iff, Nat.even_iff]

theorem arithC_hundredninetysix_1_1 : arithC (196) 1 1 = 1 / 1 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_1_2 : arithC (196) 1 2 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_1_7 : arithC (196) 1 7 = 1 / 42 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_1_7, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_1_14 : arithC (196) 1 14 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_1_14, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_2_1 : arithC (196) 2 1 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_2_2 : arithC (196) 2 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_2_7 : arithC (196) 2 7 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_2_7, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_2_14 : arithC (196) 2 14 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_2_14, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_7_1 : arithC (196) 7 1 = 1 / 42 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_7_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_7_2 : arithC (196) 7 2 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_7_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_7_7 : arithC (196) 7 7 = 1 / 294 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_7_7, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_7_14 : arithC (196) 7 14 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_7_14, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_14_1 : arithC (196) 14 1 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_14_1, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_14_2 : arithC (196) 14 2 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_14_2, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_14_7 : arithC (196) 14 7 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_14_7, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]
theorem arithC_hundredninetysix_14_14 : arithC (196) 14 14 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_hundredninetysix_14_14, oddPartN_one_val, oddPartN_two_val, oddPart117_hundredninetysix_7, oddPart117_hundredninetysix_14, totient_two_val, totient_four_val, totient117_hundredninetysix_14, totient117_hundredninetysix_28]

theorem deltaSumOver_hundredninetysix_2_7 : deltaSumOver (196) {2, 7} = 29 / 49 := by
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
  norm_num [arithC_hundredninetysix_1_1, arithC_hundredninetysix_1_2, arithC_hundredninetysix_1_7, arithC_hundredninetysix_1_14, arithC_hundredninetysix_2_1, arithC_hundredninetysix_2_2, arithC_hundredninetysix_2_7, arithC_hundredninetysix_2_14, arithC_hundredninetysix_7_1, arithC_hundredninetysix_7_2, arithC_hundredninetysix_7_7, arithC_hundredninetysix_7_14, arithC_hundredninetysix_14_1, arithC_hundredninetysix_14_2, arithC_hundredninetysix_14_7, arithC_hundredninetysix_14_14]

set_option maxRecDepth 8192 in
theorem primeSetUpTo_hundredninetysix_eq : primeSetUpTo 196 = insert 3 (insert 5 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))))))))))))) := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- The base sum at `k = 196`, `yB = 196`: exact value `334594040212112170323237503256255045744037005076069241178375322886883247964672992694735769417296706741923094355075439078374288210555382067709969173828710605658051952401971888588474717 / 915318198239568861714371081686134378666470170958443231408034640662174372561717004559668609295217386671419958332212671967736666167552111011418168249018895540912492485017600000000000000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_hundredninetysix_primeSetUpTo_196 :
    deltaSumOver (196) (primeSetUpTo 196) = 334594040212112170323237503256255045744037005076069241178375322886883247964672992694735769417296706741923094355075439078374288210555382067709969173828710605658051952401971888588474717 / 915318198239568861714371081686134378666470170958443231408034640662174372561717004559668609295217386671419958332212671967736666167552111011418168249018895540912492485017600000000000000 := by
  have hP117_hundredninetysix_3 : ∀ q' ∈ (insert 5 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_3 : (3 : ℕ) ∉ (insert 5 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_3 : D2InvAtPrime (196 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_5 : ∀ q' ∈ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_5 : (5 : ℕ) ∉ (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_5 : D2InvAtPrime (196 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_11 : ∀ q' ∈ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_11 : (11 : ℕ) ∉ (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_11 : D2InvAtPrime (196 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_13 : ∀ q' ∈ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_13 : (13 : ℕ) ∉ (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_13 : D2InvAtPrime (196 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_17 : ∀ q' ∈ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_17 : (17 : ℕ) ∉ (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_17 : D2InvAtPrime (196 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_19 : ∀ q' ∈ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_19 : (19 : ℕ) ∉ (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_19 : D2InvAtPrime (196 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_23 : ∀ q' ∈ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_23 : (23 : ℕ) ∉ (insert 29 (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_23 : D2InvAtPrime (196 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_29 : ∀ q' ∈ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_29 : (29 : ℕ) ∉ (insert 31 (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_29 : D2InvAtPrime (196 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_31 : ∀ q' ∈ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_31 : (31 : ℕ) ∉ (insert 37 (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_31 : D2InvAtPrime (196 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_37 : ∀ q' ∈ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_37 : (37 : ℕ) ∉ (insert 41 (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_37 : D2InvAtPrime (196 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_41 : ∀ q' ∈ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_41 : (41 : ℕ) ∉ (insert 43 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_41 : D2InvAtPrime (196 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_43 : ∀ q' ∈ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_43 : (43 : ℕ) ∉ (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_43 : D2InvAtPrime (196 : ℤ) 43 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_47 : ∀ q' ∈ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_47 : (47 : ℕ) ∉ (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_47 : D2InvAtPrime (196 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_53 : ∀ q' ∈ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_53 : (53 : ℕ) ∉ (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_53 : D2InvAtPrime (196 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_59 : ∀ q' ∈ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_59 : (59 : ℕ) ∉ (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_59 : D2InvAtPrime (196 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_61 : ∀ q' ∈ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_61 : (61 : ℕ) ∉ (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_61 : D2InvAtPrime (196 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_67 : ∀ q' ∈ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_67 : (67 : ℕ) ∉ (insert 71 (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_67 : D2InvAtPrime (196 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_71 : ∀ q' ∈ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_71 : (71 : ℕ) ∉ (insert 73 (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_71 : D2InvAtPrime (196 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_73 : ∀ q' ∈ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_73 : (73 : ℕ) ∉ (insert 79 (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_73 : D2InvAtPrime (196 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_79 : ∀ q' ∈ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_79 : (79 : ℕ) ∉ (insert 83 (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_79 : D2InvAtPrime (196 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_83 : ∀ q' ∈ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_83 : (83 : ℕ) ∉ (insert 89 (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_83 : D2InvAtPrime (196 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_89 : ∀ q' ∈ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_89 : (89 : ℕ) ∉ (insert 97 (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_89 : D2InvAtPrime (196 : ℤ) 89 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_97 : ∀ q' ∈ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_97 : (97 : ℕ) ∉ (insert 101 (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_97 : D2InvAtPrime (196 : ℤ) 97 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_101 : ∀ q' ∈ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_101 : (101 : ℕ) ∉ (insert 103 (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_101 : D2InvAtPrime (196 : ℤ) 101 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_103 : ∀ q' ∈ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_103 : (103 : ℕ) ∉ (insert 107 (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_103 : D2InvAtPrime (196 : ℤ) 103 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_107 : ∀ q' ∈ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_107 : (107 : ℕ) ∉ (insert 109 (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_107 : D2InvAtPrime (196 : ℤ) 107 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_109 : ∀ q' ∈ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_109 : (109 : ℕ) ∉ (insert 113 (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_109 : D2InvAtPrime (196 : ℤ) 109 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_113 : ∀ q' ∈ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_113 : (113 : ℕ) ∉ (insert 127 (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_113 : D2InvAtPrime (196 : ℤ) 113 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_127 : ∀ q' ∈ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_127 : (127 : ℕ) ∉ (insert 131 (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_127 : D2InvAtPrime (196 : ℤ) 127 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_131 : ∀ q' ∈ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_131 : (131 : ℕ) ∉ (insert 137 (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_131 : D2InvAtPrime (196 : ℤ) 131 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_137 : ∀ q' ∈ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_137 : (137 : ℕ) ∉ (insert 139 (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_137 : D2InvAtPrime (196 : ℤ) 137 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_139 : ∀ q' ∈ (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_139 : (139 : ℕ) ∉ (insert 149 (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_139 : D2InvAtPrime (196 : ℤ) 139 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_149 : ∀ q' ∈ (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_149 : (149 : ℕ) ∉ (insert 151 (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_149 : D2InvAtPrime (196 : ℤ) 149 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_151 : ∀ q' ∈ (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_151 : (151 : ℕ) ∉ (insert 157 (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_151 : D2InvAtPrime (196 : ℤ) 151 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_157 : ∀ q' ∈ (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_157 : (157 : ℕ) ∉ (insert 163 (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_157 : D2InvAtPrime (196 : ℤ) 157 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_163 : ∀ q' ∈ (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_163 : (163 : ℕ) ∉ (insert 167 (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_163 : D2InvAtPrime (196 : ℤ) 163 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_167 : ∀ q' ∈ (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_167 : (167 : ℕ) ∉ (insert 173 (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7}))))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_167 : D2InvAtPrime (196 : ℤ) 167 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_173 : ∀ q' ∈ (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_173 : (173 : ℕ) ∉ (insert 179 (insert 181 (insert 191 (insert 193 ({2, 7})))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_173 : D2InvAtPrime (196 : ℤ) 173 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_179 : ∀ q' ∈ (insert 181 (insert 191 (insert 193 ({2, 7}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_179 : (179 : ℕ) ∉ (insert 181 (insert 191 (insert 193 ({2, 7}))) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_179 : D2InvAtPrime (196 : ℤ) 179 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_181 : ∀ q' ∈ (insert 191 (insert 193 ({2, 7})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_181 : (181 : ℕ) ∉ (insert 191 (insert 193 ({2, 7})) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_181 : D2InvAtPrime (196 : ℤ) 181 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_191 : ∀ q' ∈ (insert 193 ({2, 7}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_191 : (191 : ℕ) ∉ (insert 193 ({2, 7}) : Finset ℕ) := by decide
  have hD2117_hundredninetysix_191 : D2InvAtPrime (196 : ℤ) 191 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP117_hundredninetysix_193 : ∀ q' ∈ ({2, 7} : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm117_hundredninetysix_193 : (193 : ℕ) ∉ ({2, 7} : Finset ℕ) := by decide
  have hD2117_hundredninetysix_193 : D2InvAtPrime (196 : ℤ) 193 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_hundredninetysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm117_hundredninetysix_3 hP117_hundredninetysix_3 hD2117_hundredninetysix_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm117_hundredninetysix_5 hP117_hundredninetysix_5 hD2117_hundredninetysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm117_hundredninetysix_11 hP117_hundredninetysix_11 hD2117_hundredninetysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm117_hundredninetysix_13 hP117_hundredninetysix_13 hD2117_hundredninetysix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm117_hundredninetysix_17 hP117_hundredninetysix_17 hD2117_hundredninetysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm117_hundredninetysix_19 hP117_hundredninetysix_19 hD2117_hundredninetysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm117_hundredninetysix_23 hP117_hundredninetysix_23 hD2117_hundredninetysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm117_hundredninetysix_29 hP117_hundredninetysix_29 hD2117_hundredninetysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm117_hundredninetysix_31 hP117_hundredninetysix_31 hD2117_hundredninetysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm117_hundredninetysix_37 hP117_hundredninetysix_37 hD2117_hundredninetysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm117_hundredninetysix_41 hP117_hundredninetysix_41 hD2117_hundredninetysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 43) (by norm_num) hnm117_hundredninetysix_43 hP117_hundredninetysix_43 hD2117_hundredninetysix_43, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm117_hundredninetysix_47 hP117_hundredninetysix_47 hD2117_hundredninetysix_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm117_hundredninetysix_53 hP117_hundredninetysix_53 hD2117_hundredninetysix_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm117_hundredninetysix_59 hP117_hundredninetysix_59 hD2117_hundredninetysix_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm117_hundredninetysix_61 hP117_hundredninetysix_61 hD2117_hundredninetysix_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm117_hundredninetysix_67 hP117_hundredninetysix_67 hD2117_hundredninetysix_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm117_hundredninetysix_71 hP117_hundredninetysix_71 hD2117_hundredninetysix_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm117_hundredninetysix_73 hP117_hundredninetysix_73 hD2117_hundredninetysix_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm117_hundredninetysix_79 hP117_hundredninetysix_79 hD2117_hundredninetysix_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm117_hundredninetysix_83 hP117_hundredninetysix_83 hD2117_hundredninetysix_83, deltaSumOver_insert_prime (by norm_num : Nat.Prime 89) (by norm_num) hnm117_hundredninetysix_89 hP117_hundredninetysix_89 hD2117_hundredninetysix_89, deltaSumOver_insert_prime (by norm_num : Nat.Prime 97) (by norm_num) hnm117_hundredninetysix_97 hP117_hundredninetysix_97 hD2117_hundredninetysix_97, deltaSumOver_insert_prime (by norm_num : Nat.Prime 101) (by norm_num) hnm117_hundredninetysix_101 hP117_hundredninetysix_101 hD2117_hundredninetysix_101, deltaSumOver_insert_prime (by norm_num : Nat.Prime 103) (by norm_num) hnm117_hundredninetysix_103 hP117_hundredninetysix_103 hD2117_hundredninetysix_103, deltaSumOver_insert_prime (by norm_num : Nat.Prime 107) (by norm_num) hnm117_hundredninetysix_107 hP117_hundredninetysix_107 hD2117_hundredninetysix_107, deltaSumOver_insert_prime (by norm_num : Nat.Prime 109) (by norm_num) hnm117_hundredninetysix_109 hP117_hundredninetysix_109 hD2117_hundredninetysix_109, deltaSumOver_insert_prime (by norm_num : Nat.Prime 113) (by norm_num) hnm117_hundredninetysix_113 hP117_hundredninetysix_113 hD2117_hundredninetysix_113, deltaSumOver_insert_prime (by norm_num : Nat.Prime 127) (by norm_num) hnm117_hundredninetysix_127 hP117_hundredninetysix_127 hD2117_hundredninetysix_127, deltaSumOver_insert_prime (by norm_num : Nat.Prime 131) (by norm_num) hnm117_hundredninetysix_131 hP117_hundredninetysix_131 hD2117_hundredninetysix_131, deltaSumOver_insert_prime (by norm_num : Nat.Prime 137) (by norm_num) hnm117_hundredninetysix_137 hP117_hundredninetysix_137 hD2117_hundredninetysix_137, deltaSumOver_insert_prime (by norm_num : Nat.Prime 139) (by norm_num) hnm117_hundredninetysix_139 hP117_hundredninetysix_139 hD2117_hundredninetysix_139, deltaSumOver_insert_prime (by norm_num : Nat.Prime 149) (by norm_num) hnm117_hundredninetysix_149 hP117_hundredninetysix_149 hD2117_hundredninetysix_149, deltaSumOver_insert_prime (by norm_num : Nat.Prime 151) (by norm_num) hnm117_hundredninetysix_151 hP117_hundredninetysix_151 hD2117_hundredninetysix_151, deltaSumOver_insert_prime (by norm_num : Nat.Prime 157) (by norm_num) hnm117_hundredninetysix_157 hP117_hundredninetysix_157 hD2117_hundredninetysix_157, deltaSumOver_insert_prime (by norm_num : Nat.Prime 163) (by norm_num) hnm117_hundredninetysix_163 hP117_hundredninetysix_163 hD2117_hundredninetysix_163, deltaSumOver_insert_prime (by norm_num : Nat.Prime 167) (by norm_num) hnm117_hundredninetysix_167 hP117_hundredninetysix_167 hD2117_hundredninetysix_167, deltaSumOver_insert_prime (by norm_num : Nat.Prime 173) (by norm_num) hnm117_hundredninetysix_173 hP117_hundredninetysix_173 hD2117_hundredninetysix_173, deltaSumOver_insert_prime (by norm_num : Nat.Prime 179) (by norm_num) hnm117_hundredninetysix_179 hP117_hundredninetysix_179 hD2117_hundredninetysix_179, deltaSumOver_insert_prime (by norm_num : Nat.Prime 181) (by norm_num) hnm117_hundredninetysix_181 hP117_hundredninetysix_181 hD2117_hundredninetysix_181, deltaSumOver_insert_prime (by norm_num : Nat.Prime 191) (by norm_num) hnm117_hundredninetysix_191 hP117_hundredninetysix_191 hD2117_hundredninetysix_191, deltaSumOver_insert_prime (by norm_num : Nat.Prime 193) (by norm_num) hnm117_hundredninetysix_193 hP117_hundredninetysix_193 hD2117_hundredninetysix_193, deltaSumOver_hundredninetysix_2_7]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 196`** (`yB = 196`, value `334594040212112170323237503256255045744037005076069241178375322886883247964672992694735769417296706741923094355075439078374288210555382067709969173828710605658051952401971888588474717 / 915318198239568861714371081686134378666470170958443231408034640662174372561717004559668609295217386671419958332212671967736666167552111011418168249018895540912492485017600000000000000` > 0). -/
theorem deltaBasePosFour_hundredninetysix : DeltaBasePosFour (196 : ℤ) := by
  refine ⟨196, by norm_num, ?_⟩
  rw [deltaSumOver_hundredninetysix_primeSetUpTo_196]
  norm_num

set_option linter.style.haveILetI false in
/-- `padicValRat 7 (196 : ℚ) = 2`, witness prime `7` for `HrAll`. -/
theorem padicValRat_7_hundredninetysix : padicValRat 7 (196 : ℚ) = 2 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hc : padicValRat 7 (4 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 7)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (7 ∣ 4) by norm_num)]
  have hrval : padicValRat 7 (7 : ℚ) = 1 := by
    have h := padicValRat.self (p := 7) (by norm_num : (1 : ℕ) < 7)
    simpa using h
  rw [show (196 : ℚ) = 4 * 7 ^ 2 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, hc, hrval]
  norm_num

/-- **`HrAll 196` discharged** (witness prime 7, valuation `2`, via Phase 82's `HrAll_of_val_mem`). -/
theorem hrAll_hundredninetysix : HrAll (196 : ℤ) :=
  HrAll_of_val_mem ⟨7, by norm_num, by norm_num, Or.inr padicValRat_7_hundredninetysix⟩

/-- **Master-route corollary at `k = 196`: `(A 196).Infinite` from exactly the three open named hypotheses `UniformSplitPrimeUpperHypFour 196`, `AbcConjecture`, and `HTADFour 196`, by the Phase 100 master theorem with `HrAll` and `DeltaBasePosFour` discharged above. Conditional only. -/
theorem A_hundredninetysix_infinite_of_uniformSplit_abc_HTAD
    (hU : UniformSplitPrimeUpperHypFour (196 : ℤ))
    (habc : AbcConjecture)
    (hhtad : HTADFour (196 : ℤ)) :
    (A (196 : ℤ)).Infinite :=
  A_infinite_of_uniformSplit_abc_HTAD (by norm_num) (by norm_num) (by norm_num)
    ⟨98, by norm_num⟩ hrAll_hundredninetysix deltaBasePosFour_hundredninetysix hU habc hhtad

end ProofGen.Erdos479
