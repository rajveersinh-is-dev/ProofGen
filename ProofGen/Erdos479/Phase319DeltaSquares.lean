module

public import ProofGen.Erdos479.Phase318DeltaEvenGapsTwo

/-!
# Erdős Problem 479: Phase 319 — square-blocked bases `k = 25` and `k = 49`

`k = 25 = 5 ^ 2` and `k = 49 = 7 ^ 2` satisfy `sqfInt k = 1`, so the ordinary
square descent `deltaSumOver_mul_four_of_sqfInt_ne` does not apply.  For each
we evaluate the finite base sum over the primes dividing `k` (`{2, 5}` resp.
`{2, 7}`) exactly from the arithmetic density `arithC` (Phases 73/75), adjoin
the remaining primes `≤ k` with positive local factors
(`deltaSumOver_union_prod`, `localFactor_spec`), and conclude
`DeltaBasePosFour k`.  `HrAll k` is either an upstream instance
(`hrAll_twentyfive311`) or proved directly (`k = 49`), and
`SectorSplitHypFour k` follows from Phase 298's unconditional sector split
`SectorSplitHypFour` needs only `HrAll` and `DeltaBasePosFour`.

**Scope.**  These are concrete instances only.  This file proves no general
`DeltaBasePosFour`, no infinitude of any `A k`, and resolves no open
hypothesis.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## `k = 25 = 5 ^ 2` -/

/-- `sqfInt 25 = 1` (`25 = 5 ^ 2`). -/
theorem sqfInt_twentyfive319 : sqfInt (25 : ℤ) = 1 := by
  rw [show (25 : ℤ) = 1 * 5 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt_one_299]

/-- `sqfInt (-25) = -1`. -/
theorem sqfInt_neg_twentyfive319 : sqfInt (-25 : ℤ) = -1 := by
  rw [sqfInt_neg (by norm_num), sqfInt_twentyfive319]

/-- The squarefree kernel of `2 ^ b`: `1` for even `b`, `2` for odd `b`. -/
theorem sqfInt_two_pow319 (b : ℕ) :
    sqfInt ((2 : ℤ) ^ b) = if Even b then 1 else 2 := by
  rcases Nat.even_or_odd b with hb | hb
  · rw [ite_eq_left hb]
    obtain ⟨c, rfl⟩ := hb
    rw [show (2 : ℤ) ^ (c + c) = 1 * ((2 : ℤ) ^ c) ^ 2 by
        rw [pow_add, one_mul, sq],
      sqfInt_mul_sq (by positivity), sqfInt_one_299]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hb)]
    obtain ⟨c, rfl⟩ := hb
    rw [show (2 : ℤ) ^ (2 * c + 1) = 2 * ((2 : ℤ) ^ c) ^ 2 by
        rw [pow_succ']
        congr 1
        rw [show 2 * c = c * 2 by ring, pow_mul],
      sqfInt_mul_sq (by positivity), sqfInt_two_299]

/-- For `k = 25`: the squarefree kernel of `25 ^ a * 2 ^ b` is that of `2 ^ b`. -/
theorem sqfInt_25pow_mul_2pow319 (a b : ℕ) :
    sqfInt ((25 : ℤ) ^ a * 2 ^ b) = if Even b then 1 else 2 := by
  have h25 : (25 : ℤ) ^ a = ((5 : ℤ) ^ a) ^ 2 := by
    rw [show (25 : ℤ) = 5 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
  rw [show (25 : ℤ) ^ a * 2 ^ b = 2 ^ b * ((5 : ℤ) ^ a) ^ 2 by rw [h25]; ring,
    sqfInt_mul_sq (by positivity)]
  exact sqfInt_two_pow319 b

/-- Negated form of `sqfInt_25pow_mul_2pow319`. -/
theorem sqfInt_neg_25pow_mul_2pow319 (a b : ℕ) :
    sqfInt (-((25 : ℤ) ^ a * 2 ^ b)) = -(if Even b then 1 else 2) := by
  rw [sqfInt_neg (by positivity), sqfInt_25pow_mul_2pow319]

/-- `sqfInt (25 ^ 5) = 1` (the numeral `25 ^ 5 = 9765625 = 3125 ^ 2`). -/
theorem sqfInt_9765625_319 : sqfInt (9765625 : ℤ) = 1 := by
  rw [show (9765625 : ℤ) = 1 * 3125 ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_one_299]

/-- `sqfInt (-(25 ^ 5)) = -1`. -/
theorem sqfInt_neg_9765625_319 : sqfInt (-9765625 : ℤ) = -1 := by
  rw [sqfInt_neg (by norm_num), sqfInt_9765625_319]

/-- `sqfInt (2 * 25 ^ 5) = 2` (the numeral `19531250 = 2 * 3125 ^ 2`). -/
theorem sqfInt_19531250_319 : sqfInt (19531250 : ℤ) = 2 := by
  rw [show (19531250 : ℤ) = 2 * 3125 ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_two_299]

/-- `sqfInt (-(2 * 25 ^ 5)) = -2`. -/
theorem sqfInt_neg_19531250_319 : sqfInt (-19531250 : ℤ) = -2 := by
  rw [sqfInt_neg (by norm_num), sqfInt_19531250_319]

/-- `quarticArith 10 25` holds: `25 = 1 * 5 ^ 2` and `5 ∣ 2 * 10`. -/
theorem quarticArith319_10_twentyfive : quarticArith 10 (25 : ℤ) := by
  refine ⟨5, ?_, Or.inl ⟨?_, ?_⟩⟩
  · rw [sqfInt_twentyfive319]; ring
  · rw [sqfInt_twentyfive319]
  · have h5 : (quadDisc (sqfInt (5 : ℤ))).natAbs = 5 := by
      rw [sqfInt_five309]; norm_num [quadDisc]
    rw [h5]
    norm_num

/-- `¬ quarticArith 2 25`: the only `t` with `25 = t ^ 2` are `±5`, and neither
`|disc(sqfInt (±5))| = 5, 20` divides `2 * 2 = 4`. -/
theorem not_quarticArith319_2_twentyfive : ¬ quarticArith 2 (25 : ℤ) := by
  rintro ⟨t, ht, h⟩
  rw [sqfInt_twentyfive319, one_mul] at ht
  have ht2 : t ^ 2 = (5 : ℤ) ^ 2 := by rw [← ht]; norm_num
  have h5 : (quadDisc (sqfInt (5 : ℤ))).natAbs = 5 := by
    rw [sqfInt_five309]; norm_num [quadDisc]
  have hm5 : (quadDisc (sqfInt (-(5 : ℤ)))).natAbs = 20 := by
    rw [sqfInt_neg (by norm_num), sqfInt_five309]; norm_num [quadDisc]
  rcases h with ⟨-, hD | hD⟩ | ⟨h1, -⟩
  · rcases eq_or_eq_neg_of_sq_eq_sq t 5 ht2 with rfl | rfl
    · rw [h5] at hD; norm_num at hD
    · rw [hm5] at hD; norm_num at hD
  · rcases eq_or_eq_neg_of_sq_eq_sq t 5 ht2 with rfl | rfl
    · rw [hm5] at hD; norm_num at hD
    · norm_num at hD; rw [h5] at hD; norm_num at hD
  · rw [sqfInt_twentyfive319] at h1
    norm_num at h1

/-- `10` is squarefree. -/
theorem squarefree_ten319 : Squarefree (10 : ℕ) := by
  have h : (10 : ℕ) = 2 * 5 := by norm_num
  rw [h]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨Nat.prime_two.squarefree, (by norm_num : Nat.Prime 5).squarefree⟩

/-- `sqfInt 10 = 10`. -/
theorem sqfInt_ten319 : sqfInt (10 : ℤ) = 10 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree_ten319)

/-- `¬ quarticArith 2 (4 * 25)`: the only `t` with `100 = t ^ 2` are `±10`,
and `|disc(sqfInt (±10))| = 40` does not divide `2 * 2 = 4`. -/
theorem not_quarticArith319_2_hundred : ¬ quarticArith 2 (100 : ℤ) := by
  have h100 : sqfInt (100 : ℤ) = 1 := by
    rw [show (100 : ℤ) = 1 * 10 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
      sqfInt_one_299]
  rintro ⟨t, ht, h⟩
  rw [h100, one_mul] at ht
  have ht2 : t ^ 2 = (10 : ℤ) ^ 2 := by rw [← ht]; norm_num
  have h10 : (quadDisc (sqfInt (10 : ℤ))).natAbs = 40 := by
    rw [sqfInt_ten319]; norm_num [quadDisc]
  have hm10 : (quadDisc (sqfInt (-(10 : ℤ)))).natAbs = 40 := by
    rw [sqfInt_neg (by norm_num), sqfInt_ten319]; norm_num [quadDisc]
  rcases h with ⟨-, hD | hD⟩ | ⟨h1, -⟩
  · rcases eq_or_eq_neg_of_sq_eq_sq t 10 ht2 with rfl | rfl
    · rw [h10] at hD; norm_num at hD
    · rw [hm10] at hD; norm_num at hD
  · rcases eq_or_eq_neg_of_sq_eq_sq t 10 ht2 with rfl | rfl
    · rw [hm10] at hD; norm_num at hD
    · norm_num at hD; rw [h10] at hD; norm_num at hD
  · rw [h100] at h1
    norm_num at h1

/-! ### Factorization, odd part and totient data at `25` -/

theorem fact319_1 : (1 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem fact319_2 : (2 : ℕ).factorization 2 = 1 := by
  rw [show (2 : ℕ) = 2 ^ 1 * 1 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two]
theorem fact319_4 : (4 : ℕ).factorization 2 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 * 1 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two]
theorem fact319_5 : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem fact319_10 : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 ^ 1 * 5 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]
theorem fact319_20 : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem mult319_1 : multiplicity 2 (1 : ℕ) = 0 := by
  rw [← Nat.factorization_def 1 Nat.prime_two]; exact fact319_1
theorem mult319_2 : multiplicity 2 (2 : ℕ) = 1 := by
  rw [← Nat.factorization_def 2 Nat.prime_two]; exact fact319_2
theorem mult319_4 : multiplicity 2 (4 : ℕ) = 2 := by
  rw [← Nat.factorization_def 4 Nat.prime_two]; exact fact319_4
theorem mult319_5 : multiplicity 2 (5 : ℕ) = 0 := by
  rw [← Nat.factorization_def 5 Nat.prime_two]; exact fact319_5
theorem mult319_10 : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact fact319_10
theorem mult319_20 : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact fact319_20

theorem oddPart319_one : oddPartN 1 = 1 := by unfold oddPartN; rw [fact319_1]; norm_num
theorem oddPart319_two : oddPartN 2 = 1 := by unfold oddPartN; rw [fact319_2]; norm_num
theorem oddPart319_five : oddPartN 5 = 5 := by unfold oddPartN; rw [fact319_5]; norm_num
theorem oddPart319_ten : oddPartN 10 = 5 := by unfold oddPartN; rw [fact319_10]; norm_num

set_option maxRecDepth 8192 in
theorem totient319_2 : (2 : ℕ).totient = 1 := by decide
set_option maxRecDepth 8192 in
theorem totient319_4 : (4 : ℕ).totient = 2 := by decide
set_option maxRecDepth 8192 in
theorem totient319_10 : (10 : ℕ).totient = 4 := by decide
set_option maxRecDepth 8192 in
theorem totient319_20 : (20 : ℕ).totient = 8 := by decide

/-! ### `d2arith` at `k = 25` -/

theorem d2arith319_25_1_1 : d2arith 1 1 (25) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_1_2 : d2arith 1 2 (25) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_1_5 : d2arith 1 5 (25) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_1_10 : d2arith 1 10 (25) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_2_1 : d2arith 2 1 (25) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_2_2 : d2arith 2 2 (25) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_2_5 : d2arith 2 5 (25) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_2_10 : d2arith 2 10 (25) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_5_1 : d2arith 5 1 (25) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_5_2 : d2arith 5 2 (25) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_5_5 : d2arith 5 5 (25) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_5_10 : d2arith 5 10 (25) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_10_1 : d2arith 10 1 (25) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_10_2 : d2arith 10 2 (25) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_10_5 : d2arith 10 5 (25) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_25_10_10 : d2arith 10 10 (25) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_10, fact319_20,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_10, mult319_20,
    sqfInt_one_299, sqfInt_two_299, sqfInt_twentyfive319, sqfInt_neg_twentyfive319,
    sqfInt_two_pow319, sqfInt_25pow_mul_2pow319, sqfInt_neg_25pow_mul_2pow319,
    sqfInt_9765625_319, sqfInt_neg_9765625_319, sqfInt_19531250_319,
    sqfInt_neg_19531250_319,
    quadDisc, quarticArith319_10_twentyfive, not_quarticArith319_2_twentyfive,
    not_quarticArith319_2_hundred, Nat.odd_iff, Nat.even_iff]

/-! ### `arithC` at `k = 25` -/

theorem arithC319_25_1_1 : arithC (25) 1 1 = 1 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_1_1, oddPart319_one, totient319_2]
theorem arithC319_25_1_2 : arithC (25) 1 2 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_1_2, oddPart319_two, oddPart319_one, totient319_4]
theorem arithC319_25_1_5 : arithC (25) 1 5 = 1 / 20 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_1_5, oddPart319_five, oddPart319_one, totient319_10]
theorem arithC319_25_1_10 : arithC (25) 1 10 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_1_10, oddPart319_ten, oddPart319_one, totient319_20]
theorem arithC319_25_2_1 : arithC (25) 2 1 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_2_1, oddPart319_two, oddPart319_one, totient319_4]
theorem arithC319_25_2_2 : arithC (25) 2 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_2_2, oddPart319_two, oddPart319_two, totient319_4]
theorem arithC319_25_2_5 : arithC (25) 2 5 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_2_5, oddPart319_ten, oddPart319_one, totient319_20]
theorem arithC319_25_2_10 : arithC (25) 2 10 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_2_10, oddPart319_ten, oddPart319_two, totient319_20]
theorem arithC319_25_5_1 : arithC (25) 5 1 = 1 / 20 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_5_1, oddPart319_five, oddPart319_one, totient319_10]
theorem arithC319_25_5_2 : arithC (25) 5 2 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_5_2, oddPart319_ten, oddPart319_one, totient319_20]
theorem arithC319_25_5_5 : arithC (25) 5 5 = 1 / 100 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_5_5, oddPart319_five, oddPart319_five, totient319_10]
theorem arithC319_25_5_10 : arithC (25) 5 10 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_5_10, oddPart319_ten, oddPart319_five, totient319_20]
theorem arithC319_25_10_1 : arithC (25) 10 1 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_10_1, oddPart319_ten, oddPart319_one, totient319_20]
theorem arithC319_25_10_2 : arithC (25) 10 2 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_10_2, oddPart319_ten, oddPart319_two, totient319_20]
theorem arithC319_25_10_5 : arithC (25) 10 5 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_10_5, oddPart319_ten, oddPart319_five, totient319_20]
theorem arithC319_25_10_10 : arithC (25) 10 10 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_25_10_10, oddPart319_ten, oddPart319_ten, totient319_20]

/-! ### The finite base sum at `k = 25` -/

/-- The base alternating sum over the primes `{2, 5}` dividing `25`:
`deltaSumOver 25 {2, 5} = 29/50 > 0`. -/
theorem deltaSumOver319_25_base : deltaSumOver (25) {2, 5} = 29 / 50 := by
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
  norm_num [arithC319_25_1_1, arithC319_25_1_2, arithC319_25_1_5, arithC319_25_1_10,
    arithC319_25_2_1, arithC319_25_2_2, arithC319_25_2_5, arithC319_25_2_10,
    arithC319_25_5_1, arithC319_25_5_2, arithC319_25_5_5, arithC319_25_5_10,
    arithC319_25_10_1, arithC319_25_10_2, arithC319_25_10_5, arithC319_25_10_10]

/-- **Base sum positivity at `k = 25`**: adjoining every prime
`q ∈ primeSetUpTo 25 \ {2, 5}` multiplies the positive base `29/50` by
positive local factors (all such `q` are `d2`-invariant since `q ∤ 25`). -/
theorem deltaSumOver319_25_primeSetUpTo_pos :
    0 < deltaSumOver (25 : ℤ) (primeSetUpTo 25) := by
  have hsub : ({2, 5} : Finset ℕ) ⊆ primeSetUpTo 25 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hunion : primeSetUpTo 25 = {2, 5} ∪ (primeSetUpTo 25 \ {2, 5}) :=
    (Finset.union_sdiff_of_subset hsub).symm
  rw [hunion, deltaSumOver_union_prod Finset.disjoint_sdiff ?_ ?_ ?_]
  · refine mul_pos ?_ (Finset.prod_pos ?_)
    · rw [deltaSumOver319_25_base]; norm_num
    · intro q hq
      have hqP : q ∈ primeSetUpTo 25 := (Finset.mem_sdiff.mp hq).1
      have hqT : q ∉ ({2, 5} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
      simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
      have hq2 : q ≠ 2 := by
        intro h; rw [h] at hqT; simp at hqT
      exact (localFactor_spec hqP.2 hq2).2.2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  · intro q hq
    have hqP : q ∈ primeSetUpTo 25 := (Finset.mem_sdiff.mp hq).1
    have hqT : q ∉ ({2, 5} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hqT; simp at hqT
    exact ⟨hqP.2, hq2⟩
  · intro q hq
    have hqP : q ∈ primeSetUpTo 25 := (Finset.mem_sdiff.mp hq).1
    have hqT : q ∉ ({2, 5} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
    have hqprime : q.Prime := hqP.2
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hqT; simp at hqT
    have hk319 : (25 : ℤ) ≠ 0 := by norm_num
    have hqk : ¬ q ∣ 25 := by
      intro hd
      have hd5 : q ∣ 5 ^ 2 := by simpa using hd
      have hq5 : q ∣ 5 := hqprime.dvd_of_dvd_pow hd5
      have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp hq5
      exact hqT (by simp [hqeq])
    intro m n hm hn h1 h2
    exact d2InvAtPrime_of_not_dvd (m := m) (n := n) hk319 hqprime hq2 hqk hm hn h1 h2

/-- **Finite base check at `k = 25`** (witness `yB = 25`). -/
theorem deltaBasePosFour_twentyfive : DeltaBasePosFour (25 : ℤ) := by
  refine ⟨25, by norm_num, ?_⟩
  exact deltaSumOver319_25_primeSetUpTo_pos

/-- `HrAll 25` (upstream instance `hrAll_twentyfive311`). -/
theorem hrAll_twentyfive319 : HrAll (25 : ℤ) := hrAll_twentyfive311

/-- **`SectorSplitHypFour 25`** from `HrAll 25` and `DeltaBasePosFour 25`
(Phase 298's unconditional sector split). -/
theorem sectorSplitHypFour_twentyfive : SectorSplitHypFour (25 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_twentyfive319 deltaBasePosFour_twentyfive

/-! ## `k = 49 = 7 ^ 2` -/

/-- `sqfInt 49 = 1` (`49 = 7 ^ 2`). -/
theorem sqfInt_fortynine319 : sqfInt (49 : ℤ) = 1 := by
  rw [show (49 : ℤ) = 1 * 7 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt_one_299]

/-- `sqfInt (-49) = -1`. -/
theorem sqfInt_neg_fortynine319 : sqfInt (-49 : ℤ) = -1 := by
  rw [sqfInt_neg (by norm_num), sqfInt_fortynine319]

/-- For `k = 49`: the squarefree kernel of `49 ^ a * 2 ^ b` is that of `2 ^ b`. -/
theorem sqfInt_49pow_mul_2pow319 (a b : ℕ) :
    sqfInt ((49 : ℤ) ^ a * 2 ^ b) = if Even b then 1 else 2 := by
  have h49 : (49 : ℤ) ^ a = ((7 : ℤ) ^ a) ^ 2 := by
    rw [show (49 : ℤ) = 7 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
  rw [show (49 : ℤ) ^ a * 2 ^ b = 2 ^ b * ((7 : ℤ) ^ a) ^ 2 by rw [h49]; ring,
    sqfInt_mul_sq (by positivity)]
  exact sqfInt_two_pow319 b

/-- Negated form of `sqfInt_49pow_mul_2pow319`. -/
theorem sqfInt_neg_49pow_mul_2pow319 (a b : ℕ) :
    sqfInt (-((49 : ℤ) ^ a * 2 ^ b)) = -(if Even b then 1 else 2) := by
  rw [sqfInt_neg (by positivity), sqfInt_49pow_mul_2pow319]

/-- `sqfInt (49 ^ 7) = 1` (the numeral `49 ^ 7 = 678223072849 = 823543 ^ 2`). -/
theorem sqfInt_678223072849_319 : sqfInt (678223072849 : ℤ) = 1 := by
  rw [show (678223072849 : ℤ) = 1 * 823543 ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_one_299]

/-- `sqfInt (-(49 ^ 7)) = -1`. -/
theorem sqfInt_neg_678223072849_319 : sqfInt (-678223072849 : ℤ) = -1 := by
  rw [sqfInt_neg (by norm_num), sqfInt_678223072849_319]

/-- `sqfInt (2 * 49 ^ 7) = 2` (the numeral `1356446145698 = 2 * 823543 ^ 2`). -/
theorem sqfInt_1356446145698_319 : sqfInt (1356446145698 : ℤ) = 2 := by
  rw [show (1356446145698 : ℤ) = 2 * 823543 ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_two_299]

/-- `sqfInt (-(2 * 49 ^ 7)) = -2`. -/
theorem sqfInt_neg_1356446145698_319 : sqfInt (-1356446145698 : ℤ) = -2 := by
  rw [sqfInt_neg (by norm_num), sqfInt_1356446145698_319]

/-- `sqfInt 7 = 7`. -/
theorem sqfInt_seven319 : sqfInt (7 : ℤ) = 7 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 7).squarefree)

/-- `quarticArith 14 49` holds: `49 = 1 * 7 ^ 2` and `7 ∣ 2 * 14`. -/
theorem quarticArith319_14_fortynine : quarticArith 14 (49 : ℤ) := by
  refine ⟨7, ?_, Or.inl ⟨?_, ?_⟩⟩
  · rw [sqfInt_fortynine319]; ring
  · rw [sqfInt_fortynine319]
  · have h7 : (quadDisc (sqfInt (7 : ℤ))).natAbs = 28 := by
      rw [sqfInt_seven319]; norm_num [quadDisc]
    rw [h7]
    norm_num

/-- `¬ quarticArith 2 49`: the only `t` with `49 = t ^ 2` are `±7`, and
`|disc(sqfInt (±7))| = 28, 7` does not divide `2 * 2 = 4`. -/
theorem not_quarticArith319_2_fortynine : ¬ quarticArith 2 (49 : ℤ) := by
  rintro ⟨t, ht, h⟩
  rw [sqfInt_fortynine319, one_mul] at ht
  have ht2 : t ^ 2 = (7 : ℤ) ^ 2 := by rw [← ht]; norm_num
  have h7 : (quadDisc (sqfInt (7 : ℤ))).natAbs = 28 := by
    rw [sqfInt_seven319]; norm_num [quadDisc]
  have hm7 : (quadDisc (sqfInt (-(7 : ℤ)))).natAbs = 7 := by
    rw [sqfInt_neg (by norm_num), sqfInt_seven319]; norm_num [quadDisc]
  rcases h with ⟨-, hD | hD⟩ | ⟨h1, -⟩
  · rcases eq_or_eq_neg_of_sq_eq_sq t 7 ht2 with rfl | rfl
    · rw [h7] at hD; norm_num at hD
    · rw [hm7] at hD; norm_num at hD
  · rcases eq_or_eq_neg_of_sq_eq_sq t 7 ht2 with rfl | rfl
    · rw [hm7] at hD; norm_num at hD
    · norm_num at hD; rw [h7] at hD; norm_num at hD
  · rw [sqfInt_fortynine319] at h1
    norm_num at h1

/-- `14` is squarefree. -/
theorem squarefree_fourteen319 : Squarefree (14 : ℕ) := by
  have h : (14 : ℕ) = 2 * 7 := by norm_num
  rw [h]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨Nat.prime_two.squarefree, (by norm_num : Nat.Prime 7).squarefree⟩

/-- `sqfInt 14 = 14`. -/
theorem sqfInt_fourteen319 : sqfInt (14 : ℤ) = 14 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree_fourteen319)

/-- `¬ quarticArith 2 (4 * 49)`: the only `t` with `196 = t ^ 2` are `±14`,
and `|disc(sqfInt (±14))| = 56` does not divide `2 * 2 = 4`. -/
theorem not_quarticArith319_2_hundredninetysix : ¬ quarticArith 2 (196 : ℤ) := by
  have h196 : sqfInt (196 : ℤ) = 1 := by
    rw [show (196 : ℤ) = 1 * 14 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
      sqfInt_one_299]
  rintro ⟨t, ht, h⟩
  rw [h196, one_mul] at ht
  have ht2 : t ^ 2 = (14 : ℤ) ^ 2 := by rw [← ht]; norm_num
  have h14 : (quadDisc (sqfInt (14 : ℤ))).natAbs = 56 := by
    rw [sqfInt_fourteen319]; norm_num [quadDisc]
  have hm14 : (quadDisc (sqfInt (-(14 : ℤ)))).natAbs = 56 := by
    rw [sqfInt_neg (by norm_num), sqfInt_fourteen319]; norm_num [quadDisc]
  rcases h with ⟨-, hD | hD⟩ | ⟨h1, -⟩
  · rcases eq_or_eq_neg_of_sq_eq_sq t 14 ht2 with rfl | rfl
    · rw [h14] at hD; norm_num at hD
    · rw [hm14] at hD; norm_num at hD
  · rcases eq_or_eq_neg_of_sq_eq_sq t 14 ht2 with rfl | rfl
    · rw [hm14] at hD; norm_num at hD
    · norm_num at hD; rw [h14] at hD; norm_num at hD
  · rw [h196] at h1
    norm_num at h1

/-! ### Factorization, odd part and totient data at `49` -/

theorem fact319_7 : (7 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem fact319_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 ^ 1 * 7 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem fact319_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]

theorem mult319_7 : multiplicity 2 (7 : ℕ) = 0 := by
  rw [← Nat.factorization_def 7 Nat.prime_two]; exact fact319_7
theorem mult319_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact fact319_14
theorem mult319_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact fact319_28

theorem oddPart319_seven : oddPartN 7 = 7 := by unfold oddPartN; rw [fact319_7]; norm_num
theorem oddPart319_fourteen : oddPartN 14 = 7 := by
  unfold oddPartN; rw [fact319_14]; norm_num

set_option maxRecDepth 8192 in
theorem totient319_14 : (14 : ℕ).totient = 6 := by decide
set_option maxRecDepth 8192 in
theorem totient319_28 : (28 : ℕ).totient = 12 := by decide

/-! ### `d2arith` and `arithC` at `k = 49` -/

theorem d2arith319_49_1_1 : d2arith 1 1 (49) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_1_2 : d2arith 1 2 (49) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_1_7 : d2arith 1 7 (49) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_1_14 : d2arith 1 14 (49) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_2_1 : d2arith 2 1 (49) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_2_2 : d2arith 2 2 (49) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_2_7 : d2arith 2 7 (49) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_2_14 : d2arith 2 14 (49) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_7_1 : d2arith 7 1 (49) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_7_2 : d2arith 7 2 (49) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_7_7 : d2arith 7 7 (49) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_7_14 : d2arith 7 14 (49) = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_14_1 : d2arith 14 1 (49) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_14_2 : d2arith 14 2 (49) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_14_7 : d2arith 14 7 (49) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

theorem d2arith319_49_14_14 : d2arith 14 14 (49) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [fact319_1, fact319_2, fact319_4, fact319_5, fact319_7, fact319_10,
    fact319_14, fact319_20, fact319_28,
    mult319_1, mult319_2, mult319_4, mult319_5, mult319_7, mult319_10,
    mult319_14, mult319_20, mult319_28,
    sqfInt_one_299, sqfInt_two_299, sqfInt_fortynine319, sqfInt_neg_fortynine319,
    sqfInt_two_pow319, sqfInt_49pow_mul_2pow319, sqfInt_neg_49pow_mul_2pow319,
    sqfInt_678223072849_319, sqfInt_neg_678223072849_319, sqfInt_1356446145698_319,
    sqfInt_neg_1356446145698_319,
    quadDisc, quarticArith319_14_fortynine, not_quarticArith319_2_fortynine,
    not_quarticArith319_2_hundredninetysix, Nat.odd_iff, Nat.even_iff]

/-! ### `arithC` at `k = 49` -/

theorem arithC319_49_1_1 : arithC (49) 1 1 = 1 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_1_1, oddPart319_one, totient319_2]
theorem arithC319_49_1_2 : arithC (49) 1 2 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_1_2, oddPart319_two, oddPart319_one, totient319_4]
theorem arithC319_49_1_7 : arithC (49) 1 7 = 1 / 42 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_1_7, oddPart319_seven, oddPart319_one, totient319_14]
theorem arithC319_49_1_14 : arithC (49) 1 14 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_1_14, oddPart319_fourteen, oddPart319_one, totient319_28]
theorem arithC319_49_2_1 : arithC (49) 2 1 = 1 / 4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_2_1, oddPart319_two, oddPart319_one, totient319_4]
theorem arithC319_49_2_2 : arithC (49) 2 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_2_2, oddPart319_two, oddPart319_two, totient319_4]
theorem arithC319_49_2_7 : arithC (49) 2 7 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_2_7, oddPart319_fourteen, oddPart319_one, totient319_28]
theorem arithC319_49_2_14 : arithC (49) 2 14 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_2_14, oddPart319_fourteen, oddPart319_two, totient319_28]
theorem arithC319_49_7_1 : arithC (49) 7 1 = 1 / 42 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_7_1, oddPart319_seven, oddPart319_one, totient319_14]
theorem arithC319_49_7_2 : arithC (49) 7 2 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_7_2, oddPart319_fourteen, oddPart319_one, totient319_28]
theorem arithC319_49_7_7 : arithC (49) 7 7 = 1 / 294 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_7_7, oddPart319_seven, oddPart319_seven, totient319_14]
theorem arithC319_49_7_14 : arithC (49) 7 14 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_7_14, oddPart319_fourteen, oddPart319_seven, totient319_28]
theorem arithC319_49_14_1 : arithC (49) 14 1 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_14_1, oddPart319_fourteen, oddPart319_one, totient319_28]
theorem arithC319_49_14_2 : arithC (49) 14 2 = 1 / 168 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_14_2, oddPart319_fourteen, oddPart319_two, totient319_28]
theorem arithC319_49_14_7 : arithC (49) 14 7 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_14_7, oddPart319_fourteen, oddPart319_seven, totient319_28]
theorem arithC319_49_14_14 : arithC (49) 14 14 = 1 / 1176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith319_49_14_14, oddPart319_fourteen, oddPart319_fourteen,
    totient319_28]

/-! ### The finite base sum at `k = 49` -/

/-- The base alternating sum over the primes `{2, 7}` dividing `49`:
`deltaSumOver 49 {2, 7} = 709/1176 > 0`. -/
theorem deltaSumOver319_49_base : deltaSumOver (49) {2, 7} = 709 / 1176 := by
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
  norm_num [arithC319_49_1_1, arithC319_49_1_2, arithC319_49_1_7, arithC319_49_1_14,
    arithC319_49_2_1, arithC319_49_2_2, arithC319_49_2_7, arithC319_49_2_14,
    arithC319_49_7_1, arithC319_49_7_2, arithC319_49_7_7, arithC319_49_7_14,
    arithC319_49_14_1, arithC319_49_14_2, arithC319_49_14_7, arithC319_49_14_14]

/-- **Base sum positivity at `k = 49`**: adjoining every prime
`q ∈ primeSetUpTo 49 \ {2, 7}` multiplies the positive base `709/1176` by
positive local factors (all such `q` are `d2`-invariant since `q ∤ 49`). -/
theorem deltaSumOver319_49_primeSetUpTo_pos :
    0 < deltaSumOver (49 : ℤ) (primeSetUpTo 49) := by
  have hsub : ({2, 7} : Finset ℕ) ⊆ primeSetUpTo 49 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hunion : primeSetUpTo 49 = {2, 7} ∪ (primeSetUpTo 49 \ {2, 7}) :=
    (Finset.union_sdiff_of_subset hsub).symm
  rw [hunion, deltaSumOver_union_prod Finset.disjoint_sdiff ?_ ?_ ?_]
  · refine mul_pos ?_ (Finset.prod_pos ?_)
    · rw [deltaSumOver319_49_base]; norm_num
    · intro q hq
      have hqP : q ∈ primeSetUpTo 49 := (Finset.mem_sdiff.mp hq).1
      have hqT : q ∉ ({2, 7} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
      simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
      have hq2 : q ≠ 2 := by
        intro h; rw [h] at hqT; simp at hqT
      exact (localFactor_spec hqP.2 hq2).2.2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  · intro q hq
    have hqP : q ∈ primeSetUpTo 49 := (Finset.mem_sdiff.mp hq).1
    have hqT : q ∉ ({2, 7} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hqT; simp at hqT
    exact ⟨hqP.2, hq2⟩
  · intro q hq
    have hqP : q ∈ primeSetUpTo 49 := (Finset.mem_sdiff.mp hq).1
    have hqT : q ∉ ({2, 7} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
    have hqprime : q.Prime := hqP.2
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hqT; simp at hqT
    have hk319 : (49 : ℤ) ≠ 0 := by norm_num
    have hqk : ¬ q ∣ 49 := by
      intro hd
      have hd7 : q ∣ 7 ^ 2 := by simpa using hd
      have hq7 : q ∣ 7 := hqprime.dvd_of_dvd_pow hd7
      have hqeq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp hq7
      exact hqT (by simp [hqeq])
    intro m n hm hn h1 h2
    exact d2InvAtPrime_of_not_dvd (m := m) (n := n) hk319 hqprime hq2 hqk hm hn h1 h2

/-- **Finite base check at `k = 49`** (witness `yB = 49`). -/
theorem deltaBasePosFour_fortynine : DeltaBasePosFour (49 : ℤ) := by
  refine ⟨49, by norm_num, ?_⟩
  exact deltaSumOver319_49_primeSetUpTo_pos

set_option linter.style.haveILetI false in
/-- `HrAll 49`: for every odd prime `q` the odd prime `r = 7` witnesses
`¬ q ∣ padicValRat 7 49` (since `padicValRat 7 49 = 2` and `q ≠ 2`). -/
theorem hrAll_fortynine319 : HrAll (49 : ℤ) := by
  intro q hq hq2
  refine ⟨7, by norm_num, by norm_num, ?_⟩
  have hval : padicValRat 7 (((49 : ℤ)) : ℚ) = 2 := by
    haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have h49 : (((49 : ℤ)) : ℚ) = (7 : ℚ) ^ 2 := by push_cast; norm_num
    have h77 : padicValRat 7 (7 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 7) (by norm_num : 1 < 7)
    rw [h49, padicValRat.pow, h77]
    norm_num
  rw [hval]
  intro hd
  have hq2dvd : q ∣ 2 := by exact_mod_cast hd
  have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2dvd
  exact hq2 hqeq

/-- **`SectorSplitHypFour 49`** from `HrAll 49` and `DeltaBasePosFour 49`
(Phase 298's unconditional sector split). -/
theorem sectorSplitHypFour_fortynine : SectorSplitHypFour (49 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_fortynine319 deltaBasePosFour_fortynine

end ProofGen.Erdos479
