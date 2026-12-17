module

public import ProofGen.Erdos479.Phase80AvgUB

/-!
# Erdős Problem 479: Phase 82 — HrAll-route capstones at k = 18, 36, −6, 30

Conditional capstones via Phase 75's general headline
`sectorSplitHypFour_of_deltaBasePosFour` (HrAll route; the Phase 76
HrOne route fails at k = 18, 36 since v₃ = 2 there).

For each k ∈ {18, 36, −6, 30} this file discharges unconditionally:
- `HrAll k` via the generic criterion `HrAll_of_val_mem` (some odd
  prime has k-adic valuation 1 or 2);
- `DeltaBasePosFour k` at `yB = k.natAbs` (6 for −6), with the exact
  rational value of `deltaSumOver k (primeSetUpTo yB)`, factoring out
  primes not dividing k by Phase 75's insertion lemma down to the
  base sets {2, 3} (k = 18, 36, −6) and {2, 3, 5} (k = 30).

The capstones `A_<k>_infinite_of_idealCountingHyp_UBAvg_abc` are
conditional on exactly four named, unproved hypotheses per k:
per-field ideal counting (`∃ θ < 1, IdealCountingHyp (KMN m n k) θ`),
`UBAveragedHypFour k`, `AbcConjecture`, and the error `IsLittleO`.
No unconditional infinitude is claimed; Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Step A: generic `HrAll` criterion from a valuation in {1, 2} -/

/-- **Generic `HrAll` criterion.** If some odd prime `r₀` has
`padicValRat r₀ k ∈ {1, 2}`, then `HrAll k`: for every odd prime `q`,
`q ≥ 3` gives `q ∤ 1`, and `q ∣ 2` would force `q = 2`. -/
theorem HrAll_of_val_mem {k : ℤ}
    (h : ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧
      (padicValRat r₀ (k : ℚ) = 1 ∨ padicValRat r₀ (k : ℚ) = 2)) :
    HrAll k := by
  obtain ⟨r₀, hr₀, hr₀2, hval⟩ := h
  refine fun q hq hq2 => ⟨r₀, hr₀, hr₀2, ?_⟩
  rcases hval with hval | hval <;> rw [hval]
  · intro hdvd
    have hq1 : q ∣ 1 := by exact_mod_cast hdvd
    have hqeq := Nat.dvd_one.mp hq1
    have hq2le := hq.two_le
    omega
  · intro hdvd
    have hq2dvd : q ∣ 2 := by exact_mod_cast hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hq2dvd with h | h
    · have := hq.two_le
      omega
    · exact hq2 h

/-! ## Step B: `padicValRat` computations at 3 -/

theorem padicValRat_three_two : padicValRat 3 (2 : ℚ) = 0 := by
  rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]

theorem padicValRat_three_three : padicValRat 3 (3 : ℚ) = 1 := by
  have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
  simpa using h

theorem padicValRat_three_five : padicValRat 3 (5 : ℚ) = 0 := by
  rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 5) by norm_num)]

theorem padicValRat_three_neg_one : padicValRat 3 (-1 : ℚ) = 0 := by
  rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
  simp

/-- `padicValRat 3 (18 : ℚ) = 2` (18 = 2·3²). -/
theorem padicValRat_three_eighteen : padicValRat 3 (18 : ℚ) = 2 := by
  rw [show (18 : ℚ) = 2 * 3 ^ 2 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow,
    padicValRat_three_two, padicValRat_three_three]
  norm_num

/-- `padicValRat 3 (36 : ℚ) = 2` (36 = 2²·3²). -/
theorem padicValRat_three_thirtysix : padicValRat 3 (36 : ℚ) = 2 := by
  rw [show (36 : ℚ) = 2 ^ 2 * 3 ^ 2 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, padicValRat.pow,
    padicValRat_three_two, padicValRat_three_three]
  norm_num

/-- `padicValRat 3 (-6 : ℚ) = 1` (unit −1 factor has valuation 0). -/
theorem padicValRat_three_neg_six : padicValRat 3 (-6 : ℚ) = 1 := by
  rw [show (-6 : ℚ) = (-1) * 6 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num),
    padicValRat_three_neg_one, padicValRat_three_six]
  norm_num

/-- `padicValRat 3 (30 : ℚ) = 1` (30 = (2·5)·3). -/
theorem padicValRat_three_thirty : padicValRat 3 (30 : ℚ) = 1 := by
  rw [show (30 : ℚ) = (2 * 5) * 3 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num),
    padicValRat_three_two, padicValRat_three_five, padicValRat_three_three]
  norm_num

/-- **HrAll at k = 18** (r₀ = 3, valuation 2). -/
theorem hrAll_eighteen : HrAll (18 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inr padicValRat_three_eighteen⟩

/-- **HrAll at k = 36** (r₀ = 3, valuation 2). -/
theorem hrAll_thirtysix : HrAll (36 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inr padicValRat_three_thirtysix⟩

/-- **HrAll at k = −6** (r₀ = 3, valuation 1). -/
theorem hrAll_neg_six : HrAll (-6 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_three_neg_six⟩

/-- **HrAll at k = 30** (r₀ = 3, valuation 1). -/
theorem hrAll_thirty : HrAll (30 : ℤ) :=
  HrAll_of_val_mem ⟨3, by norm_num, by norm_num, Or.inl padicValRat_three_thirty⟩

/-! ## Common numeral helpers (sqfInt values, disc values, factorizations) -/

theorem sqfInt_one_82 : sqfInt (1 : ℤ) = 1 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simp)

theorem sqfInt_two_82 : sqfInt (2 : ℤ) = 2 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using Nat.prime_two.squarefree)

theorem sqfInt_three_82 : sqfInt (3 : ℤ) = 3 := sqfInt_three_val

theorem sqfInt_six_82 : sqfInt (6 : ℤ) = 6 := sqfInt_six_val

theorem squarefree_fifteen_nat_82 : Squarefree (15 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 15 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 4 := by
    by_contra h
    have h4 : 4 ≤ x := by omega
    have h44 : 4 * 4 ≤ x * x := Nat.mul_le_mul h4 h4
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx

theorem squarefree_thirty_nat_82 : Squarefree (30 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 30 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 6 := by
    by_contra h
    have h6 : 6 ≤ x := by omega
    have h66 : 6 * 6 ≤ x * x := Nat.mul_le_mul h6 h6
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx

theorem sqfInt_fifteen_82 : sqfInt (15 : ℤ) = 15 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree_fifteen_nat_82)

theorem sqfInt_thirty_82 : sqfInt (30 : ℤ) = 30 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree_thirty_nat_82)

theorem sqfInt_neg_one_82 : sqfInt (-1 : ℤ) = -1 := by
  rw [show (-1 : ℤ) = -(1 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_one_82]

theorem sqfInt_neg_two_82 : sqfInt (-2 : ℤ) = -2 := by
  rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_two_82]

theorem sqfInt_neg_three_82 : sqfInt (-3 : ℤ) = -3 := by
  rw [show (-3 : ℤ) = -(3 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_three_82]

theorem sqfInt_neg_six_82 : sqfInt (-6 : ℤ) = -6 := by
  rw [show (-6 : ℤ) = -(6 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_six_82]

theorem sqfInt_neg_fifteen_82 : sqfInt (-15 : ℤ) = -15 := by
  rw [show (-15 : ℤ) = -(15 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_fifteen_82]

theorem sqfInt_neg_thirty_82 : sqfInt (-30 : ℤ) = -30 := by
  rw [show (-30 : ℤ) = -(30 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_thirty_82]

theorem sqfInt82_120 : sqfInt (120 : ℤ) = 30 := by
  rw [show (120 : ℤ) = 30 * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt_thirty_82]

theorem sqfInt82_neg_24 : sqfInt (-24 : ℤ) = -6 := by
  rw [show (-24 : ℤ) = -(24 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_24_val]

theorem sqfInt82_neg_28697814000000000000000 : sqfInt (-28697814000000000000000 : ℤ) = -15 := by
  rw [show (-28697814000000000000000 : ℤ) = (-15 : ℤ) * (43740000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_fifteen_82]

theorem discNatAbs82_neg_28697814000000000000000 : (quadDisc (sqfInt (-28697814000000000000000 : ℤ))).natAbs = 15 := by
  rw [sqfInt82_neg_28697814000000000000000]; norm_num [quadDisc]

theorem sqfInt82_neg_14348907000000000000000 : sqfInt (-14348907000000000000000 : ℤ) = -30 := by
  rw [show (-14348907000000000000000 : ℤ) = (-30 : ℤ) * (21870000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_thirty_82]

theorem discNatAbs82_neg_14348907000000000000000 : (quadDisc (sqfInt (-14348907000000000000000 : ℤ))).natAbs = 120 := by
  rw [sqfInt82_neg_14348907000000000000000]; norm_num [quadDisc]

theorem sqfInt82_neg_194400000 : sqfInt (-194400000 : ℤ) = -15 := by
  rw [show (-194400000 : ℤ) = (-15 : ℤ) * (3600 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_fifteen_82]

theorem discNatAbs82_neg_194400000 : (quadDisc (sqfInt (-194400000 : ℤ))).natAbs = 15 := by
  rw [sqfInt82_neg_194400000]; norm_num [quadDisc]

theorem sqfInt82_neg_48600000 : sqfInt (-48600000 : ℤ) = -15 := by
  rw [show (-48600000 : ℤ) = (-15 : ℤ) * (1800 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_fifteen_82]

theorem discNatAbs82_neg_48600000 : (quadDisc (sqfInt (-48600000 : ℤ))).natAbs = 15 := by
  rw [sqfInt82_neg_48600000]; norm_num [quadDisc]

theorem sqfInt82_neg_24300000 : sqfInt (-24300000 : ℤ) = -30 := by
  rw [show (-24300000 : ℤ) = (-30 : ℤ) * (900 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_thirty_82]

theorem discNatAbs82_neg_24300000 : (quadDisc (sqfInt (-24300000 : ℤ))).natAbs = 120 := by
  rw [sqfInt82_neg_24300000]; norm_num [quadDisc]

theorem sqfInt82_neg_983040 : sqfInt (-983040 : ℤ) = -15 := by
  rw [show (-983040 : ℤ) = (-15 : ℤ) * (256 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_fifteen_82]

theorem discNatAbs82_neg_983040 : (quadDisc (sqfInt (-983040 : ℤ))).natAbs = 15 := by
  rw [sqfInt82_neg_983040]; norm_num [quadDisc]

theorem sqfInt82_neg_864000 : sqfInt (-864000 : ℤ) = -15 := by
  rw [show (-864000 : ℤ) = (-15 : ℤ) * (240 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_fifteen_82]

theorem discNatAbs82_neg_864000 : (quadDisc (sqfInt (-864000 : ℤ))).natAbs = 15 := by
  rw [sqfInt82_neg_864000]; norm_num [quadDisc]

theorem sqfInt82_neg_93312 : sqfInt (-93312 : ℤ) = -2 := by
  rw [show (-93312 : ℤ) = (-2 : ℤ) * (216 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_two_82]

theorem discNatAbs82_neg_93312 : (quadDisc (sqfInt (-93312 : ℤ))).natAbs = 8 := by
  rw [sqfInt82_neg_93312]; norm_num [quadDisc]

theorem sqfInt82_neg_54000 : sqfInt (-54000 : ℤ) = -15 := by
  rw [show (-54000 : ℤ) = (-15 : ℤ) * (60 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_fifteen_82]

theorem discNatAbs82_neg_54000 : (quadDisc (sqfInt (-54000 : ℤ))).natAbs = 15 := by
  rw [sqfInt82_neg_54000]; norm_num [quadDisc]

theorem sqfInt82_neg_46656 : sqfInt (-46656 : ℤ) = -1 := by
  rw [show (-46656 : ℤ) = (-1 : ℤ) * (216 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_one_82]

theorem discNatAbs82_neg_46656 : (quadDisc (sqfInt (-46656 : ℤ))).natAbs = 4 := by
  rw [sqfInt82_neg_46656]; norm_num [quadDisc]

theorem sqfInt82_neg_27000 : sqfInt (-27000 : ℤ) = -30 := by
  rw [show (-27000 : ℤ) = (-30 : ℤ) * (30 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_thirty_82]

theorem discNatAbs82_neg_27000 : (quadDisc (sqfInt (-27000 : ℤ))).natAbs = 120 := by
  rw [sqfInt82_neg_27000]; norm_num [quadDisc]

theorem sqfInt82_neg_11664 : sqfInt (-11664 : ℤ) = -1 := by
  rw [show (-11664 : ℤ) = (-1 : ℤ) * (108 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_one_82]

theorem discNatAbs82_neg_11664 : (quadDisc (sqfInt (-11664 : ℤ))).natAbs = 4 := by
  rw [sqfInt82_neg_11664]; norm_num [quadDisc]

theorem sqfInt82_neg_5832 : sqfInt (-5832 : ℤ) = -2 := by
  rw [show (-5832 : ℤ) = (-2 : ℤ) * (54 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_two_82]

theorem discNatAbs82_neg_5832 : (quadDisc (sqfInt (-5832 : ℤ))).natAbs = 8 := by
  rw [sqfInt82_neg_5832]; norm_num [quadDisc]

theorem sqfInt82_neg_960 : sqfInt (-960 : ℤ) = -15 := by
  rw [show (-960 : ℤ) = (-15 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_fifteen_82]

theorem discNatAbs82_neg_960 : (quadDisc (sqfInt (-960 : ℤ))).natAbs = 15 := by
  rw [sqfInt82_neg_960]; norm_num [quadDisc]

theorem sqfInt82_neg_288 : sqfInt (-288 : ℤ) = -2 := by
  rw [show (-288 : ℤ) = (-2 : ℤ) * (12 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_two_82]

theorem discNatAbs82_neg_288 : (quadDisc (sqfInt (-288 : ℤ))).natAbs = 8 := by
  rw [sqfInt82_neg_288]; norm_num [quadDisc]

theorem sqfInt82_neg_240 : sqfInt (-240 : ℤ) = -15 := by
  rw [show (-240 : ℤ) = (-15 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_fifteen_82]

theorem discNatAbs82_neg_240 : (quadDisc (sqfInt (-240 : ℤ))).natAbs = 15 := by
  rw [sqfInt82_neg_240]; norm_num [quadDisc]

theorem sqfInt82_neg_144 : sqfInt (-144 : ℤ) = -1 := by
  rw [show (-144 : ℤ) = (-1 : ℤ) * (12 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_one_82]

theorem discNatAbs82_neg_144 : (quadDisc (sqfInt (-144 : ℤ))).natAbs = 4 := by
  rw [sqfInt82_neg_144]; norm_num [quadDisc]

theorem sqfInt82_neg_72 : sqfInt (-72 : ℤ) = -2 := by
  rw [show (-72 : ℤ) = (-2 : ℤ) * (6 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_two_82]

theorem discNatAbs82_neg_72 : (quadDisc (sqfInt (-72 : ℤ))).natAbs = 8 := by
  rw [sqfInt82_neg_72]; norm_num [quadDisc]

theorem sqfInt82_neg_60 : sqfInt (-60 : ℤ) = -15 := by
  rw [show (-60 : ℤ) = (-15 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_fifteen_82]

theorem discNatAbs82_neg_60 : (quadDisc (sqfInt (-60 : ℤ))).natAbs = 15 := by
  rw [sqfInt82_neg_60]; norm_num [quadDisc]

theorem sqfInt82_neg_36 : sqfInt (-36 : ℤ) = -1 := by
  rw [show (-36 : ℤ) = (-1 : ℤ) * (6 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_one_82]

theorem discNatAbs82_neg_36 : (quadDisc (sqfInt (-36 : ℤ))).natAbs = 4 := by
  rw [sqfInt82_neg_36]; norm_num [quadDisc]

theorem discNatAbs82_neg_30 : (quadDisc (sqfInt (-30 : ℤ))).natAbs = 120 := by
  rw [sqfInt_neg_thirty_82]; norm_num [quadDisc]

theorem sqfInt82_neg_18 : sqfInt (-18 : ℤ) = -2 := by
  rw [show (-18 : ℤ) = (-2 : ℤ) * (3 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_neg_two_82]

theorem discNatAbs82_neg_18 : (quadDisc (sqfInt (-18 : ℤ))).natAbs = 8 := by
  rw [sqfInt82_neg_18]; norm_num [quadDisc]

theorem sqfInt82_18 : sqfInt (18 : ℤ) = 2 := by
  rw [show (18 : ℤ) = (2 : ℤ) * (3 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_two_82]

theorem discNatAbs82_18 : (quadDisc (sqfInt (18 : ℤ))).natAbs = 8 := by
  rw [sqfInt82_18]; norm_num [quadDisc]

theorem discNatAbs82_30 : (quadDisc (sqfInt (30 : ℤ))).natAbs = 120 := by
  rw [sqfInt_thirty_82]; norm_num [quadDisc]

theorem sqfInt82_36 : sqfInt (36 : ℤ) = 1 := by
  rw [show (36 : ℤ) = (1 : ℤ) * (6 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_one_82]

theorem discNatAbs82_36 : (quadDisc (sqfInt (36 : ℤ))).natAbs = 1 := by
  rw [sqfInt82_36]; norm_num [quadDisc]

theorem sqfInt82_60 : sqfInt (60 : ℤ) = 15 := by
  rw [show (60 : ℤ) = (15 : ℤ) * (2 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_fifteen_82]

theorem discNatAbs82_60 : (quadDisc (sqfInt (60 : ℤ))).natAbs = 60 := by
  rw [sqfInt82_60]; norm_num [quadDisc]

theorem sqfInt82_72 : sqfInt (72 : ℤ) = 2 := by
  rw [show (72 : ℤ) = (2 : ℤ) * (6 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_two_82]

theorem discNatAbs82_72 : (quadDisc (sqfInt (72 : ℤ))).natAbs = 8 := by
  rw [sqfInt82_72]; norm_num [quadDisc]

theorem sqfInt82_144 : sqfInt (144 : ℤ) = 1 := by
  rw [show (144 : ℤ) = (1 : ℤ) * (12 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_one_82]

theorem discNatAbs82_144 : (quadDisc (sqfInt (144 : ℤ))).natAbs = 1 := by
  rw [sqfInt82_144]; norm_num [quadDisc]

theorem sqfInt82_240 : sqfInt (240 : ℤ) = 15 := by
  rw [show (240 : ℤ) = (15 : ℤ) * (4 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_fifteen_82]

theorem discNatAbs82_240 : (quadDisc (sqfInt (240 : ℤ))).natAbs = 60 := by
  rw [sqfInt82_240]; norm_num [quadDisc]

theorem sqfInt82_288 : sqfInt (288 : ℤ) = 2 := by
  rw [show (288 : ℤ) = (2 : ℤ) * (12 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_two_82]

theorem discNatAbs82_288 : (quadDisc (sqfInt (288 : ℤ))).natAbs = 8 := by
  rw [sqfInt82_288]; norm_num [quadDisc]

theorem sqfInt82_960 : sqfInt (960 : ℤ) = 15 := by
  rw [show (960 : ℤ) = (15 : ℤ) * (8 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_fifteen_82]

theorem discNatAbs82_960 : (quadDisc (sqfInt (960 : ℤ))).natAbs = 60 := by
  rw [sqfInt82_960]; norm_num [quadDisc]

theorem sqfInt82_5832 : sqfInt (5832 : ℤ) = 2 := by
  rw [show (5832 : ℤ) = (2 : ℤ) * (54 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_two_82]

theorem discNatAbs82_5832 : (quadDisc (sqfInt (5832 : ℤ))).natAbs = 8 := by
  rw [sqfInt82_5832]; norm_num [quadDisc]

theorem sqfInt82_11664 : sqfInt (11664 : ℤ) = 1 := by
  rw [show (11664 : ℤ) = (1 : ℤ) * (108 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_one_82]

theorem discNatAbs82_11664 : (quadDisc (sqfInt (11664 : ℤ))).natAbs = 1 := by
  rw [sqfInt82_11664]; norm_num [quadDisc]

theorem sqfInt82_27000 : sqfInt (27000 : ℤ) = 30 := by
  rw [show (27000 : ℤ) = (30 : ℤ) * (30 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_thirty_82]

theorem discNatAbs82_27000 : (quadDisc (sqfInt (27000 : ℤ))).natAbs = 120 := by
  rw [sqfInt82_27000]; norm_num [quadDisc]

theorem sqfInt82_46656 : sqfInt (46656 : ℤ) = 1 := by
  rw [show (46656 : ℤ) = (1 : ℤ) * (216 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_one_82]

theorem discNatAbs82_46656 : (quadDisc (sqfInt (46656 : ℤ))).natAbs = 1 := by
  rw [sqfInt82_46656]; norm_num [quadDisc]

theorem sqfInt82_54000 : sqfInt (54000 : ℤ) = 15 := by
  rw [show (54000 : ℤ) = (15 : ℤ) * (60 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_fifteen_82]

theorem discNatAbs82_54000 : (quadDisc (sqfInt (54000 : ℤ))).natAbs = 60 := by
  rw [sqfInt82_54000]; norm_num [quadDisc]

theorem sqfInt82_93312 : sqfInt (93312 : ℤ) = 2 := by
  rw [show (93312 : ℤ) = (2 : ℤ) * (216 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_two_82]

theorem discNatAbs82_93312 : (quadDisc (sqfInt (93312 : ℤ))).natAbs = 8 := by
  rw [sqfInt82_93312]; norm_num [quadDisc]

theorem sqfInt82_864000 : sqfInt (864000 : ℤ) = 15 := by
  rw [show (864000 : ℤ) = (15 : ℤ) * (240 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_fifteen_82]

theorem discNatAbs82_864000 : (quadDisc (sqfInt (864000 : ℤ))).natAbs = 60 := by
  rw [sqfInt82_864000]; norm_num [quadDisc]

theorem sqfInt82_983040 : sqfInt (983040 : ℤ) = 15 := by
  rw [show (983040 : ℤ) = (15 : ℤ) * (256 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_fifteen_82]

theorem discNatAbs82_983040 : (quadDisc (sqfInt (983040 : ℤ))).natAbs = 60 := by
  rw [sqfInt82_983040]; norm_num [quadDisc]

theorem sqfInt82_24300000 : sqfInt (24300000 : ℤ) = 30 := by
  rw [show (24300000 : ℤ) = (30 : ℤ) * (900 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_thirty_82]

theorem discNatAbs82_24300000 : (quadDisc (sqfInt (24300000 : ℤ))).natAbs = 120 := by
  rw [sqfInt82_24300000]; norm_num [quadDisc]

theorem sqfInt82_48600000 : sqfInt (48600000 : ℤ) = 15 := by
  rw [show (48600000 : ℤ) = (15 : ℤ) * (1800 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_fifteen_82]

theorem discNatAbs82_48600000 : (quadDisc (sqfInt (48600000 : ℤ))).natAbs = 60 := by
  rw [sqfInt82_48600000]; norm_num [quadDisc]

theorem sqfInt82_194400000 : sqfInt (194400000 : ℤ) = 15 := by
  rw [show (194400000 : ℤ) = (15 : ℤ) * (3600 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_fifteen_82]

theorem discNatAbs82_194400000 : (quadDisc (sqfInt (194400000 : ℤ))).natAbs = 60 := by
  rw [sqfInt82_194400000]; norm_num [quadDisc]

theorem sqfInt82_14348907000000000000000 : sqfInt (14348907000000000000000 : ℤ) = 30 := by
  rw [show (14348907000000000000000 : ℤ) = (30 : ℤ) * (21870000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_thirty_82]

theorem discNatAbs82_14348907000000000000000 : (quadDisc (sqfInt (14348907000000000000000 : ℤ))).natAbs = 120 := by
  rw [sqfInt82_14348907000000000000000]; norm_num [quadDisc]

theorem sqfInt82_28697814000000000000000 : sqfInt (28697814000000000000000 : ℤ) = 15 := by
  rw [show (28697814000000000000000 : ℤ) = (15 : ℤ) * (43740000000 : ℤ) ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_fifteen_82]

theorem discNatAbs82_28697814000000000000000 : (quadDisc (sqfInt (28697814000000000000000 : ℤ))).natAbs = 60 := by
  rw [sqfInt82_28697814000000000000000]; norm_num [quadDisc]

theorem factorization_two_fifteen_82 : (15 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem factorization_two_thirty_82 : (30 : ℕ).factorization 2 = 1 := by
  rw [show (30 : ℕ) = 2 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two, factorization_two_fifteen_82]

theorem factorization_two_sixty_82 : (60 : ℕ).factorization 2 = 2 := by
  rw [show (60 : ℕ) = 2 ^ 2 * 15 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two, factorization_two_fifteen_82]

theorem multiplicity_two_thirty_82 : multiplicity 2 (30 : ℕ) = 1 := by
  rw [← Nat.factorization_def 30 Nat.prime_two]; exact factorization_two_thirty_82

theorem multiplicity_two_sixty_82 : multiplicity 2 (60 : ℕ) = 2 := by
  rw [← Nat.factorization_def 60 Nat.prime_two]; exact factorization_two_sixty_82

theorem oddPartN_fifteen_82 : oddPartN 15 = 15 := by
  unfold oddPartN; rw [factorization_two_fifteen_82]; norm_num

theorem oddPartN_thirty_82 : oddPartN 30 = 15 := by
  unfold oddPartN; rw [factorization_two_thirty_82]; norm_num

theorem totient_thirty_82 : (30 : ℕ).totient = 8 := by decide

theorem totient_sixty_82 : (60 : ℕ).totient = 16 := by decide

/-! ## k = 18 -/

theorem not_quarticArith_eighteen (l : ℕ) : ¬ quarticArith l (18 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt82_18] at h <;> norm_num at h

theorem not_quarticArith_72_82 (l : ℕ) : ¬ quarticArith l (72 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt82_72] at h <;> norm_num at h

theorem d2arith_eighteen_1_1 : d2arith 1 1 18 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_1_2 : d2arith 1 2 18 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_1_3 : d2arith 1 3 18 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_1_6 : d2arith 1 6 18 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_2_1 : d2arith 2 1 18 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_2_2 : d2arith 2 2 18 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_2_3 : d2arith 2 3 18 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_2_6 : d2arith 2 6 18 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_3_1 : d2arith 3 1 18 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_3_2 : d2arith 3 2 18 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_3_3 : d2arith 3 3 18 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_3_6 : d2arith 3 6 18 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_6_1 : d2arith 6 1 18 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_6_2 : d2arith 6 2 18 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_6_3 : d2arith 6 3 18 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_eighteen_6_6 : d2arith 6 6 18 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_11664, discNatAbs82_neg_5832, discNatAbs82_neg_144, discNatAbs82_neg_36, discNatAbs82_neg_18, discNatAbs82_18, discNatAbs82_36, discNatAbs82_144, discNatAbs82_5832, discNatAbs82_11664, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_eighteen, not_quarticArith_72_82, Nat.odd_iff, Nat.even_iff]

theorem arithC_eighteen_1_1 : arithC 18 1 1 = 1/2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_1_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_1_2 : arithC 18 1 2 = 1/8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_1_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_1_3 : arithC 18 1 3 = 1/12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_1_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_1_6 : arithC 18 1 6 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_1_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_2_1 : arithC 18 2 1 = 1/4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_2_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_2_2 : arithC 18 2 2 = 1/8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_2_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_2_3 : arithC 18 2 3 = 1/24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_2_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_2_6 : arithC 18 2 6 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_2_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_3_1 : arithC 18 3 1 = 1/12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_3_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_3_2 : arithC 18 3 2 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_3_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_3_3 : arithC 18 3 3 = 1/36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_3_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_3_6 : arithC 18 3 6 = 1/144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_3_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_6_1 : arithC 18 6 1 = 1/24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_6_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_6_2 : arithC 18 6 2 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_6_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_6_3 : arithC 18 6 3 = 1/72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_6_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_eighteen_6_6 : arithC 18 6 6 = 1/144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eighteen_6_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

/-- The `{2, 3}` alternating sum at k = 18: exact value `13/72`. -/
theorem deltaSumOver_eighteen_two_three : deltaSumOver 18 {2, 3} = 13/72 := by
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
  norm_num [arithC_eighteen_1_1, arithC_eighteen_1_2, arithC_eighteen_1_3, arithC_eighteen_1_6, arithC_eighteen_2_1, arithC_eighteen_2_2, arithC_eighteen_2_3, arithC_eighteen_2_6, arithC_eighteen_3_1, arithC_eighteen_3_2, arithC_eighteen_3_3, arithC_eighteen_3_6, arithC_eighteen_6_1, arithC_eighteen_6_2, arithC_eighteen_6_3, arithC_eighteen_6_6]

theorem deltaSumOver_eighteen_primeSetUpTo_ten :
    deltaSumOver 18 (primeSetUpTo 10) = 47489/302400 := by
  have hD2_5 : D2InvAtPrime 18 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_7 : D2InvAtPrime 18 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hP_5 : ∀ p ∈ (insert 5 ({2, 3}) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hP_7 : ∀ p ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hnot_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hnot_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hset : primeSetUpTo 10 = insert 7 (insert 5 ({2, 3})) := by decide
  rw [hset,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnot_7 hP_5 hD2_7,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnot_5 hP0 hD2_5,
    deltaSumOver_eighteen_two_three]
  norm_num [localFactor]

theorem deltaSumOver_eighteen_primeSetUpTo_eighteen :
    deltaSumOver 18 (primeSetUpTo 18) = 3072390521257/20303281152000 := by
  have hD2_5 : D2InvAtPrime 18 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_7 : D2InvAtPrime 18 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_11 : D2InvAtPrime 18 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_13 : D2InvAtPrime 18 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_17 : D2InvAtPrime 18 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hP_5 : ∀ p ∈ (insert 5 ({2, 3}) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hP_7 : ∀ p ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hP_11 : ∀ p ∈ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_13 : ∀ p ∈ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_17 : ∀ p ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnot_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hnot_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hnot_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3})) : Finset ℕ) := by decide
  have hnot_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ) := by decide
  have hnot_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ) := by decide
  have hset : primeSetUpTo 18 = insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) := by decide
  rw [hset,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnot_17 hP_13 hD2_17,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnot_13 hP_11 hD2_13,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnot_11 hP_7 hD2_11,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnot_7 hP_5 hD2_7,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnot_5 hP0 hD2_5,
    deltaSumOver_eighteen_two_three]
  norm_num [localFactor]

/-- **Finite base check discharged at k = 18** (`yB = 18`). -/
theorem deltaBasePosFour_eighteen : DeltaBasePosFour (18 : ℤ) := by
  refine ⟨18, by norm_num, ?_⟩
  rw [deltaSumOver_eighteen_primeSetUpTo_eighteen]
  norm_num

/-- **`SectorSplitHypFour 18` under ∀-PIT** (Phase 75 base-form headline). -/
theorem sectorSplitHypFour_eighteen_of_forall_primeIdealTheoremHyp_KMN
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (18 : ℤ)) _ (numberField_KMN hm hn (by norm_num))) :
    SectorSplitHypFour (18 : ℤ) :=
  sectorSplitHypFour_of_deltaBasePosFour (by norm_num) hrAll_eighteen hPIT
    deltaBasePosFour_eighteen

/-- **Conditional capstone at k = 18**: `(A 18).Infinite` under exactly four
named, unproved hypotheses: per-field ideal counting (`θ < 1`) for every
`KMN m n 18`; `UBAveragedHypFour 18`; `AbcConjecture`; error
`IsLittleO`. Conditional only; Erdős 479 remains open. -/
theorem A_eighteen_infinite_of_idealCountingHyp_UBAvg_abc
    (hcount : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0), ∃ θ : ℝ, θ < 1 ∧
      @IdealCountingHyp (KMN m n (18 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) θ)
    (hUBAvg : UBAveragedHypFour (18 : ℤ))
    (habc : AbcConjecture)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour (18 : ℤ)) (mainFour (18 : ℤ))) :
    (A (18 : ℤ)).Infinite := by
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (18 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp (by norm_num) hcount
  have hsplit : SectorSplitHypFour (18 : ℤ) :=
    sectorSplitHypFour_eighteen_of_forall_primeIdealTheoremHyp_KMN hPIT
  have hden : SectorDensityHypFour (18 : ℤ) :=
    SectorDensityHypFour_of_SectorSplitHypFour_UBAvg (by norm_num) (by norm_num)
      hsplit hUBAvg
  have htend : Filter.Tendsto (sumInvPrimeFour (18 : ℤ)) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hsol : (solutionSet (18 : ℤ)).Infinite :=
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour
      ⟨9, by norm_num⟩ (by norm_num) habc htend herr
  rw [← solutionSet_eq_A (by norm_num : (18 : ℤ) ≠ 1)]
  exact hsol

/-! ## k = 36 -/

theorem not_quarticArith_36_at_2_82 : ¬ quarticArith 2 (36 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt82_36] at ht
    have ht2 : t ^ 2 = 6 ^ 2 := by
      have h : t ^ 2 = 36 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 6 ∨ t = -6 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [discNatAbs_six_val, discNatAbs_neg_six_val] at hd
  · rw [sqfInt82_36] at h2
    norm_num at h2

theorem not_quarticArith_36_at_6_82 : ¬ quarticArith 6 (36 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt82_36] at ht
    have ht2 : t ^ 2 = 6 ^ 2 := by
      have h : t ^ 2 = 36 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 6 ∨ t = -6 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [discNatAbs_six_val, discNatAbs_neg_six_val] at hd
  · rw [sqfInt82_36] at h2
    norm_num at h2

theorem not_quarticArith_144_at_2_82 : ¬ quarticArith 2 (144 : ℤ) := by
  rintro ⟨t, ht, h1 | h2⟩
  · rw [sqfInt82_144] at ht
    have ht2 : t ^ 2 = 12 ^ 2 := by
      have h : t ^ 2 = 144 := by linarith [ht]
      norm_num [h]
    have ht0 : t = 12 ∨ t = -12 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h1.2 with hd | hd <;> rcases ht0 with rfl | rfl <;>
      norm_num [discNatAbs_twelve_val, discNatAbs_neg_twelve_val] at hd
  · rw [sqfInt82_144] at h2
    norm_num at h2

theorem quarticArith_144_at_6_82 : quarticArith 6 (144 : ℤ) := by
  refine ⟨12, ?_, Or.inl ⟨sqfInt82_144, Or.inl ?_⟩⟩
  · rw [sqfInt82_144]; norm_num
  · rw [discNatAbs_twelve_val]

theorem d2arith_thirtysix_1_1 : d2arith 1 1 36 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_1_2 : d2arith 1 2 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_1_3 : d2arith 1 3 36 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_1_6 : d2arith 1 6 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_2_1 : d2arith 2 1 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_2_2 : d2arith 2 2 36 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_2_3 : d2arith 2 3 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_2_6 : d2arith 2 6 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_3_1 : d2arith 3 1 36 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_3_2 : d2arith 3 2 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_3_3 : d2arith 3 3 36 = 1 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_3_6 : d2arith 3 6 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_6_1 : d2arith 6 1 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_6_2 : d2arith 6 2 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_6_3 : d2arith 6 3 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirtysix_6_6 : d2arith 6 6 36 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_93312, discNatAbs82_neg_46656, discNatAbs82_neg_288, discNatAbs82_neg_72, discNatAbs82_neg_36, discNatAbs82_36, discNatAbs82_72, discNatAbs82_288, discNatAbs82_46656, discNatAbs82_93312, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_36_at_2_82, not_quarticArith_36_at_6_82, not_quarticArith_144_at_2_82, quarticArith_144_at_6_82, Nat.odd_iff, Nat.even_iff]

theorem arithC_thirtysix_1_1 : arithC 36 1 1 = 1/1 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_1_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_1_2 : arithC 36 1 2 = 1/4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_1_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_1_3 : arithC 36 1 3 = 1/6 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_1_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_1_6 : arithC 36 1 6 = 1/24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_1_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_2_1 : arithC 36 2 1 = 1/4 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_2_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_2_2 : arithC 36 2 2 = 1/8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_2_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_2_3 : arithC 36 2 3 = 1/24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_2_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_2_6 : arithC 36 2 6 = 1/24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_2_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_3_1 : arithC 36 3 1 = 1/6 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_3_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_3_2 : arithC 36 3 2 = 1/24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_3_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_3_3 : arithC 36 3 3 = 1/18 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_3_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_3_6 : arithC 36 3 6 = 1/72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_3_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_6_1 : arithC 36 6 1 = 1/24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_6_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_6_2 : arithC 36 6 2 = 1/24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_6_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_6_3 : arithC 36 6 3 = 1/72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_6_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_thirtysix_6_6 : arithC 36 6 6 = 1/72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirtysix_6_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

/-- The `{2, 3}` alternating sum at k = 36: exact value `5/12`. -/
theorem deltaSumOver_thirtysix_two_three : deltaSumOver 36 {2, 3} = 5/12 := by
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
  norm_num [arithC_thirtysix_1_1, arithC_thirtysix_1_2, arithC_thirtysix_1_3, arithC_thirtysix_1_6, arithC_thirtysix_2_1, arithC_thirtysix_2_2, arithC_thirtysix_2_3, arithC_thirtysix_2_6, arithC_thirtysix_3_1, arithC_thirtysix_3_2, arithC_thirtysix_3_3, arithC_thirtysix_3_6, arithC_thirtysix_6_1, arithC_thirtysix_6_2, arithC_thirtysix_6_3, arithC_thirtysix_6_6]

theorem deltaSumOver_thirtysix_primeSetUpTo_ten :
    deltaSumOver 36 (primeSetUpTo 10) = 3653/10080 := by
  have hD2_5 : D2InvAtPrime 36 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_7 : D2InvAtPrime 36 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hP_5 : ∀ p ∈ (insert 5 ({2, 3}) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hP_7 : ∀ p ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hnot_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hnot_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hset : primeSetUpTo 10 = insert 7 (insert 5 ({2, 3})) := by decide
  rw [hset,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnot_7 hP_5 hD2_7,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnot_5 hP0 hD2_5,
    deltaSumOver_thirtysix_two_three]
  norm_num [localFactor]

theorem deltaSumOver_thirtysix_primeSetUpTo_thirtysix :
    deltaSumOver 36 (primeSetUpTo 36) = 58933044079733264415362921/171161335076334182350848000 := by
  have hD2_5 : D2InvAtPrime 36 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_7 : D2InvAtPrime 36 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_11 : D2InvAtPrime 36 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_13 : D2InvAtPrime 36 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_17 : D2InvAtPrime 36 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_19 : D2InvAtPrime 36 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_23 : D2InvAtPrime 36 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_29 : D2InvAtPrime 36 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_31 : D2InvAtPrime 36 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hP_5 : ∀ p ∈ (insert 5 ({2, 3}) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hP_7 : ∀ p ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hP_11 : ∀ p ∈ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_13 : ∀ p ∈ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_17 : ∀ p ∈ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_19 : ∀ p ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_23 : ∀ p ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_29 : ∀ p ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_31 : ∀ p ∈ (insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnot_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hnot_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hnot_11 : (11 : ℕ) ∉ (insert 7 (insert 5 ({2, 3})) : Finset ℕ) := by decide
  have hnot_13 : (13 : ℕ) ∉ (insert 11 (insert 7 (insert 5 ({2, 3}))) : Finset ℕ) := by decide
  have hnot_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))) : Finset ℕ) := by decide
  have hnot_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))) : Finset ℕ) := by decide
  have hnot_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))) : Finset ℕ) := by decide
  have hnot_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))) : Finset ℕ) := by decide
  have hnot_31 : (31 : ℕ) ∉ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3})))))))) : Finset ℕ) := by decide
  have hset : primeSetUpTo 36 = insert 31 (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 (insert 5 ({2, 3}))))))))) := by decide
  rw [hset,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnot_31 hP_29 hD2_31,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnot_29 hP_23 hD2_29,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnot_23 hP_19 hD2_23,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnot_19 hP_17 hD2_19,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnot_17 hP_13 hD2_17,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnot_13 hP_11 hD2_13,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnot_11 hP_7 hD2_11,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnot_7 hP_5 hD2_7,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnot_5 hP0 hD2_5,
    deltaSumOver_thirtysix_two_three]
  norm_num [localFactor]

/-- **Finite base check discharged at k = 36** (`yB = 36`). -/
theorem deltaBasePosFour_thirtysix : DeltaBasePosFour (36 : ℤ) := by
  refine ⟨36, by norm_num, ?_⟩
  rw [deltaSumOver_thirtysix_primeSetUpTo_thirtysix]
  norm_num

/-- **`SectorSplitHypFour 36` under ∀-PIT** (Phase 75 base-form headline). -/
theorem sectorSplitHypFour_thirtysix_of_forall_primeIdealTheoremHyp_KMN
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (36 : ℤ)) _ (numberField_KMN hm hn (by norm_num))) :
    SectorSplitHypFour (36 : ℤ) :=
  sectorSplitHypFour_of_deltaBasePosFour (by norm_num) hrAll_thirtysix hPIT
    deltaBasePosFour_thirtysix

/-- **Conditional capstone at k = 36**: `(A 36).Infinite` under exactly four
named, unproved hypotheses: per-field ideal counting (`θ < 1`) for every
`KMN m n 36`; `UBAveragedHypFour 36`; `AbcConjecture`; error
`IsLittleO`. Conditional only; Erdős 479 remains open. -/
theorem A_thirtysix_infinite_of_idealCountingHyp_UBAvg_abc
    (hcount : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0), ∃ θ : ℝ, θ < 1 ∧
      @IdealCountingHyp (KMN m n (36 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) θ)
    (hUBAvg : UBAveragedHypFour (36 : ℤ))
    (habc : AbcConjecture)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour (36 : ℤ)) (mainFour (36 : ℤ))) :
    (A (36 : ℤ)).Infinite := by
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (36 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp (by norm_num) hcount
  have hsplit : SectorSplitHypFour (36 : ℤ) :=
    sectorSplitHypFour_thirtysix_of_forall_primeIdealTheoremHyp_KMN hPIT
  have hden : SectorDensityHypFour (36 : ℤ) :=
    SectorDensityHypFour_of_SectorSplitHypFour_UBAvg (by norm_num) (by norm_num)
      hsplit hUBAvg
  have htend : Filter.Tendsto (sumInvPrimeFour (36 : ℤ)) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hsol : (solutionSet (36 : ℤ)).Infinite :=
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour
      ⟨18, by norm_num⟩ (by norm_num) habc htend herr
  rw [← solutionSet_eq_A (by norm_num : (36 : ℤ) ≠ 1)]
  exact hsol

/-! ## k = -6 -/

theorem not_quarticArith_neg_six_82 (l : ℕ) : ¬ quarticArith l (-6 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt_neg_six_82] at h <;> norm_num at h

theorem not_quarticArith_neg_24_82 (l : ℕ) : ¬ quarticArith l (-24 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt82_neg_24] at h <;> norm_num at h

theorem d2arith_neg_six_1_1 : d2arith 1 1 (-6) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_1_2 : d2arith 1 2 (-6) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_1_3 : d2arith 1 3 (-6) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_1_6 : d2arith 1 6 (-6) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_2_1 : d2arith 2 1 (-6) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_2_2 : d2arith 2 2 (-6) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_2_3 : d2arith 2 3 (-6) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_2_6 : d2arith 2 6 (-6) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_3_1 : d2arith 3 1 (-6) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_3_2 : d2arith 3 2 (-6) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_3_3 : d2arith 3 3 (-6) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_3_6 : d2arith 3 6 (-6) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_6_1 : d2arith 6 1 (-6) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_6_2 : d2arith 6 2 (-6) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_6_3 : d2arith 6 3 (-6) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_neg_six_6_6 : d2arith 6 6 (-6) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val, discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val, discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, not_quarticArith_neg_six_82, not_quarticArith_neg_24_82, Nat.odd_iff, Nat.even_iff]

theorem arithC_neg_six_1_1 : arithC (-6) 1 1 = 1/2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_1_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_1_2 : arithC (-6) 1 2 = 1/8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_1_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_1_3 : arithC (-6) 1 3 = 1/12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_1_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_1_6 : arithC (-6) 1 6 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_1_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_2_1 : arithC (-6) 2 1 = 1/8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_2_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_2_2 : arithC (-6) 2 2 = 1/16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_2_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_2_3 : arithC (-6) 2 3 = 1/24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_2_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_2_6 : arithC (-6) 2 6 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_2_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_3_1 : arithC (-6) 3 1 = 1/12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_3_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_3_2 : arithC (-6) 3 2 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_3_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_3_3 : arithC (-6) 3 3 = 1/36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_3_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_3_6 : arithC (-6) 3 6 = 1/144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_3_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_6_1 : arithC (-6) 6 1 = 1/24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_6_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_6_2 : arithC (-6) 6 2 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_6_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_6_3 : arithC (-6) 6 3 = 1/72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_6_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_neg_six_6_6 : arithC (-6) 6 6 = 1/144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_neg_six_6_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

/-- The `{2, 3}` alternating sum at k = -6: exact value `35/144`. -/
theorem deltaSumOver_neg_six_two_three : deltaSumOver (-6) {2, 3} = 35/144 := by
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
  norm_num [arithC_neg_six_1_1, arithC_neg_six_1_2, arithC_neg_six_1_3, arithC_neg_six_1_6, arithC_neg_six_2_1, arithC_neg_six_2_2, arithC_neg_six_2_3, arithC_neg_six_2_6, arithC_neg_six_3_1, arithC_neg_six_3_2, arithC_neg_six_3_3, arithC_neg_six_3_6, arithC_neg_six_6_1, arithC_neg_six_6_2, arithC_neg_six_6_3, arithC_neg_six_6_6]

theorem deltaSumOver_neg_six_primeSetUpTo_ten :
    deltaSumOver (-6) (primeSetUpTo 10) = 3653/17280 := by
  have hD2_5 : D2InvAtPrime (-6) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_7 : D2InvAtPrime (-6) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hP_5 : ∀ p ∈ (insert 5 ({2, 3}) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hP_7 : ∀ p ∈ (insert 7 (insert 5 ({2, 3})) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hnot_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hnot_7 : (7 : ℕ) ∉ (insert 5 ({2, 3}) : Finset ℕ) := by decide
  have hset : primeSetUpTo 10 = insert 7 (insert 5 ({2, 3})) := by decide
  rw [hset,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnot_7 hP_5 hD2_7,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnot_5 hP0 hD2_5,
    deltaSumOver_neg_six_two_three]
  norm_num [localFactor]

theorem deltaSumOver_neg_six_primeSetUpTo_six :
    deltaSumOver (-6) (primeSetUpTo 6) = 637/2880 := by
  have hD2_5 : D2InvAtPrime (-6) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hP_5 : ∀ p ∈ (insert 5 ({2, 3}) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hnot_5 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hset : primeSetUpTo 6 = insert 5 ({2, 3}) := by decide
  rw [hset,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnot_5 hP0 hD2_5,
    deltaSumOver_neg_six_two_three]
  norm_num [localFactor]

/-- **Finite base check discharged at k = -6** (`yB = 6`). -/
theorem deltaBasePosFour_neg_six : DeltaBasePosFour (-6 : ℤ) := by
  refine ⟨6, by norm_num, ?_⟩
  rw [deltaSumOver_neg_six_primeSetUpTo_six]
  norm_num

/-- **`SectorSplitHypFour -6` under ∀-PIT** (Phase 75 base-form headline). -/
theorem sectorSplitHypFour_neg_six_of_forall_primeIdealTheoremHyp_KMN
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (-6 : ℤ)) _ (numberField_KMN hm hn (by norm_num))) :
    SectorSplitHypFour (-6 : ℤ) :=
  sectorSplitHypFour_of_deltaBasePosFour (by norm_num) hrAll_neg_six hPIT
    deltaBasePosFour_neg_six

/-- **Conditional capstone at k = -6**: `(A -6).Infinite` under exactly four
named, unproved hypotheses: per-field ideal counting (`θ < 1`) for every
`KMN m n -6`; `UBAveragedHypFour -6`; `AbcConjecture`; error
`IsLittleO`. Conditional only; Erdős 479 remains open. -/
theorem A_neg_six_infinite_of_idealCountingHyp_UBAvg_abc
    (hcount : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0), ∃ θ : ℝ, θ < 1 ∧
      @IdealCountingHyp (KMN m n (-6 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) θ)
    (hUBAvg : UBAveragedHypFour (-6 : ℤ))
    (habc : AbcConjecture)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour (-6 : ℤ)) (mainFour (-6 : ℤ))) :
    (A (-6 : ℤ)).Infinite := by
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (-6 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp (by norm_num) hcount
  have hsplit : SectorSplitHypFour (-6 : ℤ) :=
    sectorSplitHypFour_neg_six_of_forall_primeIdealTheoremHyp_KMN hPIT
  have hden : SectorDensityHypFour (-6 : ℤ) :=
    SectorDensityHypFour_of_SectorSplitHypFour_UBAvg (by norm_num) (by norm_num)
      hsplit hUBAvg
  have htend : Filter.Tendsto (sumInvPrimeFour (-6 : ℤ)) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hsol : (solutionSet (-6 : ℤ)).Infinite :=
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour
      ⟨-3, by norm_num⟩ (by norm_num) habc htend herr
  rw [← solutionSet_eq_A (by norm_num : (-6 : ℤ) ≠ 1)]
  exact hsol

/-! ## k = 30 -/

theorem not_quarticArith_thirty (l : ℕ) : ¬ quarticArith l (30 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt_thirty_82] at h <;> norm_num at h

theorem not_quarticArith_120_82 (l : ℕ) : ¬ quarticArith l (120 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt82_120] at h <;> norm_num at h

theorem d2arith_thirty_1_1 : d2arith 1 1 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_1_2 : d2arith 1 2 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_1_3 : d2arith 1 3 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_1_6 : d2arith 1 6 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_1_5 : d2arith 1 5 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_1_10 : d2arith 1 10 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_1_15 : d2arith 1 15 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_1_30 : d2arith 1 30 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_2_1 : d2arith 2 1 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_2_2 : d2arith 2 2 30 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_2_3 : d2arith 2 3 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_2_6 : d2arith 2 6 30 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_2_5 : d2arith 2 5 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_2_10 : d2arith 2 10 30 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_2_15 : d2arith 2 15 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_2_30 : d2arith 2 30 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_3_1 : d2arith 3 1 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_3_2 : d2arith 3 2 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_3_3 : d2arith 3 3 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_3_6 : d2arith 3 6 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_3_5 : d2arith 3 5 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_3_10 : d2arith 3 10 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_3_15 : d2arith 3 15 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_3_30 : d2arith 3 30 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_6_1 : d2arith 6 1 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_6_2 : d2arith 6 2 30 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_6_3 : d2arith 6 3 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_6_6 : d2arith 6 6 30 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_6_5 : d2arith 6 5 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_6_10 : d2arith 6 10 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_6_15 : d2arith 6 15 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_6_30 : d2arith 6 30 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_5_1 : d2arith 5 1 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_5_2 : d2arith 5 2 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_5_3 : d2arith 5 3 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_5_6 : d2arith 5 6 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_5_5 : d2arith 5 5 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_5_10 : d2arith 5 10 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_5_15 : d2arith 5 15 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_5_30 : d2arith 5 30 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_10_1 : d2arith 10 1 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_10_2 : d2arith 10 2 30 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_10_3 : d2arith 10 3 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_10_6 : d2arith 10 6 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_10_5 : d2arith 10 5 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_10_10 : d2arith 10 10 30 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_10_15 : d2arith 10 15 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_10_30 : d2arith 10 30 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_15_1 : d2arith 15 1 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_15_2 : d2arith 15 2 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_15_3 : d2arith 15 3 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_15_6 : d2arith 15 6 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_15_5 : d2arith 15 5 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_15_10 : d2arith 15 10 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_15_15 : d2arith 15 15 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_15_30 : d2arith 15 30 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_30_1 : d2arith 30 1 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_30_2 : d2arith 30 2 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_30_3 : d2arith 30 3 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_30_6 : d2arith 30 6 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_30_5 : d2arith 30 5 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_30_10 : d2arith 30 10 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_30_15 : d2arith 30 15 30 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem d2arith_thirty_30_30 : d2arith 30 30 30 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs82_neg_28697814000000000000000, discNatAbs82_neg_14348907000000000000000, discNatAbs82_neg_194400000, discNatAbs82_neg_48600000, discNatAbs82_neg_24300000, discNatAbs82_neg_983040, discNatAbs82_neg_864000, discNatAbs82_neg_54000, discNatAbs82_neg_27000, discNatAbs82_neg_960, discNatAbs82_neg_240, discNatAbs82_neg_60, discNatAbs82_neg_30, discNatAbs82_30, discNatAbs82_60, discNatAbs82_240, discNatAbs82_960, discNatAbs82_27000, discNatAbs82_54000, discNatAbs82_864000, discNatAbs82_983040, discNatAbs82_24300000, discNatAbs82_48600000, discNatAbs82_194400000, discNatAbs82_14348907000000000000000, discNatAbs82_28697814000000000000000, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val, multiplicity_two_twelve_val, multiplicity_two_ten_val, multiplicity_two_twenty_val, multiplicity_two_thirty_82, multiplicity_two_sixty_82, not_quarticArith_thirty, not_quarticArith_120_82, Nat.odd_iff, Nat.even_iff]

theorem arithC_thirty_1_1 : arithC 30 1 1 = 1/2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_1_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_1_2 : arithC 30 1 2 = 1/8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_1_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_1_3 : arithC 30 1 3 = 1/12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_1_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_1_6 : arithC 30 1 6 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_1_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_1_5 : arithC 30 1 5 = 1/40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_1_5, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_1_10 : arithC 30 1 10 = 1/160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_1_10, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_1_15 : arithC 30 1 15 = 1/240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_1_15, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_1_30 : arithC 30 1 30 = 1/960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_1_30, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_2_1 : arithC 30 2 1 = 1/8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_2_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_2_2 : arithC 30 2 2 = 1/16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_2_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_2_3 : arithC 30 2 3 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_2_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_2_6 : arithC 30 2 6 = 1/96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_2_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_2_5 : arithC 30 2 5 = 1/160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_2_5, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_2_10 : arithC 30 2 10 = 1/320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_2_10, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_2_15 : arithC 30 2 15 = 1/480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_2_15, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_2_30 : arithC 30 2 30 = 1/960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_2_30, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_3_1 : arithC 30 3 1 = 1/12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_3_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_3_2 : arithC 30 3 2 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_3_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_3_3 : arithC 30 3 3 = 1/36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_3_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_3_6 : arithC 30 3 6 = 1/144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_3_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_3_5 : arithC 30 3 5 = 1/240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_3_5, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_3_10 : arithC 30 3 10 = 1/960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_3_10, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_3_15 : arithC 30 3 15 = 1/720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_3_15, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_3_30 : arithC 30 3 30 = 1/2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_3_30, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_6_1 : arithC 30 6 1 = 1/48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_6_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_6_2 : arithC 30 6 2 = 1/96 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_6_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_6_3 : arithC 30 6 3 = 1/144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_6_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_6_6 : arithC 30 6 6 = 1/288 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_6_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_6_5 : arithC 30 6 5 = 1/480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_6_5, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_6_10 : arithC 30 6 10 = 1/960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_6_10, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_6_15 : arithC 30 6 15 = 1/1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_6_15, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_6_30 : arithC 30 6 30 = 1/2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_6_30, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_5_1 : arithC 30 5 1 = 1/40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_5_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_5_2 : arithC 30 5 2 = 1/160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_5_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_5_3 : arithC 30 5 3 = 1/240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_5_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_5_6 : arithC 30 5 6 = 1/960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_5_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_5_5 : arithC 30 5 5 = 1/200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_5_5, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_5_10 : arithC 30 5 10 = 1/800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_5_10, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_5_15 : arithC 30 5 15 = 1/1200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_5_15, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_5_30 : arithC 30 5 30 = 1/4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_5_30, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_10_1 : arithC 30 10 1 = 1/160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_10_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_10_2 : arithC 30 10 2 = 1/320 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_10_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_10_3 : arithC 30 10 3 = 1/480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_10_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_10_6 : arithC 30 10 6 = 1/960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_10_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_10_5 : arithC 30 10 5 = 1/800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_10_5, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_10_10 : arithC 30 10 10 = 1/1600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_10_10, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_10_15 : arithC 30 10 15 = 1/2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_10_15, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_10_30 : arithC 30 10 30 = 1/4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_10_30, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_15_1 : arithC 30 15 1 = 1/240 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_15_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_15_2 : arithC 30 15 2 = 1/960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_15_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_15_3 : arithC 30 15 3 = 1/720 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_15_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_15_6 : arithC 30 15 6 = 1/2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_15_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_15_5 : arithC 30 15 5 = 1/1200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_15_5, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_15_10 : arithC 30 15 10 = 1/4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_15_10, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_15_15 : arithC 30 15 15 = 1/3600 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_15_15, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_15_30 : arithC 30 15 30 = 1/14400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_15_30, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_30_1 : arithC 30 30 1 = 1/480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_30_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_30_2 : arithC 30 30 2 = 1/960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_30_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_30_3 : arithC 30 30 3 = 1/1440 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_30_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_30_6 : arithC 30 30 6 = 1/2880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_30_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_30_5 : arithC 30 30 5 = 1/2400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_30_5, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_30_10 : arithC 30 30 10 = 1/4800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_30_10, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_30_15 : arithC 30 30 15 = 1/7200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_30_15, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

theorem arithC_thirty_30_30 : arithC 30 30 30 = 1/14400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_thirty_30_30, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val, oddPartN_six_val, oddPartN_five_val, oddPartN_ten_val, oddPartN_fifteen_82, oddPartN_thirty_82, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val, totient_ten_val, totient_twenty_val, totient_thirty_82, totient_sixty_82]

/-- The `{2, 3, 5}` alternating sum at k = 30: exact value `587/2880`. -/
theorem deltaSumOver_thirty_two_three_five : deltaSumOver 30 {2, 3, 5} = 587/2880 := by
  have hpow : ({2, 3, 5} : Finset ℕ).powerset =
      {∅, {2}, {3}, {5}, {2, 3}, {2, 5}, {3, 5}, {2, 3, 5}} := by decide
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
  norm_num [arithC_thirty_1_1, arithC_thirty_1_2, arithC_thirty_1_3, arithC_thirty_1_6, arithC_thirty_1_5, arithC_thirty_1_10, arithC_thirty_1_15, arithC_thirty_1_30, arithC_thirty_2_1, arithC_thirty_2_2, arithC_thirty_2_3, arithC_thirty_2_6, arithC_thirty_2_5, arithC_thirty_2_10, arithC_thirty_2_15, arithC_thirty_2_30, arithC_thirty_3_1, arithC_thirty_3_2, arithC_thirty_3_3, arithC_thirty_3_6, arithC_thirty_3_5, arithC_thirty_3_10, arithC_thirty_3_15, arithC_thirty_3_30, arithC_thirty_6_1, arithC_thirty_6_2, arithC_thirty_6_3, arithC_thirty_6_6, arithC_thirty_6_5, arithC_thirty_6_10, arithC_thirty_6_15, arithC_thirty_6_30, arithC_thirty_5_1, arithC_thirty_5_2, arithC_thirty_5_3, arithC_thirty_5_6, arithC_thirty_5_5, arithC_thirty_5_10, arithC_thirty_5_15, arithC_thirty_5_30, arithC_thirty_10_1, arithC_thirty_10_2, arithC_thirty_10_3, arithC_thirty_10_6, arithC_thirty_10_5, arithC_thirty_10_10, arithC_thirty_10_15, arithC_thirty_10_30, arithC_thirty_15_1, arithC_thirty_15_2, arithC_thirty_15_3, arithC_thirty_15_6, arithC_thirty_15_5, arithC_thirty_15_10, arithC_thirty_15_15, arithC_thirty_15_30, arithC_thirty_30_1, arithC_thirty_30_2, arithC_thirty_30_3, arithC_thirty_30_6, arithC_thirty_30_5, arithC_thirty_30_10, arithC_thirty_30_15, arithC_thirty_30_30]

theorem deltaSumOver_thirty_primeSetUpTo_ten :
    deltaSumOver 30 (primeSetUpTo 10) = 164947/846720 := by
  have hD2_7 : D2InvAtPrime 30 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ∀ p ∈ ({2, 3, 5} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hP_7 : ∀ p ∈ (insert 7 ({2, 3, 5}) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hnot_7 : (7 : ℕ) ∉ ({2, 3, 5} : Finset ℕ) := by decide
  have hset : primeSetUpTo 10 = insert 7 ({2, 3, 5}) := by decide
  rw [hset,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnot_7 hP0 hD2_7,
    deltaSumOver_thirty_two_three_five]
  norm_num [localFactor]

theorem deltaSumOver_thirty_primeSetUpTo_thirty :
    deltaSumOver 30 (primeSetUpTo 30) = 92497257664642834599791/498701080347279615590400 := by
  have hD2_7 : D2InvAtPrime 30 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_11 : D2InvAtPrime 30 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_13 : D2InvAtPrime 30 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_17 : D2InvAtPrime 30 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_19 : D2InvAtPrime 30 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_23 : D2InvAtPrime 30 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_29 : D2InvAtPrime 30 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP0 : ∀ p ∈ ({2, 3, 5} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hP_7 : ∀ p ∈ (insert 7 ({2, 3, 5}) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hP_11 : ∀ p ∈ (insert 11 (insert 7 ({2, 3, 5})) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_13 : ∀ p ∈ (insert 13 (insert 11 (insert 7 ({2, 3, 5}))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_17 : ∀ p ∈ (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_19 : ∀ p ∈ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_23 : ∀ p ∈ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hP_29 : ∀ p ∈ (insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))) : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnot_7 : (7 : ℕ) ∉ ({2, 3, 5} : Finset ℕ) := by decide
  have hnot_11 : (11 : ℕ) ∉ (insert 7 ({2, 3, 5}) : Finset ℕ) := by decide
  have hnot_13 : (13 : ℕ) ∉ (insert 11 (insert 7 ({2, 3, 5})) : Finset ℕ) := by decide
  have hnot_17 : (17 : ℕ) ∉ (insert 13 (insert 11 (insert 7 ({2, 3, 5}))) : Finset ℕ) := by decide
  have hnot_19 : (19 : ℕ) ∉ (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))) : Finset ℕ) := by decide
  have hnot_23 : (23 : ℕ) ∉ (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))) : Finset ℕ) := by decide
  have hnot_29 : (29 : ℕ) ∉ (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5})))))) : Finset ℕ) := by decide
  have hset : primeSetUpTo 30 = insert 29 (insert 23 (insert 19 (insert 17 (insert 13 (insert 11 (insert 7 ({2, 3, 5}))))))) := by decide
  rw [hset,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnot_29 hP_23 hD2_29,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnot_23 hP_19 hD2_23,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnot_19 hP_17 hD2_19,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnot_17 hP_13 hD2_17,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnot_13 hP_11 hD2_13,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnot_11 hP_7 hD2_11,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnot_7 hP0 hD2_7,
    deltaSumOver_thirty_two_three_five]
  norm_num [localFactor]

/-- **Finite base check discharged at k = 30** (`yB = 30`). -/
theorem deltaBasePosFour_thirty : DeltaBasePosFour (30 : ℤ) := by
  refine ⟨30, by norm_num, ?_⟩
  rw [deltaSumOver_thirty_primeSetUpTo_thirty]
  norm_num

/-- **`SectorSplitHypFour 30` under ∀-PIT** (Phase 75 base-form headline). -/
theorem sectorSplitHypFour_thirty_of_forall_primeIdealTheoremHyp_KMN
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (30 : ℤ)) _ (numberField_KMN hm hn (by norm_num))) :
    SectorSplitHypFour (30 : ℤ) :=
  sectorSplitHypFour_of_deltaBasePosFour (by norm_num) hrAll_thirty hPIT
    deltaBasePosFour_thirty

/-- **Conditional capstone at k = 30**: `(A 30).Infinite` under exactly four
named, unproved hypotheses: per-field ideal counting (`θ < 1`) for every
`KMN m n 30`; `UBAveragedHypFour 30`; `AbcConjecture`; error
`IsLittleO`. Conditional only; Erdős 479 remains open. -/
theorem A_thirty_infinite_of_idealCountingHyp_UBAvg_abc
    (hcount : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0), ∃ θ : ℝ, θ < 1 ∧
      @IdealCountingHyp (KMN m n (30 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) θ)
    (hUBAvg : UBAveragedHypFour (30 : ℤ))
    (habc : AbcConjecture)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour (30 : ℤ)) (mainFour (30 : ℤ))) :
    (A (30 : ℤ)).Infinite := by
  have hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (30 : ℤ)) _ (numberField_KMN hm hn (by norm_num)) :=
    forall_primeIdealTheoremHyp_KMN_of_forall_exists_idealCountingHyp (by norm_num) hcount
  have hsplit : SectorSplitHypFour (30 : ℤ) :=
    sectorSplitHypFour_thirty_of_forall_primeIdealTheoremHyp_KMN hPIT
  have hden : SectorDensityHypFour (30 : ℤ) :=
    SectorDensityHypFour_of_SectorSplitHypFour_UBAvg (by norm_num) (by norm_num)
      hsplit hUBAvg
  have htend : Filter.Tendsto (sumInvPrimeFour (30 : ℤ)) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hsol : (solutionSet (30 : ℤ)).Infinite :=
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour
      ⟨15, by norm_num⟩ (by norm_num) habc htend herr
  rw [← solutionSet_eq_A (by norm_num : (30 : ℤ) ≠ 1)]
  exact hsol

end ProofGen.Erdos479
