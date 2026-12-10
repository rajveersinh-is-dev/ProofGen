module

public import ProofGen.Erdos479.Phase75Delta
public import ProofGen.Erdos479.Phase41UB
public import ProofGen.Erdos479.Phase21ErrorBridge

/-!
# Erdős Problem 479: Phase 76 — k = 6 finite base check + conditional capstone

This file discharges, unconditionally, the two finite inputs to
Phase 75's headline `sectorSplitHypFour_of_hrOne_deltaBasePosFour`
at `k = 6`:

- `hrOne_six : HrOne 6`, with witness `r₀ = 3` (`3 ∣ 6`,
  `padicValRat 3 (6 : ℚ) = 1`);
- `deltaBasePosFour_six : DeltaBasePosFour 6`, with base cutoff
  `yB = 6`: the exact rational value is
  `deltaSumOver 6 (primeSetUpTo 6) = 637 / 2880 > 0`
  (primes `{2, 3, 5}`; the prime `5 ∤ 6` is factored out by
  Phase 75's insertion lemma, leaving the `{2, 3}` sum
  `35 / 144`). This agrees with the Phase 75 explorer census
  (`research/phase75/computational/delta_results.txt`:
  `S₆(10) = 3653 / 17280` over primes `{2, 3, 5, 7}`).

It then applies Phase 75 under the `∀`-PIT hypothesis to get
`SectorSplitHypFour 6`, packages it with the per-prime UB input
into `SectorChebUBHypFour 6` (Phase 43), and runs the proved
chain

  `SectorDensityHypFour_of_SectorChebUBHypFour` (Phase 43)
  → `tendsto_sumInvPrimeFour_of_SectorDensityHypFour` (Phase 40)
  → `solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour`
    (Phase 21)
  → `(A 6).Infinite` via `solutionSet_eq_A` (Statement).

**The headline `A_six_infinite_of_primeIdealTheoremHyp_UB_abc`
is conditional.** Its four hypotheses are exactly:

1. `∀`-PIT: `PrimeIdealTheoremHyp` for every field `KMN m n 6`
   (`m, n ≠ 0`) — unproved (deepest blocker; ζ_K continuation
   absent from Mathlib);
2. `UBPerPrimeHypFour 6` — unproved (intermediate per-prime
   Chebotarev upper bound);
3. `AbcConjecture` — unproved (abc conjecture);
4. `IsLittleO atTop (errSumFour 6) (mainFour 6)` — unproved
   (error-term little-o input).

No unconditional infinitude is claimed anywhere in this file.

Bonus (same file, end): the identical assembly at `k = 10`
(`hrOne_ten` via `r₀ = 5`; `deltaBasePosFour_ten` at `yB = 10`
with value `105937 / 529200`), giving the conditional headline
`A_ten_infinite_of_primeIdealTheoremHyp_UB_abc` under the same
four hypothesis shapes at `k = 10`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Numeral arithmetic helpers for `k = 6` -/

theorem squarefree_three_nat : Squarefree (3 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 3 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 2 := by
    by_contra h
    have h2 : 2 ≤ x := by omega
    have h44 : 2 * 2 ≤ x * x := Nat.mul_le_mul h2 h2
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one

theorem squarefree_six_nat : Squarefree (6 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 6 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 3 := by
    by_contra h
    have h3 : 3 ≤ x := by omega
    have h33 : 3 * 3 ≤ x * x := Nat.mul_le_mul h3 h3
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx

/-- `sqfInt 6 = 6` (6 is squarefree). -/
theorem sqfInt_six_val : sqfInt (6 : ℤ) = 6 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_six_nat)

/-- `sqfInt 3 = 3` (3 is squarefree). -/
theorem sqfInt_three_val : sqfInt (3 : ℤ) = 3 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_three_nat)

theorem sqfInt_twelve_val : sqfInt (12 : ℤ) = 3 := by
  rw [show (12 : ℤ) = 3 * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num), sqfInt_three_val]

theorem sqfInt_48_val : sqfInt (48 : ℤ) = 3 := by
  rw [show (48 : ℤ) = 3 * 4 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num), sqfInt_three_val]

theorem sqfInt_216_val : sqfInt (216 : ℤ) = 6 := by
  rw [show (216 : ℤ) = 6 * 6 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num), sqfInt_six_val]

theorem sqfInt_432_val : sqfInt (432 : ℤ) = 3 := by
  rw [show (432 : ℤ) = 3 * 12 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num), sqfInt_three_val]

theorem sqfInt_24_val : sqfInt (24 : ℤ) = 6 := by
  rw [show (24 : ℤ) = 6 * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num), sqfInt_six_val]

/-- `|disc(sqfInt 6)| = 24`. -/
theorem discNatAbs_six_val : (quadDisc (sqfInt (6 : ℤ))).natAbs = 24 := by
  rw [sqfInt_six_val]; norm_num [quadDisc]

theorem discNatAbs_neg_six_val : (quadDisc (sqfInt (-6 : ℤ))).natAbs = 24 := by
  rw [show (-6 : ℤ) = -(6 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_six_val]
  norm_num [quadDisc]

theorem discNatAbs_twelve_val : (quadDisc (sqfInt (12 : ℤ))).natAbs = 12 := by
  rw [sqfInt_twelve_val]; norm_num [quadDisc]

theorem discNatAbs_48_val : (quadDisc (sqfInt (48 : ℤ))).natAbs = 12 := by
  rw [sqfInt_48_val]; norm_num [quadDisc]

theorem discNatAbs_216_val : (quadDisc (sqfInt (216 : ℤ))).natAbs = 24 := by
  rw [sqfInt_216_val]; norm_num [quadDisc]

theorem discNatAbs_432_val : (quadDisc (sqfInt (432 : ℤ))).natAbs = 12 := by
  rw [sqfInt_432_val]; norm_num [quadDisc]

theorem discNatAbs_neg_twelve_val : (quadDisc (sqfInt (-12 : ℤ))).natAbs = 3 := by
  rw [show (-12 : ℤ) = -(12 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_twelve_val]
  norm_num [quadDisc]

theorem discNatAbs_neg_48_val : (quadDisc (sqfInt (-48 : ℤ))).natAbs = 3 := by
  rw [show (-48 : ℤ) = -(48 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_48_val]
  norm_num [quadDisc]

theorem discNatAbs_neg_216_val : (quadDisc (sqfInt (-216 : ℤ))).natAbs = 24 := by
  rw [show (-216 : ℤ) = -(216 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_216_val]
  norm_num [quadDisc]

theorem discNatAbs_neg_432_val : (quadDisc (sqfInt (-432 : ℤ))).natAbs = 3 := by
  rw [show (-432 : ℤ) = -(432 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_432_val]
  norm_num [quadDisc]

/-- `quarticArith l 6` is false for every `l`: it would require
`sqfInt 6 = ±1`, but `sqfInt 6 = 6`. -/
theorem not_quarticArith_six (l : ℕ) : ¬ quarticArith l (6 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt_six_val] at h <;> norm_num at h

/-- `quarticArith l 24` is false for every `l` (`sqfInt 24 = 6`). -/
theorem not_quarticArith_24 (l : ℕ) : ¬ quarticArith l (24 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt_24_val] at h <;> norm_num at h

theorem factorization_two_two_val : (2 : ℕ).factorization 2 = 1 :=
  Nat.Prime.factorization_self Nat.prime_two

theorem factorization_two_four_val : (4 : ℕ).factorization 2 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two]

theorem factorization_two_six_val : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization_two_twelve_val : (12 : ℕ).factorization 2 = 2 := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 3) by norm_num)]

theorem factorization_two_three_val : (3 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

/-- `multiplicity 2 n` numeral values (`norm_num` rewrites
`factorization` to `multiplicity` via `Nat.factorization_def`). -/
theorem multiplicity_two_two_val : multiplicity 2 (2 : ℕ) = 1 := by
  rw [← Nat.factorization_def 2 Nat.prime_two]; exact factorization_two_two_val

theorem multiplicity_two_four_val : multiplicity 2 (4 : ℕ) = 2 := by
  rw [← Nat.factorization_def 4 Nat.prime_two]; exact factorization_two_four_val

theorem multiplicity_two_six_val : multiplicity 2 (6 : ℕ) = 1 := by
  rw [← Nat.factorization_def 6 Nat.prime_two]; exact factorization_two_six_val

theorem multiplicity_two_twelve_val : multiplicity 2 (12 : ℕ) = 2 := by
  rw [← Nat.factorization_def 12 Nat.prime_two]; exact factorization_two_twelve_val

theorem oddPartN_one_val : oddPartN 1 = 1 := by simp [oddPartN]

theorem oddPartN_two_val : oddPartN 2 = 1 := by
  unfold oddPartN; rw [factorization_two_two_val]; norm_num

theorem oddPartN_three_val : oddPartN 3 = 3 := by
  unfold oddPartN; rw [factorization_two_three_val]; norm_num

theorem oddPartN_six_val : oddPartN 6 = 3 := by
  unfold oddPartN; rw [factorization_two_six_val]; norm_num

theorem totient_two_val : (2 : ℕ).totient = 1 := by decide

theorem totient_four_val : (4 : ℕ).totient = 2 := by decide

theorem totient_six_val : (6 : ℕ).totient = 2 := by decide

theorem totient_twelve_val : (12 : ℕ).totient = 4 := by decide

/-! ## `d2arith` values at `k = 6` on `{1, 2, 3, 6}²`

For `k = 6` every `quarticArith` condition occurring here is
false (`sqfInt 6 = sqfInt 24 = 6`), so `d2arith` reduces to the
discriminant-divisibility conditions evaluated above; each value
below is nevertheless proved by unfolding `d2arith` /
`d2SecondArith` and discharging every side condition. -/

theorem d2arith_six_1_1 : d2arith 1 1 6 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_1_2 : d2arith 1 2 6 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_1_3 : d2arith 1 3 6 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_1_6 : d2arith 1 6 6 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_2_1 : d2arith 2 1 6 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_2_2 : d2arith 2 2 6 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_2_3 : d2arith 2 3 6 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_2_6 : d2arith 2 6 6 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_3_1 : d2arith 3 1 6 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_3_2 : d2arith 3 2 6 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_3_3 : d2arith 3 3 6 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_3_6 : d2arith 3 6 6 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_6_1 : d2arith 6 1 6 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_6_2 : d2arith 6 2 6 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_6_3 : d2arith 6 3 6 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_six_6_6 : d2arith 6 6 6 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_six_val, discNatAbs_neg_six_val, discNatAbs_twelve_val,
    discNatAbs_neg_twelve_val, discNatAbs_48_val, discNatAbs_neg_48_val,
    discNatAbs_216_val, discNatAbs_neg_216_val, discNatAbs_432_val, discNatAbs_neg_432_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_six_val,
    multiplicity_two_twelve_val, not_quarticArith_six, not_quarticArith_24,
    Nat.odd_iff, Nat.even_iff]

/-! ## `arithC` values at `k = 6` (from the `d2arith` values) -/

theorem arithC_six_1_1 : arithC 6 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_1_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_1_2 : arithC 6 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_1_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_1_3 : arithC 6 1 3 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_1_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_1_6 : arithC 6 1 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_1_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_2_1 : arithC 6 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_2_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_2_2 : arithC 6 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_2_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_2_3 : arithC 6 2 3 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_2_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_2_6 : arithC 6 2 6 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_2_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_3_1 : arithC 6 3 1 = 1 / 12 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_3_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_3_2 : arithC 6 3 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_3_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_3_3 : arithC 6 3 3 = 1 / 36 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_3_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_3_6 : arithC 6 3 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_3_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_6_1 : arithC 6 6 1 = 1 / 24 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_6_1, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_6_2 : arithC 6 6 2 = 1 / 48 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_6_2, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_6_3 : arithC 6 6 3 = 1 / 72 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_6_3, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

theorem arithC_six_6_6 : arithC 6 6 6 = 1 / 144 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_six_6_6, oddPartN_one_val, oddPartN_two_val, oddPartN_three_val,
    oddPartN_six_val, totient_two_val, totient_four_val, totient_six_val, totient_twelve_val]

/-! ## The finite base sum at `k = 6` -/

/-- The `{2, 3}` alternating sum: exact value `35 / 144`. -/
theorem deltaSumOver_six_two_three : deltaSumOver 6 {2, 3} = 35 / 144 := by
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
  norm_num [arithC_six_1_1, arithC_six_1_2, arithC_six_1_3, arithC_six_1_6,
    arithC_six_2_1, arithC_six_2_2, arithC_six_2_3, arithC_six_2_6,
    arithC_six_3_1, arithC_six_3_2, arithC_six_3_3, arithC_six_3_6,
    arithC_six_6_1, arithC_six_6_2, arithC_six_6_3, arithC_six_6_6]
theorem primeSetUpTo_six_eq : primeSetUpTo 6 = {2, 3, 5} := by decide

/-- The base sum at `yB = 6`: exact value `637 / 2880 > 0`
(prime `5 ∤ 6` factored out by Phase 75's insertion lemma with
local factor `L₅ = 91 / 100`). -/
theorem deltaSumOver_six_primeSetUpTo_six :
    deltaSumOver 6 (primeSetUpTo 6) = 637 / 2880 := by
  have h5k : ¬ (5 : ℕ) ∣ (6 : ℤ).natAbs := by norm_num
  have hD2 : D2InvAtPrime 6 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) h5k
  have hP : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have h53 : (5 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have hset : primeSetUpTo 6 = insert 5 {2, 3} := by decide
  rw [hset,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) h53 hP hD2,
    deltaSumOver_six_two_three]
  norm_num [localFactor]

/-- **Finite base check discharged at `k = 6`** (`yB = 6`,
value `637 / 2880 > 0`). -/
theorem deltaBasePosFour_six : DeltaBasePosFour 6 := by
  refine ⟨6, by norm_num, ?_⟩
  rw [deltaSumOver_six_primeSetUpTo_six]
  norm_num

/-- `padicValRat 3 (6 : ℚ) = 1`, via
`padicValRat.mul`, `padicValRat.self` and the factorization
formula of Phase 66. -/
theorem padicValRat_three_six : padicValRat 3 (6 : ℚ) = 1 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 2) by norm_num)]
  have h3 : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (6 : ℚ) = 2 * 3 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, h3]
  norm_num

/-- **`HrOne 6` discharged**, witness `r₀ = 3`. -/
theorem hrOne_six : HrOne 6 :=
  ⟨3, by norm_num, by norm_num, by norm_num, padicValRat_three_six⟩

/-! ## Sector split at `k = 6` under `∀`-PIT, and the capstone -/

/-- **`SectorSplitHypFour 6` under `∀`-PIT for all `KMN m n 6`**:
Phase 75's base-form headline with `HrOne 6` and
`DeltaBasePosFour 6` discharged above. The PIT hypothesis
remains open. -/
theorem sectorSplitHypFour_six_of_forall_primeIdealTheoremHyp_KMN
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (6 : ℤ)) _ (numberField_KMN hm hn (by norm_num))) :
    SectorSplitHypFour (6 : ℤ) :=
  sectorSplitHypFour_of_hrOne_deltaBasePosFour (by norm_num) hrOne_six hPIT
    deltaBasePosFour_six

/-- **Conditional capstone at `k = 6`**: `(A 6).Infinite` under
exactly four named, unproved hypotheses:

1. `hPIT` — `∀`-PIT: `PrimeIdealTheoremHyp` for every field
   `KMN m n 6` (`m, n ≠ 0`); unproved (ζ_K continuation /
   prime ideal theorem absent from Mathlib);
2. `hUB` — `UBPerPrimeHypFour 6`: the intermediate per-prime
   Chebotarev upper bound `badFour ≪ π(X)/ℓ²`; unproved;
3. `habc` — `AbcConjecture` (rpow form, Phase 20); unproved;
4. `herr` — `errSumFour 6 = o(mainFour 6)` at `atTop`;
   unproved (error-term little-o input).

The finite inputs (`HrOne 6`, `DeltaBasePosFour 6` with value
`637 / 2880`) and the `SectorSplitHypFour` assembly are proved
in this file / Phase 75; the chain links are Phase 43
(`SectorDensityHypFour_of_SectorChebUBHypFour`), Phase 40
(`tendsto_sumInvPrimeFour_of_SectorDensityHypFour`), Phase 21
(`solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour`)
and `solutionSet_eq_A`. This is a conditional theorem only:
Erdős 479 remains open and no unconditional infinitude is
claimed. -/
theorem A_six_infinite_of_primeIdealTheoremHyp_UB_abc
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (6 : ℤ)) _ (numberField_KMN hm hn (by norm_num)))
    (hUB : UBPerPrimeHypFour (6 : ℤ))
    (habc : AbcConjecture)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour (6 : ℤ)) (mainFour (6 : ℤ))) :
    (A (6 : ℤ)).Infinite := by
  have hsplit : SectorSplitHypFour (6 : ℤ) :=
    sectorSplitHypFour_six_of_forall_primeIdealTheoremHyp_KMN hPIT
  have hcheb : SectorChebUBHypFour (6 : ℤ) := ⟨hsplit, hUB⟩
  have hden : SectorDensityHypFour (6 : ℤ) :=
    SectorDensityHypFour_of_SectorChebUBHypFour (by norm_num) (by norm_num) hcheb
  have htend : Filter.Tendsto (sumInvPrimeFour (6 : ℤ)) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hsol : (solutionSet (6 : ℤ)).Infinite :=
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour
      ⟨3, by norm_num⟩ (by norm_num) habc htend herr
  rw [← solutionSet_eq_A (by norm_num : (6 : ℤ) ≠ 1)]
  exact hsol


/-! ## Bonus: the same capstone at `k = 10`

`HrOne 10` holds with witness `r₀ = 5` (`padicValRat 5 (10 : ℚ) = 1`),
and the finite base check holds at `yB = 10`:
`deltaSumOver 10 (primeSetUpTo 10) = 105937 / 529200 > 0`
(primes `{2, 3, 5, 7}`; the primes `3, 7 ∤ 10` are factored out
by Phase 75's insertion lemma, leaving the `{2, 5}` sum
`29 / 100`; this matches the Phase 75 explorer value
`S₁₀(10) = 105937 / 529200`). For `k = 10`,
`sqfInt 10 = sqfInt 40 = 10`, so every `quarticArith` condition
below is false, exactly as at `k = 6`. -/

theorem squarefree_ten_nat : Squarefree (10 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 10 := Nat.le_of_dvd (by norm_num) hx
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

theorem sqfInt_ten_val : sqfInt (10 : ℤ) = 10 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_ten_nat)

theorem sqfInt_five_val : sqfInt (5 : ℤ) = 5 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using (by norm_num : Nat.Prime 5).squarefree)

theorem sqfInt_twenty_val : sqfInt (20 : ℤ) = 5 := by
  rw [show (20 : ℤ) = 5 * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num), sqfInt_five_val]

theorem sqfInt_320_val : sqfInt (320 : ℤ) = 5 := by
  rw [show (320 : ℤ) = 5 * 8 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num), sqfInt_five_val]

theorem sqfInt_100000_val : sqfInt (100000 : ℤ) = 10 := by
  rw [show (100000 : ℤ) = 10 * 100 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num), sqfInt_ten_val]

theorem sqfInt_200000_val : sqfInt (200000 : ℤ) = 5 := by
  rw [show (200000 : ℤ) = 5 * 200 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num), sqfInt_five_val]

theorem sqfInt_40_val : sqfInt (40 : ℤ) = 10 := by
  rw [show (40 : ℤ) = 10 * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num), sqfInt_ten_val]

theorem discNatAbs_ten_val : (quadDisc (sqfInt (10 : ℤ))).natAbs = 40 := by
  rw [sqfInt_ten_val]; norm_num [quadDisc]

theorem discNatAbs_neg_ten_val : (quadDisc (sqfInt (-10 : ℤ))).natAbs = 40 := by
  rw [show (-10 : ℤ) = -(10 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_ten_val]
  norm_num [quadDisc]

theorem discNatAbs_twenty_val : (quadDisc (sqfInt (20 : ℤ))).natAbs = 5 := by
  rw [sqfInt_twenty_val]; norm_num [quadDisc]

theorem discNatAbs_320_val : (quadDisc (sqfInt (320 : ℤ))).natAbs = 5 := by
  rw [sqfInt_320_val]; norm_num [quadDisc]

theorem discNatAbs_100000_val : (quadDisc (sqfInt (100000 : ℤ))).natAbs = 40 := by
  rw [sqfInt_100000_val]; norm_num [quadDisc]

theorem discNatAbs_200000_val : (quadDisc (sqfInt (200000 : ℤ))).natAbs = 5 := by
  rw [sqfInt_200000_val]; norm_num [quadDisc]

theorem discNatAbs_neg_twenty_val : (quadDisc (sqfInt (-20 : ℤ))).natAbs = 20 := by
  rw [show (-20 : ℤ) = -(20 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_twenty_val]
  norm_num [quadDisc]

theorem discNatAbs_neg_320_val : (quadDisc (sqfInt (-320 : ℤ))).natAbs = 20 := by
  rw [show (-320 : ℤ) = -(320 : ℤ) by norm_num, sqfInt_neg (by norm_num), sqfInt_320_val]
  norm_num [quadDisc]

theorem discNatAbs_neg_100000_val : (quadDisc (sqfInt (-100000 : ℤ))).natAbs = 40 := by
  rw [show (-100000 : ℤ) = -(100000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt_100000_val]
  norm_num [quadDisc]

theorem discNatAbs_neg_200000_val : (quadDisc (sqfInt (-200000 : ℤ))).natAbs = 20 := by
  rw [show (-200000 : ℤ) = -(200000 : ℤ) by norm_num, sqfInt_neg (by norm_num),
    sqfInt_200000_val]
  norm_num [quadDisc]

theorem not_quarticArith_ten (l : ℕ) : ¬ quarticArith l (10 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt_ten_val] at h <;> norm_num at h

theorem not_quarticArith_40 (l : ℕ) : ¬ quarticArith l (40 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt_40_val] at h <;> norm_num at h

theorem factorization_two_ten_val : (10 : ℕ).factorization 2 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization_two_twenty_val : (20 : ℕ).factorization 2 = 2 := by
  rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 5) by norm_num)]

theorem factorization_two_five_val : (5 : ℕ).factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by norm_num)

theorem multiplicity_two_ten_val : multiplicity 2 (10 : ℕ) = 1 := by
  rw [← Nat.factorization_def 10 Nat.prime_two]; exact factorization_two_ten_val

theorem multiplicity_two_twenty_val : multiplicity 2 (20 : ℕ) = 2 := by
  rw [← Nat.factorization_def 20 Nat.prime_two]; exact factorization_two_twenty_val

theorem oddPartN_five_val : oddPartN 5 = 5 := by
  unfold oddPartN; rw [factorization_two_five_val]; norm_num

theorem oddPartN_ten_val : oddPartN 10 = 5 := by
  unfold oddPartN; rw [factorization_two_ten_val]; norm_num

theorem totient_ten_val : (10 : ℕ).totient = 4 := by decide

theorem totient_twenty_val : (20 : ℕ).totient = 8 := by decide

theorem d2arith_ten_1_1 : d2arith 1 1 10 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_1_2 : d2arith 1 2 10 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_1_5 : d2arith 1 5 10 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_1_10 : d2arith 1 10 10 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_2_1 : d2arith 2 1 10 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_2_2 : d2arith 2 2 10 = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_2_5 : d2arith 2 5 10 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_2_10 : d2arith 2 10 10 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_5_1 : d2arith 5 1 10 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_5_2 : d2arith 5 2 10 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_5_5 : d2arith 5 5 10 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_5_10 : d2arith 5 10 10 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_10_1 : d2arith 10 1 10 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_10_2 : d2arith 10 2 10 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_10_5 : d2arith 10 5 10 = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem d2arith_ten_10_10 : d2arith 10 10 10 = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [discNatAbs_ten_val, discNatAbs_neg_ten_val, discNatAbs_twenty_val,
    discNatAbs_neg_twenty_val, discNatAbs_320_val, discNatAbs_neg_320_val,
    discNatAbs_100000_val, discNatAbs_neg_100000_val, discNatAbs_200000_val,
    discNatAbs_neg_200000_val,
    multiplicity_two_two_val, multiplicity_two_four_val, multiplicity_two_ten_val,
    multiplicity_two_twenty_val, not_quarticArith_ten, not_quarticArith_40,
    Nat.odd_iff, Nat.even_iff]

theorem arithC_ten_1_1 : arithC 10 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_1_1, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_1_2 : arithC 10 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_1_2, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_1_5 : arithC 10 1 5 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_1_5, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_1_10 : arithC 10 1 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_1_10, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_2_1 : arithC 10 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_2_1, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_2_2 : arithC 10 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_2_2, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_2_5 : arithC 10 2 5 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_2_5, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_2_10 : arithC 10 2 10 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_2_10, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_5_1 : arithC 10 5 1 = 1 / 40 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_5_1, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_5_2 : arithC 10 5 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_5_2, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_5_5 : arithC 10 5 5 = 1 / 200 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_5_5, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_5_10 : arithC 10 5 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_5_10, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_10_1 : arithC 10 10 1 = 1 / 80 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_10_1, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_10_2 : arithC 10 10 2 = 1 / 160 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_10_2, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_10_5 : arithC 10 10 5 = 1 / 400 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_10_5, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

theorem arithC_ten_10_10 : arithC 10 10 10 = 1 / 800 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_ten_10_10, oddPartN_one_val, oddPartN_two_val, oddPartN_five_val, oddPartN_ten_val,
    totient_two_val, totient_four_val, totient_ten_val, totient_twenty_val]

/-- The `{2, 5}` alternating sum at `k = 10`: exact value `29 / 100`. -/
theorem deltaSumOver_ten_two_five : deltaSumOver 10 {2, 5} = 29 / 100 := by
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
  norm_num [arithC_ten_1_1, arithC_ten_1_2, arithC_ten_1_5, arithC_ten_1_10,
    arithC_ten_2_1, arithC_ten_2_2, arithC_ten_2_5, arithC_ten_2_10,
    arithC_ten_5_1, arithC_ten_5_2, arithC_ten_5_5, arithC_ten_5_10,
    arithC_ten_10_1, arithC_ten_10_2, arithC_ten_10_5, arithC_ten_10_10]

theorem primeSetUpTo_ten_eq : primeSetUpTo 10 = insert 7 (insert 3 {2, 5}) := by decide

/-- The base sum at `k = 10`, `yB = 10`: exact value
`105937 / 529200 > 0` (primes `3, 7 ∤ 10` factored out by
Phase 75's insertion lemma). -/
theorem deltaSumOver_ten_primeSetUpTo_ten :
    deltaSumOver 10 (primeSetUpTo 10) = 105937 / 529200 := by
  have hD2_3 : D2InvAtPrime 10 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hD2_7 : D2InvAtPrime 10 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP25 : ∀ p ∈ ({2, 5} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hP352 : ∀ p ∈ (insert 3 {2, 5} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have h3 : (3 : ℕ) ∉ ({2, 5} : Finset ℕ) := by decide
  have h7 : (7 : ℕ) ∉ (insert 3 {2, 5} : Finset ℕ) := by decide
  rw [primeSetUpTo_ten_eq,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) h7 hP352 hD2_7,
    deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) h3 hP25 hD2_3,
    deltaSumOver_ten_two_five]
  norm_num [localFactor]

theorem deltaBasePosFour_ten : DeltaBasePosFour 10 := by
  refine ⟨10, by norm_num, ?_⟩
  rw [deltaSumOver_ten_primeSetUpTo_ten]
  norm_num

set_option linter.style.haveILetI false in
theorem padicValRat_five_ten : padicValRat 5 (10 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : padicValRat 5 (2 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (5 ∣ 2) by norm_num)]
  have h5 : padicValRat 5 (5 : ℚ) = 1 := by
    have h := padicValRat.self (p := 5) (by norm_num : (1 : ℕ) < 5)
    simpa using h
  rw [show (10 : ℚ) = 2 * 5 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h2, h5]
  norm_num

/-- **`HrOne 10` discharged**, witness `r₀ = 5`. -/
theorem hrOne_ten : HrOne 10 :=
  ⟨5, by norm_num, by norm_num, by norm_num, padicValRat_five_ten⟩

/-- **`SectorSplitHypFour 10` under `∀`-PIT for all `KMN m n 10`**:
Phase 75's base-form headline with `HrOne 10` and
`DeltaBasePosFour 10` discharged above. The PIT hypothesis
remains open. -/
theorem sectorSplitHypFour_ten_of_forall_primeIdealTheoremHyp_KMN
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (10 : ℤ)) _ (numberField_KMN hm hn (by norm_num))) :
    SectorSplitHypFour (10 : ℤ) :=
  sectorSplitHypFour_of_hrOne_deltaBasePosFour (by norm_num) hrOne_ten hPIT
    deltaBasePosFour_ten

/-- **Conditional capstone at `k = 10`** (bonus): `(A 10).Infinite`
under exactly four named, unproved hypotheses: `∀`-PIT for all
`KMN m n 10`; `UBPerPrimeHypFour 10`; `AbcConjecture`;
`errSumFour 10 = o(mainFour 10)`. Same proved chain as at
`k = 6`; conditional only, no unconditional infinitude claimed. -/
theorem A_ten_infinite_of_primeIdealTheoremHyp_UB_abc
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n (10 : ℤ)) _ (numberField_KMN hm hn (by norm_num)))
    (hUB : UBPerPrimeHypFour (10 : ℤ))
    (habc : AbcConjecture)
    (herr : Asymptotics.IsLittleO Filter.atTop (errSumFour (10 : ℤ)) (mainFour (10 : ℤ))) :
    (A (10 : ℤ)).Infinite := by
  have hsplit : SectorSplitHypFour (10 : ℤ) :=
    sectorSplitHypFour_ten_of_forall_primeIdealTheoremHyp_KMN hPIT
  have hcheb : SectorChebUBHypFour (10 : ℤ) := ⟨hsplit, hUB⟩
  have hden : SectorDensityHypFour (10 : ℤ) :=
    SectorDensityHypFour_of_SectorChebUBHypFour (by norm_num) (by norm_num) hcheb
  have htend : Filter.Tendsto (sumInvPrimeFour (10 : ℤ)) Filter.atTop Filter.atTop :=
    tendsto_sumInvPrimeFour_of_SectorDensityHypFour hden
  have hsol : (solutionSet (10 : ℤ)).Infinite :=
    solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour
      ⟨5, by norm_num⟩ (by norm_num) habc htend herr
  rw [← solutionSet_eq_A (by norm_num : (10 : ℤ) ≠ 1)]
  exact hsol



end ProofGen.Erdos479
