module

public import ProofGen.Erdos479.Phase240K2MNDensity
public import ProofGen.Erdos479.Phase240TerminalTwo
public import ProofGen.Erdos479.Phase240PPowTwo
public import ProofGen.Erdos479.Phase240SignedEquidTwo

/-!
# Erdős Problem 479: Phase 249 (base-2 instances)

Concrete base-2 instances of the named inputs of the terminal package
`terminal_packageTwo` (`Phase240TerminalTwo.lean`), following the wave-7
memo `research/wave7/WALL_BASE2.md`.

## What is proved here

* `hrAll_three249 : HrAll 3` (witness prime `3`, valuation `1`);
* `deltaBasePosTwo_three249 : DeltaBasePosTwo 3` (finite δ-sum
  `deltaSumOverTwo 3 (primeSetUpTo 3) = 13 / 72 > 0`);
* `sectorSplitHypTwo_three249 : SectorSplitHypTwo 3`
  (`sectorSplitHypTwo_of_finiteLevel240`);
* `densityHypTwo_two249 : DensityHypTwo 2` (constant `1 / 2`);
* `not_densityHypTwo_*` at `k = 0, 1, -1`: `DensityHypTwo` is **false**
  there (`admLeTwo 0 X = admLeTwo 1 X = ∅`,
  `admLeTwo (-1) X ⊆ {3}`).

Erdős 479 is **OPEN**: no infinitude is proved here, and every result is
either an instance of a named input or a refutation of one.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped Topology

/-! ## 1. `HrAll` at `k = 3` -/

/-- `padicValRat 3 (3 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_three_three249 : padicValRat 3 (3 : ℚ) = 1 := by
  simpa using padicValRat.self (p := 3) (by norm_num)

/-- `HrOne 3`: the witness prime `3` has valuation `1` at `k = 3`. -/
theorem hrOne_three249 : HrOne (3 : ℤ) :=
  ⟨3, by norm_num, by norm_num, by norm_num, padicValRat_three_three249⟩

/-- **`HrAll 3`** (via `HrAll_of_HrOne`). -/
theorem hrAll_three249 : HrAll (3 : ℤ) := HrAll_of_HrOne hrOne_three249

/-! ## 2. The finite δ-sum at `k = 3`

`primeSetUpTo 3 = {2, 3}`, and the alternating sum of the arithmetic
densities `arithC2 3` over `{2, 3} × {2, 3}` is `13 / 72`, so
`DeltaBasePosTwo 3` holds with `yB = 3`. -/

/-- `3` is squarefree. -/
theorem squarefree_three249 : Squarefree (3 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hle : p * p ≤ 3 := Nat.le_of_dvd (by norm_num) hpp
  have h2 : 2 ≤ p := hp.two_le
  nlinarith

/-- `6` is squarefree. -/
theorem squarefree_six249 : Squarefree (6 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hle : p * p ≤ 6 := Nat.le_of_dvd (by norm_num) hpp
  have h2 : 2 ≤ p := hp.two_le
  have hle2 : p ≤ 2 := by nlinarith
  interval_cases p
  norm_num at hpp

/-- `sqfInt 3 = 3` (squarefree). -/
theorem sqfInt_three249 : sqfInt (3 : ℤ) = 3 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_three249)

/-- `sqfInt 6 = 6` (squarefree). -/
theorem sqfInt_six249 : sqfInt (6 : ℤ) = 6 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_six249)

/-- `quadDisc 3 = 12`. -/
theorem quadDisc_three249 : quadDisc (3 : ℤ) = 12 := by
  rw [quadDisc_eq_four_mul_of_mod_four_ne_one (by norm_num)]
  norm_num

/-- `quadDisc 6 = 24`. -/
theorem quadDisc_six249 : quadDisc (6 : ℤ) = 24 := by
  rw [quadDisc_eq_four_mul_of_mod_four_ne_one (by norm_num)]
  norm_num

/-- `oddPartN 1 = 1`. -/
theorem oddPartN_one249 : oddPartN 1 = 1 := by
  rw [oddPartN, Nat.factorization_one]
  simp

/-- `oddPartN 2 = 1`. -/
theorem oddPartN_two249 : oddPartN 2 = 1 := by
  rw [oddPartN, Nat.Prime.factorization_self Nat.prime_two]
  norm_num

/-- `oddPartN 3 = 3`. -/
theorem oddPartN_three249 : oddPartN 3 = 3 := by
  rw [oddPartN, Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  simp

/-- `oddPartN 6 = 3`. -/
theorem oddPartN_six249 : oddPartN 6 = 3 := by
  rw [oddPartN, show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  norm_num

/-- `φ 1 = 1`. -/
theorem totient_one249 : Nat.totient 1 = 1 := by decide

/-- `φ 2 = 1`. -/
theorem totient_two249 : Nat.totient 2 = 1 := by decide

/-- `φ 3 = 2`. -/
theorem totient_three249 : Nat.totient 3 = 2 := by decide

/-- `φ 6 = 2`. -/
theorem totient_six249 : Nat.totient 6 = 2 := by decide

/-- Arithmetic density at `k = 3`, `(m, n) = (1, 1)`: `1`. -/
theorem arithC2_three_1_1 : arithC2 3 1 1 = 1 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [oddPartN_one249, totient_one249, d2arithTwo_odd_odd]

/-- Arithmetic density at `k = 3`, `(m, n) = (1, 2)`: `1/2`. -/
theorem arithC2_three_1_2 : arithC2 3 1 2 = 1 / 2 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arithTwo, sqfInt_three249, quadDisc_three249,
    oddPartN_one249, oddPartN_two249, totient_one249, totient_two249]

/-- Arithmetic density at `k = 3`, `(m, n) = (1, 3)`: `1/6`. -/
theorem arithC2_three_1_3 : arithC2 3 1 3 = 1 / 6 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [oddPartN_one249, oddPartN_three249, totient_one249, totient_three249,
    d2arithTwo_odd_odd]

/-- Arithmetic density at `k = 3`, `(m, n) = (1, 6)`: `1/12`. -/
theorem arithC2_three_1_6 : arithC2 3 1 6 = 1 / 12 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num),
    show Nat.lcm 1 6 = 6 from by norm_num,
    show Nat.gcd 1 6 = 1 from by norm_num,
    totient_six249, oddPartN_six249, oddPartN_one249]
  have hd2 : d2arithTwo 1 6 3 = 2 := by
    rw [d2arithTwo_odd_even (by norm_num) (by norm_num), sqfInt_three249, quadDisc_three249]
    norm_num
  rw [hd2]
  norm_num

/-- Arithmetic density at `k = 3`, `(m, n) = (2, 1)`: `1/2`. -/
theorem arithC2_three_2_1 : arithC2 3 2 1 = 1 / 2 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arithTwo, sqfInt_three249, quadDisc_three249,
    oddPartN_one249, oddPartN_two249, totient_one249, totient_two249]

/-- Arithmetic density at `k = 3`, `(m, n) = (2, 2)`: `1/4`. -/
theorem arithC2_three_2_2 : arithC2 3 2 2 = 1 / 4 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arithTwo, sqfInt_three249, sqfInt_six249, quadDisc_three249, quadDisc_six249,
    oddPartN_two249, totient_two249]

/-- Arithmetic density at `k = 3`, `(m, n) = (2, 3)`: `1/12`. -/
theorem arithC2_three_2_3 : arithC2 3 2 3 = 1 / 12 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num),
    show Nat.lcm 2 3 = 6 from by norm_num, show Nat.gcd 2 3 = 1 from by norm_num,
    totient_six249, oddPartN_six249, oddPartN_one249]
  have hd2 : d2arithTwo 2 3 3 = 2 := by
    rw [d2arithTwo_even_odd (by norm_num) (by norm_num)]
    norm_num
  rw [hd2]
  norm_num

/-- Arithmetic density at `k = 3`, `(m, n) = (2, 6)`: `1/24`. -/
theorem arithC2_three_2_6 : arithC2 3 2 6 = 1 / 24 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arithTwo, sqfInt_three249, sqfInt_six249, quadDisc_three249, quadDisc_six249,
    oddPartN_two249, oddPartN_six249, totient_two249, totient_six249]

/-- Arithmetic density at `k = 3`, `(m, n) = (3, 1)`: `1/6`. -/
theorem arithC2_three_3_1 : arithC2 3 3 1 = 1 / 6 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [oddPartN_one249, oddPartN_three249, totient_one249, totient_three249,
    d2arithTwo_odd_odd]

/-- Arithmetic density at `k = 3`, `(m, n) = (3, 2)`: `1/12`. -/
theorem arithC2_three_3_2 : arithC2 3 3 2 = 1 / 12 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num),
    show Nat.lcm 3 2 = 6 from by norm_num, show Nat.gcd 3 2 = 1 from by norm_num,
    totient_six249, oddPartN_six249, oddPartN_one249]
  have hd2 : d2arithTwo 3 2 3 = 2 := by
    rw [d2arithTwo_odd_even (by norm_num) (by norm_num), sqfInt_three249, quadDisc_three249]
    norm_num
  rw [hd2]
  norm_num

/-- Arithmetic density at `k = 3`, `(m, n) = (3, 3)`: `1/18`. -/
theorem arithC2_three_3_3 : arithC2 3 3 3 = 1 / 18 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [oddPartN_three249, totient_three249, d2arithTwo_odd_odd]

/-- Arithmetic density at `k = 3`, `(m, n) = (3, 6)`: `1/36`. -/
theorem arithC2_three_3_6 : arithC2 3 3 6 = 1 / 36 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arithTwo, sqfInt_three249, quadDisc_three249,
    oddPartN_three249, oddPartN_six249, totient_three249, totient_six249]

/-- Arithmetic density at `k = 3`, `(m, n) = (6, 1)`: `1/12`. -/
theorem arithC2_three_6_1 : arithC2 3 6 1 = 1 / 12 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num),
    show Nat.lcm 6 1 = 6 from by norm_num,
    show Nat.gcd 6 1 = 1 from by norm_num,
    totient_six249, oddPartN_six249, oddPartN_one249]
  have hd2 : d2arithTwo 6 1 3 = 2 := by
    rw [d2arithTwo_even_odd (by norm_num) (by norm_num)]
    norm_num
  rw [hd2]
  norm_num

/-- Arithmetic density at `k = 3`, `(m, n) = (6, 2)`: `1/24`. -/
theorem arithC2_three_6_2 : arithC2 3 6 2 = 1 / 24 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arithTwo, sqfInt_three249, sqfInt_six249, quadDisc_three249, quadDisc_six249,
    oddPartN_two249, oddPartN_six249, totient_two249, totient_six249]

/-- Arithmetic density at `k = 3`, `(m, n) = (6, 3)`: `1/36`. -/
theorem arithC2_three_6_3 : arithC2 3 6 3 = 1 / 36 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arithTwo, sqfInt_three249, quadDisc_three249,
    oddPartN_three249, oddPartN_six249, totient_three249, totient_six249]

/-- Arithmetic density at `k = 3`, `(m, n) = (6, 6)`: `1/72`. -/
theorem arithC2_three_6_6 : arithC2 3 6 6 = 1 / 72 := by
  rw [arithC2_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arithTwo, sqfInt_three249, sqfInt_six249, quadDisc_three249, quadDisc_six249,
    oddPartN_six249, totient_six249]

/-- `∅ ≠ {2, 3}` (discharges an `∉` side condition of `Finset.sum_insert`
on the explicit powerset). -/
theorem finset_ne_empty_pair249 : (∅ : Finset ℕ) ≠ {2, 3} := by
  intro h
  have h2 := congrArg Finset.card h
  simp at h2

/-- `{2} ≠ {2, 3}`. -/
theorem finset_ne_two_pair249 : ({2} : Finset ℕ) ≠ {2, 3} := by
  intro h
  have h2 := congrArg Finset.card h
  simp at h2

/-- `{3} ≠ {2, 3}`. -/
theorem finset_ne_three_pair249 : ({3} : Finset ℕ) ≠ {2, 3} := by
  intro h
  have h2 := congrArg Finset.card h
  simp at h2

/-- **The finite base sum at `k = 3`, `yB = 3`**: `13 / 72`. -/
theorem deltaSumOverTwo_three249 : deltaSumOverTwo 3 (primeSetUpTo 3) = 13 / 72 := by
  have hP : primeSetUpTo 3 = {2, 3} := by decide
  have hpow : ({2, 3} : Finset ℕ).powerset = {∅, {2}, {3}, {2, 3}} := by decide
  unfold deltaSumOverTwo
  rw [hP, hpow]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton,
    Finset.card_insert_of_notMem, Finset.card_singleton, Finset.card_empty,
    Finset.mem_insert, Finset.mem_singleton,
    finset_ne_empty_pair249, finset_ne_two_pair249, finset_ne_three_pair249,
    arithC2_three_1_1, arithC2_three_1_2, arithC2_three_1_3, arithC2_three_1_6,
    arithC2_three_2_1, arithC2_three_2_2, arithC2_three_2_3, arithC2_three_2_6,
    arithC2_three_3_1, arithC2_three_3_2, arithC2_three_3_3, arithC2_three_3_6,
    arithC2_three_6_1, arithC2_three_6_2, arithC2_three_6_3, arithC2_three_6_6]

/-- **`DeltaBasePosTwo 3`** (`yB = 3`, value `13 / 72 > 0`). -/
theorem deltaBasePosTwo_three249 : DeltaBasePosTwo (3 : ℤ) := by
  refine ⟨3, by norm_num, ?_⟩
  rw [deltaSumOverTwo_three249]
  norm_num

/-- **`SectorSplitHypTwo 3`** from the finite base check. -/
theorem sectorSplitHypTwo_three249 : SectorSplitHypTwo (3 : ℤ) :=
  sectorSplitHypTwo_of_finiteLevel240 (by norm_num) hrAll_three249 deltaBasePosTwo_three249

/-! ## 3. `DensityHypTwo` at `k = 2`

At `k = 2` the admissibility conditions reduce to `p` an odd prime:
`p ∤ 2` for `p > 2`, and the order equality is trivial.  Hence
`admLeTwo 2 X` is the set of odd primes `≤ X`, whose cardinality is
`π(X) - 1`, so `DensityHypTwo 2` holds with constant `1 / 2`. -/

/-- At `k = 2`, `admLeTwo 2 X` is the set of primes `2 < p ≤ X`. -/
theorem admLeTwo_two249 (X : ℕ) :
    admLeTwo 2 X = (Finset.Icc 0 X).filter (fun p => p.Prime ∧ 2 < p) := by
  unfold admLeTwo
  apply Finset.filter_congr
  intro p _
  simp only [admTwoBool, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, -, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_, by simp⟩
    intro hd
    have hpn : p ∣ 2 := by exact_mod_cast hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hpn with h | h
    · rw [h] at h1
      exact Nat.not_prime_one h1
    · omega

/-- For `X ≥ 2`: `(admLeTwo 2 X).card + 1 = π(X)`. -/
theorem card_admLeTwo_two_add_one249 {X : ℕ} (hX : 2 ≤ X) :
    (admLeTwo 2 X).card + 1 = Nat.primeCounting X := by
  have hπ : Nat.primeCounting X =
      ((Finset.range (X + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.count_eq_card_filter_range Nat.Prime (X + 1)
  have hIcc : Finset.Icc 0 X = Finset.range (X + 1) := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  have hsplit : (Finset.range (X + 1)).filter Nat.Prime =
      insert 2 ((Finset.range (X + 1)).filter (fun p => p.Prime ∧ 2 < p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨hpX, hpr⟩
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨hpX, hpr, by have := hpr.two_le; omega⟩
    · rintro (h | ⟨hpX, hpr, -⟩)
      · subst h
        exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨hpX, hpr⟩
  rw [hπ, admLeTwo_two249, hIcc, hsplit,
    Finset.card_insert_of_notMem (by simp)]

/-- **`DensityHypTwo 2`**: the admissible primes are the odd primes, of
density `1 / 2`. -/
theorem densityHypTwo_two249 : DensityHypTwo (2 : ℤ) := by
  refine ⟨1 / 2, by norm_num, 4, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hcard := card_admLeTwo_two_add_one249 hX2
  have h3mem : 3 ∈ admLeTwo 2 X := by
    rw [mem_admLeTwo_iff]
    refine ⟨by omega, ?_⟩
    unfold admissibleTwoPrimes
    exact ⟨by norm_num, by norm_num, by norm_num, rfl⟩
  have hpos : 0 < (admLeTwo 2 X).card := Finset.card_pos.mpr ⟨3, h3mem⟩
  have h1 : (1 : ℝ) ≤ ((admLeTwo 2 X).card : ℝ) := by exact_mod_cast hpos
  have hπ : (Nat.primeCounting X : ℝ) = ((admLeTwo 2 X).card : ℝ) + 1 := by
    rw [← hcard]
    push_cast
    ring
  rw [hπ]
  linarith

/-! ## 3. `DensityHypTwo` is false at `k = 0, 1, -1`

These refutations are the base-2 counterparts of the square-`k`
refutations of `KummerSignedRemainder220`: the admissible set is finite,
so no positive-density bound can hold. -/

/-- If the admissible set is uniformly bounded, `DensityHypTwo` fails. -/
theorem not_densityHypTwo_of_card_le249 {k : ℤ} {C : ℕ}
    (hC : ∀ X : ℕ, (admLeTwo k X).card ≤ C) : ¬ DensityHypTwo k := by
  rintro ⟨c, hc, X₀, hX₀⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / c)
  have hdiv : (C : ℝ) < c * (N : ℝ) := by
    rw [div_lt_iff₀ hc] at hN
    linarith
  have hev : ∀ᶠ X : ℕ in Filter.atTop, N ≤ Nat.primeCounting X :=
    Nat.tendsto_primeCounting.eventually (Filter.eventually_ge_atTop N)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₁, hX₁⟩ := hev
  have h1 : c * (Nat.primeCounting (max X₀ X₁) : ℝ) ≤
      ((admLeTwo k (max X₀ X₁)).card : ℝ) :=
    hX₀ _ (le_max_left _ _)
  have h2 : (N : ℝ) ≤ (Nat.primeCounting (max X₀ X₁) : ℝ) := by
    exact_mod_cast hX₁ _ (le_max_right _ _)
  have h3 : c * (N : ℝ) ≤ c * (Nat.primeCounting (max X₀ X₁) : ℝ) :=
    mul_le_mul_of_nonneg_left h2 hc.le
  have h4 : ((admLeTwo k (max X₀ X₁)).card : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast hC _
  linarith

/-- **`¬ DensityHypTwo 0`**: no admissible primes at `k = 0`. -/
theorem not_densityHypTwo_zero249 : ¬ DensityHypTwo (0 : ℤ) :=
  not_densityHypTwo_of_card_le249 (C := 0) (fun X => by
    rw [admLeTwo_zero240]
    simp)

/-- **`¬ DensityHypTwo 1`**: no admissible primes at `k = 1`. -/
theorem not_densityHypTwo_one249 : ¬ DensityHypTwo (1 : ℤ) :=
  not_densityHypTwo_of_card_le249 (C := 0) (fun X => by
    rw [admLeTwo_one240]
    simp)

/-- **`¬ DensityHypTwo (-1)`**: the only admissible prime at `k = -1` is `3`. -/
theorem not_densityHypTwo_neg_one249 : ¬ DensityHypTwo (-1 : ℤ) := by
  apply not_densityHypTwo_of_card_le249 (C := 1)
  intro X
  rw [admLeTwo_negOne240]
  split_ifs <;> simp

end ProofGen.Erdos479
