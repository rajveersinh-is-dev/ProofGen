module

public import ProofGen.Erdos479.Phase301DeltaDescents
public import ProofGen.Erdos479.Phase103MoreK3
public import ProofGen.Erdos479.Phase106MoreK6
public import ProofGen.Erdos479.Phase82MoreK

/-!
# Erdős Problem 479: Phase 309 — more concrete `k` for the δ-base

The coverage map up to this phase has the concrete even range `k ≤ 264`
and the odd values `3, 7, 9, 11, 13, 15` (Phase 301).  This file extends
the odd range to `k = 5` and `k = 17`; it also records `HrAll 72`.

The key observation is a **square descent at `4 = 2 ^ 2`** for
`d2arith`: `d2arith` depends on `k` through `sqfInt k` (unchanged by a
square factor) together with the quartic test `quarticArith`, which can
only hold when `sqfInt k = 1` or `sqfInt k = -1`.  Hence for
`sqfInt k ≠ ±1`,

```
d2arith m n (4 * k) = d2arith m n k,
```

and so `deltaSumOver` is unchanged as well.  This is *not* the false
general square invariance of Phase 299 (`HrAll` really is not square
invariant, and `d2arith` is not invariant at `sqfInt k = ±1`): it needs
the quartic test to be vacuous, which holds exactly away from
`sqfInt k = ±1`.

Concretely:

| `k` | source instance `4 * k` | instance |
|-----|------------------------|----------|
| `5` | `deltaBasePosFour_twenty` (Phase 103) | `DeltaBasePosFour 20` |
| `17` | `deltaBasePosFour_sixtyeight` (Phase 106) | `DeltaBasePosFour 68` |

(The same descent would give `DeltaBasePosFour 72` from the Phase 82
instance at `18`, but the cutoff of that instance is only `yB ≥ 18`,
below the `yB ≥ 72` required at `k = 72`, so only `HrAll 72` is recorded.)

Together with `HrAll` (from `HrOne`, or from `HrAll 18` by the
no-odd-prime square invariance of Phase 299) and the unconditional
sector split `sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond`
(Phase 298) this yields `SectorSplitHypFour` at `5` and `17`.

**Scope.** These are concrete instances only.  This file proves no
general `DeltaBasePosFour`, no infinitude of any `A k`, and resolves no
general open hypothesis.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Square factor `4 = 2 ^ 2` and `sqfInt` -/

/-- Multiplying by the square `4 = 2 ^ 2` does not change `sqfInt`. -/
theorem sqfInt_mul_four (d : ℤ) : sqfInt (4 * d) = sqfInt d := by
  rw [show (4 : ℤ) * d = d * 2 ^ 2 by ring]
  exact sqfInt_mul_sq (d := d) (t := 2) (by norm_num)

/-- Multiplying by the square `4 = 2 ^ 2` does not change `sqfInt` of a
negation. -/
theorem sqfInt_neg_mul_four (d : ℤ) : sqfInt (-(4 * d)) = sqfInt (-d) := by
  rw [show -(4 * d) = -d * 2 ^ 2 by ring]
  exact sqfInt_mul_sq (d := -d) (t := 2) (by norm_num)

/-- `(4 * k) ^ a` has the same signed squarefree kernel as `k ^ a`: the
quotient `(4 * k) ^ a / k ^ a = 4 ^ a = (2 ^ a) ^ 2` is a square. -/
theorem sqfInt_pow_mul_four (k : ℤ) (a : ℕ) :
    sqfInt ((4 * k) ^ a) = sqfInt (k ^ a) := by
  have h4 : (4 : ℤ) ^ a = (2 ^ a) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  have h : (4 * k) ^ a = k ^ a * (2 ^ a) ^ 2 := by
    rw [mul_pow, h4]; ring
  rw [h]
  exact sqfInt_mul_sq (d := k ^ a) (t := 2 ^ a) (by positivity)

/-- Negated version of `sqfInt_pow_mul_four`. -/
theorem sqfInt_neg_pow_mul_four (k : ℤ) (a : ℕ) :
    sqfInt (-((4 * k) ^ a)) = sqfInt (-(k ^ a)) := by
  have h4 : (4 : ℤ) ^ a = (2 ^ a) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  have h : -((4 * k) ^ a) = -(k ^ a) * (2 ^ a) ^ 2 := by
    rw [mul_pow, h4]; ring
  rw [h]
  exact sqfInt_mul_sq (d := -(k ^ a)) (t := 2 ^ a) (by positivity)

/-- `(4 * k) ^ a * 2 ^ b` has the same signed squarefree kernel as
`k ^ a * 2 ^ b`. -/
theorem sqfInt_pow_mul_four_mul_two (k : ℤ) (a b : ℕ) :
    sqfInt ((4 * k) ^ a * 2 ^ b) = sqfInt (k ^ a * 2 ^ b) := by
  have h4 : (4 : ℤ) ^ a = (2 ^ a) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  have h : (4 * k) ^ a * 2 ^ b = (k ^ a * 2 ^ b) * (2 ^ a) ^ 2 := by
    rw [mul_pow, h4]; ring
  rw [h]
  exact sqfInt_mul_sq (d := k ^ a * 2 ^ b) (t := 2 ^ a) (by positivity)

/-- Negated version of `sqfInt_pow_mul_four_mul_two`. -/
theorem sqfInt_neg_pow_mul_four_mul_two (k : ℤ) (a b : ℕ) :
    sqfInt (-((4 * k) ^ a * 2 ^ b)) = sqfInt (-(k ^ a * 2 ^ b)) := by
  have h4 : (4 : ℤ) ^ a = (2 ^ a) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  have h : -((4 * k) ^ a * 2 ^ b) = (-(k ^ a * 2 ^ b)) * (2 ^ a) ^ 2 := by
    rw [mul_pow, h4]; ring
  rw [h]
  exact sqfInt_mul_sq (d := -(k ^ a * 2 ^ b)) (t := 2 ^ a) (by positivity)

/-! ## The quartic test is vacuous when `sqfInt K ≠ ±1` -/

/-- `quarticArith l K` forces `sqfInt K` to be `1` or `-1`; hence it is
false whenever `sqfInt K` is neither. -/
theorem quarticArith_false_of_sqfInt_ne {l : ℕ} {K : ℤ}
    (h1 : sqfInt K ≠ 1) (h2 : sqfInt K ≠ -1) : ¬ quarticArith l K := by
  rintro ⟨t, -, hcase | hcase⟩
  · exact h1 hcase.1
  · exact h2 hcase.1

/-! ## `d2arith` is invariant under `k ↦ 4 * k` away from `sqfInt k = ±1` -/

/-- **Square descent at `4 = 2 ^ 2` for `d2arith`.**  When `sqfInt k` is
neither `1` nor `-1`, multiplying `k` by the square `4` changes neither
the `sqfInt` data nor the (vacuous) quartic test, so `d2arith` is
unchanged.  (At `sqfInt k = ±1` this is false: `k = 1` versus `k = 4`.) -/
theorem d2arith_mul_four_of_sqfInt_ne (m n : ℕ) {k : ℤ}
    (h1 : sqfInt k ≠ 1) (h2 : sqfInt k ≠ -1) :
    d2arith m n (4 * k) = d2arith m n k := by
  have hq0 : ¬ quarticArith (Nat.lcm m n) k :=
    quarticArith_false_of_sqfInt_ne h1 h2
  have hq1 : ¬ quarticArith (Nat.lcm m n) (4 * k) :=
    quarticArith_false_of_sqfInt_ne
      (by rw [sqfInt_mul_four]; exact h1)
      (by rw [sqfInt_mul_four]; exact h2)
  have hq2 : ¬ quarticArith (Nat.lcm m n) (4 * (4 * k)) :=
    quarticArith_false_of_sqfInt_ne
      (by rw [sqfInt_mul_four, sqfInt_mul_four]; exact h1)
      (by rw [sqfInt_mul_four, sqfInt_mul_four]; exact h2)
  simp only [d2arith, d2SecondArith, sqfInt_mul_four, sqfInt_neg_mul_four,
    sqfInt_pow_mul_four, sqfInt_neg_pow_mul_four,
    sqfInt_pow_mul_four_mul_two, sqfInt_neg_pow_mul_four_mul_two,
    hq0, hq1, hq2]

/-- `arithC` inherits the square descent from `d2arith`. -/
theorem arithC_mul_four_of_sqfInt_ne (m n : ℕ) {k : ℤ}
    (h1 : sqfInt k ≠ 1) (h2 : sqfInt k ≠ -1) :
    arithC (4 * k) m n = arithC k m n := by
  unfold arithC
  rw [d2arith_mul_four_of_sqfInt_ne m n h1 h2]

/-- `deltaSumOver` inherits the square descent from `arithC`. -/
theorem deltaSumOver_mul_four_of_sqfInt_ne (P : Finset ℕ) {k : ℤ}
    (h1 : sqfInt k ≠ 1) (h2 : sqfInt k ≠ -1) :
    deltaSumOver (4 * k) P = deltaSumOver k P := by
  unfold deltaSumOver
  refine Finset.sum_congr rfl ?_
  intro S4 _
  refine Finset.sum_congr rfl ?_
  intro Sk _
  rw [arithC_mul_four_of_sqfInt_ne _ _ h1 h2]

/-! ## The signed squarefree kernels of `5`, `17`, `72` -/

theorem squarefree_five309 : Squarefree (5 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp5 : p ∣ 5 := dvd_trans (dvd_mul_right p p) hpp
  have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp5
  subst hp_eq
  norm_num at hpp

theorem sqfInt_five309 : sqfInt (5 : ℤ) = 5 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_five309)

theorem sqfInt_five309_ne_one : sqfInt (5 : ℤ) ≠ 1 := by
  rw [sqfInt_five309]; norm_num

theorem sqfInt_five309_ne_neg_one : sqfInt (5 : ℤ) ≠ -1 := by
  rw [sqfInt_five309]; norm_num

theorem squarefree_seventeen309 : Squarefree (17 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp17 : p ∣ 17 := dvd_trans (dvd_mul_right p p) hpp
  have hp_eq : p = 17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp17
  subst hp_eq
  norm_num at hpp

theorem sqfInt_seventeen309 : sqfInt (17 : ℤ) = 17 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num)
    (by simpa using squarefree_seventeen309)

theorem sqfInt_seventeen309_ne_one : sqfInt (17 : ℤ) ≠ 1 := by
  rw [sqfInt_seventeen309]; norm_num

theorem sqfInt_seventeen309_ne_neg_one : sqfInt (17 : ℤ) ≠ -1 := by
  rw [sqfInt_seventeen309]; norm_num

theorem sqfInt_seventytwo309 : sqfInt (72 : ℤ) = 2 := by
  rw [show (72 : ℤ) = 2 * 6 ^ 2 by norm_num,
    sqfInt_mul_sq (d := 2) (t := 6) (by norm_num)]
  exact sqfInt_two_299

theorem sqfInt_seventytwo309_ne_one : sqfInt (72 : ℤ) ≠ 1 := by
  rw [sqfInt_seventytwo309]; norm_num

theorem sqfInt_seventytwo309_ne_neg_one : sqfInt (72 : ℤ) ≠ -1 := by
  rw [sqfInt_seventytwo309]; norm_num

/-! ## `k = 5` -/

/-- `HrOne 5`: the witness prime `5` has valuation `1` at `k = 5`. -/
theorem hrOne_five309 : HrOne (5 : ℤ) :=
  ⟨5, by norm_num, by norm_num, by norm_num,
    by simpa using padicValRat.self (p := 5) (by norm_num)⟩

/-- **`HrAll 5`** (via `HrAll_of_HrOne`). -/
theorem hrAll_five309 : HrAll (5 : ℤ) := HrAll_of_HrOne hrOne_five309

/-- **Finite base check discharged at `k = 5`**, descended from the
Phase 103 instance `DeltaBasePosFour 20` (`20 = 4 · 5`) using the square
descent `deltaSumOver_mul_four_of_sqfInt_ne`. -/
theorem deltaBasePosFour_five : DeltaBasePosFour (5 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_twenty
  refine ⟨yB, ?_, ?_⟩
  · have h20 : (20 : ℤ).natAbs = 20 := by norm_num
    have h5 : (5 : ℤ).natAbs = 5 := by norm_num
    rw [h5] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_five309_ne_one sqfInt_five309_ne_neg_one]
    exact hpos

/-- **`SectorSplitHypFour 5`** from `HrAll 5` and `DeltaBasePosFour 5`
(Phase 298's unconditional sector split). -/
theorem sectorSplitHypFour_five : SectorSplitHypFour (5 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_five309 deltaBasePosFour_five

/-! ## `k = 17` -/

/-- `HrOne 17`: the witness prime `17` has valuation `1` at `k = 17`. -/
theorem hrOne_seventeen309 : HrOne (17 : ℤ) :=
  ⟨17, by norm_num, by norm_num, by norm_num,
    by simpa using padicValRat.self (p := 17) (by norm_num)⟩

/-- **`HrAll 17`** (via `HrAll_of_HrOne`). -/
theorem hrAll_seventeen309 : HrAll (17 : ℤ) := HrAll_of_HrOne hrOne_seventeen309

/-- **Finite base check discharged at `k = 17`**, descended from the
Phase 106 instance `DeltaBasePosFour 68` (`68 = 4 · 17`) using the
square descent `deltaSumOver_mul_four_of_sqfInt_ne`. -/
theorem deltaBasePosFour_seventeen : DeltaBasePosFour (17 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_sixtyeight
  refine ⟨yB, ?_, ?_⟩
  · have h68 : (68 : ℤ).natAbs = 68 := by norm_num
    have h17 : (17 : ℤ).natAbs = 17 := by norm_num
    rw [h17] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_seventeen309_ne_one sqfInt_seventeen309_ne_neg_one]
    exact hpos

/-- **`SectorSplitHypFour 17`** from `HrAll 17` and
`DeltaBasePosFour 17` (Phase 298's unconditional sector split). -/
theorem sectorSplitHypFour_seventeen : SectorSplitHypFour (17 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_seventeen309 deltaBasePosFour_seventeen

/-! ## `k = 72` -/

/-- **`HrAll 72`** from `HrAll 18`: `72 = 18 · 2 ^ 2` and `4` has no odd
prime factor, so Phase 299's `hrAll_mul_sq_iff_of_no_odd_dvd` applies. -/
theorem hrAll_seventytwo309 : HrAll (72 : ℤ) := by
  have hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (2 : ℤ).natAbs := by
    intro r hr hr2 hd
    have hd' : r ∣ 2 := by simpa using hd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd')
  have h := (hrAll_mul_sq_iff_of_no_odd_dvd (k := (18 : ℤ)) (t := (2 : ℤ))
    (by norm_num) hodd).mpr hrAll_eighteen
  simpa using h

end ProofGen.Erdos479
