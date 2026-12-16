module

public import ProofGen.Erdos479.Phase237ChoiceFree
public import ProofGen.Erdos479.Phase251WithinMin

/-!
# Erdős Problem 479: Phase 256 — a single choice-free pair-minimum statistic

Plan source: `research/wave14/WALL_KUMMER4_ROUND2.md` Proposal D
(also `WALL_KUMMER4.md` §5), Class 5 / implementation difficulty 1–2.

## What this file does

`FourRepChiSq225CF k` (`Phase237ChoiceFree.lean:425`) is the conjunction

```
OrbitKLogFive237 k ∧ OrbitFourLogFive237 k
```

of the two choice-free orbit aggregates `a = k` (over `μ_{2ℓ}`) and `a = 4`
(over `μ_ℓ`).  This file compresses both into a single real-valued
pair-minimum statistic

```
minTwistPairStat255 X k
  = ∑_{ℓ ∈ levelRange169 X}
      ((orbitWeighted237(z) + withinRemainder237(z))
        + (orbitWeightedFour237 + withinRemainderFour237)),
```

where `z = powResidueVal169`, and defines the single scalar predicate

```
MinTwistPairLogFive255 k :  ∃ C > 0, ∃ X₀, ∀ X ≥ X₀,
  minTwistPairStat255 X k ≤ C · X√X/(log X)^5.
```

Main results:

* `withinRemainder237_nonneg255`: the `a = k` integer remainder is
  nonnegative (general `z`, and the canonical specialization).
* `twistMinK255_isLeast` and `twistMinFour255_isLeast`: each summand of
  `minTwistPairStat255` is the exact per-level minimum of its statistic over
  the admissible per-prime-unit twist class, by the already-proved
  lower-bound/attainment anchors.
* `minTwistPairLogFive255_iff_fourRepChiSq225CF`: the new scalar predicate
  is **equivalent** to `FourRepChiSq225CF k`.
* `minTwistPairLogFive255_iff_orbitPair255`: the same equivalence in the
  orbit-pair form `OrbitKLogFive237 k ∧ OrbitFourLogFive237 k`.
* `kummerSignedRemainder220_of_minTwistPairLogFive255`: the scalar
  predicate implies `KummerSignedRemainder220 k` for `k ≠ 0`, through
  `kummerSignedRemainder220_of_fourRepChiSq225CF`.

## Honesty notes

* The two minima are at different characters (`a = k` over `μ_{2ℓ}` and
  `a = 4` over `μ_ℓ`); their sum is the canonical **sum of the two exact
  per-`a` minima** and is **not** claimed to be attained by a single common
  twist.  No simultaneous-twist statement is made.
* The equivalence is exact for the definitions in the tree: forward, every
  summand of `minTwistPairStat255` is nonnegative, so each orbit sum is at
  most the pair sum; backward, add the two orbit bounds and the two proved
  remainder bounds (`withinRemainder237LogFive237`,
  `withinRemainderFourLogFive237`).
* No open orbit bound becomes easier.  `OrbitKLogFive237`,
  `OrbitFourLogFive237`, `FourRepChiSq225CF` (and hence
  `MinTwistPairLogFive255`) remain **open at difficulty 5**; this file is
  choice-free repackaging only.  Erdős 479 remains **OPEN**: no infinitude
  of any `A(k)` is claimed.
- No incomplete proof markers, custom axioms, or compiler-trust escapes.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Nonnegativity of the `a = k` integer remainder -/

/-- **The `a = k` remainder term is nonnegative:** `withinRemainder237` is a
sum over divisors of nonnegative natural products divided by nonnegative
natural casts.  Stated for a general family `z` and exception set `E`. -/
theorem withinRemainder237_nonneg255 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : 0 ≤ withinRemainder237 z X ℓ a E := by
  unfold withinRemainder237
  exact Finset.sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Canonical specialization of `withinRemainder237_nonneg255`. -/
theorem withinRemainder237_nonneg255_canonical (X ℓ : ℕ) (k : ℤ) :
    0 ≤ withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
  withinRemainder237_nonneg255 powResidueVal169 X ℓ k (Ek' ℓ k)

/-! ## 2. Per-level exact twist minima -/

/-- Exact `a = k` twist minimum at level `ℓ`: the orbit aggregate over
`μ_{2ℓ}` plus the integer remainder (`orbit_add_withinRemainder_le_chiSq_twist237`,
`exists_twist_chiSq221_eq_orbitK_add_withinK249`). -/
noncomputable def twistMinK255 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
    withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k)

/-- Exact `a = 4` twist minimum at level `ℓ`: the orbit aggregate over
`μ_ℓ` plus the integer remainder. -/
noncomputable def twistMinFour255 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  orbitWeightedFour237 X ℓ k + withinRemainderFour237 X ℓ k

/-- **Choice-free sum of the two exact per-level twist minima** (`a = k` and
`a = 4`), summed over the prime level range.  No twist quantifier and no
`Classical.choose` over twists occur in this statistic. -/
noncomputable def minTwistPairStat255 (X : ℕ) (k : ℤ) : ℝ :=
  ∑ ℓ ∈ levelRange169 X,
    ((orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
        withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k)) +
      (orbitWeightedFour237 X ℓ k + withinRemainderFour237 X ℓ k))

/-- The pair statistic is the sum of the two per-level twist minima. -/
theorem minTwistPairStat255_eq_sum_twistMin255 (X : ℕ) (k : ℤ) :
    minTwistPairStat255 X k =
      ∑ ℓ ∈ levelRange169 X, (twistMinK255 X ℓ k + twistMinFour255 X ℓ k) := by
  unfold minTwistPairStat255 twistMinK255 twistMinFour255
  rfl

/-- **The `a = 4` per-level minimum is exact** (`IsLeast`): it is attained by
an admissible unit twist and is a lower bound for every admissible twist
(`isLeast_twistClassFour237`). -/
theorem twistMinFour255_isLeast {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    IsLeast (twistClassFour237 X ℓ k) (twistMinFour255 X ℓ k) :=
  isLeast_twistClassFour237 hℓp k

/-- The `χ²` values over `μ_{2ℓ}` on the twist class of the `a = k`
statistic (all admissible per-prime unit twists of the canonical family). -/
noncomputable def twistClassK255 (X ℓ : ℕ) (k : ℤ) : Set ℝ :=
  { y | ∃ u : ℕ → ℕ, (∀ p, Nat.Coprime (u p) (2 * ℓ)) ∧
      y = chiSq221 (twistZ220 powResidueVal169 (fun p _ _ => u p))
        X ℓ k (Ek' ℓ k) }

/-- **The `a = k` per-level minimum is exact** (`IsLeast`): attainment is
`exists_twist_chiSq221_eq_orbitK_add_withinK249`, and every admissible twist
is at least `orbit + withinRemainder` by
`orbit_add_withinRemainder_le_chiSq_twist237`. -/
theorem twistMinK255_isLeast {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    IsLeast (twistClassK255 X ℓ k) (twistMinK255 X ℓ k) := by
  constructor
  · obtain ⟨u, hu, heq⟩ :=
      exists_twist_chiSq221_eq_orbitK_add_withinK249 (X := X) (ℓ := ℓ) hℓp hk
    exact ⟨u, hu, heq.symm⟩
  · rintro y ⟨u, hu, rfl⟩
    have hz : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
        (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 :=
      fun p hp => powResidueVal169_pow_mk221 hℓp hk hp
    exact orbit_add_withinRemainder_le_chiSq_twist237 hℓp.pos
      (fun p => hu p) hz

/-! ## 3. The scalar predicate and its equivalence -/

/-- **Choice-free pair-minimum statistic at the `(log X)^5` scale:**
the summed pair of exact per-`a` twist minima is `O(X√X/(log X)^5)`.
No twist quantifier occurs. -/
def MinTwistPairLogFive255 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    minTwistPairStat255 X k ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5

/-- Nonnegativity of the pair statistic (sum of four nonnegative parts). -/
theorem minTwistPairStat255_nonneg (X : ℕ) (k : ℤ) :
    0 ≤ minTwistPairStat255 X k := by
  unfold minTwistPairStat255
  exact Finset.sum_nonneg fun ℓ _ => by
    have h1 : 0 ≤ orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
      orbitWeighted237_nonneg powResidueVal169 X ℓ k (Ek' ℓ k)
    have h2 : 0 ≤ withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
      withinRemainder237_nonneg255_canonical X ℓ k
    have h3 : 0 ≤ orbitWeightedFour237 X ℓ k := orbitWeightedFour237_nonneg X ℓ k
    have h4 : 0 ≤ withinRemainderFour237 X ℓ k := withinRemainderFour237_nonneg X ℓ k
    linarith

/-- The `a = k` orbit sum is at most the pair statistic, termwise, because
all four summands are nonnegative. -/
theorem sum_orbitK_le_minTwistPairStat255 (X : ℕ) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X,
        orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      minTwistPairStat255 X k := by
  unfold minTwistPairStat255
  apply Finset.sum_le_sum
  intro ℓ _
  have h1 : 0 ≤ orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    orbitWeighted237_nonneg powResidueVal169 X ℓ k (Ek' ℓ k)
  have h2 : 0 ≤ withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    withinRemainder237_nonneg255_canonical X ℓ k
  have h3 : 0 ≤ orbitWeightedFour237 X ℓ k := orbitWeightedFour237_nonneg X ℓ k
  have h4 : 0 ≤ withinRemainderFour237 X ℓ k := withinRemainderFour237_nonneg X ℓ k
  linarith

/-- The `a = 4` orbit sum is at most the pair statistic, termwise, because
all four summands are nonnegative. -/
theorem sum_orbitFour_le_minTwistPairStat255 (X : ℕ) (k : ℤ) :
    (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) ≤
      minTwistPairStat255 X k := by
  unfold minTwistPairStat255
  apply Finset.sum_le_sum
  intro ℓ _
  have h1 : 0 ≤ orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    orbitWeighted237_nonneg powResidueVal169 X ℓ k (Ek' ℓ k)
  have h2 : 0 ≤ withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k) :=
    withinRemainder237_nonneg255_canonical X ℓ k
  have h3 : 0 ≤ orbitWeightedFour237 X ℓ k := orbitWeightedFour237_nonneg X ℓ k
  have h4 : 0 ≤ withinRemainderFour237 X ℓ k := withinRemainderFour237_nonneg X ℓ k
  linarith

/-- Exact splitting of the pair statistic into the four summed pieces. -/
theorem minTwistPairStat255_eq_add (X : ℕ) (k : ℤ) :
    minTwistPairStat255 X k =
      (∑ ℓ ∈ levelRange169 X,
          orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) +
        (∑ ℓ ∈ levelRange169 X,
          withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k)) +
        (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) +
        (∑ ℓ ∈ levelRange169 X, withinRemainderFour237 X ℓ k) := by
  unfold minTwistPairStat255
  simp only [Finset.sum_add_distrib]
  ring

/-- Forward: the pair bound gives the `a = k` orbit aggregate. -/
theorem orbitKLogFive237_of_minTwistPairLogFive255 {k : ℤ}
    (h : MinTwistPairLogFive255 k) : OrbitKLogFive237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  exact (sum_orbitK_le_minTwistPairStat255 X k).trans (hb X hX)

/-- Forward: the pair bound gives the `a = 4` orbit aggregate. -/
theorem orbitFourLogFive237_of_minTwistPairLogFive255 {k : ℤ}
    (h : MinTwistPairLogFive255 k) : OrbitFourLogFive237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  exact (sum_orbitFour_le_minTwistPairStat255 X k).trans (hb X hX)

/-- Backward: the orbit pair gives the pair-minimum bound, adding the two
proved remainder bounds (`withinRemainder237LogFive237`,
`withinRemainderFourLogFive237`). -/
theorem minTwistPairLogFive255_of_orbitPair255 {k : ℤ}
    (hK : OrbitKLogFive237 k) (hFour : OrbitFourLogFive237 k) :
    MinTwistPairLogFive255 k := by
  obtain ⟨Ck, hCk, Xk, hbk⟩ := hK
  obtain ⟨C4, hC4, X4, hb4⟩ := hFour
  obtain ⟨Crk, hCrk, Xrk, hbrk⟩ := withinRemainder237LogFive237 k
  obtain ⟨Cr4, hCr4, Xr4, hbr4⟩ := withinRemainderFourLogFive237 k
  refine ⟨Ck + C4 + Crk + Cr4, by linarith, Xk + X4 + Xrk + Xr4, fun X hX => ?_⟩
  have hXk : Xk ≤ X := by omega
  have hX4 : X4 ≤ X := by omega
  have hXrk : Xrk ≤ X := by omega
  have hXr4 : Xr4 ≤ X := by omega
  have hsumK := hbk X hXk
  have hsum4 := hb4 X hX4
  have hsumrk := hbrk X hXrk
  have hsumr4 := hbr4 X hXr4
  rw [minTwistPairStat255_eq_add]
  calc (∑ ℓ ∈ levelRange169 X,
          orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) +
        (∑ ℓ ∈ levelRange169 X,
          withinRemainder237 powResidueVal169 X ℓ k (Ek' ℓ k)) +
        (∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k) +
        (∑ ℓ ∈ levelRange169 X, withinRemainderFour237 X ℓ k)
      ≤ Ck * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 +
          Crk * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 +
          C4 * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 +
          Cr4 * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
        linarith
    _ = (Ck + C4 + Crk + Cr4) * (X : ℝ) * Real.sqrt (X : ℝ) /
          (Real.log (X : ℝ)) ^ 5 := by
        ring

/-- **Proposal D equivalence:** the single choice-free pair-minimum
statistic is equivalent to `FourRepChiSq225CF`. -/
theorem minTwistPairLogFive255_iff_fourRepChiSq225CF (k : ℤ) :
    MinTwistPairLogFive255 k ↔ FourRepChiSq225CF k := by
  constructor
  · intro h
    exact ⟨orbitKLogFive237_of_minTwistPairLogFive255 h,
      orbitFourLogFive237_of_minTwistPairLogFive255 h⟩
  · intro h
    exact minTwistPairLogFive255_of_orbitPair255 h.1 h.2

/-- The same equivalence written in terms of the orbit pair
`OrbitKLogFive237 k ∧ OrbitFourLogFive237 k` (definitionally
`FourRepChiSq225CF k`). -/
theorem minTwistPairLogFive255_iff_orbitPair255 (k : ℤ) :
    MinTwistPairLogFive255 k ↔
      OrbitKLogFive237 k ∧ OrbitFourLogFive237 k :=
  (minTwistPairLogFive255_iff_fourRepChiSq225CF k).trans
    (fourRepChiSq225CF_iff_orbitPair237 k)

/-- **Downstream:** the pair-minimum statistic implies the choice-free
signed remainder `KummerSignedRemainder220 k` for `k ≠ 0`, via
`kummerSignedRemainder220_of_fourRepChiSq225CF`. -/
theorem kummerSignedRemainder220_of_minTwistPairLogFive255 {k : ℤ} (hk : k ≠ 0)
    (h : MinTwistPairLogFive255 k) : KummerSignedRemainder220 k :=
  kummerSignedRemainder220_of_fourRepChiSq225CF hk
    ((minTwistPairLogFive255_iff_fourRepChiSq225CF k).mp h)

end ProofGen.Erdos479
