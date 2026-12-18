module

public import ProofGen.Erdos479.Phase309DeltaMoreK

/-!
# Erdős Problem 479: Phase 311 — odd batch `k = 19, 21, 23, 25, 29, 31` and `k = 72`

Phase 309 extended the odd concrete range of `DeltaBasePosFour`, `HrAll` and
`SectorSplitHypFour` to `k = 5, 17` by the square descent
`deltaSumOver_mul_four_of_sqfInt_ne` (`Phase309DeltaMoreK.lean:155`): when
`sqfInt k ≠ 1` and `sqfInt k ≠ -1`,

```
deltaSumOver (4 * k) P = deltaSumOver k P,
```

so a finite base check at `4 * k` descends to `k`.  This file applies that
descent to the odd values whose `4 * k` instance is already proved:

| `k` | source instance `4 * k` | instance |
|-----|------------------------|----------|
| `19` | `deltaBasePosFour_seventysix` (Phase 106) | `DeltaBasePosFour 76` |
| `21` | `deltaBasePosFour_eightyfour` (Phase 107) | `DeltaBasePosFour 84` |
| `23` | `deltaBasePosFour_ninetytwo` (Phase 108) | `DeltaBasePosFour 92` |
| `29` | `deltaBasePosFour_hundredsixteen` (Phase 110) | `DeltaBasePosFour 116` |
| `31` | `deltaBasePosFour_hundredtwentyfour` (Phase 111) | `DeltaBasePosFour 124` |

For each such `k` we also record `HrAll k` (from `HrOne` at a prime witness)
and assemble `SectorSplitHypFour k` via Phase 298's unconditional sector
split `sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond`.

Two extra rows:

* `k = 25` (`25 = 5 ^ 2`) is **excluded from the delta descent**: `sqfInt 25
  = 1`, exactly the exception where the square descent fails (`k = 1`
  versus `k = 4`).  Only `HrAll 25` is recorded, from `HrAll 100` by the
  no-odd-prime square invariance `hrAll_mul_sq_iff_of_no_odd_dvd`.
* `k = 72`: Phase 309 recorded `HrAll 72` but not `DeltaBasePosFour 72`,
  because the source instance `DeltaBasePosFour 18` only gives a witness
  cutoff `yB ≥ 18`, below the `yB ≥ 72` required at `72`.  Here we close
  that gap: extending the cutoff is legitimate because adjoining further odd
  primes multiplies the base sum by positive local factors
  (`deltaSumOver_union_prod`, `localFactor_spec`), so positivity at `yB`
  propagates to any larger cutoff.  Combined with the square descent at
  `18 = 2 · 3 ^ 2` (`sqfInt 18 = 2`) this yields `DeltaBasePosFour 72`, hence
  `SectorSplitHypFour 72` (`HrAll 72` is `hrAll_seventytwo309`).

**Scope.** These are concrete instances only.  This file proves no general
`DeltaBasePosFour`, no infinitude of any `A k`, and resolves no open
hypothesis.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## Squarefree kernels of the batch values -/

theorem squarefree_nineteen311 : Squarefree (19 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp19 : p ∣ 19 := dvd_trans (dvd_mul_right p p) hpp
  have hp_eq : p = 19 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp19
  subst hp_eq
  norm_num at hpp

theorem squarefree_twentyone311 : Squarefree (21 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp21 : p ∣ 21 := dvd_trans (dvd_mul_right p p) hpp
  have h37 : p ∣ 3 * 7 := by rw [show (3 * 7 : ℕ) = 21 by norm_num]; exact hp21
  rcases hp.dvd_mul.mp h37 with h3 | h7
  · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3
    subst hp3
    norm_num at hpp
  · have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7
    subst hp7
    norm_num at hpp

theorem squarefree_twentythree311 : Squarefree (23 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp23 : p ∣ 23 := dvd_trans (dvd_mul_right p p) hpp
  have hp_eq : p = 23 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp23
  subst hp_eq
  norm_num at hpp

theorem squarefree_twentynine311 : Squarefree (29 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp29 : p ∣ 29 := dvd_trans (dvd_mul_right p p) hpp
  have hp_eq : p = 29 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp29
  subst hp_eq
  norm_num at hpp

theorem squarefree_thirtyone311 : Squarefree (31 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp31 : p ∣ 31 := dvd_trans (dvd_mul_right p p) hpp
  have hp_eq : p = 31 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp31
  subst hp_eq
  norm_num at hpp

/-! ## `sqfInt` of the batch values -/

theorem sqfInt_nineteen311 : sqfInt (19 : ℤ) = 19 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_nineteen311)

theorem sqfInt_nineteen311_ne_one : sqfInt (19 : ℤ) ≠ 1 := by
  rw [sqfInt_nineteen311]; norm_num

theorem sqfInt_nineteen311_ne_neg_one : sqfInt (19 : ℤ) ≠ -1 := by
  rw [sqfInt_nineteen311]; norm_num

theorem sqfInt_twentyone311 : sqfInt (21 : ℤ) = 21 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_twentyone311)

theorem sqfInt_twentyone311_ne_one : sqfInt (21 : ℤ) ≠ 1 := by
  rw [sqfInt_twentyone311]; norm_num

theorem sqfInt_twentyone311_ne_neg_one : sqfInt (21 : ℤ) ≠ -1 := by
  rw [sqfInt_twentyone311]; norm_num

theorem sqfInt_twentythree311 : sqfInt (23 : ℤ) = 23 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_twentythree311)

theorem sqfInt_twentythree311_ne_one : sqfInt (23 : ℤ) ≠ 1 := by
  rw [sqfInt_twentythree311]; norm_num

theorem sqfInt_twentythree311_ne_neg_one : sqfInt (23 : ℤ) ≠ -1 := by
  rw [sqfInt_twentythree311]; norm_num

theorem sqfInt_twentynine311 : sqfInt (29 : ℤ) = 29 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_twentynine311)

theorem sqfInt_twentynine311_ne_one : sqfInt (29 : ℤ) ≠ 1 := by
  rw [sqfInt_twentynine311]; norm_num

theorem sqfInt_twentynine311_ne_neg_one : sqfInt (29 : ℤ) ≠ -1 := by
  rw [sqfInt_twentynine311]; norm_num

theorem sqfInt_thirtyone311 : sqfInt (31 : ℤ) = 31 :=
  sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree_thirtyone311)

theorem sqfInt_thirtyone311_ne_one : sqfInt (31 : ℤ) ≠ 1 := by
  rw [sqfInt_thirtyone311]; norm_num

theorem sqfInt_thirtyone311_ne_neg_one : sqfInt (31 : ℤ) ≠ -1 := by
  rw [sqfInt_thirtyone311]; norm_num

/-- `25 = 5 ^ 2` has squarefree kernel `1`: this is exactly the blocked
case of the square descent. -/
theorem sqfInt_twentyfive311 : sqfInt (25 : ℤ) = 1 := by
  rw [show (25 : ℤ) = 1 * 5 ^ 2 by norm_num,
    sqfInt_mul_sq (d := 1) (t := 5) (by norm_num), sqfInt_one_299]

/-- `18 = 2 · 3 ^ 2` has squarefree kernel `2` (source: Phase 105). -/
theorem sqfInt_eighteen311 : sqfInt (18 : ℤ) = 2 := sqfInt105_neg_eighteen_18

theorem sqfInt_eighteen311_ne_one : sqfInt (18 : ℤ) ≠ 1 := by
  rw [sqfInt_eighteen311]; norm_num

theorem sqfInt_eighteen311_ne_neg_one : sqfInt (18 : ℤ) ≠ -1 := by
  rw [sqfInt_eighteen311]; norm_num

/-! ## `HrAll` of the batch values -/

theorem hrOne_nineteen311 : HrOne (19 : ℤ) :=
  ⟨19, by norm_num, by norm_num, by norm_num,
    by simpa using padicValRat.self (p := 19) (by norm_num)⟩

theorem hrAll_nineteen311 : HrAll (19 : ℤ) := HrAll_of_HrOne hrOne_nineteen311

set_option linter.style.haveILetI false in
/-- `padicValRat 3 (21 : ℚ) = 1`, witness prime `3` for `HrAll`. -/
theorem padicValRat_three_twentyone311 : padicValRat 3 (21 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h7 : padicValRat 3 (7 : ℚ) = 0 := by
    rw [padicValRat_eq_factorization_sub (by norm_num : Nat.Prime 3)]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ (3 ∣ 7) by norm_num)]
  have h3 : padicValRat 3 (3 : ℚ) = 1 := by
    have h := padicValRat.self (p := 3) (by norm_num : (1 : ℕ) < 3)
    simpa using h
  rw [show (21 : ℚ) = (3 : ℚ) * 7 by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), h3, h7]
  norm_num

theorem hrOne_twentyone311 : HrOne (21 : ℤ) :=
  ⟨3, by norm_num, by norm_num, by norm_num,
    by simpa using padicValRat_three_twentyone311⟩

theorem hrAll_twentyone311 : HrAll (21 : ℤ) := HrAll_of_HrOne hrOne_twentyone311

theorem hrOne_twentythree311 : HrOne (23 : ℤ) :=
  ⟨23, by norm_num, by norm_num, by norm_num,
    by simpa using padicValRat.self (p := 23) (by norm_num)⟩

theorem hrAll_twentythree311 : HrAll (23 : ℤ) := HrAll_of_HrOne hrOne_twentythree311

/-- **`HrAll 25`** from `HrAll 100`: `100 = 25 · 2 ^ 2` and `2` has no odd
prime factor, so `hrAll_mul_sq_iff_of_no_odd_dvd` applies.  (`HrOne` is
impossible at `25 = 5 ^ 2`: no prime divisor has valuation `1`.) -/
theorem hrAll_twentyfive311 : HrAll (25 : ℤ) := by
  have hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (2 : ℤ).natAbs := by
    intro r hr hr2 hd
    have hd' : r ∣ 2 := by simpa using hd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd')
  have hiff := hrAll_mul_sq_iff_of_no_odd_dvd (k := (25 : ℤ)) (t := (2 : ℤ))
    (by norm_num) hodd
  exact hiff.mp (by simpa using hrAll_hundred)

theorem hrOne_twentynine311 : HrOne (29 : ℤ) :=
  ⟨29, by norm_num, by norm_num, by norm_num,
    by simpa using padicValRat.self (p := 29) (by norm_num)⟩

theorem hrAll_twentynine311 : HrAll (29 : ℤ) := HrAll_of_HrOne hrOne_twentynine311

theorem hrOne_thirtyone311 : HrOne (31 : ℤ) :=
  ⟨31, by norm_num, by norm_num, by norm_num,
    by simpa using padicValRat.self (p := 31) (by norm_num)⟩

theorem hrAll_thirtyone311 : HrAll (31 : ℤ) := HrAll_of_HrOne hrOne_thirtyone311

/-! ## `DeltaBasePosFour` by square descent from `4 * k` -/

/-- **Finite base check at `k = 19`**, descended from `DeltaBasePosFour 76`
(`76 = 4 · 19`) using `deltaSumOver_mul_four_of_sqfInt_ne`. -/
theorem deltaBasePosFour_nineteen : DeltaBasePosFour (19 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_seventysix
  refine ⟨yB, ?_, ?_⟩
  · have h76 : (76 : ℤ).natAbs = 76 := by norm_num
    have h19 : (19 : ℤ).natAbs = 19 := by norm_num
    rw [h19] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_nineteen311_ne_one sqfInt_nineteen311_ne_neg_one]
    exact hpos

/-- **Finite base check at `k = 21`**, descended from `DeltaBasePosFour 84`
(`84 = 4 · 21`). -/
theorem deltaBasePosFour_twentyone : DeltaBasePosFour (21 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_eightyfour
  refine ⟨yB, ?_, ?_⟩
  · have h84 : (84 : ℤ).natAbs = 84 := by norm_num
    have h21 : (21 : ℤ).natAbs = 21 := by norm_num
    rw [h21] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_twentyone311_ne_one sqfInt_twentyone311_ne_neg_one]
    exact hpos

/-- **Finite base check at `k = 23`**, descended from `DeltaBasePosFour 92`
(`92 = 4 · 23`). -/
theorem deltaBasePosFour_twentythree : DeltaBasePosFour (23 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_ninetytwo
  refine ⟨yB, ?_, ?_⟩
  · have h92 : (92 : ℤ).natAbs = 92 := by norm_num
    have h23 : (23 : ℤ).natAbs = 23 := by norm_num
    rw [h23] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_twentythree311_ne_one sqfInt_twentythree311_ne_neg_one]
    exact hpos

/-- **Finite base check at `k = 29`**, descended from `DeltaBasePosFour 116`
(`116 = 4 · 29`). -/
theorem deltaBasePosFour_twentynine : DeltaBasePosFour (29 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_hundredsixteen
  refine ⟨yB, ?_, ?_⟩
  · have h116 : (116 : ℤ).natAbs = 116 := by norm_num
    have h29 : (29 : ℤ).natAbs = 29 := by norm_num
    rw [h29] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_twentynine311_ne_one sqfInt_twentynine311_ne_neg_one]
    exact hpos

/-- **Finite base check at `k = 31`**, descended from `DeltaBasePosFour 124`
(`124 = 4 · 31`). -/
theorem deltaBasePosFour_thirtyone : DeltaBasePosFour (31 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_hundredtwentyfour
  refine ⟨yB, ?_, ?_⟩
  · have h124 : (124 : ℤ).natAbs = 124 := by norm_num
    have h31 : (31 : ℤ).natAbs = 31 := by norm_num
    rw [h31] at *
    omega
  · rw [← deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
      sqfInt_thirtyone311_ne_one sqfInt_thirtyone311_ne_neg_one]
    exact hpos

/-! ## `k = 72`: square descent from `18` plus cutoff extension -/

/-- **Finite base check at `k = 72`.**  From `DeltaBasePosFour 18`
(witness `yB ≥ 18`) we descend `18 ↦ 72 = 4 · 18` (`sqfInt 18 = 2`), then
extend the witness cutoff to `max yB 72`: adjoining the primes in
`(yB, max yB 72]` multiplies the base sum by positive local factors
(`deltaSumOver_union_prod`), all of which are `d2`-invariant since they
exceed `yB ≥ 18` and hence do not divide `72`. -/
theorem deltaBasePosFour_seventytwo : DeltaBasePosFour (72 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_eighteen
  have hyB18 : 18 ≤ yB := by
    have hmax : max 2 (18 : ℤ).natAbs = 18 := by
      have h : (18 : ℤ).natAbs = 18 := by norm_num
      rw [h]; norm_num
    omega
  refine ⟨max yB 72, ?_, ?_⟩
  · have h72 : (72 : ℤ).natAbs = 72 := by norm_num
    rw [h72]
    omega
  · have hYb : yB ≤ max yB 72 := le_max_left _ _
    have hsplit : deltaSumOver (72 : ℤ) (primeSetUpTo (max yB 72)) =
        deltaSumOver (72 : ℤ) (primeSetUpTo yB) *
          ∏ q ∈ primesBetween yB (max yB 72), localFactor q := by
      rw [primeSetUpTo_eq_union hYb]
      apply deltaSumOver_union_prod disjoint_primeSetUpTo_primesBetween
      · intro p hp
        simp only [primeSetUpTo, Finset.mem_filter] at hp
        exact hp.2
      · intro q hq
        obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
        exact ⟨hqprime, by omega⟩
      · intro q hq
        obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
        refine d2InvAtPrime_of_not_dvd (by norm_num) hqprime (by omega) ?_
        intro hd
        have hq72 : q ∣ 72 := by simpa using hd
        have hfac : q ∣ 2 ^ 3 * 3 ^ 2 := by
          rw [show (2 : ℕ) ^ 3 * 3 ^ 2 = 72 by norm_num]
          exact hq72
        rcases hqprime.dvd_mul.mp hfac with h | h
        · have h2 : q ∣ 2 := hqprime.dvd_of_dvd_pow h
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp h2
          omega
        · have h3 : q ∣ 3 := hqprime.dvd_of_dvd_pow h
          have hqeq : q = 3 :=
            (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h3
          omega
    rw [hsplit]
    refine mul_pos ?_ ?_
    · have hdes : deltaSumOver (72 : ℤ) (primeSetUpTo yB) =
          deltaSumOver (18 : ℤ) (primeSetUpTo yB) := by
        have h := deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
          (k := (18 : ℤ)) sqfInt_eighteen311_ne_one sqfInt_eighteen311_ne_neg_one
        simpa using h
      rw [hdes]
      exact hpos
    · apply Finset.prod_pos
      intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact (localFactor_spec hqprime (by omega)).2.2

/-! ## `SectorSplitHypFour` from `HrAll` and `DeltaBasePosFour` -/

theorem sectorSplitHypFour_nineteen : SectorSplitHypFour (19 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_nineteen311 deltaBasePosFour_nineteen

theorem sectorSplitHypFour_twentyone : SectorSplitHypFour (21 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_twentyone311 deltaBasePosFour_twentyone

theorem sectorSplitHypFour_twentythree : SectorSplitHypFour (23 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_twentythree311 deltaBasePosFour_twentythree

theorem sectorSplitHypFour_twentynine : SectorSplitHypFour (29 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_twentynine311 deltaBasePosFour_twentynine

theorem sectorSplitHypFour_thirtyone : SectorSplitHypFour (31 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_thirtyone311 deltaBasePosFour_thirtyone

theorem sectorSplitHypFour_seventytwo : SectorSplitHypFour (72 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_seventytwo309 deltaBasePosFour_seventytwo

end ProofGen.Erdos479

