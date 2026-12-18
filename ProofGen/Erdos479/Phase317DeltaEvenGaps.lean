module

public import ProofGen.Erdos479.Phase313DeltaOddBatchFour

/-!
# Erdős Problem 479: Phase 317 — even gaps `k = 80` and `k = 86`

The even coverage map skips `k = 80` and `k = 86`.  This file fills both.

## `k = 80 = 5 · 2 ^ 4`

`DeltaBasePosFour` is known at `20` (`deltaBasePosFour_twenty`, witness
`yB = 20`), and `sqfInt 20 = 5 ≠ ±1`, so Phase 309's square descent
`deltaSumOver_mul_four_of_sqfInt_ne` gives
`deltaSumOver 80 P = deltaSumOver 20 P` for every `P`.  The witness cutoff
`20` is too small for `80` (which needs `yB ≥ 80`), so we extend it exactly
as Phase 311 did at `72`: adjoining the primes in `(20, max yB 80]`
multiplies the base sum by positive local factors (`deltaSumOver_union_prod`,
`localFactor_spec`), all `d2`-invariant since they exceed `20` and hence do
not divide `80`.

*Correction to the proposed route.*  `deltaBasePosFour_of_mul_pow_four`
(`Phase299DeltaMulSq.lean:328`) descends `DeltaBasePosFour (k · s ^ 4)` to
`DeltaBasePosFour k`, i.e. it cannot *lift* `DeltaBasePosFour 5` to
`DeltaBasePosFour 80`.  The cutoff-extension argument above is the correct
direction.

`HrAll 80` follows from `HrAll 5` because `80 = 5 · 4 ^ 2` and `4` has no odd
prime factor (`hrAll_mul_sq_iff_of_no_odd_dvd`).

## `k = 86 = 43 · 2`

`HrAll 86` follows from `HrAll 43` (the odd prime valuations only see the odd
part `43` of `86`).

For `DeltaBasePosFour 86` there is no available descent: `86 ≡ 2 (mod 4)`, so
it is neither `4 * k` nor `k * s ^ 4` for an integer `s ≥ 2`, and no covered
multiple of `86` exists in the tree.  We therefore discharge the finite base
check directly: the base sum over the primes `{2, 43}` dividing `86` is
evaluated exactly, the remaining primes `≤ 86` are adjoined with
`deltaSumOver_insert_prime` (they do not divide `86`, so are `d2`-invariant),
and the resulting value is positive.

**Scope.**  These are concrete instances only.  This file proves no general
`DeltaBasePosFour`, no infinitude of any `A k`, and resolves no open
hypothesis.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## `k = 80 = 5 · 2 ^ 4` -/

/-- `sqfInt 20 = 5` (the squarefree kernel of `20 = 5 · 2 ^ 2`). -/
theorem sqfInt_twenty317 : sqfInt (20 : ℤ) = 5 := by
  rw [show (20 : ℤ) = 5 * 2 ^ 2 by norm_num,
    sqfInt_mul_sq (by norm_num), sqfInt_five309]

theorem sqfInt_twenty317_ne_one : sqfInt (20 : ℤ) ≠ 1 := by
  rw [sqfInt_twenty317]; norm_num

theorem sqfInt_twenty317_ne_neg_one : sqfInt (20 : ℤ) ≠ -1 := by
  rw [sqfInt_twenty317]; norm_num

/-- `HrAll 80` from `HrAll 5`: `80 = 5 · 4 ^ 2` and `4` has no odd prime
factor. -/
theorem hrAll_eighty317 : HrAll (80 : ℤ) := by
  have hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (4 : ℤ).natAbs := by
    intro r hr hr2 hd
    have hd4 : r ∣ 4 := by simpa using hd
    have hd2 : r ∣ 2 := by
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4] at hd4
      exact hr.dvd_of_dvd_pow hd4
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd2)
  have hiff :=
    hrAll_mul_sq_iff_of_no_odd_dvd (k := (5 : ℤ)) (t := (4 : ℤ)) (by norm_num) hodd
  exact hiff.mpr hrAll_five309

/-- **Finite base check at `k = 80`.**  From `DeltaBasePosFour 20` (witness
`yB ≥ 20`) we descend `20 ↦ 80 = 4 · 20` (`sqfInt 20 = 5`) and extend the
cutoff to `max yB 80`, adjoining primes `> 20` that do not divide `80`. -/
theorem deltaBasePosFour_eighty : DeltaBasePosFour (80 : ℤ) := by
  obtain ⟨yB, hyB, hpos⟩ := deltaBasePosFour_twenty
  have hyB20 : 20 ≤ yB := by
    have hmax : max 2 (20 : ℤ).natAbs = 20 := by
      have h : (20 : ℤ).natAbs = 20 := by norm_num
      rw [h]; norm_num
    omega
  refine ⟨max yB 80, ?_, ?_⟩
  · have h80 : (80 : ℤ).natAbs = 80 := by norm_num
    rw [h80]
    omega
  · have hYb : yB ≤ max yB 80 := le_max_left _ _
    have hsplit : deltaSumOver (80 : ℤ) (primeSetUpTo (max yB 80)) =
        deltaSumOver (80 : ℤ) (primeSetUpTo yB) *
          ∏ q ∈ primesBetween yB (max yB 80), localFactor q := by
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
        have hq80 : q ∣ 80 := by simpa using hd
        have hfac : q ∣ 2 ^ 4 * 5 := by
          rw [show (2 : ℕ) ^ 4 * 5 = 80 by norm_num]; exact hq80
        rcases hqprime.dvd_mul.mp hfac with h | h
        · have h2 : q ∣ 2 := hqprime.dvd_of_dvd_pow h
          have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp h2
          omega
        · have hqeq : q = 5 :=
            (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h
          omega
    rw [hsplit]
    refine mul_pos ?_ ?_
    · have hdes : deltaSumOver (80 : ℤ) (primeSetUpTo yB) =
          deltaSumOver (20 : ℤ) (primeSetUpTo yB) := by
        have h := deltaSumOver_mul_four_of_sqfInt_ne (P := primeSetUpTo yB)
          (k := (20 : ℤ)) sqfInt_twenty317_ne_one sqfInt_twenty317_ne_neg_one
        simpa using h
      rw [hdes]
      exact hpos
    · apply Finset.prod_pos
      intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact (localFactor_spec hqprime (by omega)).2.2

theorem sectorSplitHypFour_eighty : SectorSplitHypFour (80 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_eighty317 deltaBasePosFour_eighty

/-! ## `k = 86 = 43 · 2` -/

/-- `HrAll 86` from `HrAll 43`: the odd prime valuations only see the odd part
`43` of `86 = 2 · 43`. -/
theorem hrAll_eightysix317 : HrAll (86 : ℤ) := by
  intro q hq hq2
  obtain ⟨r, hr, hr2, hndvd⟩ := hrAll_fortythree313 q hq hq2
  refine ⟨r, hr, hr2, ?_⟩
  have hval : padicValRat r (((86 : ℤ)) : ℚ) = padicValRat r (((43 : ℤ)) : ℚ) := by
    have : Fact r.Prime := ⟨hr⟩
    have h86 : (((86 : ℤ)) : ℚ) = (2 : ℚ) * ((43 : ℤ) : ℚ) := by push_cast; norm_num
    have h2 : padicValRat r (2 : ℚ) = 0 := by
      apply padicValRat_int_eq_zero_of_not_dvd
      intro hd
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
        (by exact_mod_cast hd))
    rw [h86, padicValRat.mul (by norm_num) (by norm_num), h2, zero_add]
  rwa [hval]

/-- `sqfInt 344 = 86` (`344 = 86 · 2 ^ 2`). -/
theorem sqfInt317_344 : sqfInt (344 : ℤ) = 86 := by
  rw [show (344 : ℤ) = 86 * 2 ^ 2 by norm_num, sqfInt_mul_sq (by norm_num),
    sqfInt121_neg_eightysix_86]

theorem not_quarticArith317_eightysix (l : ℕ) : ¬ quarticArith l (86 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt121_neg_eightysix_86] at h <;> norm_num at h
theorem not_quarticArith317_threehundredfortyfour (l : ℕ) : ¬ quarticArith l (344 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt317_344] at h <;> norm_num at h

theorem d2arith_eightysix317_1_1 : d2arith 1 1 (86) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_1_2 : d2arith 1 2 (86) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_1_43 : d2arith 1 43 (86) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_1_86 : d2arith 1 86 (86) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_2_1 : d2arith 2 1 (86) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_2_2 : d2arith 2 2 (86) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_2_43 : d2arith 2 43 (86) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_2_86 : d2arith 2 86 (86) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_43_1 : d2arith 43 1 (86) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_43_2 : d2arith 43 2 (86) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_43_43 : d2arith 43 43 (86) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_43_86 : d2arith 43 86 (86) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_86_1 : d2arith 86 1 (86) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_86_2 : d2arith 86 2 (86) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_86_43 : d2arith 86 43 (86) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]
theorem d2arith_eightysix317_86_86 : d2arith 86 86 (86) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc121_neg_eightysix_86, disc121_neg_eightysix_172, disc121_neg_eightysix_756463999909888, disc121_neg_eightysix_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, disc121_neg_eightysix_neg_86, disc121_neg_eightysix_neg_172, disc121_neg_eightysix_neg_756463999909888, disc121_neg_eightysix_neg_152557443892491885854961192350073669245406050914671941810204214608665040109443219456, disc121_neg_eightysix_neg_305114887784983771709922384700147338490812101829343883620408429217330080218886438912, multiplicity_two_two_val, multiplicity_two_four_val, multiplicity121_neg_eightysix_86, multiplicity121_neg_eightysix_172, not_quarticArith317_eightysix, not_quarticArith317_threehundredfortyfour, Nat.odd_iff, Nat.even_iff]

theorem arithC_eightysix317_1_1 : arithC (86) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_1_1, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_1_2 : arithC (86) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_1_2, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_1_43 : arithC (86) 1 43 = 1 / 3612 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_1_43, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_1_86 : arithC (86) 1 86 = 1 / 14448 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_1_86, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_2_1 : arithC (86) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_2_1, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_2_2 : arithC (86) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_2_2, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_2_43 : arithC (86) 2 43 = 1 / 7224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_2_43, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_2_86 : arithC (86) 2 86 = 1 / 14448 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_2_86, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_43_1 : arithC (86) 43 1 = 1 / 3612 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_43_1, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_43_2 : arithC (86) 43 2 = 1 / 14448 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_43_2, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_43_43 : arithC (86) 43 43 = 1 / 155316 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_43_43, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_43_86 : arithC (86) 43 86 = 1 / 621264 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_43_86, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_86_1 : arithC (86) 86 1 = 1 / 7224 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_86_1, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_86_2 : arithC (86) 86 2 = 1 / 14448 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_86_2, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_86_43 : arithC (86) 86 43 = 1 / 310632 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_86_43, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem arithC_eightysix317_86_86 : arithC (86) 86 86 = 1 / 621264 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith_eightysix317_86_86, oddPartN_one_val, oddPartN_two_val, oddPart121_neg_eightysix_43, oddPart121_neg_eightysix_86, totient_two_val, totient_four_val, totient121_neg_eightysix_86, totient121_neg_eightysix_172]
theorem deltaSumOver_eightysix317_2_43 : deltaSumOver (86) {2, 43} = 193975 / 621264 := by
  have hpow : ({2, 43} : Finset ℕ).powerset = {∅, {2}, {43}, {2, 43}} := by decide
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
  norm_num [arithC_eightysix317_1_1, arithC_eightysix317_1_2, arithC_eightysix317_1_43, arithC_eightysix317_1_86, arithC_eightysix317_2_1, arithC_eightysix317_2_2, arithC_eightysix317_2_43, arithC_eightysix317_2_86, arithC_eightysix317_43_1, arithC_eightysix317_43_2, arithC_eightysix317_43_43, arithC_eightysix317_43_86, arithC_eightysix317_86_1, arithC_eightysix317_86_2, arithC_eightysix317_86_43, arithC_eightysix317_86_86]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- The base sum at `k = 86`, `yB = 86`: exact value `549460018593659492165944312451835412850591096565662937997221007477721357863 / 2970265733972815102419632079754943964100350987435193664597868082416844800000` > 0 (primes not dividing `k` factored out by Phase 75's insertion lemma). -/
theorem deltaSumOver_eightysix317_primeSetUpTo_86 :
    deltaSumOver (86) (primeSetUpTo 86) = 549460018593659492165944312451835412850591096565662937997221007477721357863 / 2970265733972815102419632079754943964100350987435193664597868082416844800000 := by
  have hP317_eightysix_3 : ∀ q' ∈ ((insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_3 : (3 : ℕ) ∉ ((insert 5 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_3 : D2InvAtPrime (86 : ℤ) 3 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_5 : ∀ q' ∈ ((insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_5 : (5 : ℕ) ∉ ((insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_5 : D2InvAtPrime (86 : ℤ) 5 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_7 : ∀ q' ∈ ((insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_7 : (7 : ℕ) ∉ ((insert 11 (insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_7 : D2InvAtPrime (86 : ℤ) 7 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_11 : ∀ q' ∈ ((insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_11 : (11 : ℕ) ∉ ((insert 13 (insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_11 : D2InvAtPrime (86 : ℤ) 11 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_13 : ∀ q' ∈ ((insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_13 : (13 : ℕ) ∉ ((insert 17 (insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_13 : D2InvAtPrime (86 : ℤ) 13 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_17 : ∀ q' ∈ ((insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_17 : (17 : ℕ) ∉ ((insert 19 (insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_17 : D2InvAtPrime (86 : ℤ) 17 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_19 : ∀ q' ∈ ((insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_19 : (19 : ℕ) ∉ ((insert 23 (insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_19 : D2InvAtPrime (86 : ℤ) 19 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_23 : ∀ q' ∈ ((insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_23 : (23 : ℕ) ∉ ((insert 29 (insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_23 : D2InvAtPrime (86 : ℤ) 23 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_29 : ∀ q' ∈ ((insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_29 : (29 : ℕ) ∉ ((insert 31 (insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_29 : D2InvAtPrime (86 : ℤ) 29 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_31 : ∀ q' ∈ ((insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_31 : (31 : ℕ) ∉ ((insert 37 (insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_31 : D2InvAtPrime (86 : ℤ) 31 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_37 : ∀ q' ∈ ((insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_37 : (37 : ℕ) ∉ ((insert 41 (insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_37 : D2InvAtPrime (86 : ℤ) 37 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_41 : ∀ q' ∈ ((insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_41 : (41 : ℕ) ∉ ((insert 47 (insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_41 : D2InvAtPrime (86 : ℤ) 41 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_47 : ∀ q' ∈ ((insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_47 : (47 : ℕ) ∉ ((insert 53 (insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_47 : D2InvAtPrime (86 : ℤ) 47 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_53 : ∀ q' ∈ ((insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_53 : (53 : ℕ) ∉ ((insert 59 (insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_53 : D2InvAtPrime (86 : ℤ) 53 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_59 : ∀ q' ∈ ((insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_59 : (59 : ℕ) ∉ ((insert 61 (insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))))) : Finset ℕ) := by decide
  have hD2317_eightysix_59 : D2InvAtPrime (86 : ℤ) 59 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_61 : ∀ q' ∈ ((insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_61 : (61 : ℕ) ∉ ((insert 67 (insert 71 (insert 73 (insert 79 (insert 83 ({2, 43})))))) : Finset ℕ) := by decide
  have hD2317_eightysix_61 : D2InvAtPrime (86 : ℤ) 61 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_67 : ∀ q' ∈ ((insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_67 : (67 : ℕ) ∉ ((insert 71 (insert 73 (insert 79 (insert 83 ({2, 43}))))) : Finset ℕ) := by decide
  have hD2317_eightysix_67 : D2InvAtPrime (86 : ℤ) 67 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_71 : ∀ q' ∈ ((insert 73 (insert 79 (insert 83 ({2, 43})))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_71 : (71 : ℕ) ∉ ((insert 73 (insert 79 (insert 83 ({2, 43})))) : Finset ℕ) := by decide
  have hD2317_eightysix_71 : D2InvAtPrime (86 : ℤ) 71 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_73 : ∀ q' ∈ ((insert 79 (insert 83 ({2, 43}))) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_73 : (73 : ℕ) ∉ ((insert 79 (insert 83 ({2, 43}))) : Finset ℕ) := by decide
  have hD2317_eightysix_73 : D2InvAtPrime (86 : ℤ) 73 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_79 : ∀ q' ∈ ((insert 83 ({2, 43})) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl | rfl <;> norm_num
  have hnm317_eightysix_79 : (79 : ℕ) ∉ ((insert 83 ({2, 43})) : Finset ℕ) := by decide
  have hD2317_eightysix_79 : D2InvAtPrime (86 : ℤ) 79 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP317_eightysix_83 : ∀ q' ∈ (({2, 43}) : Finset ℕ), q'.Prime := by
    intro q' hq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl <;> norm_num
  have hnm317_eightysix_83 : (83 : ℕ) ∉ (({2, 43}) : Finset ℕ) := by decide
  have hD2317_eightysix_83 : D2InvAtPrime (86 : ℤ) 83 :=
    d2InvAtPrime_of_not_dvd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [primeSetUpTo_neg_eightysix_eq, deltaSumOver_insert_prime (by norm_num : Nat.Prime 3) (by norm_num) hnm317_eightysix_3 hP317_eightysix_3 hD2317_eightysix_3, deltaSumOver_insert_prime (by norm_num : Nat.Prime 5) (by norm_num) hnm317_eightysix_5 hP317_eightysix_5 hD2317_eightysix_5, deltaSumOver_insert_prime (by norm_num : Nat.Prime 7) (by norm_num) hnm317_eightysix_7 hP317_eightysix_7 hD2317_eightysix_7, deltaSumOver_insert_prime (by norm_num : Nat.Prime 11) (by norm_num) hnm317_eightysix_11 hP317_eightysix_11 hD2317_eightysix_11, deltaSumOver_insert_prime (by norm_num : Nat.Prime 13) (by norm_num) hnm317_eightysix_13 hP317_eightysix_13 hD2317_eightysix_13, deltaSumOver_insert_prime (by norm_num : Nat.Prime 17) (by norm_num) hnm317_eightysix_17 hP317_eightysix_17 hD2317_eightysix_17, deltaSumOver_insert_prime (by norm_num : Nat.Prime 19) (by norm_num) hnm317_eightysix_19 hP317_eightysix_19 hD2317_eightysix_19, deltaSumOver_insert_prime (by norm_num : Nat.Prime 23) (by norm_num) hnm317_eightysix_23 hP317_eightysix_23 hD2317_eightysix_23, deltaSumOver_insert_prime (by norm_num : Nat.Prime 29) (by norm_num) hnm317_eightysix_29 hP317_eightysix_29 hD2317_eightysix_29, deltaSumOver_insert_prime (by norm_num : Nat.Prime 31) (by norm_num) hnm317_eightysix_31 hP317_eightysix_31 hD2317_eightysix_31, deltaSumOver_insert_prime (by norm_num : Nat.Prime 37) (by norm_num) hnm317_eightysix_37 hP317_eightysix_37 hD2317_eightysix_37, deltaSumOver_insert_prime (by norm_num : Nat.Prime 41) (by norm_num) hnm317_eightysix_41 hP317_eightysix_41 hD2317_eightysix_41, deltaSumOver_insert_prime (by norm_num : Nat.Prime 47) (by norm_num) hnm317_eightysix_47 hP317_eightysix_47 hD2317_eightysix_47, deltaSumOver_insert_prime (by norm_num : Nat.Prime 53) (by norm_num) hnm317_eightysix_53 hP317_eightysix_53 hD2317_eightysix_53, deltaSumOver_insert_prime (by norm_num : Nat.Prime 59) (by norm_num) hnm317_eightysix_59 hP317_eightysix_59 hD2317_eightysix_59, deltaSumOver_insert_prime (by norm_num : Nat.Prime 61) (by norm_num) hnm317_eightysix_61 hP317_eightysix_61 hD2317_eightysix_61, deltaSumOver_insert_prime (by norm_num : Nat.Prime 67) (by norm_num) hnm317_eightysix_67 hP317_eightysix_67 hD2317_eightysix_67, deltaSumOver_insert_prime (by norm_num : Nat.Prime 71) (by norm_num) hnm317_eightysix_71 hP317_eightysix_71 hD2317_eightysix_71, deltaSumOver_insert_prime (by norm_num : Nat.Prime 73) (by norm_num) hnm317_eightysix_73 hP317_eightysix_73 hD2317_eightysix_73, deltaSumOver_insert_prime (by norm_num : Nat.Prime 79) (by norm_num) hnm317_eightysix_79 hP317_eightysix_79 hD2317_eightysix_79, deltaSumOver_insert_prime (by norm_num : Nat.Prime 83) (by norm_num) hnm317_eightysix_83 hP317_eightysix_83 hD2317_eightysix_83, deltaSumOver_eightysix317_2_43]
  norm_num [localFactor]
/-- **Finite base check discharged at `k = 86`** (`yB = 86`, the base sum
`549460018593659492165944312451835412850591096565662937997221007477721357863 / 2970265733972815102419632079754943964100350987435193664597868082416844800000`
is positive). -/
theorem deltaBasePosFour_eightysix : DeltaBasePosFour (86 : ℤ) := by
  refine ⟨86, by norm_num, ?_⟩
  rw [deltaSumOver_eightysix317_primeSetUpTo_86]
  norm_num

theorem sectorSplitHypFour_eightysix : SectorSplitHypFour (86 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num)
    hrAll_eightysix317 deltaBasePosFour_eightysix

end ProofGen.Erdos479
