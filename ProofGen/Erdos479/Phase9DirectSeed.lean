module

public import ProofGen.Erdos479.Phase9ReciprocalOrders
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 479: Phase 9 — Direct-Seed Witnesses, `T_k`-Orbits & Residue Pinning

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 9 Track C direct-seed results:

1. **New Gap-Case Multiplicity Witnesses (`K_remaining`):**
   - `gap_nine_witnesses`: `7 ∈ A 9 ∧ 2228071 ∈ A 9 ∧ 16888457 ∈ A 9`
     (`17 * 131063` and `239 * 70663`), resolving `k = 9` (`2 - 9 = -7`) beyond its sole
     witness `7 ≤ 500,000`.
   - `gap_twenty_seven_second_witness`: `5 ∈ A 27 ∧ 174934013 ∈ A 27 ∧ 5 ≠ 174934013`
     (`11213 * 15601`), resolving `k = 27` (`2 - 27 = -5^2`) beyond `5 ≤ 500,000`.
   - `gap_neg_twenty_nine_second_witness`: `31 ∈ A (-29) ∧ 1502261 ∈ A (-29) ∧ 31 ≠ 1502261`
     (`47 * 31963`), resolving `k = -29` (`2 - (-29) = 31`) beyond `31 ≤ 500,000`.
   - `even_six_anchored_witness` (`6611474 = 2 * 211 * 15667 ∈ A 6`) and
     `reported_witnesses_verified` (`16666 ∈ A 10`, `167716 ∈ A 12`, `125714 ∈ A 12`).
2. **Generalized `T_k`-Orbit Criterion & `k = -6` Refutation:**
   - `generalized_tk_mem_iff`: exact `m = 2^a * m_odd = 2^n - k ∈ A k` characterization.
   - `k_neg_six_tk_1030_not_mem`: `2, 10, 1030 ∈ A (-6)` yet `2^1030 + 6 ∉ A (-6)`
     (disproving the `k = -6` `T_k`-orbit extension via `p = 103`).
3. **Pre-Seed Cofactor Residue-Pinning Obstruction:**
   - `preseed_cofactor_residue_pinning`: proves `orderOf ((2 : ZMod (oddPart M)) ^ M) =
     outsideOrderIndex M` and that any `M * p^e ∈ A k` pins `p^e` to a unique residue class
     modulo `outsideOrderIndex M`, blocking non-reciprocal CRT and `r`-prime bypasses.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Verified Gap-Case Witnesses & Reported Witnesses -/

/-- **Gap Case `k = 9` Second & Third Witnesses:**
`2228071 = 17 * 131063 ∈ A 9` and `16888457 = 239 * 70663 ∈ A 9`, upgrading `k = 9`
(`|2 - 9| = 7`) beyond its sole witness `7 ≤ 500,000`. -/
theorem gap_nine_witnesses :
    7 ∈ A 9 ∧ 2228071 ∈ A 9 ∧ 16888457 ∈ A 9 := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
  · have hp : Nat.Prime 17 := by norm_num
    have hq : Nat.Prime 131063 := by norm_num
    have hne : (17 : ℕ) ≠ 131063 := by decide
    have hqdvd : ((131063 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 17 - 9 := by
      have p8 : (2 : ZMod 131063) ^ 8 = 256 := by clear * -; decide
      have p16 : (2 : ZMod 131063) ^ 16 = 65536 := by
        rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
      have hpow : (2 : ZMod 131063) ^ 17 = 9 := by
        rw [show (17 : ℕ) = 16 + 1 by norm_num, pow_add, p16]; clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      simpa [sub_eq_zero] using hpow
    have hpdvd : ((17 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 131063 - 9 := by
      have p8 : (2 : ZMod 17) ^ 8 = 1 := by clear * -; decide
      have hpow : (2 : ZMod 17) ^ 131063 = 9 := by
        rw [show (131063 : ℕ) = 8 * 16382 + 7 by norm_num, pow_add, pow_mul, p8,
          one_pow, one_mul]
        clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      simpa [sub_eq_zero] using hpow
    simpa [show 17 * 131063 = 2228071 by norm_num] using
      trackF_pair_mem_A hp hq hne hqdvd hpdvd
  · have hp : Nat.Prime 239 := by norm_num
    have hq : Nat.Prime 70663 := by norm_num
    have hne : (239 : ℕ) ≠ 70663 := by decide
    have hqdvd : ((70663 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 239 - 9 := by
      have p8 : (2 : ZMod 70663) ^ 8 = 256 := by clear * -; decide
      have p16 : (2 : ZMod 70663) ^ 16 = 65536 := by
        rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
      have p32 : (2 : ZMod 70663) ^ 32 = 70156 := by
        rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; clear * -; decide
      have p64 : (2 : ZMod 70663) ^ 64 = 45060 := by
        rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; clear * -; decide
      have p128 : (2 : ZMod 70663) ^ 128 = 43621 := by
        rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; clear * -; decide
      have hpow : (2 : ZMod 70663) ^ 239 = 9 := by
        rw [show (239 : ℕ) = 128 + (64 + (32 + (8 + (4 + (2 + 1))))) by norm_num,
          pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, p128, p64, p32, p8]
        clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      simpa [sub_eq_zero] using hpow
    have hpdvd : ((239 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 70663 - 9 := by
      have p8 : (2 : ZMod 239) ^ 8 = 17 := by clear * -; decide
      have p16 : (2 : ZMod 239) ^ 16 = 50 := by
        rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
      have p32 : (2 : ZMod 239) ^ 32 = 110 := by
        rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; clear * -; decide
      have p64 : (2 : ZMod 239) ^ 64 = 150 := by
        rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; clear * -; decide
      have p128 : (2 : ZMod 239) ^ 128 = 34 := by
        rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; clear * -; decide
      have p256 : (2 : ZMod 239) ^ 256 = 200 := by
        rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, p128]; clear * -; decide
      have p512 : (2 : ZMod 239) ^ 512 = 87 := by
        rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, p256]; clear * -; decide
      have p1024 : (2 : ZMod 239) ^ 1024 = 160 := by
        rw [show (1024 : ℕ) = 512 * 2 by norm_num, pow_mul, p512]; clear * -; decide
      have p2048 : (2 : ZMod 239) ^ 2048 = 27 := by
        rw [show (2048 : ℕ) = 1024 * 2 by norm_num, pow_mul, p1024]; clear * -; decide
      have p4096 : (2 : ZMod 239) ^ 4096 = 12 := by
        rw [show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul, p2048]; clear * -; decide
      have p8192 : (2 : ZMod 239) ^ 8192 = 144 := by
        rw [show (8192 : ℕ) = 4096 * 2 by norm_num, pow_mul, p4096]; clear * -; decide
      have p16384 : (2 : ZMod 239) ^ 16384 = 182 := by
        rw [show (16384 : ℕ) = 8192 * 2 by norm_num, pow_mul, p8192]; clear * -; decide
      have p32768 : (2 : ZMod 239) ^ 32768 = 142 := by
        rw [show (32768 : ℕ) = 16384 * 2 by norm_num, pow_mul, p16384]; clear * -; decide
      have p65536 : (2 : ZMod 239) ^ 65536 = 88 := by
        rw [show (65536 : ℕ) = 32768 * 2 by norm_num, pow_mul, p32768]; clear * -; decide
      have hpow : (2 : ZMod 239) ^ 70663 = 9 := by
        rw [show (70663 : ℕ) = 65536 + (4096 + (1024 + (4 + (2 + 1)))) by norm_num,
          pow_add, pow_add, pow_add, pow_add, pow_add, p65536, p4096, p1024]
        clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      simpa [sub_eq_zero] using hpow
    simpa [show 239 * 70663 = 16888457 by norm_num] using
      trackF_pair_mem_A hp hq hne hqdvd hpdvd

/-- **Gap Case `k = 27` Second Witness:**
`174934013 = 11213 * 15601 ∈ A 27`, upgrading `k = 27` (`|2 - 27| = 5^2`) beyond `5 ≤ 500,000`. -/
theorem gap_twenty_seven_second_witness :
    5 ∈ A 27 ∧ 174934013 ∈ A 27 ∧ (5 : ℕ) ≠ 174934013 := by
  refine ⟨⟨by decide, by decide⟩, ?_, by decide⟩
  have hp : Nat.Prime 11213 := by norm_num
  have hq : Nat.Prime 15601 := by norm_num
  have hne : (11213 : ℕ) ≠ 15601 := by decide
  have hqdvd : ((15601 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 11213 - 27 := by
    have p8 : (2 : ZMod 15601) ^ 8 = 256 := by clear * -; decide
    have p16 : (2 : ZMod 15601) ^ 16 = 3132 := by
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
    have p32 : (2 : ZMod 15601) ^ 32 = 11996 := by
      rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; clear * -; decide
    have p64 : (2 : ZMod 15601) ^ 64 = 392 := by
      rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; clear * -; decide
    have p128 : (2 : ZMod 15601) ^ 128 = 13255 := by
      rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; clear * -; decide
    have p256 : (2 : ZMod 15601) ^ 256 = 12164 := by
      rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, p128]; clear * -; decide
    have p512 : (2 : ZMod 15601) ^ 512 = 3012 := by
      rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, p256]; clear * -; decide
    have p1024 : (2 : ZMod 15601) ^ 1024 = 7963 := by
      rw [show (1024 : ℕ) = 512 * 2 by norm_num, pow_mul, p512]; clear * -; decide
    have p2048 : (2 : ZMod 15601) ^ 2048 = 6905 := by
      rw [show (2048 : ℕ) = 1024 * 2 by norm_num, pow_mul, p1024]; clear * -; decide
    have p4096 : (2 : ZMod 15601) ^ 4096 = 2369 := by
      rw [show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul, p2048]; clear * -; decide
    have p8192 : (2 : ZMod 15601) ^ 8192 = 11402 := by
      rw [show (8192 : ℕ) = 4096 * 2 by norm_num, pow_mul, p4096]; clear * -; decide
    have hpow : (2 : ZMod 15601) ^ 11213 = 27 := by
      rw [show (11213 : ℕ) = 8192 + (2048 + (512 + (256 + (128 + (64 + (8 + (4 + 1)))))))
        by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
        p8192, p2048, p512, p256, p128, p64, p8]
      clear * -; decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hpow
  have hpdvd : ((11213 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 15601 - 27 := by
    have p8 : (2 : ZMod 11213) ^ 8 = 256 := by clear * -; decide
    have p16 : (2 : ZMod 11213) ^ 16 = 9471 := by
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
    have p32 : (2 : ZMod 11213) ^ 32 = 7054 := by
      rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; clear * -; decide
    have p64 : (2 : ZMod 11213) ^ 64 = 6835 := by
      rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; clear * -; decide
    have p128 : (2 : ZMod 11213) ^ 128 = 3867 := by
      rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; clear * -; decide
    have p256 : (2 : ZMod 11213) ^ 256 = 6760 := by
      rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, p128]; clear * -; decide
    have p512 : (2 : ZMod 11213) ^ 512 = 4625 := by
      rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, p256]; clear * -; decide
    have p1024 : (2 : ZMod 11213) ^ 1024 = 7434 := by
      rw [show (1024 : ℕ) = 512 * 2 by norm_num, pow_mul, p512]; clear * -; decide
    have p2048 : (2 : ZMod 11213) ^ 2048 = 6692 := by
      rw [show (2048 : ℕ) = 1024 * 2 by norm_num, pow_mul, p1024]; clear * -; decide
    have p4096 : (2 : ZMod 11213) ^ 4096 = 9355 := by
      rw [show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul, p2048]; clear * -; decide
    have p8192 : (2 : ZMod 11213) ^ 8192 = 9773 := by
      rw [show (8192 : ℕ) = 4096 * 2 by norm_num, pow_mul, p4096]; clear * -; decide
    have hpow : (2 : ZMod 11213) ^ 15601 = 27 := by
      rw [show (15601 : ℕ) = 8192 + (4096 + (2048 + (1024 + (128 + (64 + (32 + (16 + 1)))))))
        by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
        p8192, p4096, p2048, p1024, p128, p64, p32, p16]
      clear * -; decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hpow
  simpa [show 11213 * 15601 = 174934013 by norm_num] using
    trackF_pair_mem_A hp hq hne hqdvd hpdvd

/-- **Gap Case `k = -29` Second Witness:**
`1502261 = 47 * 31963 ∈ A (-29)`, upgrading `k = -29` (`|2 - (-29)| = 31`) beyond `31 ≤ 500,000`. -/
theorem gap_neg_twenty_nine_second_witness :
    31 ∈ A (-29) ∧ 1502261 ∈ A (-29) ∧ (31 : ℕ) ≠ 1502261 := by
  refine ⟨⟨by decide, by decide⟩, ?_, by decide⟩
  have hp : Nat.Prime 47 := by norm_num
  have hq : Nat.Prime 31963 := by norm_num
  have hne : (47 : ℕ) ≠ 31963 := by decide
  have hqdvd : ((31963 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 47 - (-29) := by
    have p8 : (2 : ZMod 31963) ^ 8 = 256 := by clear * -; decide
    have p16 : (2 : ZMod 31963) ^ 16 = 1610 := by
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
    have p32 : (2 : ZMod 31963) ^ 32 = 3097 := by
      rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; clear * -; decide
    have hpow : (2 : ZMod 31963) ^ 47 = ((-29 : ℤ) : ZMod 31963) := by
      rw [show (47 : ℕ) = 32 + (8 + (4 + (2 + 1))) by norm_num,
        pow_add, pow_add, pow_add, pow_add, p32, p8]
      clear * -; decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    push_cast at hpow ⊢
    rw [hpow, sub_self]
  have hpdvd : ((47 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 31963 - (-29) := by
    have p8 : (2 : ZMod 47) ^ 8 = 21 := by clear * -; decide
    have p16 : (2 : ZMod 47) ^ 16 = 18 := by
      have hexp : (16 : ℕ) = 8 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p8]
      clear * -; decide
    have p32 : (2 : ZMod 47) ^ 32 = 42 := by
      have hexp : (32 : ℕ) = 16 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p16]
      clear * -; decide
    have p64 : (2 : ZMod 47) ^ 64 = 25 := by
      have hexp : (64 : ℕ) = 32 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p32]
      clear * -; decide
    have p128 : (2 : ZMod 47) ^ 128 = 14 := by
      have hexp : (128 : ℕ) = 64 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p64]
      clear * -; decide
    have p256 : (2 : ZMod 47) ^ 256 = 8 := by
      have hexp : (256 : ℕ) = 128 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p128]
      clear * -; decide
    have p512 : (2 : ZMod 47) ^ 512 = 17 := by
      have hexp : (512 : ℕ) = 256 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p256]
      clear * -; decide
    have p1024 : (2 : ZMod 47) ^ 1024 = 7 := by
      have hexp : (1024 : ℕ) = 512 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p512]
      clear * -; decide
    have p2048 : (2 : ZMod 47) ^ 2048 = 2 := by
      have hexp : (2048 : ℕ) = 1024 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p1024]
      clear * -; decide
    have p4096 : (2 : ZMod 47) ^ 4096 = 4 := by
      have hexp : (4096 : ℕ) = 2048 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p2048]
      clear * -; decide
    have p8192 : (2 : ZMod 47) ^ 8192 = 16 := by
      have hexp : (8192 : ℕ) = 4096 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p4096]
      clear * -; decide
    have p16384 : (2 : ZMod 47) ^ 16384 = 21 := by
      have hexp : (16384 : ℕ) = 8192 * 2 := by norm_num
      conv_lhs => rw [hexp, pow_mul, p8192]
      clear * -; decide
    have hpow : (2 : ZMod 47) ^ 31963 = ((-29 : ℤ) : ZMod 47) := by
      rw [show (31963 : ℕ) = 16384 + (8192 + (4096 + (2048 + (1024 + (128 + (64 + (16 + (8 + (2 + 1)))))))))
        by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
        p16384, p8192, p4096, p2048, p1024, p128, p64, p16, p8]
      clear * -; decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    push_cast at hpow ⊢
    rw [hpow, sub_self]
  simpa [show 47 * 31963 = 1502261 by norm_num] using
    trackF_pair_mem_A hp hq hne hqdvd hpdvd

/-- **Even Candidate `k = 6` Anchored Witness:**
`6611474 = 2 * 211 * 15667 ∈ A 6`, realized by the anchored reciprocal pair `(211, 15667)`. -/
theorem even_six_anchored_witness :
    2 ∈ A 6 ∧ 6611474 ∈ A 6 := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  have hp : Nat.Prime 211 := by norm_num
  have hq : Nat.Prime 15667 := by norm_num
  have hne : (211 : ℕ) ≠ 15667 := by decide
  have hpdvd : ((211 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 15667) - 6 := by
    have p8 : (2 : ZMod 211) ^ 8 = 45 := by clear * -; decide
    have p16 : (2 : ZMod 211) ^ 16 = 126 := by
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
    have p32 : (2 : ZMod 211) ^ 32 = 51 := by
      rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; clear * -; decide
    have p64 : (2 : ZMod 211) ^ 64 = 69 := by
      rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; clear * -; decide
    have p128 : (2 : ZMod 211) ^ 128 = 119 := by
      rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; clear * -; decide
    have p256 : (2 : ZMod 211) ^ 256 = 24 := by
      rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, p128]; clear * -; decide
    have p512 : (2 : ZMod 211) ^ 512 = 154 := by
      rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, p256]; clear * -; decide
    have p1024 : (2 : ZMod 211) ^ 1024 = 84 := by
      rw [show (1024 : ℕ) = 512 * 2 by norm_num, pow_mul, p512]; clear * -; decide
    have p2048 : (2 : ZMod 211) ^ 2048 = 93 := by
      rw [show (2048 : ℕ) = 1024 * 2 by norm_num, pow_mul, p1024]; clear * -; decide
    have p4096 : (2 : ZMod 211) ^ 4096 = 209 := by
      rw [show (4096 : ℕ) = 2048 * 2 by norm_num, pow_mul, p2048]; clear * -; decide
    have p8192 : (2 : ZMod 211) ^ 8192 = 4 := by
      rw [show (8192 : ℕ) = 4096 * 2 by norm_num, pow_mul, p4096]; clear * -; decide
    have p16384 : (2 : ZMod 211) ^ 16384 = 16 := by
      rw [show (16384 : ℕ) = 8192 * 2 by norm_num, pow_mul, p8192]; clear * -; decide
    have hpow : (2 : ZMod 211) ^ (2 * 15667) = 6 := by
      rw [show (2 * 15667 : ℕ) = 16384 + (8192 + (4096 + (2048 + (512 + (64 + (32 + (4 + 2)))))))
        by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
        p16384, p8192, p4096, p2048, p512, p64, p32]
      clear * -; decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hpow
  have hqdvd : ((15667 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 211) - 6 := by
    have p8 : (2 : ZMod 15667) ^ 8 = 256 := by clear * -; decide
    have p16 : (2 : ZMod 15667) ^ 16 = 2868 := by
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
    have p32 : (2 : ZMod 15667) ^ 32 = 249 := by
      rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; clear * -; decide
    have p64 : (2 : ZMod 15667) ^ 64 = 15000 := by
      rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; clear * -; decide
    have p128 : (2 : ZMod 15667) ^ 128 = 6213 := by
      rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; clear * -; decide
    have p256 : (2 : ZMod 15667) ^ 256 = 13548 := by
      rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, p128]; clear * -; decide
    have hpow : (2 : ZMod 15667) ^ (2 * 211) = 6 := by
      rw [show (2 * 211 : ℕ) = 256 + (128 + (32 + (4 + 2))) by norm_num,
        pow_add, pow_add, pow_add, pow_add, p256, p128, p32]
      clear * -; decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hpow
  simpa [show 2 * 211 * 15667 = 6611474 by norm_num] using
    reciprocalTwo_mem_A (by decide) hp hq hne (by decide) (by decide) hpdvd hqdvd

/-- Independent verification of reported witnesses `16666 ∈ A 10` (`2 * 13 * 641`),
`167716 ∈ A 12` (`4 * 23 * 1823`), and `125714 ∈ A 12` (`2 * 239 * 263`). -/
theorem reported_witnesses_verified :
    16666 ∈ A 10 ∧ 167716 ∈ A 12 ∧ 125714 ∈ A 12 := by
  refine ⟨?_, ?_, ?_⟩
  · have hp : Nat.Prime 13 := by norm_num
    have hq : Nat.Prime 641 := by norm_num
    have hpdvd : ((13 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 641) - 10 := by
      have p8 : (2 : ZMod 13) ^ 8 = 9 := by clear * -; decide
      have p16 : (2 : ZMod 13) ^ 16 = 3 := by
        rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
      have p12 : (2 : ZMod 13) ^ 12 = 1 := by clear * -; decide
      have hpow : (2 : ZMod 13) ^ (2 * 641) = 10 := by
        rw [show (2 * 641 : ℕ) = 12 * 106 + 10 by norm_num, pow_add, pow_mul, p12,
          one_pow, one_mul]
        clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      simpa [sub_eq_zero] using hpow
    have hqdvd : ((641 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 13) - 10 := by
      have p8 : (2 : ZMod 641) ^ 8 = 256 := by clear * -; decide
      have p16 : (2 : ZMod 641) ^ 16 = 154 := by
        rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
      have hpow : (2 : ZMod 641) ^ (2 * 13) = 10 := by
        rw [show (2 * 13 : ℕ) = 16 + (8 + 2) by norm_num, pow_add, pow_add, p16, p8]
        clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      simpa [sub_eq_zero] using hpow
    simpa [show 2 * 13 * 641 = 16666 by norm_num] using
      reciprocalTwo_mem_A (by decide) hp hq (by decide) (by decide) (by decide) hpdvd hqdvd
  · -- 167716 = 4 * 23 * 1823 ∈ A 12
    have h4 : (4 : ℤ) ∣ (2 : ℤ) ^ 167716 - 12 := by
      have hpow : (4 : ℤ) ∣ (2 : ℤ) ^ 167716 := by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
        exact pow_dvd_pow 2 (by decide)
      exact dvd_sub hpow (by decide)
    have h23 : ((23 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 167716 - 12 := by
      have p11 : (2 : ZMod 23) ^ 11 = 1 := by clear * -; decide
      have p22 : (2 : ZMod 23) ^ 22 = 1 := by
        rw [show (22 : ℕ) = 11 * 2 by norm_num, pow_mul, p11, one_pow]
      have hpow : (2 : ZMod 23) ^ 167716 = 12 := by
        rw [show (167716 : ℕ) = 22 * 7623 + 10 by norm_num, pow_add, pow_mul, p22,
          one_pow, one_mul]
        clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      simpa [sub_eq_zero] using hpow
    have h1823 : ((1823 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 167716 - 12 := by
      have h92 : (2 : ZMod 1823) ^ 92 = 12 := by
        have p8 : (2 : ZMod 1823) ^ 8 = 256 := by clear * -; decide
        have p16 : (2 : ZMod 1823) ^ 16 = 1731 := by
          have hexp : (16 : ℕ) = 8 * 2 := by norm_num
          conv_lhs => rw [hexp, pow_mul, p8]
          clear * -; decide
        have p32 : (2 : ZMod 1823) ^ 32 = 1172 := by
          have hexp : (32 : ℕ) = 16 * 2 := by norm_num
          conv_lhs => rw [hexp, pow_mul, p16]
          clear * -; decide
        have p64 : (2 : ZMod 1823) ^ 64 = 865 := by
          have hexp : (64 : ℕ) = 32 * 2 := by norm_num
          conv_lhs => rw [hexp, pow_mul, p32]
          clear * -; decide
        rw [show (92 : ℕ) = 64 + (16 + (8 + 4)) by norm_num, pow_add, pow_add, pow_add,
          p64, p16, p8]
        clear * -; decide
      have hpow : (2 : ZMod 1823) ^ 167716 = 12 := by
        haveI : Fact (Nat.Prime 1823) := ⟨by norm_num⟩
        rw [show (167716 : ℕ) = 92 * 1823 by norm_num, pow_mul, h92, ZMod.pow_card]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      simpa [sub_eq_zero] using hpow
    have h4_23 : ((4 * 23 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 167716 - 12 := by
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr (by decide : Nat.Coprime 4 23)).mul_dvd h4 h23
    have hall : ((167716 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 167716 - 12 := by
      rw [show (167716 : ℕ) = (4 * 23) * 1823 by norm_num, Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr (by decide : Nat.Coprime (4 * 23) 1823)).mul_dvd
        h4_23 h1823
    exact ⟨by decide, hall⟩
  · -- 125714 = 2 * 239 * 263 ∈ A 12
    have hp : Nat.Prime 239 := by norm_num
    have hq : Nat.Prime 263 := by norm_num
    have hpdvd : ((239 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 263) - 12 := by
      have p8 : (2 : ZMod 239) ^ 8 = 17 := by clear * -; decide
      have p16 : (2 : ZMod 239) ^ 16 = 50 := by
        rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; clear * -; decide
      have p32 : (2 : ZMod 239) ^ 32 = 110 := by
        rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; clear * -; decide
      have p64 : (2 : ZMod 239) ^ 64 = 150 := by
        rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; clear * -; decide
      have p128 : (2 : ZMod 239) ^ 128 = 34 := by
        rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; clear * -; decide
      have p256 : (2 : ZMod 239) ^ 256 = 200 := by
        rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, p128]; clear * -; decide
      have p512 : (2 : ZMod 239) ^ 512 = 87 := by
        rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, p256]; clear * -; decide
      have hpow : (2 : ZMod 239) ^ (2 * 263) = 12 := by
        rw [show (2 * 263 : ℕ) = 512 + (8 + (4 + 2)) by norm_num,
          pow_add, pow_add, pow_add, p512, p8]
        clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      simpa [sub_eq_zero] using hpow
    have hqdvd : ((263 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 239) - 12 := by
      have p8 : (2 : ZMod 263) ^ 8 = 256 := by clear * -; decide
      have p16 : (2 : ZMod 263) ^ 16 = 49 := by
        have hexp : (16 : ℕ) = 8 * 2 := by norm_num
        conv_lhs => rw [hexp, pow_mul, p8]
        clear * -; decide
      have p32 : (2 : ZMod 263) ^ 32 = 34 := by
        have hexp : (32 : ℕ) = 16 * 2 := by norm_num
        conv_lhs => rw [hexp, pow_mul, p16]
        clear * -; decide
      have p64 : (2 : ZMod 263) ^ 64 = 104 := by
        have hexp : (64 : ℕ) = 32 * 2 := by norm_num
        conv_lhs => rw [hexp, pow_mul, p32]
        clear * -; decide
      have p128 : (2 : ZMod 263) ^ 128 = 33 := by
        have hexp : (128 : ℕ) = 64 * 2 := by norm_num
        conv_lhs => rw [hexp, pow_mul, p64]
        clear * -; decide
      have p256 : (2 : ZMod 263) ^ 256 = 37 := by
        have hexp : (256 : ℕ) = 128 * 2 := by norm_num
        conv_lhs => rw [hexp, pow_mul, p128]
        clear * -; decide
      have hpow : (2 : ZMod 263) ^ (2 * 239) = 12 := by
        rw [show (2 * 239 : ℕ) = 256 + (128 + (64 + (16 + (8 + (4 + 2))))) by norm_num,
          pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, p256, p128, p64, p16, p8]
        clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      simpa [sub_eq_zero] using hpow
    simpa [show 2 * 239 * 263 = 125714 by norm_num] using
      reciprocalTwo_mem_A (by decide) hp hq (by decide) (by decide) (by decide) hpdvd hqdvd

/-! ## 2. Generalized `T_k`-Orbit Criterion & `k = -6` Refutation -/

/-- Generalized `T_k(n) = 2^n - k` membership criterion (covering even and odd `m`):
if `m = 2^a * m_odd` (`Odd m_odd`, `0 < m_odd`) satisfies `(m : ℤ) = 2^n - k` and `n ≤ m`,
then `m ∈ A k ↔ ((2^a : ℤ) ∣ k) ∧ (2 : ZMod m_odd) ^ (m - n) = 1`. -/
theorem generalized_tk_mem_iff {k : ℤ} {n a m_odd : ℕ} (hm_odd : Odd m_odd)
    (hm_pos : 0 < m_odd) (hmn : n ≤ 2 ^ a * m_odd)
    (heq : ((2 ^ a * m_odd : ℕ) : ℤ) = (2 : ℤ) ^ n - k) :
    2 ^ a * m_odd ∈ A k ↔ ((2 ^ a : ℤ) ∣ k) ∧ (2 : ZMod m_odd) ^ (2 ^ a * m_odd - n) = 1 := by
  let m := 2 ^ a * m_odd
  have hm_ge1 : 0 < m := by positivity
  have ha_le_m : a ≤ m := by
    have h1 : a ≤ 2 ^ a := (Nat.lt_pow_self (by decide : 1 < 2)).le
    exact h1.trans (Nat.le_mul_of_pos_right _ hm_pos)
  have h2a_dvd_m : ((2 ^ a : ℤ) ∣ (2 : ℤ) ^ m) := by
    exact_mod_cast pow_dvd_pow 2 ha_le_m
  have hcop : Nat.Coprime (2 ^ a) m_odd := by
    refine Nat.Coprime.pow_left a ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by obtain ⟨u, hu⟩ := hm_odd; omega
  have hmod_m : ((2 : ℤ) ^ m - k) ≡ ((2 : ℤ) ^ m - (2 : ℤ) ^ n) [ZMOD (m_odd : ℤ)] := by
    have hm_dvd_diff : (m_odd : ℤ) ∣ (2 : ℤ) ^ n - k := by
      rw [← heq]
      push_cast
      exact dvd_mul_left _ _
    have hcong : (2 : ℤ) ^ n ≡ k [ZMOD (m_odd : ℤ)] := (Int.modEq_iff_dvd.mpr hm_dvd_diff).symm
    exact hcong.symm.sub_left ((2 : ℤ) ^ m)
  have : NeZero m_odd := ⟨hm_pos.ne'⟩
  have h2_unit : IsUnit (2 : ZMod m_odd) := by
    rw [show (2 : ZMod m_odd) = ((2 : ℕ) : ZMod m_odd) by rfl, ZMod.isUnit_iff_coprime]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by obtain ⟨u, hu⟩ := hm_odd; omega
  have hpow_split : (2 : ZMod m_odd) ^ m = (2 : ZMod m_odd) ^ n * (2 : ZMod m_odd) ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hmn]
  constructor
  · intro hmA
    have h2a_mem : (2 ^ a : ℤ) ∣ (2 : ℤ) ^ m - k := by
      have h1 : (2 : ℤ) ^ a ∣ (m : ℤ) := by
        have h1' : ((2 ^ a : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
        push_cast at h1'
        exact h1'
      exact h1.trans hmA.2
    have h2a_k : (2 : ℤ) ^ a ∣ k := by
      have hk_eq : k = (2 : ℤ) ^ m - ((2 : ℤ) ^ m - k) := by ring
      rw [hk_eq]
      exact dvd_sub h2a_dvd_m h2a_mem
    refine ⟨h2a_k, ?_⟩
    have hmo_mem : (m_odd : ℤ) ∣ (2 : ℤ) ^ m - k := by
      have h1 : (m_odd : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
      exact h1.trans hmA.2
    have hz : ((2 : ZMod m_odd) ^ m - (2 : ZMod m_odd) ^ n) = 0 := by
      have hdvd2 := hmod_m.dvd_iff.mp hmo_mem
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m_odd).2 hdvd2
      push_cast at h0
      exact h0
    rw [hpow_split, sub_eq_zero] at hz
    have h2n_unit : IsUnit ((2 : ZMod m_odd) ^ n) := h2_unit.pow n
    exact h2n_unit.mul_left_cancel (by simpa [mul_one] using hz)
  · rintro ⟨h2a_k, hpow1⟩
    refine ⟨hm_ge1, ?_⟩
    have h2a_mem : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ m - k := by
      push_cast
      exact dvd_sub h2a_dvd_m h2a_k
    have hmo_mem : (m_odd : ℤ) ∣ (2 : ℤ) ^ m - k := by
      have hz : ((2 : ZMod m_odd) ^ m - (2 : ZMod m_odd) ^ n) = 0 := by
        rw [hpow_split, hpow1, mul_one, sub_self]
      have hdvd2 : (m_odd : ℤ) ∣ (2 : ℤ) ^ m - (2 : ℤ) ^ n := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact hz
      exact hmod_m.dvd_iff.mpr hdvd2
    change ((2 ^ a * m_odd : ℕ) : ℤ) ∣ (2 : ℤ) ^ m - k
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd h2a_mem hmo_mem

/-- **Refutation of `k = -6` `T_k`-Orbit Extension (`2 → 10 → 1030 ∉ 2^1030 + 6`):**
`2, 10, 1030 ∈ A (-6)`, yet `2^1030 + 6 ∉ A (-6)` (obstructed at `p = 103 ∣ 1030`). -/
theorem k_neg_six_tk_1030_not_mem :
    2 ∈ A (-6) ∧ 10 ∈ A (-6) ∧ 1030 ∈ A (-6) ∧
      ((2 : ℤ) ^ 1030 + 6).toNat ∉ A (-6) := by
  have h1030 : 1030 ∈ A (-6) := by
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ 1030 - (-6) := by
      have hpow : (2 : ℤ) ∣ (2 : ℤ) ^ 1030 := dvd_pow_self 2 (by decide)
      exact dvd_sub hpow (by decide)
    have h5 : ((5 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 1030 - (-6) := by
      have h4 : (2 : ZMod 5) ^ 4 = 1 := by clear * -; decide
      have hpow : (2 : ZMod 5) ^ 1030 = (-6 : ℤ) := by
        rw [show (1030 : ℕ) = 4 * 257 + 2 by norm_num, pow_add, pow_mul, h4, one_pow, one_mul]
        clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      push_cast at hpow ⊢
      rw [hpow, sub_self]
    have h103 : ((103 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 1030 - (-6) := by
      have h51 : (2 : ZMod 103) ^ 51 = 1 := by clear * -; decide
      have hpow : (2 : ZMod 103) ^ 1030 = (-6 : ℤ) := by
        rw [show (1030 : ℕ) = 51 * 20 + 10 by norm_num, pow_add, pow_mul, h51, one_pow, one_mul]
        clear * -; decide
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
      push_cast at hpow ⊢
      rw [hpow, sub_self]
    have h10 : ((2 * 5 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 1030 - (-6) := by
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr (by decide : Nat.Coprime 2 5)).mul_dvd h2 h5
    have hall : ((1030 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 1030 - (-6) := by
      rw [show (1030 : ℕ) = (2 * 5) * 103 by norm_num, Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr (by decide : Nat.Coprime (2 * 5) 103)).mul_dvd h10 h103
    exact ⟨by decide, hall⟩
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, h1030, ?_⟩
  intro hmA
  let m : ℕ := ((2 : ℤ) ^ 1030 + 6).toNat
  have hnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ 1030 + 6 := by
    have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ 1030 := pow_nonneg (by norm_num) 1030
    omega
  have hm_eq : (m : ℤ) = (2 : ℤ) ^ 1030 + 6 := Int.toNat_of_nonneg hnonneg
  have h103_1030 : ((103 : ℕ) : ℤ) ∣ (1030 : ℕ) := by decide
  have h103_m : (103 : ℤ) ∣ (m : ℤ) := by
    rw [hm_eq]
    exact h103_1030.trans h1030.2
  have h103_mem : (103 : ℤ) ∣ (2 : ℤ) ^ m - (-6) := h103_m.trans hmA.2
  have hz : (2 : ZMod 103) ^ m = ((-6 : ℤ) : ZMod 103) := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 103).2 h103_mem
    rw [Int.cast_sub, Int.cast_pow] at h0
    exact sub_eq_zero.mp h0
  have h51_pow : (2 : ZMod 103) ^ 51 = 1 := by clear * -; decide
  have hm_mod51 : m % 51 = 19 := by
    have h2_8 : (2 : ZMod 51) ^ 8 = 1 := by clear * -; decide
    have hm_zmod : (m : ZMod 51) = 19 := by
      have hm_cast : ((m : ℤ) : ZMod 51) = (2 : ZMod 51) ^ 1030 + 6 := by
        rw [hm_eq, Int.cast_add, Int.cast_pow]
        rfl
      have hpow1030 : (2 : ZMod 51) ^ 1030 = 13 := by
        rw [show (1030 : ℕ) = 8 * 128 + 6 by norm_num, pow_add, pow_mul, h2_8, one_pow, one_mul]
        clear * -; decide
      rw [show (m : ZMod 51) = ((m : ℤ) : ZMod 51) by rfl, hm_cast, hpow1030]
      clear * -; decide
    rw [← ZMod.val_natCast (n := 51) m, hm_zmod]
    rfl
  have h2m_eq : (2 : ZMod 103) ^ m = 18 := by
    conv_lhs => rw [← Nat.div_add_mod m 51, hm_mod51, pow_add, pow_mul, h51_pow, one_pow, one_mul]
    clear * -; decide
  rw [h2m_eq] at hz
  revert hz; clear * -; decide

/-! ## 3. Pre-Seed Cofactor Residue-Pinning Obstruction -/

/-- **Pre-Seed Cofactor Residue-Pinning Obstruction (Track C):**
For any cofactor `M ≥ 1` and odd prime `p ∤ 2 * M`, `e ≥ 1`, if `M * p^e ∈ A k`, then:
1. `orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M`;
2. `p^e` is pinned to a **unique** residue class modulo `outsideOrderIndex M`
   (any `r` with `(2 : ZMod (oddPart M)) ^ (M * r) = k` forces `p^e ≡ r [MOD outsideOrderIndex M]`).
Combined with `finite_mem_A_mul_prime_pow_of_outsideOrderIndex_le`, this proves that non-reciprocal
CRT / `r`-prime bypasses cannot evade the unbounded prime-in-residue-class bottleneck. -/
theorem preseed_cofactor_residue_pinning {k : ℤ} {M p e : ℕ}
    (hM : 1 ≤ M) (hp : p.Prime) (hpM : ¬ p ∣ 2 * M) (he : 1 ≤ e) (hmem : M * p ^ e ∈ A k) :
    orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M ∧
      (∀ r : ℕ, (2 : ZMod (oddPart M)) ^ (M * r) = (k : ZMod (oddPart M)) →
        p ^ e ≡ r [MOD outsideOrderIndex M]) := by
  have hM_ne0 : M ≠ 0 := by omega
  have ho_pos : 0 < oddPart M := oddPart_pos hM
  have : NeZero (oddPart M) := ⟨ho_pos.ne'⟩
  have hcop2o : Nat.Coprime 2 (oddPart M) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_oddPart hM_ne0)
  have h2_unit : IsUnit (2 : ZMod (oddPart M)) := (ZMod.isUnit_iff_coprime 2 _).mpr hcop2o
  have h2M_unit : IsUnit ((2 : ZMod (oddPart M)) ^ M) := h2_unit.pow M
  have ho_dvd_pe : (oddPart M : ℤ) ∣ (2 : ℤ) ^ (M * p ^ e) - k := by
    have h1 : oddPart M ∣ M * p ^ e :=
      (Nat.div_dvd_of_dvd (Nat.ordProj_dvd M 2)).trans (dvd_mul_right M _)
    exact (Int.natCast_dvd_natCast.mpr h1).trans hmem.2
  have h2Mpe : ((2 : ZMod (oddPart M)) ^ M) ^ (p ^ e) = (k : ZMod (oddPart M)) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart M)).2 ho_dvd_pe
    push_cast at hz
    rw [← pow_mul]
    exact sub_eq_zero.mp hz
  have hord_k_eq : orderOf (k : ZMod (oddPart M)) =
      orderOf ((2 : ZMod (oddPart M)) ^ M) / Nat.gcd (orderOf ((2 : ZMod (oddPart M)) ^ M)) (p ^ e) := by
    rw [← h2Mpe]
    exact orderOf_pow' ((2 : ZMod (oddPart M)) ^ M) (pow_pos hp.pos e).ne'
  -- Wait: use preseed_cofactor_orderOf_k_dvd_outsideOrderIndex and orderOf_pow' directly!
  have h2X_dvd : oddPrimeOrderLcm M ∣ M * outsideOrderIndex M := by
    dsimp [outsideOrderIndex]
    have hg : Nat.gcd (oddPrimeOrderLcm M) M ∣ oddPrimeOrderLcm M := Nat.gcd_dvd_left _ _
    have hgM : Nat.gcd (oddPrimeOrderLcm M) M ∣ M := Nat.gcd_dvd_right _ _
    obtain ⟨u, hu⟩ := hgM
    calc oddPrimeOrderLcm M = Nat.gcd (oddPrimeOrderLcm M) M * outsideOrderIndex M := by
          dsimp [outsideOrderIndex]; exact (Nat.mul_div_cancel' hg).symm
      _ ∣ (u * Nat.gcd (oddPrimeOrderLcm M) M) * outsideOrderIndex M :=
          Nat.mul_dvd_mul_right (dvd_mul_left _ u) _
      _ = M * outsideOrderIndex M := by rw [← mul_comm (Nat.gcd _ M) u, ← hu]
  have ho_dvd_pow : (oddPart M : ℤ) ∣ (2 : ℤ) ^ (M * outsideOrderIndex M) - 1 := by
    have ho_pf : (oddPart M).primeFactors = oddPrimeSupport M := by
      ext q
      rw [mem_oddPrimeSupport, Nat.mem_primeFactors, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqo, _⟩
        exact ⟨⟨hq, hqo.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd M 2)), hM_ne0⟩,
          fun h => not_two_dvd_oddPart hM_ne0 (h ▸ hqo)⟩
      · rintro ⟨⟨hq, hqM, _⟩, hq2⟩
        have hcop2q : Nat.Coprime (2 ^ M.factorization 2) q :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
            hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm).pow_left _
        exact ⟨hq, hcop2q.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hqM),
          ho_pos.ne'⟩
    have ho_prod : oddPart M =
        ∏ q ∈ oddPrimeSupport M, q ^ (oddPart M).factorization q := by
      rw [← ho_pf]
      exact Nat.prod_primeFactors_pow_factorization ho_pos.ne'
    have hM_dvd_MX : M ∣ M * outsideOrderIndex M := dvd_mul_right _ _
    have hL_dvd_MX : oddPrimeOrderLcm M ∣ M * outsideOrderIndex M := h2X_dvd
    have hprod_dvd : ∀ P : Finset ℕ, (∀ q ∈ P, q ∈ oddPrimeSupport M) →
        ((∏ q ∈ P, q ^ (oddPart M).factorization q : ℕ) : ℤ) ∣
          (2 : ℤ) ^ (M * outsideOrderIndex M) - 1 := by
      intro P
      induction P using Finset.induction_on with
      | empty => intro _; simp
      | @insert q s hrs ih =>
        intro hall
        have hq_supp := hall q (Finset.mem_insert_self q s)
        have hq_pf := (mem_oddPrimeSupport.mp hq_supp).1
        have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
        have hq2 := (mem_oddPrimeSupport.mp hq_supp).2
        have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq_pf
        have hfac_eq : (oddPart M).factorization q = M.factorization q := by
          have hmul := two_pow_mul_oddPart (n := M)
          conv_rhs => rw [← hmul]
          rw [Nat.factorization_mul (by positivity) ho_pos.ne', Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization Nat.prime_two]
          simp [hq2]
        have hc_pos : 1 ≤ M.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq_pr hM_ne0 hqM
        have hqc_dvd_M : q ^ M.factorization q ∣ M := Nat.ordProj_dvd M q
        have hqc1_dvd_M : q ^ (M.factorization q - 1) ∣ M :=
          (Nat.pow_dvd_pow q (Nat.sub_le _ _)).trans hqc_dvd_M
        have hord_dvd_L : orderOf (2 : ZMod q) ∣ oddPrimeOrderLcm M := Finset.dvd_lcm hq_supp
        have hord_dvd_q1 : orderOf (2 : ZMod q) ∣ q - 1 := by
          have : Fact q.Prime := ⟨hq_pr⟩
          refine ZMod.orderOf_dvd_card_sub_one fun hz => hq2 ?_
          have hh := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using hz)
          exact (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp hh
        have hcop_q_ord : Nat.Coprime (q ^ (M.factorization q - 1)) (orderOf (2 : ZMod q)) := by
          refine Nat.Coprime.pow_left _ ?_
          refine hq_pr.coprime_iff_not_dvd.mpr fun h => ?_
          have hle := Nat.le_of_dvd (by have := hq_pr.two_le; omega) (h.trans hord_dvd_q1)
          have := hq_pr.two_le
          omega
        have hmul_dvd_MX : q ^ (M.factorization q - 1) * orderOf (2 : ZMod q) ∣
            M * outsideOrderIndex M :=
          Int.natCast_dvd_natCast.mp (by
            rw [Nat.cast_mul]
            exact (Nat.isCoprime_iff_coprime.mpr hcop_q_ord).mul_dvd
              (Int.natCast_dvd_natCast.mpr (hqc1_dvd_M.trans hM_dvd_MX))
              (Int.natCast_dvd_natCast.mpr (hord_dvd_L.trans hL_dvd_MX)))
        have h2_pow_qc : ((q ^ M.factorization q : ℕ) : ℤ) ∣
            (2 : ℤ) ^ (q ^ (M.factorization q - 1) * orderOf (2 : ZMod q)) - 1 := by
          have hmod1 : (2 : ℤ) ^ orderOf (2 : ZMod q) ≡ 1 [ZMOD (q : ℤ)] := by
            have hz : (((2 : ℤ) ^ orderOf (2 : ZMod q) - 1 : ℤ) : ZMod q) = 0 := by
              push_cast
              rw [pow_orderOf_eq_one, sub_self]
            exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hz))
          have hmod_pow := modEq_pow_prime_pow_from_ge hq_pr (by decide : 1 ≤ 1)
            (by simpa using hmod1) (M.factorization q - 1)
          have hexp : 1 + (M.factorization q - 1) = M.factorization q := by omega
          rw [hexp, ← pow_mul, one_pow,
            mul_comm (orderOf (2 : ZMod q)) (q ^ (M.factorization q - 1))] at hmod_pow
          exact hmod_pow.symm.dvd
        obtain ⟨t, ht⟩ := hmul_dvd_MX
        have hmod_mx : (2 : ℤ) ^ (M * outsideOrderIndex M) ≡ 1
            [ZMOD ((q ^ M.factorization q : ℕ) : ℤ)] := by
          have h1 : (2 : ℤ) ^ (q ^ (M.factorization q - 1) * orderOf (2 : ZMod q)) ≡ 1
              [ZMOD ((q ^ M.factorization q : ℕ) : ℤ)] :=
            Int.ModEq.symm (Int.modEq_iff_dvd.mpr h2_pow_qc)
          have hp := h1.pow t
          rw [one_pow, ← pow_mul, ← ht] at hp
          exact hp
        have hq_dvd_mx : ((q ^ (oddPart M).factorization q : ℕ) : ℤ) ∣
            (2 : ℤ) ^ (M * outsideOrderIndex M) - 1 := by
          rw [hfac_eq]
          exact hmod_mx.symm.dvd
        have hcop_qs : Nat.Coprime (q ^ (oddPart M).factorization q)
            (∏ r ∈ s, r ^ (oddPart M).factorization r) := by
          refine Nat.Coprime.prod_right fun r hr => ?_
          have hr_pr := Nat.prime_of_mem_primeFactors (mem_oddPrimeSupport.mp
            (hall r (Finset.mem_insert_of_mem hr))).1
          have hne : q ≠ r := by rintro rfl; exact hrs hr
          exact ((Nat.coprime_primes hq_pr hr_pr).mpr hne).pow _ _
        rw [Finset.prod_insert hrs, Nat.cast_mul]
        exact (Nat.isCoprime_iff_coprime.mpr hcop_qs).mul_dvd hq_dvd_mx
          (ih fun r hr => hall r (Finset.mem_insert_of_mem hr))
    rw [ho_prod]
    exact hprod_dvd _ fun q hq => hq
  have hord_lcm : orderOf ((2 : ZMod (oddPart M)) ^ M) ∣ outsideOrderIndex M := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart M)).2 ho_dvd_pow
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hlcm_ord : outsideOrderIndex M ∣ orderOf ((2 : ZMod (oddPart M)) ^ M) := by
    have hlcm_eq : (oddPrimeSupport M).lcm
          (fun r => orderOf (2 : ZMod r) / Nat.gcd (orderOf (2 : ZMod r)) M) =
        outsideOrderIndex M := by
      change (oddPrimeSupport M).lcm
          (fun r => orderOf (2 : ZMod r) / Nat.gcd (orderOf (2 : ZMod r)) M) =
        oddPrimeOrderLcm M / Nat.gcd (oddPrimeOrderLcm M) M
      refine lcm_div_gcd_eq (oddPrimeSupport M) (fun r => orderOf (2 : ZMod r)) M hM_ne0
        fun r hr => ?_
      have hr_pf := (mem_oddPrimeSupport.mp hr).1
      have hr_pr := Nat.prime_of_mem_primeFactors hr_pf
      have hr2 := (mem_oddPrimeSupport.mp hr).2
      have : Fact r.Prime := ⟨hr_pr⟩
      have h2ne0 : (2 : ZMod r) ≠ 0 := fun hz => hr2 (by
        have hh := (ZMod.natCast_eq_zero_iff 2 r).1 (by simpa using hz)
        exact (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp hh)
      obtain ⟨u, hu⟩ := Ne.isUnit h2ne0
      have hpos : 0 < orderOf (2 : ZMod r) := by
        simpa [← hu, orderOf_units] using orderOf_pos u
      exact hpos.ne'
    rw [← hlcm_eq]
    refine Finset.lcm_dvd fun q hq => ?_
    have hq_pf := (mem_oddPrimeSupport.mp hq).1
    have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
    have hq2 := (mem_oddPrimeSupport.mp hq).2
    have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq_pf
    have hcop2q : Nat.Coprime (2 ^ M.factorization 2) q :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_pr).mp h).symm).pow_left _
    have hqo : q ∣ oddPart M :=
      hcop2q.symm.dvd_of_dvd_mul_left (by rw [two_pow_mul_oddPart]; exact hqM)
    rw [← orderOf_pow' (2 : ZMod q) hM_ne0, orderOf_dvd_iff_pow_eq_one]
    let φ := ZMod.castHom hqo (ZMod q)
    have h1 : ((2 : ZMod (oddPart M)) ^ M) ^ orderOf ((2 : ZMod (oddPart M)) ^ M) = 1 :=
      pow_orderOf_eq_one _
    have h2 := congrArg φ h1
    rw [map_pow, map_pow, map_one, map_ofNat] at h2
    exact h2
  have hord_eq : orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M :=
    Nat.dvd_antisymm hord_lcm hlcm_ord
  refine ⟨hord_eq, fun r hr => ?_⟩
  have hpow_eq : ((2 : ZMod (oddPart M)) ^ M) ^ (p ^ e) = ((2 : ZMod (oddPart M)) ^ M) ^ r := by
    rw [h2Mpe, ← hr, ← pow_mul, mul_comm M r, pow_mul]
  have hmodeq : p ^ e ≡ r [MOD orderOf ((2 : ZMod (oddPart M)) ^ M)] := by
    have hcong : ∀ x y : ℕ, ((2 : ZMod (oddPart M)) ^ M) ^ x = ((2 : ZMod (oddPart M)) ^ M) ^ y →
        x ≡ y [MOD orderOf ((2 : ZMod (oddPart M)) ^ M)] := by
      intro x y hxy
      wlog hle : y ≤ x generalizing x y
      · exact (this y x hxy.symm (le_of_not_ge hle)).symm
      have hdiff : ((2 : ZMod (oddPart M)) ^ M) ^ (x - y) = 1 := by
        have hmul : ((2 : ZMod (oddPart M)) ^ M) ^ y * ((2 : ZMod (oddPart M)) ^ M) ^ (x - y) =
            ((2 : ZMod (oddPart M)) ^ M) ^ y * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, ← hxy, mul_one]
        exact (h2M_unit.pow y).mul_left_cancel hmul
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hdiff
      obtain ⟨t, ht⟩ := hdvd
      have hx_eq : x = y + orderOf ((2 : ZMod (oddPart M)) ^ M) * t := by omega
      rw [Nat.ModEq, hx_eq, Nat.add_mul_mod_self_left]
    exact hcong (p ^ e) r hpow_eq
  rwa [hord_eq] at hmodeq

end ProofGen.Erdos479
