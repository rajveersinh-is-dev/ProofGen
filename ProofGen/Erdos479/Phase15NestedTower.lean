module

public import ProofGen.Erdos479.Phase14CoherentPool
public import ProofGen.Erdos479.Phase10StructuralAndObstructions

/-!
# Erdős Problem 479: Phase 15 — Nested-Order Tower Step

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A nested-order step adjoins one prime `r` to a solution `n` when the order of `2`
modulo `oddPart n` divides the order of `2` modulo `r`. Nesting discharges the
odd-part congruence in `preseed_adjoin_prime_iff`; the only remaining arithmetic
input is `r ∣ 2 ^ n - k`.

1. `nested_order_adjoin_mem_A`: the general nested-order step.
2. `nested_two_pow_order_adjoin_mem_A`: the 2-power (Fermat) specialization.
3. `orderOf_two_eq_two_pow_succ_of_dvd_fermat`: every odd prime divisor of a
   Fermat number `2 ^ (2 ^ s) + 1` has multiplicative order `2 ^ (s + 1)`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- **Nested-order adjoining step.** If `n ∈ A k`, `1 ≤ n`, `r` is prime,
`r ∤ 2 * n`, `orderOf (2 : ZMod (oddPart n))` divides `orderOf (2 : ZMod r)`,
and `r ∣ 2 ^ n - k`, then `n * r ∈ A k`.

Proof via `preseed_adjoin_prime_iff`: the nesting hypothesis gives
`orderOf (2 : ZMod (oddPart n)) ∣ r - 1`, hence `2 ^ (n * (r - 1)) = 1` modulo
`oddPart n`, so `(2 ^ n) ^ r ≡ 2 ^ n ≡ k`. -/
theorem nested_order_adjoin_mem_A {k : ℤ} {n r : ℕ}
    (hn : n ∈ A k) (hn1 : 1 ≤ n) (hr : r.Prime) (hrn : ¬ r ∣ 2 * n)
    (hord : orderOf (2 : ZMod (oddPart n)) ∣ orderOf (2 : ZMod r))
    (hrdvd : (r : ℤ) ∣ (2 : ℤ) ^ n - k) :
    n * r ∈ A k := by
  have hr_ne2 : r ≠ 2 := by
    intro h
    rw [h] at hrn
    exact hrn (dvd_mul_right 2 n)
  rw [preseed_adjoin_prime_iff hn1 hr hrn]
  refine ⟨two_pow_dvd_k_of_mem_A hn (Nat.ordProj_dvd n 2), hrdvd, ?_⟩
  have hodd_dvd : oddPart n ∣ n := Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2)
  have h2n : (2 : ZMod (oddPart n)) ^ n = (k : ZMod (oddPart n)) := by
    have hdvd : ((oddPart n : ℕ) : ℤ) ∣ (2 : ℤ) ^ n - k :=
      (Int.natCast_dvd_natCast.mpr hodd_dvd).trans hn.2
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (oddPart n)).2 hdvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  have : Fact r.Prime := ⟨hr⟩
  have h2ne0 : (2 : ZMod r) ≠ 0 := by
    intro hz
    have := (ZMod.natCast_eq_zero_iff 2 r).1 (by simpa using hz)
    exact hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this)
  have hordr : orderOf (2 : ZMod r) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hL_dvd : orderOf (2 : ZMod (oddPart n)) ∣ n * (r - 1) := by
    have h1 : orderOf (2 : ZMod (oddPart n)) ∣ r - 1 := hord.trans hordr
    have h2 := dvd_mul_of_dvd_right h1 n
    exact (mul_comm (r - 1) n) ▸ h2
  have hpow1 : (2 : ZMod (oddPart n)) ^ (n * (r - 1)) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hL_dvd
  have hexp : n * r = n + n * (r - 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := hr.two_le; omega⟩
    rw [show s + 1 - 1 = s from rfl, Nat.mul_succ, add_comm]
  rw [← pow_mul, hexp, pow_add, hpow1, mul_one, h2n]

/-- **2-power nested step (Fermat specialization).** If additionally
`orderOf (2 : ZMod (oddPart n)) ∣ 2 ^ t`, `orderOf (2 : ZMod r) = 2 ^ T`, and
`t ≤ T`, then `n * r ∈ A k`. -/
theorem nested_two_pow_order_adjoin_mem_A {k : ℤ} {n r t T : ℕ}
    (hn : n ∈ A k) (hn1 : 1 ≤ n) (hr : r.Prime) (hrn : ¬ r ∣ 2 * n)
    (hordn : orderOf (2 : ZMod (oddPart n)) ∣ 2 ^ t)
    (hrord : orderOf (2 : ZMod r) = 2 ^ T) (htT : t ≤ T)
    (hrdvd : (r : ℤ) ∣ (2 : ℤ) ^ n - k) :
    n * r ∈ A k := by
  apply nested_order_adjoin_mem_A hn hn1 hr hrn _ hrdvd
  rw [hrord]
  exact hordn.trans (pow_dvd_pow 2 htT)

/-- **Prime divisors of Fermat numbers have exact 2-power order.**
If the odd prime `r` divides `2 ^ (2 ^ s) + 1`, then
`orderOf (2 : ZMod r) = 2 ^ (s + 1)`. -/
theorem orderOf_two_eq_two_pow_succ_of_dvd_fermat {s r : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hdvd : r ∣ 2 ^ (2 ^ s) + 1) :
    orderOf (2 : ZMod r) = 2 ^ (s + 1) := by
  have : Fact r.Prime := ⟨hr⟩
  have hbase : (2 : ZMod r) ^ (2 ^ s) = -1 := by
    have hz : ((2 ^ (2 ^ s) + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ r).2 hdvd
    push_cast at hz
    linear_combination hz
  have hneg1 : (-1 : ZMod r) ≠ 1 := by
    intro h
    have h2eq : (2 : ZMod r) = 0 := by
      have hh : (1 : ZMod r) - (-1) = 0 := by rw [h, sub_self]
      have h2 : (1 : ZMod r) - (-1) = 2 := by norm_num
      rwa [h2] at hh
    have := (ZMod.natCast_eq_zero_iff 2 r).1 (by simpa using h2eq)
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this)
  have hdvd2 : orderOf (2 : ZMod r) ∣ 2 ^ (s + 1) := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_succ, pow_mul, hbase]
    norm_num
  have hndvd : ¬ orderOf (2 : ZMod r) ∣ 2 ^ s := by
    intro hd
    have h1 : (2 : ZMod r) ^ (2 ^ s) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hbase] at h1
    exact hneg1 h1
  obtain ⟨i, hi_le, hi_eq⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
  rcases eq_or_lt_of_le hi_le with h | hlt
  · rw [hi_eq, ← h]
  · exact absurd (hi_eq ▸ (pow_dvd_pow 2 (by omega : i ≤ s))) hndvd

end ProofGen.Erdos479
