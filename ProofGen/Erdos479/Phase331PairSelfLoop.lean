module

public import ProofGen.Erdos479.WeakenedReductions

/-!
# Phase 331: pair self-loop closure and the refutation of `H_pair (-1)`

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module records two NO-GO facts for the coupled two-prime route
`H_pair` (the inline hypothesis of `ClosingReductions.H_pair_implies_infinite`):

* `self_loop_iff`: for a prime `q`, the divisibility
  `q ∣ 2 ^ (2 ^ a * q) - k` is equivalent to `q ∣ 2 ^ (2 ^ a) - k`.
  In other words, the `q`-part of the pair condition is invariant under the
  "self-loop" substitution `p ↦ q`: it carries no information beyond the
  fixed `2 ^ a`-power. Consequently the exponents `a` that can contribute are
  bounded (`a ≤ k.natAbs` for `k ≠ 0`, `self_loop_exponent_bdd`), so the
  self-loop closure of `H_pair` is finite.

* `not_H_pair_neg_one`: `H_pair` is FALSE at `k = -1`. The hypothesis
  `2 ^ a ∣ -1` forces `a = 0`; the two divisibilities then read
  `p ∣ 2 ^ q + 1` and `q ∣ 2 ^ p + 1`, whose multiplicative orders force
  `q < p` and `p < q` simultaneously (or `p = q = 3`), contradicting
  `p ≠ q`.

Neither result proves infinitude of `A k`; the Erdős 479 problem remains OPEN.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Self-loop invariance for a prime `q`: the divisibility
`q ∣ 2 ^ (2 ^ a * q) - k` is equivalent to `q ∣ 2 ^ (2 ^ a) - k`.
In `ZMod q`, `2 ^ (2 ^ a * q) = (2 ^ (2 ^ a)) ^ q = 2 ^ (2 ^ a)`
by Fermat's little theorem (`ZMod.pow_card`). -/
theorem self_loop_iff {k : ℤ} {a q : ℕ} (hq : q.Prime) :
    ((q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - k) ↔ ((q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a) - k) := by
  have : Fact q.Prime := ⟨hq⟩
  have hpow : (2 : ZMod q) ^ (2 ^ a * q) = (2 : ZMod q) ^ (2 ^ a) := by
    rw [pow_mul, ZMod.pow_card]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ (2 ^ a * q) - k) q,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ (2 ^ a) - k) q]
  push_cast
  rw [sub_eq_zero, sub_eq_zero, hpow]

/-- The exponent of the `2`-part of `k ≠ 0` is bounded by `k.natAbs`:
if `2 ^ a ∣ k` then `a ≤ k.natAbs`. (For the self-loop closure this bounds
the finitely many exponents that can occur in `H_pair`.) -/
theorem self_loop_exponent_bdd {k : ℤ} (hk : k ≠ 0) {a : ℕ}
    (ha : ((2 ^ a : ℕ) : ℤ) ∣ k) : a ≤ k.natAbs := by
  have hnat : 2 ^ a ∣ k.natAbs := Int.natCast_dvd.mp ha
  have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  exact Nat.lt_two_pow_self.le.trans (Nat.le_of_dvd hpos hnat)

/-- Order-theoretic core of the pair refutation: if an odd prime `p ≠ 3` divides
`2 ^ q + 1` for a prime `q`, then `q < p`. Indeed, in `ZMod p` the element `2`
satisfies `2 ^ q = -1`, so its multiplicative order divides `2 * q` but not `q`;
as `p ≠ 3` rules out order `2`, the order is exactly `2 * q`, and Fermat's little
theorem (`ZMod.orderOf_dvd_card_sub_one`) gives `2 * q ∣ p - 1`. -/
private theorem prime_lt_of_dvd_two_pow_add_one {p q : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq : q.Prime)
    (hpd : (p : ℤ) ∣ (2 : ℤ) ^ q + 1) : q < p := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hp_dvd_two : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_two)
  have h2q : (2 : ZMod p) ^ q = -1 := by
    have hz : (((2 : ℤ) ^ q + 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hord_dvd : orderOf (2 : ZMod p) ∣ 2 * q := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm 2 q, pow_mul, h2q]
    ring
  have hord_ndvd : ¬ orderOf (2 : ZMod p) ∣ q := by
    intro hd
    have h1 : (2 : ZMod p) ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [h2q] at h1
    have h2zero : (2 : ZMod p) = 0 := by linear_combination -h1
    exact h2ne0 h2zero
  have hord_eq : orderOf (2 : ZMod p) = 2 * q := by
    by_cases hqd : q ∣ orderOf (2 : ZMod p)
    · obtain ⟨t, ht⟩ := hqd
      have ht_dvd : t ∣ 2 := by
        have h : q * t ∣ q * 2 := by
          rw [← ht, mul_comm q 2]
          exact hord_dvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h
      have ht_ne1 : t ≠ 1 := by
        rintro rfl
        exact hord_ndvd (by rw [ht, mul_one])
      rcases (Nat.dvd_prime Nat.prime_two).mp ht_dvd with h1 | h2
      · exact absurd h1 ht_ne1
      · rw [ht, h2]
        omega
    · have hcop : Nat.Coprime (orderOf (2 : ZMod p)) q :=
        (hq.coprime_iff_not_dvd.mpr hqd).symm
      have hd_dvd2 : orderOf (2 : ZMod p) ∣ 2 := hcop.dvd_of_dvd_mul_right hord_dvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd_dvd2 with h1 | h2
      · exact absurd (by rw [h1]; exact one_dvd q) hord_ndvd
      · exfalso
        apply hp3
        have hpow2 : (2 : ZMod p) ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one (2 : ZMod p)
        have h3z : ((3 : ℕ) : ZMod p) = 0 := by
          have hsub : (2 : ZMod p) ^ 2 - 1 = 0 := sub_eq_zero.mpr hpow2
          norm_num at hsub ⊢
          exact hsub
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
          ((ZMod.natCast_eq_zero_iff 3 p).mp h3z)
  have h2q_dvd : 2 * q ∣ p - 1 := hord_eq ▸ ZMod.orderOf_dvd_card_sub_one h2ne0
  have hle : 2 * q ≤ p - 1 :=
    Nat.le_of_dvd (by have := hp.two_le; omega) h2q_dvd
  have := hq.two_le
  omega

/-- `H_pair (-1)` is FALSE: there are no arbitrarily large distinct odd primes
`p, q` with `2 ^ a ∣ -1`, `p ∣ 2 ^ (2 ^ a * q) + 1` and `q ∣ 2 ^ (2 ^ a * p) + 1`.
The condition `2 ^ a ∣ -1` forces `a = 0`; then `p ≠ 3` gives `q < p` and
`q ≠ 3` gives `p < q` (`prime_lt_of_dvd_two_pow_add_one`), while `p = 3` or
`q = 3` forces both to be `3`, contradicting `p ≠ q`. -/
theorem not_H_pair_neg_one :
    ¬ (∀ B : ℕ, ∃ a p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
      B < p ∧ B < q ∧ ((2 ^ a : ℕ) : ℤ) ∣ (-1 : ℤ) ∧
      (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - (-1) ∧
      (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - (-1)) := by
  intro h
  obtain ⟨a, p, q, hp, hq, hp2, hq2, hpq, -, -, h2a, hpd, hqd⟩ := h 0
  have ha : a = 0 := by
    have h2a_dvd_one : (2 ^ a : ℕ) ∣ 1 :=
      Int.natCast_dvd_natCast.mp (Int.dvd_neg.mp h2a)
    have h2a_eq_one : 2 ^ a = 1 := Nat.dvd_one.mp h2a_dvd_one
    by_contra hne
    have h1 : 1 < 2 ^ a := Nat.one_lt_two_pow hne
    omega
  subst ha
  have hpd' : (p : ℤ) ∣ (2 : ℤ) ^ q + 1 := by simpa using hpd
  have hqd' : (q : ℤ) ∣ (2 : ℤ) ^ p + 1 := by simpa using hqd
  by_cases hp3 : p = 3
  · -- `p = 3` forces `q ∣ 2 ^ 3 + 1 = 9`, hence `q = 3 = p`.
    have hq3 : q = 3 := by
      have hq9 : (q : ℤ) ∣ (9 : ℤ) := by
        have h := hqd'
        rw [hp3] at h
        norm_num at h ⊢
        exact h
      have hq9' : q ∣ 9 := Int.natCast_dvd_natCast.mp hq9
      have hq_dvd3 : q ∣ 3 :=
        hq.dvd_of_dvd_pow (n := 2) (by simpa [show (3 : ℕ) ^ 2 = 9 by norm_num] using hq9')
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq_dvd3
    exact hpq (hp3.trans hq3.symm)
  by_cases hq3 : q = 3
  · -- `q = 3` forces `p ∣ 2 ^ 3 + 1 = 9`, hence `p = 3`.
    have hp3' : p = 3 := by
      have hp9 : (p : ℤ) ∣ (9 : ℤ) := by
        have h := hpd'
        rw [hq3] at h
        norm_num at h ⊢
        exact h
      have hp9' : p ∣ 9 := Int.natCast_dvd_natCast.mp hp9
      have hp_dvd3 : p ∣ 3 :=
        hp.dvd_of_dvd_pow (n := 2) (by simpa [show (3 : ℕ) ^ 2 = 9 by norm_num] using hp9')
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp_dvd3
    exact hp3 hp3'
  · -- Otherwise both orders give opposite strict inequalities.
    have h1 : q < p := prime_lt_of_dvd_two_pow_add_one hp hp2 hp3 hq hpd'
    have h2 : p < q := prime_lt_of_dvd_two_pow_add_one hq hq2 hq3 hp hqd'
    omega

end ProofGen.Erdos479
