module

public import ProofGen.Erdos479.Phase13FactorizedTarget

/-!
# Erdős Problem 479: Phase 14 — Coherent Pools and Signed-Pair Obstructions

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

1. `coherent_pool_mem_A`: if `S` is a finite set of odd primes, `L` is a multiple
   of every `p - 1` (`p ∈ S`), `2 ^ E ≡ k (mod p)` on `S`, and `∏ S ≡ E (mod L)`,
   then `∏ S ∈ A k`.
2. `finite_pool_of_ne_two_pow`: for `k ≠ 2 ^ E` the pool `{p : p prime, p ∣ 2^E - k}`
   is finite (equivalently, an infinite pool forces `k = 2^E`).
3. `dvd_c_mul_c_sub_one_of_mem_sq` and `dvd_c_mul_c_add_one_of_mem_sq`: signed-pair
   obstructions for square targets: if `p q ∈ A (c^2)` and `2^p ≡ ± c (mod q)`, then
   `q ∣ c (c ∓ 1)`; the right-hand side is fixed, so signed pairs yield only finitely
   many primes.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Cast form: `(2 : ZMod m) ^ n = k` gives `(m : ℤ) ∣ 2 ^ n - k`. -/
private lemma phase14_int_dvd_of_zmod_pow_eq {k : ℤ} {m n : ℕ}
    (h : (2 : ZMod m) ^ n = (k : ZMod m)) : (m : ℤ) ∣ (2 : ℤ) ^ n - k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h, sub_self]

/-- A product of distinct primes divides an integer as soon as each prime does. -/
private lemma phase14_prod_dvd_of_forall_prime_dvd {S : Finset ℕ} {x : ℤ}
    (hS : ∀ p ∈ S, p.Prime) (h : ∀ p ∈ S, (p : ℤ) ∣ x) :
    ((S.prod id : ℕ) : ℤ) ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (s.prod id) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_pr : p.Prime := hS p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := by rintro rfl; exact has hp
      exact (Nat.coprime_primes ha hp_pr).mpr hne
    rw [Finset.prod_insert has, Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
      (h a (Finset.mem_insert_self a s))
      (ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
        (fun p hp => h p (Finset.mem_insert_of_mem hp)))

/-- **Coherent-pool criterion.** If `S` is a finite set of odd primes, `L` is a
multiple of `p - 1` for every `p ∈ S`, `2 ^ E ≡ k (mod p)` on `S`, and
`∏ S ≡ E (mod L)`, then `∏ S ∈ A k`.

Proof: for each `p ∈ S`, `orderOf (2 : ZMod p) ∣ p - 1 ∣ L` and
`∏ S ≡ E (mod L)` give `2 ^ (∏ S) ≡ 2 ^ E ≡ k (mod p)`; the product of the
distinct primes divides `2 ^ (∏ S) - k`. -/
theorem coherent_pool_mem_A {k : ℤ} {L E : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (hL : ∀ p ∈ S, p - 1 ∣ L)
    (hk : ∀ p ∈ S, (2 : ZMod p) ^ E = (k : ZMod p))
    (hprod : S.prod id ≡ E [MOD L]) :
    S.prod id ∈ A k := by
  have hn_pos : 0 < S.prod id := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  refine ⟨hn_pos, ?_⟩
  have hpdvd : ∀ p ∈ S, (p : ℤ) ∣ (2 : ℤ) ^ (S.prod id) - k := by
    intro p hp
    obtain ⟨hpp, hp2⟩ := hS p hp
    have : Fact p.Prime := ⟨hpp⟩
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
      exact hp2.ne' ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp this)
    have hord : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hordL : orderOf (2 : ZMod p) ∣ L := hord.trans (hL p hp)
    have hmod : S.prod id % orderOf (2 : ZMod p) = E % orderOf (2 : ZMod p) := by
      have h1 : S.prod id % orderOf (2 : ZMod p) =
          (S.prod id % L) % orderOf (2 : ZMod p) := (Nat.mod_mod_of_dvd _ hordL).symm
      have h2 : (E % L) % orderOf (2 : ZMod p) = E % orderOf (2 : ZMod p) :=
        Nat.mod_mod_of_dvd E hordL
      rw [h1, hprod, h2]
    have hpow : (2 : ZMod p) ^ (S.prod id) = (2 : ZMod p) ^ E := by
      have h1 : (2 : ZMod p) ^ (S.prod id) =
          (2 : ZMod p) ^ (S.prod id % orderOf (2 : ZMod p)) := by
        conv_lhs => rw [← Nat.div_add_mod (S.prod id) (orderOf (2 : ZMod p))]
        rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
      have h2 : (2 : ZMod p) ^ E = (2 : ZMod p) ^ (E % orderOf (2 : ZMod p)) := by
        conv_lhs => rw [← Nat.div_add_mod E (orderOf (2 : ZMod p))]
        rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
      rw [h1, h2, hmod]
    apply phase14_int_dvd_of_zmod_pow_eq
    rw [hpow, hk p hp]
  exact phase14_prod_dvd_of_forall_prime_dvd (fun p hp => (hS p hp).1) hpdvd

/-- **Fixed-exponent pool finiteness.** If `k ≠ 2 ^ E`, the set of primes
`p` with `p ∣ 2 ^ E - k` is finite. Consequently an infinite coherent pool
forces `k = 2 ^ E`. -/
theorem finite_pool_of_ne_two_pow {k : ℤ} {E : ℕ} (hk : k ≠ (2 : ℤ) ^ E) :
    {p : ℕ | p.Prime ∧ (p : ℤ) ∣ (2 : ℤ) ^ E - k}.Finite := by
  by_contra h
  have hdvd : ∀ p ∈ {p : ℕ | p.Prime ∧ (p : ℤ) ∣ (2 : ℤ) ^ E - k},
      (p : ℤ) ∣ k - (2 : ℤ) ^ E := by
    intro p hp
    have hneg : (p : ℤ) ∣ -((2 : ℤ) ^ E - k) := dvd_neg.mpr hp.2
    simpa [neg_sub] using hneg
  exact hk (eq_two_pow_of_infinite_prime_dvd_sub h (fun p hp => hp.1) hdvd)

/-- **Signed-pair obstruction, `+` sign.** For distinct primes `p, q`, if
`2 ^ p ≡ c (mod q)` and `p * q ∈ A (c ^ 2)`, then `q ∣ c (c - 1)`. -/
theorem dvd_c_mul_c_sub_one_of_mem_sq {c p q : ℕ} (_hp : p.Prime) (hq : q.Prime)
    (_hpq : p ≠ q)
    (h2p : (2 : ZMod q) ^ p = (c : ZMod q))
    (hmem : p * q ∈ A (c ^ 2)) :
    (q : ℤ) ∣ (c : ℤ) * ((c : ℤ) - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ (p * q) - (c : ℤ) ^ 2 :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_left q p)).trans hmem.2
  have hz : (2 : ZMod q) ^ (p * q) = (c : ZMod q) ^ 2 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hq_dvd
    push_cast at h
    exact sub_eq_zero.mp h
  rw [pow_mul, h2p, ZMod.pow_card] at hz
  have hzero : (c : ZMod q) * ((c : ZMod q) - 1) = 0 := by
    have h : (c : ZMod q) ^ 2 - (c : ZMod q) = 0 := by rw [← hz]; ring
    calc (c : ZMod q) * ((c : ZMod q) - 1) = (c : ZMod q) ^ 2 - (c : ZMod q) := by ring
      _ = 0 := h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact hzero

/-- **Signed-pair obstruction, `-` sign.** For distinct primes `p, q` with `q ≠ 2`,
if `2 ^ p ≡ -c (mod q)` and `p * q ∈ A (c ^ 2)`, then `q ∣ c (c + 1)`. -/
theorem dvd_c_mul_c_add_one_of_mem_sq {c p q : ℕ} (_hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (_hpq : p ≠ q)
    (h2p : (2 : ZMod q) ^ p = -(c : ZMod q))
    (hmem : p * q ∈ A (c ^ 2)) :
    (q : ℤ) ∣ (c : ℤ) * ((c : ℤ) + 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_dvd : (q : ℤ) ∣ (2 : ℤ) ^ (p * q) - (c : ℤ) ^ 2 :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_left q p)).trans hmem.2
  have hz : (2 : ZMod q) ^ (p * q) = (c : ZMod q) ^ 2 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hq_dvd
    push_cast at h
    exact sub_eq_zero.mp h
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hneg : (-(c : ZMod q)) ^ q = -(c : ZMod q) := by
    rw [hq_odd.neg_pow, ZMod.pow_card]
  rw [pow_mul, h2p, hneg] at hz
  have hzero : (c : ZMod q) * ((c : ZMod q) + 1) = 0 := by
    have h : (c : ZMod q) ^ 2 + (c : ZMod q) = 0 := by rw [← hz]; ring
    calc (c : ZMod q) * ((c : ZMod q) + 1) = (c : ZMod q) ^ 2 + (c : ZMod q) := by ring
      _ = 0 := h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact hzero

end ProofGen.Erdos479
