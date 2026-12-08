module

public import ProofGen.Erdos479.Phase11DivisorSpectrum
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 479: Phase 12 — Recursive Frontier: Supply Dictionary

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes the exact dictionary between the prime-supply residue
class and mutual divisibility, together with the modulus half-bound.

1. `orderOf_four_dvd_half`: for an odd prime `p`, `orderOf (4 : ZMod p) ∣ (p - 1) / 2`.
2. `four_pow_sub_dvd_iff_modEq_discreteLog`: for `a < orderOf (4 : ZMod p)` with
   `4 ^ a ≡ k (mod p)`, one has `p ∣ 4 ^ q - k ↔ q ≡ a [MOD orderOf (4 : ZMod p)]`.
   This is the exact supply dictionary: the class condition and the divisibility
   are the same statement.
3. `SelfLogSupplyOdd` and `selfLogSupplyOdd_implies_infinite`: the base-2
   (odd `k`) analogue of the Phase 11 self-log supply bridge.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Cast form: `(2 : ZMod m) ^ n = k` gives `(m : ℤ) ∣ 2 ^ n - k`. -/
private lemma phase12_int_dvd_of_zmod_pow_eq {k : ℤ} {m n : ℕ}
    (h : (2 : ZMod m) ^ n = (k : ZMod m)) : (m : ℤ) ∣ (2 : ℤ) ^ n - k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h, sub_self]

/-! ## 1. The modulus half-bound -/

/-- **Half-bound on the order of `4`:** for an odd prime `p`,
`orderOf (4 : ZMod p) ∣ (p - 1) / 2`.

Proof: `4 ^ ((p - 1) / 2) = 2 ^ (p - 1) = 1` by Fermat, then
`orderOf_dvd_iff_pow_eq_one`. -/
theorem orderOf_four_dvd_half {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    orderOf (4 : ZMod p) ∣ (p - 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have hexp : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    omega
  rw [show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num, ← pow_mul, hexp]
  exact ZMod.pow_card_sub_one_eq_one h2ne

/-! ## 2. The supply dictionary -/

/-- **Supply dictionary.** For an odd prime `p` and `a < orderOf (4 : ZMod p)`
with `4 ^ a ≡ k (mod p)`,
`p ∣ 4 ^ q - k ↔ q ≡ a [MOD orderOf (4 : ZMod p)]`.

The forward direction is `four_pow_sub_dvd_iff_discreteLog` plus uniqueness of
the discrete log (`four_discreteLog_unique`); the reverse direction reduces
`4 ^ q` to `4 ^ a` modulo `p`. -/
theorem four_pow_sub_dvd_iff_modEq_discreteLog {k : ℤ} {p q a : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (ha_lt : a < orderOf (4 : ZMod p))
    (ha_eq : (4 : ZMod p) ^ a = (k : ZMod p)) :
    (p : ℤ) ∣ (4 : ℤ) ^ q - k ↔ q ≡ a [MOD orderOf (4 : ZMod p)] := by
  have : Fact p.Prime := ⟨hp⟩
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 4 p).1 (by simpa using hz)
    have hp2dvd : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hh)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2dvd)
  constructor
  · intro hdvd
    have hne : ¬ (p : ℤ) ∣ k := by
      intro hpk
      have hk0 : (k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).2 hpk
      rw [← ha_eq] at hk0
      exact pow_ne_zero a h4ne hk0
    obtain ⟨-, -, a', ha'_lt, ha'_eq, hmod⟩ :=
      (four_pow_sub_dvd_iff_discreteLog hp hp2).mp hdvd
    have ha' : a' = a := four_discreteLog_unique hp hp2 ha'_lt ha_lt ha'_eq ha_eq
    rwa [ha'] at hmod
  · intro hmod
    have hq_eq : (4 : ZMod p) ^ q = (4 : ZMod p) ^ a := by
      have h1 : (4 : ZMod p) ^ q = (4 : ZMod p) ^ (q % orderOf (4 : ZMod p)) := by
        conv_lhs => rw [← Nat.div_add_mod q (orderOf (4 : ZMod p))]
        rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
      have h2 : (4 : ZMod p) ^ a = (4 : ZMod p) ^ (a % orderOf (4 : ZMod p)) := by
        conv_lhs => rw [← Nat.div_add_mod a (orderOf (4 : ZMod p))]
        rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
      rw [h1, h2]
      exact congrArg _ hmod
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hq_eq, ha_eq, sub_self]

/-- **Discrete logs are units.** If `p` is an odd prime, `orderOf (k : ZMod p) =
orderOf (4 : ZMod p)`, and `a < orderOf (4 : ZMod p)` satisfies `4 ^ a ≡ k`,
then `gcd a (orderOf (4 : ZMod p)) = 1`.

Proof: `orderOf (4 ^ a) = orderOf 4 / gcd (orderOf 4) a` (`orderOf_pow'`), while
`orderOf (4 ^ a) = orderOf k = orderOf 4`; cancel `orderOf 4 > 0`. -/
theorem gcd_pow_discreteLog_orderOf {k : ℤ} {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hord : orderOf (k : ZMod p) = orderOf (4 : ZMod p))
    (ha_eq : (4 : ZMod p) ^ a = (k : ZMod p)) :
    Nat.gcd a (orderOf (4 : ZMod p)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 4 p).1 (by simpa using hz)
    have hp2dvd : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hh)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2dvd)
  have hD : 0 < orderOf (4 : ZMod p) := by
    have h := ZMod.orderOf_dvd_card_sub_one h4ne
    have hpge : 2 ≤ p := hp.two_le
    have hpgt : 2 < p := by omega
    exact Nat.pos_of_dvd_of_pos h (by omega)
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · rw [Nat.gcd_zero_left]
    rw [pow_zero] at ha_eq
    have h1 : orderOf (k : ZMod p) = 1 := by
      rw [← ha_eq]
      exact orderOf_one
    rw [← hord, h1]
  · have hord_pow : orderOf (k : ZMod p) =
        orderOf (4 : ZMod p) / Nat.gcd (orderOf (4 : ZMod p)) a := by
      rw [← ha_eq]
      exact orderOf_pow' _ ha_pos.ne'
    have hdiv : orderOf (4 : ZMod p) / Nat.gcd (orderOf (4 : ZMod p)) a =
        orderOf (4 : ZMod p) := by
      rw [← hord_pow, hord]
    have hg_dvd : Nat.gcd (orderOf (4 : ZMod p)) a ∣ orderOf (4 : ZMod p) :=
      Nat.gcd_dvd_left _ _
    have hmul : Nat.gcd (orderOf (4 : ZMod p)) a *
        (orderOf (4 : ZMod p) / Nat.gcd (orderOf (4 : ZMod p)) a) =
        orderOf (4 : ZMod p) := Nat.mul_div_cancel' hg_dvd
    have hg1 : Nat.gcd (orderOf (4 : ZMod p)) a = 1 := by
      have hstep : Nat.gcd (orderOf (4 : ZMod p)) a * orderOf (4 : ZMod p) =
          orderOf (4 : ZMod p) := by
        have h' := hmul
        rw [hdiv] at h'
        exact h'
      exact Nat.mul_right_cancel hD (by rw [one_mul]; exact hstep)
    rw [Nat.gcd_comm]
    exact hg1

/-! ## 4. Divisor dichotomy -/

/-- **Divisor dichotomy.** Let `q` be an odd prime with `q ∣ 4 ^ p - k`, `q ≠ p`,
and `q ∤ k`. Then either `q` is admissible for `k`, or `q ≡ 1 (mod p)` (in the
form `p ∣ q - 1`).

Proof: with `e = orderOf (4 : ZMod q)` and `f = orderOf (k : ZMod q)`, the
relation `4 ^ p ≡ k` gives `f ∣ e` and `e / gcd e p = f`. Since `p` is prime,
`gcd e p` is `1` or `p`: in the first case `f = e` (admissible), in the second
`p ∣ e ∣ q - 1`. -/
theorem prime_dvd_four_pow_sub_dichotomy {k : ℤ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hpq : q ≠ p) (hqk : ¬ (q : ℤ) ∣ k)
    (hqdvd : (q : ℤ) ∣ (4 : ℤ) ^ p - k) :
    q ∈ admissibleFourPrimes k ∨ p ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h4ne : (4 : ZMod q) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 4 q).1 (by simpa using hz)
    have hq2dvd : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by simpa using hh)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2dvd)
  have h4p : (4 : ZMod q) ^ p = (k : ZMod q) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqdvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hf_eq : orderOf (k : ZMod q) =
      orderOf (4 : ZMod q) / Nat.gcd (orderOf (4 : ZMod q)) p := by
    rw [← h4p, orderOf_pow' (4 : ZMod q) hp.pos.ne']
  rcases eq_or_ne (Nat.gcd (orderOf (4 : ZMod q)) p) 1 with hg | hg
  · left
    have hq_gt2 : 2 < q := by
      have := hq.two_le
      omega
    exact ⟨hq, hq_gt2, hqk, by rw [hf_eq, hg, Nat.div_one]⟩
  · right
    have hg_dvd : Nat.gcd (orderOf (4 : ZMod q)) p ∣ p := Nat.gcd_dvd_right _ _
    rcases (Nat.dvd_prime hp).mp hg_dvd with h1 | hp_eq
    · exact absurd h1 hg
    · have hp_dvd_e : p ∣ orderOf (4 : ZMod q) := hp_eq ▸ Nat.gcd_dvd_left _ _
      exact hp_dvd_e.trans (ZMod.orderOf_dvd_card_sub_one h4ne)

/-! ## 5. Odd-`k` self-log supply bridge -/

/-- Unbounded self-log supply for the base-`2` (odd `k`) track: for every bound
`B` there are `p > B` and an odd prime `a > 2` with `a < p`, `2 ^ a ≡ k (mod p)`,
and `a ∣ 2 ^ p - k`. -/
def SelfLogSupplyOdd (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p a : ℕ, B < p ∧ p.Prime ∧ a.Prime ∧ 2 < a ∧ a < p ∧
    (2 : ZMod p) ^ a = (k : ZMod p) ∧ (a : ℤ) ∣ (2 : ℤ) ^ p - k

/-- **Odd self-log supply implies infinitude** of `A k`. -/
theorem selfLogSupplyOdd_implies_infinite {k : ℤ} (H : SelfLogSupplyOdd k) :
    (A k).Infinite := by
  apply trackF_infinite_of_pairHypothesis
  intro B
  obtain ⟨p, a, hBp, hp, ha, _, hpa, ha_eq, ha_dvd⟩ := H B
  have hpa_ne : p ≠ a := by omega
  have hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ a - k := phase12_int_dvd_of_zmod_pow_eq ha_eq
  exact ⟨p, a, hBp, hp, ha, hpa_ne, ha_dvd, hpdvd⟩

end ProofGen.Erdos479
