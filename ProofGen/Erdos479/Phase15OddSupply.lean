module

public import ProofGen.Erdos479.Phase14CoherentPool
public import ProofGen.Erdos479.TrackFAnalyticDynamics

/-!
# Erdős Problem 479: Phase 15 — Odd-Track Supply Dictionary

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module completes the base-`2` supply dictionary that was missing from the odd
(`TrackF`) track:

1. `two_discreteLog_unique`: uniqueness of the base-`2` discrete logarithm.
2. `two_pow_sub_dvd_iff_modEq_discreteLog`: for `2 ^ a ≡ k (mod p)`,
   `p ∣ 2 ^ q - k ↔ q ≡ a [MOD orderOf (2 : ZMod p)]`.
3. `admissibleTwoPrimes` and `mem_admissibleTwoPrimes_of_pair`: the smaller prime
   of a reciprocal pair is admissible for base `2`.
4. `gcd_two_discreteLog_orderOf`: discrete logs of admissible primes are units.
5. `ReciprocalTwoPrimeSupply` and the exact equivalence with
   `TrackFPairHypothesis` for `k` not a power of two.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Cast form of `(m : ℤ) ∣ 2 ^ n - k` in `ZMod m`. -/
private lemma phase15_zmod_pow_eq_of_dvd {k : ℤ} {m n : ℕ}
    (h : (m : ℤ) ∣ (2 : ℤ) ^ n - k) : (2 : ZMod m) ^ n = (k : ZMod m) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 h
  push_cast at hz
  exact sub_eq_zero.mp hz

/-- Reverse cast form: `(2 : ZMod m) ^ n = k` gives `(m : ℤ) ∣ 2 ^ n - k`. -/
private lemma phase15_int_dvd_of_zmod_pow_eq {k : ℤ} {m n : ℕ}
    (h : (2 : ZMod m) ^ n = (k : ZMod m)) : (m : ℤ) ∣ (2 : ℤ) ^ n - k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h, sub_self]

/-- `2` is nonzero modulo an odd prime. -/
private lemma phase15_two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro hz
  have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)

/-- The order of `2` modulo an odd prime is positive. -/
private lemma phase15_orderOf_two_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one
    (phase15_two_ne_zero_zmod hp hp2)) (Nat.sub_pos_of_lt hp.one_lt)

/-- Powers of `2` modulo `p` are unchanged by reducing the exponent modulo the order. -/
private lemma phase15_two_pow_mod {p x : ℕ} :
    (2 : ZMod p) ^ x = (2 : ZMod p) ^ (x % orderOf (2 : ZMod p)) := by
  conv_lhs => rw [← Nat.div_add_mod x (orderOf (2 : ZMod p))]
  rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]

/-- Uniqueness of the base-`2` discrete logarithm modulo `orderOf (2 : ZMod r)`. -/
theorem two_discreteLog_unique {k : ℤ} {r a₁ a₂ : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (ha₁ : a₁ < orderOf (2 : ZMod r)) (ha₂ : a₂ < orderOf (2 : ZMod r))
    (h₁ : (2 : ZMod r) ^ a₁ = (k : ZMod r)) (h₂ : (2 : ZMod r) ^ a₂ = (k : ZMod r)) :
    a₁ = a₂ := by
  have : Fact r.Prime := ⟨hr⟩
  have h2ne0 : (2 : ZMod r) ≠ 0 := phase15_two_ne_zero_zmod hr hr2
  wlog hle : a₁ ≤ a₂ generalizing a₁ a₂
  · exact (this ha₂ ha₁ h₂ h₁ (le_of_not_ge hle)).symm
  have hdiff : (2 : ZMod r) ^ (a₂ - a₁) = 1 := by
    have hmul : (2 : ZMod r) ^ a₁ * (2 : ZMod r) ^ (a₂ - a₁) =
        (2 : ZMod r) ^ a₁ * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hle, h₂, ← h₁, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero a₁ h2ne0) hmul
  have hdvd : orderOf (2 : ZMod r) ∣ a₂ - a₁ := orderOf_dvd_iff_pow_eq_one.mpr hdiff
  have hzero : a₂ - a₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- **Base-`2` supply dictionary.** For an odd prime `p` and
`a < orderOf (2 : ZMod p)` with `2 ^ a ≡ k (mod p)`,
`p ∣ 2 ^ q - k ↔ q ≡ a [MOD orderOf (2 : ZMod p)]`. -/
theorem two_pow_sub_dvd_iff_modEq_discreteLog {k : ℤ} {p q a : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (ha_lt : a < orderOf (2 : ZMod p))
    (ha_eq : (2 : ZMod p) ^ a = (k : ZMod p)) :
    (p : ℤ) ∣ (2 : ℤ) ^ q - k ↔ q ≡ a [MOD orderOf (2 : ZMod p)] := by
  have hdpos : 0 < orderOf (2 : ZMod p) := phase15_orderOf_two_pos hp hp2
  constructor
  · intro hdvd
    have h2q : (2 : ZMod p) ^ q = (k : ZMod p) := phase15_zmod_pow_eq_of_dvd hdvd
    have ha'_eq : (2 : ZMod p) ^ (q % orderOf (2 : ZMod p)) = (k : ZMod p) := by
      rw [← phase15_two_pow_mod, h2q]
    have huniq : q % orderOf (2 : ZMod p) = a :=
      two_discreteLog_unique hp hp2 (Nat.mod_lt q hdpos) ha_lt ha'_eq ha_eq
    have hmod : q ≡ q % orderOf (2 : ZMod p) [MOD orderOf (2 : ZMod p)] :=
      (Nat.mod_modEq q _).symm
    rwa [huniq] at hmod
  · intro hmod
    have hmod' : q % orderOf (2 : ZMod p) = a % orderOf (2 : ZMod p) := hmod
    have hq_eq : (2 : ZMod p) ^ q = (2 : ZMod p) ^ a := by
      calc (2 : ZMod p) ^ q = (2 : ZMod p) ^ (q % orderOf (2 : ZMod p)) :=
            phase15_two_pow_mod
        _ = (2 : ZMod p) ^ (a % orderOf (2 : ZMod p)) := congrArg _ hmod'
        _ = (2 : ZMod p) ^ a := phase15_two_pow_mod.symm
    apply phase15_int_dvd_of_zmod_pow_eq
    rw [hq_eq, ha_eq]

/-- Admissible primes for base `2`: odd primes `p ∤ k` with
`orderOf (k : ZMod p) = orderOf (2 : ZMod p)`. -/
def admissibleTwoPrimes (k : ℤ) : Set ℕ :=
  { p : ℕ | p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ k ∧
      orderOf (k : ZMod p) = orderOf (2 : ZMod p) }

/-- **Discrete logs are units (base `2`).** If `orderOf (k : ZMod p) =
orderOf (2 : ZMod p)` and `2 ^ a ≡ k`, then `gcd a (orderOf (2 : ZMod p)) = 1`. -/
theorem gcd_two_discreteLog_orderOf {k : ℤ} {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hord : orderOf (k : ZMod p) = orderOf (2 : ZMod p))
    (ha_eq : (2 : ZMod p) ^ a = (k : ZMod p)) :
    Nat.gcd a (orderOf (2 : ZMod p)) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hD : 0 < orderOf (2 : ZMod p) := phase15_orderOf_two_pos hp hp2
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · rw [Nat.gcd_zero_left]
    rw [pow_zero] at ha_eq
    have h1 : orderOf (k : ZMod p) = 1 := by
      rw [← ha_eq]
      exact orderOf_one
    rw [← hord, h1]
  · have hord_pow : orderOf (k : ZMod p) =
        orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) a := by
      rw [← ha_eq]
      exact orderOf_pow' _ ha_pos.ne'
    have hdiv : orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) a =
        orderOf (2 : ZMod p) := by
      rw [← hord_pow, hord]
    have hg_dvd : Nat.gcd (orderOf (2 : ZMod p)) a ∣ orderOf (2 : ZMod p) :=
      Nat.gcd_dvd_left _ _
    have hmul : Nat.gcd (orderOf (2 : ZMod p)) a *
        (orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) a) =
        orderOf (2 : ZMod p) := Nat.mul_div_cancel' hg_dvd
    have hg1 : Nat.gcd (orderOf (2 : ZMod p)) a = 1 := by
      have hstep : Nat.gcd (orderOf (2 : ZMod p)) a * orderOf (2 : ZMod p) =
          orderOf (2 : ZMod p) := by
        have h' := hmul
        rw [hdiv] at h'
        exact h'
      exact Nat.mul_right_cancel hD (by rw [one_mul]; exact hstep)
    rw [Nat.gcd_comm]
    exact hg1

/-- **The smaller prime of a base-`2` reciprocal pair is admissible.**
If `p < q` are odd primes and `p ∣ 2 ^ q - k`, then `p ∈ admissibleTwoPrimes k`.
(The usual reciprocal-pair companion divisibility `q ∣ 2 ^ p - k` is not needed.)

Proof: `k ≡ 2 ^ q (mod p)`, so `ord_p(k) = ord_p(2) / gcd (ord_p(2)) q`;
but `ord_p(2) ∣ p - 1 < q`, hence `gcd (ord_p(2)) q = 1`. -/
theorem mem_admissibleTwoPrimes_of_pair {k : ℤ} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q)
    (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ q - k) :
    p ∈ admissibleTwoPrimes k := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := phase15_two_ne_zero_zmod hp hp_ne2
  have h2q : (2 : ZMod p) ^ q = (k : ZMod p) := phase15_zmod_pow_eq_of_dvd hpdvd
  have hpk : ¬ (p : ℤ) ∣ k := by
    intro hpk
    have hk0 : (k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).2 hpk
    rw [← h2q] at hk0
    exact pow_ne_zero q h2ne0 hk0
  have hord_dvd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hq_gt : p - 1 < q := by omega
  have hq_ndvd : ¬ q ∣ orderOf (2 : ZMod p) := by
    intro hqdvd
    have hle : q ≤ orderOf (2 : ZMod p) :=
      Nat.le_of_dvd (phase15_orderOf_two_pos hp hp_ne2) hqdvd
    have hle2 : orderOf (2 : ZMod p) ≤ p - 1 :=
      Nat.le_of_dvd (by omega) hord_dvd
    omega
  have hgcd : Nat.gcd (orderOf (2 : ZMod p)) q = 1 :=
    (hq.coprime_iff_not_dvd.mpr hq_ndvd).symm
  have hord_eq : orderOf (k : ZMod p) = orderOf (2 : ZMod p) := by
    rw [← h2q, orderOf_pow' _ hq.pos.ne', hgcd, Nat.div_one]
  exact ⟨hp, hp2, hpk, hord_eq⟩

/-- Minimal base-`2` prime-supply statement: for every bound `B`, odd primes
`B < p < q` and `a < ord_p(2)` with `2 ^ a ≡ k (mod p)`, `q ∣ 2 ^ p - k`, and
`q ≡ a [MOD ord_p(2)]`. -/
def ReciprocalTwoPrimeSupply (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ p q a : ℕ,
    B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧
    a < orderOf (2 : ZMod p) ∧ (2 : ZMod p) ^ a = (k : ZMod p) ∧
    (q : ℤ) ∣ (2 : ℤ) ^ p - k ∧ q ≡ a [MOD orderOf (2 : ZMod p)]

/-- `ReciprocalTwoPrimeSupply k` implies `TrackFPairHypothesis k`. -/
theorem reciprocalTwoPrimeSupply_implies_trackF {k : ℤ}
    (hs : ReciprocalTwoPrimeSupply k) :
    TrackFPairHypothesis k := by
  intro B
  obtain ⟨p, q, a, hBp, hpq_lt, hp, hq, hp2, ha_lt, ha_eq, hqdvd, hq_mod⟩ := hs B
  have hp_ne2 : p ≠ 2 := by omega
  have hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ q - k :=
    (two_pow_sub_dvd_iff_modEq_discreteLog hp hp_ne2 ha_lt ha_eq).mpr hq_mod
  exact ⟨p, q, hBp, hp, hq, hpq_lt.ne, hqdvd, hpdvd⟩

/-- Exact equivalence `ReciprocalTwoPrimeSupply k ↔ TrackFPairHypothesis k`
for every `k` not a power of two (in particular every `k ∈ K_remaining`). -/
theorem reciprocalTwoPrimeSupply_iff_trackF {k : ℤ}
    (hk2 : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) :
    ReciprocalTwoPrimeSupply k ↔ TrackFPairHypothesis k := by
  constructor
  · exact reciprocalTwoPrimeSupply_implies_trackF
  · intro hrec B
    let B1 := max B (2 ^ B + k.natAbs + 4)
    obtain ⟨p, q, hB1p, hp, hq, hpq, hqdvd, hpdvd⟩ := hrec B1
    have hBq : B < q := by
      by_contra hqle
      push Not at hqle
      have hne0 : (2 : ℤ) ^ q - k ≠ 0 := fun h0 => hk2 q (sub_eq_zero.mp h0).symm
      have hp_le : p ≤ ((2 : ℤ) ^ q - k).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp hpdvd)
      have habs : ((2 : ℤ) ^ q - k).natAbs ≤ 2 ^ B + k.natAbs := by
        have htri := Int.natAbs_sub_le ((2 : ℤ) ^ q) k
        have h2q_le : ((2 : ℤ) ^ q).natAbs ≤ 2 ^ B := by
          have hnat : ((2 : ℤ) ^ q).natAbs = 2 ^ q := by norm_cast
          rw [hnat]
          exact Nat.pow_le_pow_right (by norm_num) hqle
        omega
      have hp_le_B1 : p ≤ B1 :=
        (hp_le.trans habs).trans ((by omega : 2 ^ B + k.natAbs ≤ 2 ^ B + k.natAbs + 4).trans
          (le_max_right _ _))
      omega
    have hBp : B < p := lt_of_le_of_lt (le_max_left _ _) hB1p
    have hB1ge : 2 ≤ B1 := le_trans (by norm_num) (le_max_right _ _)
    have hp2 : 2 < p := by omega
    have hq2 : 2 < q := by
      by_contra hqle2
      push Not at hqle2
      have hq_eq2 : q = 2 := by
        have hqge := hq.two_le
        omega
      have hne0 : (2 : ℤ) ^ q - k ≠ 0 := by
        rw [hq_eq2]
        intro h0
        exact hk2 2 (by
          norm_num at h0 ⊢
          exact (sub_eq_zero.mp h0).symm)
      have hp_le : p ≤ ((2 : ℤ) ^ q - k).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp hpdvd)
      have habs : ((2 : ℤ) ^ q - k).natAbs ≤ 4 + k.natAbs := by
        have htri := Int.natAbs_sub_le ((2 : ℤ) ^ q) k
        have h2q_eq : ((2 : ℤ) ^ q).natAbs = 4 := by
          rw [hq_eq2]
          norm_num
        omega
      have hp_le_B1 : p ≤ B1 := by
        refine le_trans (hp_le.trans habs) ?_
        have hpow_pos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
        have hle : 4 + k.natAbs ≤ 2 ^ B + k.natAbs + 4 := by omega
        exact hle.trans (le_max_right _ _)
      omega
    rcases lt_or_gt_of_ne hpq with hp_lt_q | hq_lt_p
    · -- smaller prime is p; the larger prime q divides 2^p - k by hypothesis
      have hdpos : 0 < orderOf (2 : ZMod p) := phase15_orderOf_two_pos hp (by omega)
      have h2q : (2 : ZMod p) ^ q = (k : ZMod p) := phase15_zmod_pow_eq_of_dvd hpdvd
      have ha_eq : (2 : ZMod p) ^ (q % orderOf (2 : ZMod p)) = (k : ZMod p) := by
        rw [← phase15_two_pow_mod, h2q]
      have hq_mod : q ≡ q % orderOf (2 : ZMod p) [MOD orderOf (2 : ZMod p)] :=
        (Nat.mod_modEq q _).symm
      exact ⟨p, q, q % orderOf (2 : ZMod p), hBp, hp_lt_q, hp, hq, hp2,
        Nat.mod_lt q hdpos, ha_eq, hqdvd, hq_mod⟩
    · -- smaller prime is q; the larger prime p divides 2^q - k by hypothesis
      have hdpos : 0 < orderOf (2 : ZMod q) := phase15_orderOf_two_pos hq (by omega)
      have h2p : (2 : ZMod q) ^ p = (k : ZMod q) := phase15_zmod_pow_eq_of_dvd hqdvd
      have ha_eq : (2 : ZMod q) ^ (p % orderOf (2 : ZMod q)) = (k : ZMod q) := by
        rw [← phase15_two_pow_mod, h2p]
      have hp_mod : p ≡ p % orderOf (2 : ZMod q) [MOD orderOf (2 : ZMod q)] :=
        (Nat.mod_modEq p _).symm
      exact ⟨q, p, p % orderOf (2 : ZMod q), hBq, hq_lt_p, hq, hp, hq2,
        Nat.mod_lt p hdpos, ha_eq, hpdvd, hp_mod⟩

/-- `ReciprocalTwoPrimeSupply k` implies `(A k).Infinite`. -/
theorem reciprocalTwoPrimeSupply_implies_infinite {k : ℤ}
    (hs : ReciprocalTwoPrimeSupply k) : (A k).Infinite :=
  trackF_infinite_of_pairHypothesis (reciprocalTwoPrimeSupply_implies_trackF hs)

/-- `ReciprocalTwoPrimeSupply k` implies `(solutionSet k).Infinite` for `k ≠ 1`. -/
theorem reciprocalTwoPrimeSupply_implies_solutionSet_infinite {k : ℤ} (hk1 : k ≠ 1)
    (hs : ReciprocalTwoPrimeSupply k) : (solutionSet k).Infinite :=
  trackF_solutionSet_infinite_of_pairHypothesis hk1
    (reciprocalTwoPrimeSupply_implies_trackF hs)

end ProofGen.Erdos479
