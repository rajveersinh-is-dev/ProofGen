module

public import ProofGen.Erdos479.Phase8SeedAndObstructions
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 479: Phase 9 — Reciprocal Orders & Discrete-Log Equivalences

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 9 Track A/B order-theoretic foundations for anchored reciprocal
prime pairs:

1. **Exact Anchored Reciprocal-Pair Predicates (`ReciprocalTwoPair`, `ReciprocalTwoHypothesis`):**
   - `reciprocalTwo_mem_A` and `reciprocalTwoHypothesis_implies_infinite`: exact `2 * p * q ∈ A k`
     and infinitude bridge matching `anchored_reciprocal_two_implies_infinite`.
   - `anchored_reciprocal_pow_two_implies_infinite`: generalization to arbitrary `2^a`-anchors
     (`1 ≤ a`, `((2^a : ℕ) : ℤ) ∣ k`), covering `4 ∣ k` (e.g., `k = 12` at `n₀ = 4`).
2. **Exact Order & Discrete-Log Formulation for `r ∣ 4^x - k`:**
   - `not_dvd_k_of_dvd_four_pow_sub` and `orderOf_k_dvd_orderOf_four_of_dvd`: explicit handling of
     the `r ∣ k` exclusion and subgroup-membership condition `orderOf (k : ZMod r) ∣ orderOf (4 : ZMod r)`.
   - `four_discreteLog_unique`, `exists_discreteLog_four_of_orderOf_dvd`, and
     `four_pow_sub_dvd_iff_discreteLog`: exact equivalence between `(r : ℤ) ∣ (4 : ℤ) ^ x - k`
     and `¬ (r : ℤ) ∣ k ∧ orderOf (k : ZMod r) ∣ orderOf (4 : ZMod r) ∧
     ∃ a < orderOf (4 : ZMod r), (4 : ZMod r) ^ a = (k : ZMod r) ∧ x ≡ a [MOD orderOf (4 : ZMod r)]`.
3. **Symmetric Two-Prime Reciprocal Constraints:**
   - `reciprocal_two_smaller_prime_orderOf_four_eq`: for odd prime `p < q`,
     `(p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - k → orderOf (k : ZMod p) = orderOf (4 : ZMod p)`.
   - `reciprocal_two_legendre_k_eq_one` and `reciprocal_two_legendre_two_mul_k_eq_legendre_two`.
   - `prime_le_two_pow_orderOf_four_add_one`: sharp growth bound `p ≤ 2 ^ orderOf (4 : ZMod p) + 1`.
   - `reciprocal_two_larger_prime_orderOf_k_eq` and `reciprocal_two_larger_prime_orderOf_eq_p`:
     larger-prime `q > p` order characterization.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Helper Lemmas -/

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro hz
  have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)

private lemma four_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero_zmod hp hp2
  have h4 : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
  rw [h4]
  exact pow_ne_zero 2 h2

private lemma orderOf_four_mod_prime_pos {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < orderOf (4 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := Ne.isUnit (four_ne_zero_zmod hp hp2)
  simpa [← hu, orderOf_units] using orderOf_pos u

/-! ## 2. Anchored Reciprocal-Pair Predicates & Generalized `2^a`-Anchor Bridge -/

/-- The anchored-at-`2` reciprocal-pair property `R_k(B)`:
there exist distinct odd primes `p, q > 2` with `B < p`, `p ∣ 2^(2q) - k`, and `q ∣ 2^(2p) - k`. -/
def ReciprocalTwoPair (k : ℤ) (B : ℕ) : Prop :=
  ∃ p q : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 < p ∧ 2 < q ∧
    (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - k ∧ (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - k

/-- Unbounded anchored-at-`2` reciprocal-pair hypothesis `∀ B, R_k(B)`. -/
def ReciprocalTwoHypothesis (k : ℤ) : Prop :=
  ∀ B : ℕ, ReciprocalTwoPair k B

/-- Explicit `2 * p * q ∈ A k` construction from an anchored reciprocal prime pair. -/
theorem reciprocalTwo_mem_A {k : ℤ} {p q : ℕ} (hk_even : Even k)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q)
    (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - k)
    (hqdvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - k) :
    2 * p * q ∈ A k := by
  have hcop2p : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hcop2q : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      (by omega : q ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_2pq : Nat.Coprime 2 (p * q) := hcop2p.mul_right hcop2q
  have h2_dvd : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k := by
    have hpow2 : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) := dvd_pow_self 2 (by positivity)
    obtain ⟨s, hs⟩ := hk_even
    exact dvd_sub hpow2 ⟨s, by omega⟩
  have hp_dvd_pq : (p : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k := by
    have : Fact p.Prime := ⟨hp⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
    push_cast at hz
    have h2q : (2 : ZMod p) ^ (2 * q) = (k : ZMod p) := sub_eq_zero.mp hz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show 2 * p * q = 2 * q * p by ring, pow_mul, h2q, ZMod.pow_card, sub_self]
  have hq_dvd_pq : (q : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k := by
    have : Fact q.Prime := ⟨hq⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqdvd
    push_cast at hz
    have h2p : (2 : ZMod q) ^ (2 * p) = (k : ZMod q) := sub_eq_zero.mp hz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_mul, h2p, ZMod.pow_card, sub_self]
  have hpq_dvd : ((p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k := by
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_pq).mul_dvd hp_dvd_pq hq_dvd_pq
  have h2pq_dvd : ((2 * (p * q) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * p * q) - k := by
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_2pq).mul_dvd h2_dvd hpq_dvd
  exact ⟨by positivity, by simpa [mul_assoc] using h2pq_dvd⟩

/-- Infinitude implication from `ReciprocalTwoHypothesis k`. -/
theorem reciprocalTwoHypothesis_implies_infinite {k : ℤ} (hk_even : Even k) (hk0 : k ≠ 0)
    (hrec : ReciprocalTwoHypothesis k) :
    (solutionSet k).Infinite :=
  anchored_reciprocal_two_implies_infinite hk_even hk0 hrec

/-- **Generalized `2^a`-Anchored Reciprocal Reduction:**
For `a ≥ 1` and `((2 ^ a : ℕ) : ℤ) ∣ k` (covering `4 ∣ k` at `a = 2`, `8 ∣ k` at `a = 3`, etc.),
unbounded distinct odd primes `p, q > 2` with `p ∣ 2^(2^a * q) - k` and `q ∣ 2^(2^a * p) - k`
imply `(solutionSet k).Infinite` via `2^a * p * q ∈ A k`. -/
theorem anchored_reciprocal_pow_two_implies_infinite {k : ℤ} {a : ℕ} (ha : 1 ≤ a)
    (h2a_dvd : ((2 ^ a : ℕ) : ℤ) ∣ k)
    (hrec : ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2 < p ∧ 2 < q ∧
      (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - k ∧ (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k) :
    (solutionSet k).Infinite := by
  have hk_even : Even k := by
    have h2_dvd : (2 : ℤ) ∣ ((2 ^ a : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self 2 (by omega : a ≠ 0)
    exact even_iff_two_dvd.mpr (h2_dvd.trans h2a_dvd)
  have hk_ne1 : k ≠ 1 := by
    obtain ⟨s, hs⟩ := hk_even
    omega
  rw [solutionSet_eq_A hk_ne1]
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨p, q, hBp, hp, hq, hpq, hp2, hq2, hpdvd, hqdvd⟩ := hrec B
  have hcop2p : Nat.Coprime (2 ^ a) p := by
    refine Nat.Coprime.pow_left a ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hcop2q : Nat.Coprime (2 ^ a) q := by
    refine Nat.Coprime.pow_left a ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      (by omega : q ≠ 2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_2pq : Nat.Coprime (2 ^ a) (p * q) := hcop2p.mul_right hcop2q
  have h2a_pow_dvd : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) - k := by
    have ha_le : a ≤ 2 ^ a * p * q := by
      have ha2 : a ≤ 2 ^ a := (Nat.lt_pow_self (by decide : 1 < 2)).le
      have h2a_le : 2 ^ a ≤ 2 ^ a * p * q := by
        calc 2 ^ a ≤ 2 ^ a * p := Nat.le_mul_of_pos_right _ hp.pos
          _ ≤ 2 ^ a * p * q := Nat.le_mul_of_pos_right _ hq.pos
      exact ha2.trans h2a_le
    have hpow : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) := by
      push_cast
      exact pow_dvd_pow 2 ha_le
    exact dvd_sub hpow h2a_dvd
  have hp_dvd_pq : (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) - k := by
    have : Fact p.Prime := ⟨hp⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
    push_cast at hz
    have h2q : (2 : ZMod p) ^ (2 ^ a * q) = (k : ZMod p) := sub_eq_zero.mp hz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show 2 ^ a * p * q = 2 ^ a * q * p by ring, pow_mul, h2q, ZMod.pow_card, sub_self]
  have hq_dvd_pq : (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) - k := by
    have : Fact q.Prime := ⟨hq⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqdvd
    push_cast at hz
    have h2p : (2 : ZMod q) ^ (2 ^ a * p) = (k : ZMod q) := sub_eq_zero.mp hz
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_mul, h2p, ZMod.pow_card, sub_self]
  have hpq_dvd : ((p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) - k := by
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_pq).mul_dvd hp_dvd_pq hq_dvd_pq
  have h2apq_dvd : ((2 ^ a * (p * q) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) - k := by
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_2pq).mul_dvd h2a_pow_dvd hpq_dvd
  have hmem : 2 ^ a * p * q ∈ A k := ⟨by positivity, by simpa [mul_assoc] using h2apq_dvd⟩
  have hlt : B < 2 ^ a * p * q := by
    have hp_le : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
    have h2a_pos : 0 < 2 ^ a := by positivity
    have hq_le : p * q ≤ 2 ^ a * (p * q) := Nat.le_mul_of_pos_left _ h2a_pos
    rw [mul_assoc]
    exact lt_of_lt_of_le hBp (hp_le.trans hq_le)
  exact ⟨2 ^ a * p * q, hmem, hlt⟩

/-! ## 3. Exact Order & Discrete-Log Formulation for `r ∣ 4^x - k` -/

/-- If an odd prime `r` divides `4^x - k`, then `r ∤ k`. -/
theorem not_dvd_k_of_dvd_four_pow_sub {k : ℤ} {r x : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hdvd : (r : ℤ) ∣ (4 : ℤ) ^ x - k) : ¬ (r : ℤ) ∣ k := by
  intro hrk
  have hr4 : (r : ℤ) ∣ (4 : ℤ) ^ x := by
    simpa using dvd_add hdvd hrk
  have hr4_nat : r ∣ 2 ^ (2 * x) := by
    have h : (4 : ℤ) ^ x = (2 : ℤ) ^ (2 * x) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h] at hr4
    exact_mod_cast hr4
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hr4_nat))

/-- If an odd prime `r` divides `4^x - k`, then `k ∈ ⟨4⟩ (mod r)`, i.e. `ord_r(k) ∣ ord_r(4)`. -/
theorem orderOf_k_dvd_orderOf_four_of_dvd {k : ℤ} {r x : ℕ} (_hr : r.Prime) (_hr2 : r ≠ 2)
    (hdvd : (r : ℤ) ∣ (4 : ℤ) ^ x - k) :
    orderOf (k : ZMod r) ∣ orderOf (4 : ZMod r) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).2 hdvd
  push_cast at hz
  have h4x : (4 : ZMod r) ^ x = (k : ZMod r) := sub_eq_zero.mp hz
  rw [← h4x]
  exact orderOf_pow_dvd (n := x)

/-- Uniqueness of the discrete logarithm `a < orderOf (4 : ZMod r)` modulo `orderOf (4 : ZMod r)`. -/
theorem four_discreteLog_unique {k : ℤ} {r a₁ a₂ : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (ha₁ : a₁ < orderOf (4 : ZMod r)) (ha₂ : a₂ < orderOf (4 : ZMod r))
    (h₁ : (4 : ZMod r) ^ a₁ = (k : ZMod r)) (h₂ : (4 : ZMod r) ^ a₂ = (k : ZMod r)) :
    a₁ = a₂ := by
  have : Fact r.Prime := ⟨hr⟩
  have h4ne0 : (4 : ZMod r) ≠ 0 := four_ne_zero_zmod hr hr2
  wlog hle : a₁ ≤ a₂ generalizing a₁ a₂
  · exact (this ha₂ ha₁ h₂ h₁ (le_of_not_ge hle)).symm
  have hdiff : (4 : ZMod r) ^ (a₂ - a₁) = 1 := by
    have hmul : (4 : ZMod r) ^ a₁ * (4 : ZMod r) ^ (a₂ - a₁) = (4 : ZMod r) ^ a₁ * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hle, h₂, ← h₁, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero a₁ h4ne0) hmul
  have hdvd : orderOf (4 : ZMod r) ∣ a₂ - a₁ := orderOf_dvd_iff_pow_eq_one.mpr hdiff
  have hzero : a₂ - a₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- Subgroup characterization: if `¬ (r : ℤ) ∣ k` and `orderOf (k : ZMod r) ∣ orderOf (4 : ZMod r)`,
then there exists a unique `a < orderOf (4 : ZMod r)` with `(4 : ZMod r)^a = (k : ZMod r)`. -/
theorem exists_discreteLog_four_of_orderOf_dvd {k : ℤ} {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hrk : ¬ (r : ℤ) ∣ k) (hord : orderOf (k : ZMod r) ∣ orderOf (4 : ZMod r)) :
    ∃ a : ℕ, a < orderOf (4 : ZMod r) ∧ (4 : ZMod r) ^ a = (k : ZMod r) := by
  have : Fact r.Prime := ⟨hr⟩
  have h4ne0 : (4 : ZMod r) ≠ 0 := four_ne_zero_zmod hr hr2
  have hkne0 : (k : ZMod r) ≠ 0 := fun hz =>
    hrk ((ZMod.intCast_zmod_eq_zero_iff_dvd k r).1 hz)
  set d := orderOf (4 : ZMod r) with hd_def
  have hd_pos : 0 < d := orderOf_four_mod_prime_pos hr hr2
  have hk_pow_d : (k : ZMod r) ^ d = 1 := by
    obtain ⟨t, ht⟩ := hord
    rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
  by_cases hd1 : d = 1
  · refine ⟨0, hd1 ▸ Nat.zero_lt_one, ?_⟩
    rw [pow_zero]
    rw [hd1, pow_one] at hk_pow_d
    exact hk_pow_d.symm
  let u4 : (ZMod r)ˣ := Units.mk0 (4 : ZMod r) h4ne0
  let uk : (ZMod r)ˣ := Units.mk0 (k : ZMod r) hkne0
  have hu4_ord : orderOf u4 = d := by rw [hd_def, ← orderOf_units]; rfl
  have huk_d : uk ^ d = 1 := by ext; simpa [uk] using hk_pow_d
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
  have hg_pos : 0 < orderOf g := orderOf_pos g
  have hmem_nat : ∀ y : (ZMod r)ˣ, ∃ t : ℕ, g ^ t = y := by
    intro y
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    refine ⟨Int.toNat (z % orderOf g), ?_⟩
    have hposZ : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr hg_pos
    have hmod : g ^ (z % orderOf g) = g ^ z := by
      have hdiv : g ^ ((orderOf g : ℤ) * (z / orderOf g) + z % orderOf g) = g ^ z := by
        rw [Int.mul_ediv_add_emod]
      rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul] at hdiv
      exact hdiv
    have hnonneg : 0 ≤ z % orderOf g := Int.emod_nonneg z hposZ.ne'
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, hmod, hz]
  obtain ⟨u, hu⟩ := hmem_nat u4
  obtain ⟨v, hv⟩ := hmem_nat uk
  have hd_dvd_g : d ∣ orderOf g := by
    rw [← hu4_ord, ← hu]
    exact orderOf_pow_dvd (n := u)
  let m := orderOf g / d
  have hmd : m * d = orderOf g := Nat.div_mul_cancel hd_dvd_g
  have hu_pos : u ≠ 0 := by
    rintro rfl
    have : u4 = 1 := by simpa using hu.symm
    have hd_eq1 : d = 1 := by rw [← hu4_ord, this, orderOf_one]
    exact hd1 hd_eq1
  have hm_eq_gcd : Nat.gcd (orderOf g) u = m := by
    have hord_u : d = orderOf g / Nat.gcd (orderOf g) u := by
      rw [← hu4_ord, ← hu]
      exact orderOf_pow' g hu_pos
    have hg_dvd : Nat.gcd (orderOf g) u ∣ orderOf g := Nat.gcd_dvd_left _ _
    have hmul : Nat.gcd (orderOf g) u * d = orderOf g := by
      rw [hord_u]; exact Nat.mul_div_cancel' hg_dvd
    exact (Nat.div_eq_of_eq_mul_left hd_pos hmul.symm).symm
  have hm_dvd_u : m ∣ u := hm_eq_gcd ▸ Nat.gcd_dvd_right (orderOf g) u
  have hm_dvd_v : m ∣ v := by
    have hg_dvd_vd : orderOf g ∣ v * d := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hv]
      exact huk_d
    rw [← hmd] at hg_dvd_vd
    exact (Nat.mul_dvd_mul_iff_right hd_pos).mp hg_dvd_vd
  obtain ⟨u', hu'⟩ := hm_dvd_u
  obtain ⟨v', hv'⟩ := hm_dvd_v
  have hcop_du' : Nat.Coprime d u' := by
    have hg1 : m * Nat.gcd d u' = m * 1 := by
      calc m * Nat.gcd d u' = Nat.gcd (m * d) (m * u') := (Nat.gcd_mul_left m d u').symm
        _ = Nat.gcd (orderOf g) u := by rw [hmd, ← hu']
        _ = m * 1 := by rw [hm_eq_gcd, mul_one]
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hg_pos hd_dvd_g) hd_pos
    exact Nat.mul_left_cancel hm_pos hg1
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hu'_inv : (u' : ZMod d) * (u' : ZMod d)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime u' d).mpr hcop_du'.symm)
  let a := ((u' : ZMod d)⁻¹ * (v' : ZMod d)).val
  have ha_lt : a < d := ZMod.val_lt _
  have ha_mod : (u' * a) % d = v' % d := by
    have hz : ((u' * a : ℕ) : ZMod d) = ((v' : ℕ) : ZMod d) := by
      push_cast
      dsimp [a]
      rw [ZMod.natCast_zmod_val, ← mul_assoc, hu'_inv, one_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ d).1 hz
  have hbmod : d ∣ Int.natAbs ((u' * a : ℤ) - v') := by
    change u' * a ≡ v' [MOD d] at ha_mod
    rw [← Int.natCast_modEq_iff] at ha_mod
    have hsub : (d : ℤ) ∣ (u' * a : ℤ) - v' := Int.modEq_iff_dvd.mp ha_mod.symm
    exact Int.natCast_dvd.mp (by simpa using hsub.trans Int.dvd_natAbs_self)
  have hpow_g : g ^ (u * a) = g ^ v := by
    have hdiff : ((u * a : ℤ) - v : ℤ) = (m : ℤ) * ((u' * a : ℤ) - v') := by
      rw [hu', hv']; push_cast; ring
    have hdvd_g : (orderOf g : ℤ) ∣ (u * a : ℤ) - v := by
      have h1 : ((m * d : ℕ) : ℤ) ∣ (m : ℤ) * ((u' * a : ℤ) - v') := by
        push_cast
        refine mul_dvd_mul_left (m : ℤ) ?_
        have h2 : (d : ℤ) ∣ (Int.natAbs ((u' * a : ℤ) - v') : ℤ) :=
          Int.natCast_dvd_natCast.mpr hbmod
        exact h2.trans (Int.natAbs_dvd.mpr (dvd_refl _))
      rwa [hmd, ← hdiff] at h1
    have hmodeq : u * a ≡ v [MOD orderOf g] :=
      Int.natCast_modEq_iff.mp (Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdvd_g))
    have h1 : (g : (ZMod r)ˣ) ^ (u * a) = g ^ ((u * a) % orderOf g) := by
      conv_lhs =>
        rw [← Nat.div_add_mod (u * a) (orderOf g), pow_add, pow_mul,
          pow_orderOf_eq_one, one_pow, one_mul]
    have h2 : (g : (ZMod r)ˣ) ^ v = g ^ (v % orderOf g) := by
      conv_lhs =>
        rw [← Nat.div_add_mod v (orderOf g), pow_add, pow_mul,
          pow_orderOf_eq_one, one_pow, one_mul]
    rw [h1, h2, hmodeq]
  refine ⟨a, ha_lt, ?_⟩
  have hu_eq : u4 ^ a = uk := by rw [← hu, ← pow_mul, hpow_g, hv]
  exact congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) hu_eq

/-- **Exact Order / Discrete-Log Equivalence for `r ∣ 4^x - k`:**
For any odd prime `r`, integer `k`, and exponent `x : ℕ`, `(r : ℤ) ∣ 4^x - k` holds if and only if
`¬ (r : ℤ) ∣ k`, `orderOf (k : ZMod r) ∣ orderOf (4 : ZMod r)` (subgroup membership `k ∈ ⟨4⟩`),
and there exists `a < orderOf (4 : ZMod r)` with `4^a ≡ k (mod r)` and `x ≡ a [MOD orderOf (4 : ZMod r)]`. -/
theorem four_pow_sub_dvd_iff_discreteLog {k : ℤ} {r x : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ((r : ℤ) ∣ (4 : ℤ) ^ x - k) ↔
      ¬ (r : ℤ) ∣ k ∧
      orderOf (k : ZMod r) ∣ orderOf (4 : ZMod r) ∧
      ∃ a : ℕ, a < orderOf (4 : ZMod r) ∧ (4 : ZMod r) ^ a = (k : ZMod r) ∧
        x ≡ a [MOD orderOf (4 : ZMod r)] := by
  have : Fact r.Prime := ⟨hr⟩
  set d := orderOf (4 : ZMod r) with hd_def
  have hd_pos : 0 < d := orderOf_four_mod_prime_pos hr hr2
  constructor
  · intro hdvd
    have hrk := not_dvd_k_of_dvd_four_pow_sub hr hr2 hdvd
    have hord := orderOf_k_dvd_orderOf_four_of_dvd hr hr2 hdvd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).2 hdvd
    push_cast at hz
    have h4x : (4 : ZMod r) ^ x = (k : ZMod r) := sub_eq_zero.mp hz
    refine ⟨hrk, hord, x % d, Nat.mod_lt x hd_pos, ?_, ?_⟩
    · rw [← h4x]
      conv_rhs => rw [← Nat.div_add_mod x d, pow_add, pow_mul, hd_def, pow_orderOf_eq_one,
        one_pow, one_mul]
    · exact (Nat.mod_modEq x d).symm
  · rintro ⟨_, _, a, _, ha_eq, hmod⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero, ← ha_eq]
    have hpow_x : (4 : ZMod r) ^ x = (4 : ZMod r) ^ (x % d) := by
      conv_lhs => rw [← Nat.div_add_mod x d, pow_add, pow_mul, hd_def, pow_orderOf_eq_one,
        one_pow, one_mul]
    have hpow_a : (4 : ZMod r) ^ a = (4 : ZMod r) ^ (a % d) := by
      conv_lhs => rw [← Nat.div_add_mod a d, pow_add, pow_mul, hd_def, pow_orderOf_eq_one,
        one_pow, one_mul]
    rw [hpow_x, hpow_a]
    change x % d = a % d at hmod
    rw [hmod]

/-! ## 4. Symmetric Two-Prime Reciprocal Order & Growth Laws -/

/-- **Smaller-Prime Base-4 Order Collapse (`Phase 9` counterpart to `reciprocal_smaller_prime_orderOf_eq`):**
For odd prime `p` and prime `q > p`, `(p : ℤ) ∣ 2^(2*q) - k` forces `orderOf (k : ZMod p) = orderOf (4 : ZMod p)`. -/
theorem reciprocal_two_smaller_prime_orderOf_four_eq {k : ℤ} {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p < q)
    (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - k) :
    orderOf (k : ZMod p) = orderOf (4 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h4ne0 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp hp2
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
  push_cast at hz
  have h4q : (4 : ZMod p) ^ q = (k : ZMod p) := by
    have h4 : (4 : ZMod p) ^ q = (2 : ZMod p) ^ (2 * q) := by
      rw [show (4 : ZMod p) = (2 : ZMod p) ^ 2 by norm_num, ← pow_mul]
    rw [h4]
    exact sub_eq_zero.mp hz
  have hord_dvd_p1 : orderOf (4 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h4ne0
  have hord_lt_q : orderOf (4 : ZMod p) < q :=
    lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hord_dvd_p1)
      (by have := hp.two_le; omega)
  have hnot_q : ¬ q ∣ orderOf (4 : ZMod p) := fun hd =>
    absurd (Nat.le_of_dvd (orderOf_four_mod_prime_pos hp hp2) hd) (not_le_of_gt hord_lt_q)
  have hcop : Nat.Coprime (orderOf (4 : ZMod p)) q :=
    (hq.coprime_iff_not_dvd.mpr hnot_q).symm
  rw [← h4q, orderOf_pow' (4 : ZMod p) hq.ne_zero, hcop, Nat.div_one]

/-- Both primes in an anchored-at-2 reciprocal pair satisfy `(k/p) = +1` and `(k/q) = +1`. -/
private lemma legendre_k_eq_one_of_dvd_two_mul {k : ℤ} {r t : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hrdvd : (r : ℤ) ∣ (2 : ℤ) ^ (2 * t) - k) :
    ((k : ℤ) : ZMod r) ^ ((r - 1) / 2) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).2 hrdvd
  push_cast at hz
  have hsq : (k : ZMod r) = ((2 : ZMod r) ^ t) ^ 2 := by
    rw [← pow_mul, mul_comm t 2]
    exact (sub_eq_zero.mp hz).symm
  have hbase : (2 : ZMod r) ^ t ≠ 0 := pow_ne_zero t (two_ne_zero_zmod hr hr2)
  have hr1 : 2 * ((r - 1) / 2) = r - 1 := by
    obtain ⟨u, hu⟩ := hr.odd_of_ne_two hr2
    omega
  rw [hsq, ← pow_mul, hr1]
  exact ZMod.pow_card_sub_one_eq_one hbase

theorem reciprocal_two_legendre_k_eq_one {k : ℤ} {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - k)
    (hqdvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - k) :
    ((k : ℤ) : ZMod p) ^ ((p - 1) / 2) = 1 ∧ ((k : ℤ) : ZMod q) ^ ((q - 1) / 2) = 1 :=
  ⟨legendre_k_eq_one_of_dvd_two_mul hp hp2 hpdvd, legendre_k_eq_one_of_dvd_two_mul hq hq2 hqdvd⟩

/-- Consequently `(2k/p) = (2/p)` for any prime `p` with `p ∣ 4^q - k` (unlike odd `2^q - k`). -/
theorem reciprocal_two_legendre_two_mul_k_eq_legendre_two {k : ℤ} {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - k) :
    ((2 * k : ℤ) : ZMod p) ^ ((p - 1) / 2) = (2 : ZMod p) ^ ((p - 1) / 2) := by
  have hk1 := legendre_k_eq_one_of_dvd_two_mul hp hp2 hpdvd
  push_cast
  rw [mul_pow, hk1, mul_one]

/-- **Sharp Exponential Growth Bound on `orderOf (4 : ZMod p)`:**
For every odd prime `p`, `p ≤ 2 ^ orderOf (4 : ZMod p) + 1` (since `p ∣ 4^d - 1 = (2^d - 1)(2^d + 1)`).
Hence `orderOf (4 : ZMod p) → ∞` as `p → ∞`. -/
theorem prime_le_two_pow_orderOf_four_add_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ≤ 2 ^ orderOf (4 : ZMod p) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set d := orderOf (4 : ZMod p) with hd_def
  have h4d : (4 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (4 : ZMod p)
  have hpow : (2 : ZMod p) ^ (2 * d) = 1 := by
    rw [pow_mul]
    simpa [show (2 : ZMod p) ^ 2 = 4 by norm_num] using h4d
  have hdvd_4d : p ∣ 2 ^ (2 * d) - 1 := by
    have hz : ((2 ^ (2 * d) - 1 : ℕ) : ZMod p) = 0 := by
      have hpos : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).1 hz
  have hdiff_sq : 2 ^ (2 * d) - 1 = (2 ^ d - 1) * (2 ^ d + 1) := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    zify [h1, Nat.one_le_pow (2 * d) 2 (by decide)]
    rw [mul_comm 2 d, pow_mul]
    ring
  rw [hdiff_sq] at hdvd_4d
  rcases hp.dvd_mul.mp hdvd_4d with hdvd1 | hdvd2
  · have hpos : 0 < 2 ^ d - 1 := by
      have hd_pos : 0 < d := orderOf_four_mod_prime_pos hp hp2
      have h2d : 2 ≤ 2 ^ d := Nat.le_self_pow hd_pos.ne' 2
      omega
    exact (Nat.le_of_dvd hpos hdvd1).trans (by omega)
  · exact Nat.le_of_dvd (by positivity) hdvd2

/-- **Larger-Prime Order Formula (`q > p`):**
For odd prime `q`, prime `p`, and `(q : ℤ) ∣ 2^(2*p) - k`, we have
`orderOf (k : ZMod q) = orderOf (4 : ZMod q) / Nat.gcd (orderOf (4 : ZMod q)) p`. -/
theorem reciprocal_two_larger_prime_orderOf_k_eq {k : ℤ} {p q : ℕ}
    (hp : p.Prime) (_hq : q.Prime) (hqdvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - k) :
    orderOf (k : ZMod q) = orderOf (4 : ZMod q) / Nat.gcd (orderOf (4 : ZMod q)) p := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqdvd
  push_cast at hz
  have h4p : (4 : ZMod q) ^ p = (k : ZMod q) := by
    rw [show (4 : ZMod q) = (2 : ZMod q) ^ 2 by norm_num, ← pow_mul]
    exact sub_eq_zero.mp hz
  rw [← h4p]
  exact orderOf_pow' (4 : ZMod q) hp.ne_zero

/-- If `orderOf (4 : ZMod q) = p` and `(q : ℤ) ∣ 2^(2*p) - k`, then `(q : ℤ) ∣ k - 1`. -/
theorem reciprocal_two_larger_prime_orderOf_eq_p {k : ℤ} {p q : ℕ}
    (hqdvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - k) (hord : orderOf (4 : ZMod q) = p) :
    (q : ℤ) ∣ k - 1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqdvd
  push_cast at hz
  have h4p : (4 : ZMod q) ^ p = (k : ZMod q) := by
    rw [show (4 : ZMod q) = (2 : ZMod q) ^ 2 by norm_num, ← pow_mul]
    exact sub_eq_zero.mp hz
  have h1 : (4 : ZMod q) ^ p = 1 := by rw [← hord, pow_orderOf_eq_one]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← h4p, h1, sub_self]

end ProofGen.Erdos479
