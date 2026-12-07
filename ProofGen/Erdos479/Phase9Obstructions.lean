module

public import ProofGen.Erdos479.Phase9ReciprocalOrders
public import ProofGen.Erdos479.WeakenedReductions
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 479: Phase 9 — Adversarial Obstructions & Factorization Barriers

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 9 Track E and Track A/B obstruction theorems:

1. **Exact Refutation of `R_{-4}` and `n₀ = 2^a` Anchor Impossibility for `-(2^(2^a))`:**
   - `not_anchored_reciprocal_two_neg_four` and `not_reciprocalTwoHypothesis_neg_four`:
     unconditional 2-adic descent proof that `R_{-4}(B)` is empty for all `B` (even without `p ≠ q`),
     showing `ReciprocalTwoHypothesis` cannot hold universally across even `k ≠ 0`.
   - `not_anchored_reciprocal_pow_two_neg_two_pow`: general `n₀ = 2^a` (`a ≥ 1`) anchor
     impossibility for `k = -(2 : ℤ)^(2^a)`.
2. **Odd-Order Collapse for `k = 2^(2a + 1)`:**
   - `odd_two_pow_anchored_reciprocal_odd_orderOf`: any anchored-at-2 reciprocal pair for
     `k = 2^(2a + 1)` forces `Odd (orderOf (2 : ZMod p))` and `Odd (orderOf (2 : ZMod q))`.
3. **Pure-Congruence Obstruction (`Theorem F`):**
   - `pure_congruence_obstruction_units`: in any finite group `G` of cardinality `≥ 3` and any
     `a, g : G`, there exist `x, y ∈ G` with `x ≠ a`, `y ≠ a`, and `x * y = g`.
   - `pure_congruence_obstruction_zmod_units`: instantiated to `(ZMod d)ˣ` for `3 ≤ Nat.totient d`,
     proving no congruence condition on `M_p mod d_p` forces a prime factor `q ≡ a_p (mod d_p)`.
4. **Mersenne/Fermat-Type & Self-Multiplier Finiteness Obstructions:**
   - `mersenne_fermat_type_mem_A_finite`: finiteness of `m * (2^e ∓ 1) ∈ A k` for `k ≠ ±2^r`.
   - `self_mul_two_pow_sub_one_mem_A_finite` (all `k`) and
     `self_mul_two_pow_add_one_mem_A_finite` (`k ≠ -1` required; counterexample `t = 3^m` at `k = -1`).
5. **Quartic Factorization Classification & Reciprocal Non-Closure:**
   - `poly_four_mul_pow_four_factorizations`: exact algebraic identities for `k = c^2`,
     `k = 4 * t^4`, and `k = -c^4` (Sophie Germain), plus `quartic_reducible_324_counterexample`
     (`k = 324 = 4 * 3^4`, `q = 11`, `p = 29 = 2^5 - 3`, `¬ (11 : ℤ) ∣ 4^29 - 324`).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Refutation of `R_{-4}` & `n₀ = 2^a` Anchor Impossibility for `-(2^(2^a))` -/

private lemma factorization_two_sub_one_ge_of_pow_eq_neg_one {p m : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    (hpow : (2 : ZMod p) ^ m = -1) :
    m.factorization 2 + 1 ≤ (p - 1).factorization 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have h2m : (2 : ZMod p) ^ (2 * m) = 1 := by
    rw [mul_comm 2 m, pow_mul, hpow]
    norm_num
  have hord_dvd_2m : orderOf (2 : ZMod p) ∣ 2 * m := orderOf_dvd_iff_pow_eq_one.mpr h2m
  have hnot_dvd_m : ¬ orderOf (2 : ZMod p) ∣ m := by
    intro hd
    have h1 : (2 : ZMod p) ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hpow] at h1
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      have h0 : (2 : ZMod p) = 0 := by
        calc (2 : ZMod p) = 1 - (-1) := by ring
          _ = 1 - 1 := by rw [h1]
          _ = 0 := sub_self 1
      simpa using h0
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h2z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2)
  have h2_pow_dvd : 2 ^ (m.factorization 2 + 1) ∣ orderOf (2 : ZMod p) := by
    let d := orderOf (2 : ZMod p)
    have hd_pos : 0 < d := by
      obtain ⟨u, hu⟩ := Ne.isUnit h2ne0
      simpa [d, ← hu, orderOf_units] using orderOf_pos u
    have h2m_ne0 : 2 * m ≠ 0 := by omega
    have hv_le : d.factorization 2 ≤ (2 * m).factorization 2 :=
      (Nat.factorization_le_iff_dvd hd_pos.ne' h2m_ne0).mpr hord_dvd_2m 2
    have hfac_2m : (2 * m).factorization 2 = m.factorization 2 + 1 := by
      rw [Nat.factorization_mul (by decide) hm.ne', Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two]
      simp [add_comm]
    have hv_eq : d.factorization 2 = m.factorization 2 + 1 := by
      by_contra hne
      have hlt : d.factorization 2 ≤ m.factorization 2 := by omega
      apply hnot_dvd_m
      rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hm.ne']
      intro r
      rcases eq_or_ne r 2 with rfl | hr2
      · exact hlt
      · have hd_r := (Nat.factorization_le_iff_dvd hd_pos.ne' h2m_ne0).mpr hord_dvd_2m r
        rw [Nat.factorization_mul (by decide) hm.ne', Finsupp.add_apply,
          Nat.Prime.factorization Nat.prime_two] at hd_r
        simp [hr2] at hd_r
        exact hd_r
    rw [← hv_eq]
    exact Nat.ordProj_dvd d 2
  have hord_dvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
  have hp1_ne0 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hpow_p1 : 2 ^ (m.factorization 2 + 1) ∣ p - 1 := h2_pow_dvd.trans hord_dvd_p1
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hp1_ne0).mp hpow_p1

/-- **Complete 2-adic Refutation of `R_{-4}`:**
No odd primes `p, q` (even with `p = q`) satisfy `p ∣ 2^(2q) + 4` and `q ∣ 2^(2p) + 4`. -/
theorem not_anchored_reciprocal_two_neg_four {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - (-4))
    (hqdvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - (-4)) : False := by
  have step : ∀ {r s : ℕ}, r.Prime → r ≠ 2 → s.Prime → s ≠ 2 →
      (r : ℤ) ∣ (2 : ℤ) ^ (2 * s) - (-4) →
      (s - 1).factorization 2 + 2 ≤ (r - 1).factorization 2 := by
    intro r s hr hr2 hs hs2 hrdvd
    have : Fact r.Prime := ⟨hr⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).2 hrdvd
    push_cast at hz
    have h2s_neg4 : (2 : ZMod r) ^ (2 * s) = -4 := by
      have h0 : (2 : ZMod r) ^ (2 * s) + 4 = 0 := by simpa using hz
      exact eq_neg_of_add_eq_zero_left h0
    have hs1 : 1 ≤ s := hs.pos
    have hsplit : (2 : ZMod r) ^ (2 * s) = (4 : ZMod r) * (2 : ZMod r) ^ (2 * (s - 1)) := by
      have hexp : 2 * s = 2 + 2 * (s - 1) := by omega
      rw [hexp, pow_add]
      norm_num
    rw [hsplit] at h2s_neg4
    have h4ne0 : (4 : ZMod r) ≠ 0 := by
      intro h0
      have hr4 : r ∣ 4 := (ZMod.natCast_eq_zero_iff 4 r).1 (by simpa using h0)
      have hr2_dvd : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2_dvd)
    have hpow_neg1 : (2 : ZMod r) ^ (2 * (s - 1)) = -1 := by
      have hmul : (4 : ZMod r) * (2 : ZMod r) ^ (2 * (s - 1)) = (4 : ZMod r) * (-1) := by
        rw [h2s_neg4]; ring
      exact mul_left_cancel₀ h4ne0 hmul
    have hs_ge3 : 3 ≤ s := by have := hs.two_le; omega
    have h2s1_pos : 0 < 2 * (s - 1) := by omega
    have hbound := factorization_two_sub_one_ge_of_pow_eq_neg_one hr hr2 h2s1_pos hpow_neg1
    have hfac : (2 * (s - 1)).factorization 2 = (s - 1).factorization 2 + 1 := by
      rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization Nat.prime_two]
      simp [add_comm]
    omega
  have h1 := step hp hp2 hq hq2 hpdvd
  have h2 := step hq hq2 hp hp2 hqdvd
  omega

/-- `ReciprocalTwoHypothesis (-4)` is unconditionally false. -/
theorem not_reciprocalTwoHypothesis_neg_four : ¬ ReciprocalTwoHypothesis (-4) := by
  intro hrec
  obtain ⟨p, q, _, hp, hq, _, hp2, hq2, hpdvd, hqdvd⟩ := hrec 0
  exact not_anchored_reciprocal_two_neg_four hp hq (by omega) (by omega) hpdvd hqdvd

/-- General `n₀ = 2^a` anchor impossibility for `k = -(2 : ℤ) ^ (2 ^ a)` (`1 ≤ a`):
distinct odd primes `p, q` cannot satisfy `p ∣ 2^(2^a * q) + 2^(2^a)` and `q ∣ 2^(2^a * p) + 2^(2^a)`. -/
theorem not_anchored_reciprocal_pow_two_neg_two_pow {a p q : ℕ} (ha : 1 ≤ a)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - (-((2 : ℤ) ^ (2 ^ a))))
    (hqdvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - (-((2 : ℤ) ^ (2 ^ a)))) : False := by
  have hmem : 2 ^ a * p * q ∈ A (-((2 : ℤ) ^ (2 ^ a))) := by
    have hcop2p : Nat.Coprime (2 ^ a) p :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left a
    have hcop2q : Nat.Coprime (2 ^ a) q :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm).pow_left a
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hcop_2pq : Nat.Coprime (2 ^ a) (p * q) := hcop2p.mul_right hcop2q
    have ha_le_2a : a ≤ 2 ^ a := (Nat.lt_pow_self (by decide : 1 < 2)).le
    have h2a_dvd : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) - (-((2 : ℤ) ^ (2 ^ a))) := by
      have ha_le : a ≤ 2 ^ a * p * q := by
        have h2a_le : 2 ^ a ≤ 2 ^ a * p * q :=
          (Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)
        exact ha_le_2a.trans h2a_le
      have h1 : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) := by
        push_cast; exact pow_dvd_pow 2 ha_le
      have h2 : ((2 ^ a : ℕ) : ℤ) ∣ -((2 : ℤ) ^ (2 ^ a)) := by
        push_cast; exact dvd_neg.mpr (pow_dvd_pow 2 ha_le_2a)
      exact dvd_sub h1 h2
    have hp_dvd_pq : (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) - (-((2 : ℤ) ^ (2 ^ a))) := by
      have : Fact p.Prime := ⟨hp⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpdvd
      push_cast at hz
      have h2q : (2 : ZMod p) ^ (2 ^ a * q) = -((2 : ZMod p) ^ (2 ^ a)) := by
        have h0 : (2 : ZMod p) ^ (2 ^ a * q) + (2 : ZMod p) ^ (2 ^ a) = 0 := by simpa using hz
        exact eq_neg_of_add_eq_zero_left h0
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [show 2 ^ a * p * q = 2 ^ a * q * p by ring, pow_mul, h2q, hp_odd.neg_pow,
        ← pow_mul, mul_comm (2 ^ a) p, pow_mul, ZMod.pow_card, sub_neg_eq_add, neg_add_cancel]
    have hq_dvd_pq : (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) - (-((2 : ℤ) ^ (2 ^ a))) := by
      have : Fact q.Prime := ⟨hq⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hqdvd
      push_cast at hz
      have h2p : (2 : ZMod q) ^ (2 ^ a * p) = -((2 : ZMod q) ^ (2 ^ a)) := by
        have h0 : (2 : ZMod q) ^ (2 ^ a * p) + (2 : ZMod q) ^ (2 ^ a) = 0 := by simpa using hz
        exact eq_neg_of_add_eq_zero_left h0
      have hq_odd : Odd q := hq.odd_of_ne_two hq2
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [pow_mul, h2p, hq_odd.neg_pow, ← pow_mul, mul_comm (2 ^ a) q, pow_mul,
        ZMod.pow_card, sub_neg_eq_add, neg_add_cancel]
    have hpq_dvd : ((p * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p * q) - (-((2 : ℤ) ^ (2 ^ a))) := by
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop_pq).mul_dvd hp_dvd_pq hq_dvd_pq
    have h2apq_dvd : ((2 ^ a * (p * q) : ℕ) : ℤ) ∣
        (2 : ℤ) ^ (2 ^ a * p * q) - (-((2 : ℤ) ^ (2 ^ a))) := by
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop_2pq).mul_dvd h2a_dvd hpq_dvd
    exact ⟨Nat.mul_pos (Nat.mul_pos (by positivity) hp.pos) hq.pos, by simpa [mul_assoc] using h2apq_dvd⟩
  have hodd_gt1 : 1 < p * q := by
    have := hp.two_le; have := hq.two_le; nlinarith
  have hodd_pq : Odd (p * q) := (hp.odd_of_ne_two hp2).mul (hq.odd_of_ne_two hq2)
  exact two_pow_mul_odd_gt_one_not_mem_neg_two_pow (a := a) hodd_pq hodd_gt1
    (by simpa [mul_assoc] using hmem)

/-! ## 2. Odd-Order Collapse for `k = 2^(2a + 1)` -/

/-- For any odd power of `2` (`k = 2^(2a+1)`), every anchored-at-2 reciprocal pair `(p, q)`
forces `Odd (orderOf (2 : ZMod p))` and `Odd (orderOf (2 : ZMod q))`. -/
theorem odd_two_pow_anchored_reciprocal_odd_orderOf {a p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ (2 * q) - (2 : ℤ) ^ (2 * a + 1))
    (hqdvd : (q : ℤ) ∣ (2 : ℤ) ^ (2 * p) - (2 : ℤ) ^ (2 * a + 1)) :
    Odd (orderOf (2 : ZMod p)) ∧ Odd (orderOf (2 : ZMod q)) := by
  have one_side : ∀ {r t : ℕ}, r.Prime → r ≠ 2 →
      (r : ℤ) ∣ (2 : ℤ) ^ (2 * t) - (2 : ℤ) ^ (2 * a + 1) →
      Odd (orderOf (2 : ZMod r)) := by
    intro r t hr hr2 hrdvd
    have : Fact r.Prime := ⟨hr⟩
    have h2ne0 : (2 : ZMod r) ≠ 0 := by
      intro hz
      have hh := (ZMod.natCast_eq_zero_iff 2 r).1 (by simpa using hz)
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hh)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).2 hrdvd
    push_cast at hz
    have heq : (2 : ZMod r) ^ (2 * t) = (2 : ZMod r) ^ (2 * a + 1) := sub_eq_zero.mp hz
    let d := Int.natAbs ((2 * t : ℤ) - (2 * a + 1 : ℤ))
    have hd_odd : Odd d := by
      have hpar : ((2 * t : ℤ) - (2 * a + 1 : ℤ)) % 2 = 1 ∨
          ((2 * t : ℤ) - (2 * a + 1 : ℤ)) % 2 = -1 := by omega
      have hmod : d % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hmod
    have hpow_d : (2 : ZMod r) ^ d = 1 := by
      rcases le_or_gt (2 * a + 1) (2 * t) with hle | hlt
      · have hd_eq : d = 2 * t - (2 * a + 1) := by dsimp [d]; omega
        have hmul : (2 : ZMod r) ^ (2 * a + 1) * (2 : ZMod r) ^ d =
            (2 : ZMod r) ^ (2 * a + 1) * 1 := by
          rw [← pow_add, hd_eq, Nat.add_sub_cancel' hle, heq, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero _ h2ne0) hmul
      · have hd_eq : d = (2 * a + 1) - 2 * t := by dsimp [d]; omega
        have hmul : (2 : ZMod r) ^ (2 * t) * (2 : ZMod r) ^ d =
            (2 : ZMod r) ^ (2 * t) * 1 := by
          rw [← pow_add, hd_eq, Nat.add_sub_cancel' hlt.le, ← heq, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero _ h2ne0) hmul
    have hord_dvd := orderOf_dvd_iff_pow_eq_one.mpr hpow_d
    obtain ⟨u, hu⟩ := hord_dvd
    rw [hu] at hd_odd
    exact (Nat.odd_mul.mp hd_odd).1
  exact ⟨one_side hp hp2 hpdvd, one_side hq hq2 hqdvd⟩

/-! ## 3. Pure-Congruence Obstruction (`Theorem F`) -/

/-- **Pure-Congruence Obstruction (Finite Group Formulation):**
In any finite group `G` with `3 ≤ Fintype.card G` and any forbidden element `a : G`,
every target residue `g : G` factors as `x * y = g` with `x ≠ a` and `y ≠ a`. -/
theorem pure_congruence_obstruction_units {G : Type*} [Group G] [Fintype G]
    (hcard : 3 ≤ Fintype.card G) (a g : G) :
    ∃ x y : G, x ≠ a ∧ y ≠ a ∧ x * y = g := by
  open scoped Classical in
  let s : Finset G := (Finset.univ.erase a).erase (g * a⁻¹)
  have hs_pos : 0 < s.card := by
    dsimp [s]
    have h1 : (Finset.univ.erase a).card = Fintype.card G - 1 :=
      Finset.card_erase_of_mem (Finset.mem_univ a)
    have h2 : (Finset.univ.erase a).card - 1 ≤ ((Finset.univ.erase a).erase (g * a⁻¹)).card :=
      Finset.pred_card_le_card_erase
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hs_pos
  have hx_ne_ga : x ≠ g * a⁻¹ := (Finset.mem_erase.mp hx).1
  have hx_ne_a : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
  refine ⟨x, x⁻¹ * g, hx_ne_a, ?_, by simp⟩
  intro hy
  apply hx_ne_ga
  calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
    _ = (g * a⁻¹) := by
      have h1 : x⁻¹ * g = a := hy
      have h2 : x⁻¹ = a * g⁻¹ := eq_mul_inv_iff_mul_eq.mpr h1
      rw [h2, mul_inv_rev, inv_inv]

/-- Instantiation of `pure_congruence_obstruction_units` to `(ZMod d)ˣ` whenever
`3 ≤ Nat.totient d` (equivalently `d ∉ {1, 2, 3, 4, 6}`): no target congruence on `M_p mod d`
can force a prime factor in residue class `a`. -/
theorem pure_congruence_obstruction_zmod_units {d : ℕ} [NeZero d]
    (hphi : 3 ≤ Nat.totient d) (a g : (ZMod d)ˣ) :
    ∃ x y : (ZMod d)ˣ, x ≠ a ∧ y ≠ a ∧ x * y = g :=
  pure_congruence_obstruction_units (by simpa [ZMod.card_units_eq_totient] using hphi) a g

/-! ## 4. Mersenne/Fermat-Type & Self-Multiplier Finiteness Obstructions -/

/-- **Mersenne-Type Map Finiteness (`m * (2^e - 1)`):**
For every `m : ℕ` and `k` not of the form `± 2^r`, `{ e : ℕ | m * (2 ^ e - 1) ∈ A k }.Finite`. -/
theorem mersenne_type_mem_A_finite {k : ℤ} (m : ℕ)
    (hk2p : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk2n : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i)) :
    { e : ℕ | m * (2 ^ e - 1) ∈ A k }.Finite := by
  by_cases hm0 : m = 0
  · subst hm0; have : { e : ℕ | 0 * (2 ^ e - 1) ∈ A k } = ∅ := by ext e; simp [A]
    rw [this]; exact Set.finite_empty
  refine (Set.finite_Iic (k.natAbs + 1)).union (Set.finite_Iic 1) |>.subset ?_
  intro e he
  by_cases he1 : e ≤ 1
  · exact Or.inr he1
  · left
    change e ≤ k.natAbs + 1
    have he_ge2 : 2 ≤ e := by omega
    let M : ℕ := 2 ^ e - 1
    have hM_ge_e : e ≤ M := by
      have := Nat.lt_pow_self (by decide : 1 < 2) (n := e)
      dsimp [M]; omega
    have h2e_mod : (2 : ℤ) ^ e ≡ 1 [ZMOD (M : ℤ)] := by
      refine (Int.modEq_iff_dvd.mpr ?_).symm
      have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
      have : (M : ℤ) = (2 : ℤ) ^ e - 1 := by dsimp [M]; rw [Nat.cast_sub h1]; norm_cast
      rw [this]
    have hM_dvd : (M : ℤ) ∣ (2 : ℤ) ^ (m * M) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left M m)).trans he.2
    let q := (m * M) / e
    let r := (m * M) % e
    have hdiv : m * M = e * q + r := (Nat.div_add_mod (m * M) e).symm
    have hr_lt : r < e := Nat.mod_lt _ (by omega)
    have h2_pow : (2 : ℤ) ^ (m * M) ≡ (2 : ℤ) ^ r [ZMOD (M : ℤ)] := by
      rw [hdiv, pow_add, pow_mul]
      simpa [one_pow, one_mul] using (h2e_mod.pow q).mul_right ((2 : ℤ) ^ r)
    have hM_dvd_rk : (M : ℤ) ∣ (2 : ℤ) ^ r - k :=
      (h2_pow.symm.trans (Int.modEq_iff_dvd.mpr hM_dvd).symm).symm.dvd
    have hne0 : (2 : ℤ) ^ r - k ≠ 0 := fun h0 => hk2p r (sub_eq_zero.mp h0).symm
    have hM_le : M ≤ ((2 : ℤ) ^ r - k).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp (by simpa using hM_dvd_rk))
    have h2r_le : 2 ^ r ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have habs : ((2 : ℤ) ^ r - k).natAbs ≤ 2 ^ (e - 1) + k.natAbs := by
      have htri := Int.natAbs_sub_le ((2 : ℤ) ^ r) k
      have hcast : ((2 : ℤ) ^ r).natAbs = 2 ^ r := by norm_cast
      omega
    have h2e_split : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have he_le_pow : e ≤ 2 ^ (e - 1) := by
      have h := Nat.lt_pow_self (by decide : 1 < 2) (n := e - 1)
      omega
    have hM_eq : M = 2 ^ e - 1 := rfl
    rw [hM_eq, h2e_split] at hM_le
    omega

/-- **Fermat-Type Map Finiteness (`m * (2^e + 1)`):**
For every `m : ℕ` and `k` not of the form `± 2^r`, `{ e : ℕ | m * (2 ^ e + 1) ∈ A k }.Finite`. -/
theorem fermat_type_mem_A_finite {k : ℤ} (m : ℕ)
    (hk2p : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk2n : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i)) :
    { e : ℕ | m * (2 ^ e + 1) ∈ A k }.Finite := by
  by_cases hm0 : m = 0
  · subst hm0; have : { e : ℕ | 0 * (2 ^ e + 1) ∈ A k } = ∅ := by ext e; simp [A]
    rw [this]; exact Set.finite_empty
  refine (Set.finite_Iic (k.natAbs + 1)).union (Set.finite_Iic 1) |>.subset ?_
  intro e he
  by_cases he1 : e ≤ 1
  · exact Or.inr he1
  · left
    change e ≤ k.natAbs + 1
    have he_ge2 : 2 ≤ e := by omega
    let M : ℕ := 2 ^ e + 1
    have h2e_mod : (2 : ℤ) ^ e ≡ -1 [ZMOD (M : ℤ)] := by
      refine (Int.modEq_iff_dvd.mpr ?_).symm
      have : (M : ℤ) = (2 : ℤ) ^ e + 1 := rfl
      rw [this]; exact ⟨1, by ring⟩
    have hM_dvd : (M : ℤ) ∣ (2 : ℤ) ^ (m * M) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left M m)).trans he.2
    let q := (m * M) / e
    let r := (m * M) % e
    have hdiv : m * M = e * q + r := (Nat.div_add_mod (m * M) e).symm
    have hr_lt : r < e := Nat.mod_lt _ (by omega)
    have h2_pow : (2 : ℤ) ^ (m * M) ≡ (-1 : ℤ) ^ q * (2 : ℤ) ^ r [ZMOD (M : ℤ)] := by
      rw [hdiv, pow_add, pow_mul]
      exact (h2e_mod.pow q).mul_right ((2 : ℤ) ^ r)
    have hM_dvd_rk : (M : ℤ) ∣ (-1 : ℤ) ^ q * (2 : ℤ) ^ r - k :=
      (h2_pow.symm.trans (Int.modEq_iff_dvd.mpr hM_dvd).symm).symm.dvd
    have hne0 : (-1 : ℤ) ^ q * (2 : ℤ) ^ r - k ≠ 0 := by
      intro h0
      have heq : k = (-1 : ℤ) ^ q * (2 : ℤ) ^ r := (sub_eq_zero.mp h0).symm
      rcases Nat.even_or_odd q with hq_ev | hq_od
      · rw [hq_ev.neg_one_pow, one_mul] at heq; exact hk2p r heq
      · rw [hq_od.neg_one_pow, neg_one_mul] at heq; exact hk2n r heq
    have hM_le : M ≤ ((-1 : ℤ) ^ q * (2 : ℤ) ^ r - k).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp (by simpa using hM_dvd_rk))
    have h2r_le : 2 ^ r ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have habs : ((-1 : ℤ) ^ q * (2 : ℤ) ^ r - k).natAbs ≤ 2 ^ (e - 1) + k.natAbs := by
      have htri := Int.natAbs_sub_le ((-1 : ℤ) ^ q * (2 : ℤ) ^ r) k
      have hmul : ((-1 : ℤ) ^ q * (2 : ℤ) ^ r).natAbs = 2 ^ r := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
      omega
    have h2e_split : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have he_le_pow : e ≤ 2 ^ (e - 1) := by
      have h := Nat.lt_pow_self (by decide : 1 < 2) (n := e - 1)
      omega
    have hM_eq : M = 2 ^ e + 1 := rfl
    rw [hM_eq, h2e_split] at hM_le
    omega

/-- Self-multiplier finiteness `t * (2^t - 1) ∈ A k` (valid for ALL `k : ℤ`). -/
theorem self_mul_two_pow_sub_one_mem_A_finite (k : ℤ) :
    { t : ℕ | t * (2 ^ t - 1) ∈ A k }.Finite := by
  by_cases hk1 : k = 1
  · subst hk1
    refine (Set.finite_singleton 1).subset fun t ht => ?_
    have h1 := mem_A_one_iff.mp ht
    have htdvd : t ∣ 1 := h1 ▸ dvd_mul_right t _
    exact Set.mem_singleton_iff.mpr (Nat.dvd_one.mp htdvd)
  · refine (Set.finite_Iic (1 - k).natAbs).union (Set.finite_singleton 0) |>.subset ?_
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · exact Or.inr rfl
    · left
      change t ≤ (1 - k).natAbs
      let M := 2 ^ t - 1
      have h2t_ge : 2 ≤ 2 ^ t := Nat.le_self_pow ht0 2
      have hM_ge_t : t ≤ M := by
        have := Nat.lt_pow_self (by decide : 1 < 2) (n := t)
        dsimp [M]; omega
      have h2t_mod : (2 : ℤ) ^ t ≡ 1 [ZMOD (M : ℤ)] := by
        refine (Int.modEq_iff_dvd.mpr ?_).symm
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
        have : (M : ℤ) = (2 : ℤ) ^ t - 1 := by dsimp [M]; rw [Nat.cast_sub h1]; norm_cast
        rw [this]
      have hM_dvd : (M : ℤ) ∣ (2 : ℤ) ^ (t * M) - k :=
        (Int.natCast_dvd_natCast.mpr (dvd_mul_left M t)).trans ht.2
      have h2_pow : (2 : ℤ) ^ (t * M) ≡ 1 [ZMOD (M : ℤ)] := by
        rw [pow_mul]
        simpa [one_pow] using h2t_mod.pow M
      have hM_dvd_1k : (M : ℤ) ∣ 1 - k :=
        (h2_pow.symm.trans (Int.modEq_iff_dvd.mpr hM_dvd).symm).symm.dvd
      have hne0 : 1 - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk1)
      have hM_le : M ≤ ((1 : ℤ) - k).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp (by simpa using hM_dvd_1k))
      exact hM_ge_t.trans hM_le

/-- Self-multiplier finiteness `t * (2^t + 1) ∈ A k` (requires `k ≠ -1`; at `k = -1`,
every Novák power `t = 3^m` satisfies `t * (2^t + 1) ∈ A (-1)`). -/
theorem self_mul_two_pow_add_one_mem_A_finite {k : ℤ} (hkm1 : k ≠ -1) :
    { t : ℕ | t * (2 ^ t + 1) ∈ A k }.Finite := by
  refine (Set.finite_Iic ((-1 : ℤ) - k).natAbs).union (Set.finite_singleton 0) |>.subset ?_
  intro t ht
  rcases eq_or_ne t 0 with rfl | ht0
  · exact Or.inr rfl
  · left
    change t ≤ ((-1 : ℤ) - k).natAbs
    let M := 2 ^ t + 1
    have hM_ge_t : t ≤ M := by
      have := Nat.lt_pow_self (by decide : 1 < 2) (n := t)
      dsimp [M]; omega
    have h2t_mod : (2 : ℤ) ^ t ≡ -1 [ZMOD (M : ℤ)] := by
      refine (Int.modEq_iff_dvd.mpr ?_).symm
      have : (M : ℤ) = (2 : ℤ) ^ t + 1 := rfl
      rw [this]; exact ⟨1, by ring⟩
    have hM_odd : Odd M := by
      have h2t_even : 2 ∣ 2 ^ t := dvd_pow_self 2 ht0
      obtain ⟨s, hs⟩ := h2t_even
      exact ⟨s, by dsimp [M]; omega⟩
    have hM_dvd : (M : ℤ) ∣ (2 : ℤ) ^ (t * M) - k :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left M t)).trans ht.2
    have h2_pow : (2 : ℤ) ^ (t * M) ≡ -1 [ZMOD (M : ℤ)] := by
      rw [pow_mul]
      simpa [hM_odd.neg_one_pow] using h2t_mod.pow M
    have hM_dvd_m1k : (M : ℤ) ∣ (-1 : ℤ) - k :=
      (h2_pow.symm.trans (Int.modEq_iff_dvd.mpr hM_dvd).symm).symm.dvd
    have hne0 : (-1 : ℤ) - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkm1)
    have hM_le : M ≤ ((-1 : ℤ) - k).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp (by simpa using hM_dvd_m1k))
    exact hM_ge_t.trans hM_le

/-! ## 5. Quartic Factorization Identities & Reciprocal Non-Closure -/

/-- Exact polynomial factorization identities for the two reducible families of `4 * U^4 - k`
(`k = c^2`, `k = 4 * t^4`, and Sophie Germain `k = -c^4`). -/
theorem poly_four_mul_pow_four_factorizations (U c t : ℤ) :
    (4 * U ^ 4 - c ^ 2 = (2 * U ^ 2 - c) * (2 * U ^ 2 + c)) ∧
    (4 * U ^ 4 - 4 * t ^ 4 = 4 * (U - t) * (U + t) * (U ^ 2 + t ^ 2)) ∧
    (4 * U ^ 4 + c ^ 4 = (2 * U ^ 2 - 2 * c * U + c ^ 2) * (2 * U ^ 2 + 2 * c * U + c ^ 2)) := by
  refine ⟨by ring, by ring, by ring⟩

/-- Even in the fully reducible quartic family `k = 4 * 3^4 = 324`, the linear factor
`p = 2^5 - 3 = 29` at `q = 11` fails reciprocal divisibility `11 ∣ 4^29 - 324`. -/
theorem quartic_reducible_324_counterexample :
    Nat.Prime 11 ∧ Nat.Prime 29 ∧ 29 = 2 ^ ((11 - 1) / 2) - 3 ∧
      ((29 : ℤ) ∣ (4 : ℤ) ^ 11 - 324) ∧ ¬ ((11 : ℤ) ∣ (4 : ℤ) ^ 29 - 324) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hmod : (4 : ZMod 29) ^ 11 = (324 : ℤ) := by clear * -; decide
    change ((29 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 11 - 324
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
    simpa [sub_eq_zero] using hmod
  · intro hdvd
    change ((11 : ℕ) : ℤ) ∣ (4 : ℤ) ^ 29 - 324 at hdvd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).2 hdvd
    rw [Int.cast_sub, Int.cast_pow] at hz
    have hpow5 : (4 : ZMod 11) ^ 5 = 1 := by clear * -; decide
    have h29 : (4 : ZMod 11) ^ 29 = 3 := by
      rw [show (29 : ℕ) = 5 * 5 + 4 by norm_num, pow_add, pow_mul, hpow5, one_pow, one_mul]
      clear * -; decide
    rw [show ((4 : ℤ) : ZMod 11) = 4 by rfl, h29] at hz
    revert hz; clear * -; decide

end ProofGen.Erdos479
