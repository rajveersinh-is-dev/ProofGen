module

public import ProofGen.Erdos479.Phase7PrimePowerGap
public import ProofGen.Erdos479.BridgeLiftingTransfer
public import Mathlib.Tactic.NormNum.Prime

/-!
# Erdős Problem 479: Phase 8 — Sharp Transfer Graph & Saturation Obstructions

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 8 Track B theorems, tightening and completing the conditional
power-transfer graph across Phases 4–7:

1. **Sharp Odd-Base Order-Based Power Transfer:**
   - `odd_order_power_transfer_mem_A` & `odd_order_power_transfer_infinite`:
     for odd `c` and odd `m ≥ 1`, requiring only `¬ (q : ℤ) ∣ c`, `orderOf (4 : ZMod q) ∣ m`,
     and `orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m` for every prime `q ∣ m` (strictly
     generalizing `mod_six_eq_five_pow_quad_chain_infinite` by dropping `(q - 1)/2 ∣ m` and
     the Legendre-symbol condition).
   - `mod_six_eq_five_order_power_transfer_infinite`: `c % 6 = 5` convenience form (`q = 3` free).
   - `neg_ninety_one_pow_657_infinite` (`c = -91, m = 3^2 * 73`) and
     `fifty_three_pow_5414031_infinite` (`c = 53, m = 3^2 * 7 * 19 * 4523`): explicit
     separations outside Phase 7's quadratic-chain theorem.
   - `gap_prime_pow_two_mem_A`, `fifteen_mem_A_two_add_three_pow`, and
     `fifteen_mem_A_two_sub_three_pow`: explicit multi-witness corollaries.
2. **Exact Odd-Base Transfer Classification & `c ≡ 1, 3 (mod 6)` Obstruction:**
   - `odd_order_power_transfer_forces_mod_six_eq_five`: any `m > 1` passing the sharp odd
     order hypotheses forces `3 ∣ m ∧ c % 6 = 5`.
   - `odd_universal_transfer_obstruction`: universal transfer `∀ t ∈ A c, m * t ∈ A (c^m)`
     (`m > 1`, odd `c`) forces `(m.minFac : ℤ) ∣ 2 - c` and `orderOf (2 : ZMod m.minFac) ∣ t - 1`
     on all `t ∈ A c`.
   - `three_base_no_nontrivial_power_transfer`: `m ∈ A (3 ^ m) → m = 1` (for `m ≥ 1`).
3. **Even-Base Transfer Saturation, Sign Collapse, and Gap-Prime Transfer:**
   - `even_universal_power_transfer_iff`: proves `even_order_power_transfer_mem_A` is exact
     for universal transfer `∀ t ∈ A c, m * t ∈ A (c^m)`.
   - `even_order_power_transfer_forces_even_m`: `m > 1` forces `Even m ∧ 0 < c ^ m`.
   - `even_order_power_transfer_mul_closed`: multi-step compositions collapse to one step.
   - `gap_prime_power_transfer_iff`: `ℓ ^ r * t ∈ A (k ^ (ℓ ^ r)) ↔ orderOf (2 : ZMod ℓ) ∣ t - 1`
     when `ℓ ∣ 2 - k`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## Helper Lemmas -/

private lemma coprime_sub_one_of_minFac_eq {m q : ℕ} (hq : q = m.minFac) (hm : 1 < m) :
    Nat.Coprime (q - 1) m := by
  have hqp : q.Prime := hq ▸ Nat.minFac_prime hm.ne'
  rw [Nat.coprime_comm]
  refine Nat.coprime_of_dvd fun r hr hrm hrq => ?_
  have hr_lt : r < q := lt_of_le_of_lt (Nat.le_of_dvd (by have := hqp.two_le; omega) hrq)
    (by have := hqp.two_le; omega)
  have hmin := Nat.minFac_le_of_dvd hr.two_le hrm
  rw [← hq] at hmin
  omega

private lemma solutionSet_one_finite : (solutionSet 1).Finite := by
  have hsub : solutionSet 1 ⊆ {0, 1} := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have hA : n ∈ A 1 := ⟨hpos, Int.ModEq.dvd hn.symm⟩
      simp [mem_A_one_iff.mp hA]
  exact Set.Finite.subset (by simp) hsub

/-! ## 1. Sharp Odd-Base Order-Based Power Transfer -/

/-- **Sharp Odd-Base Order-Based Power Transfer (Membership):**
For odd `c` and odd `m ≥ 1`, if every prime `q ∣ m` satisfies `¬ (q : ℤ) ∣ c`,
`orderOf (4 : ZMod q) ∣ m`, and `orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m`,
then `t ∈ A c → m * t ∈ A (c ^ m)`. -/
theorem odd_order_power_transfer_mem_A {c : ℤ} (hc_odd : c % 2 = 1)
    {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hord : ∀ q : ℕ, q.Prime → q ∣ m →
      ¬ (q : ℤ) ∣ c ∧ orderOf (4 : ZMod q) ∣ m ∧
        orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m)
    {t : ℕ} (ht : t ∈ A c) :
    m * t ∈ A (c ^ m) := by
  have hc0 : c ≠ 0 := by omega
  refine (exact_power_transfer_mem_A_iff hc0 ht hm_pos).mpr ⟨?_, ?_⟩
  · intro h2m
    exfalso
    obtain ⟨u, hu⟩ := hm_odd
    omega
  · intro q hq _hq2 hqm
    obtain ⟨hqc, h4m, h2cm⟩ := hord q hq hqm
    refine ⟨hqc, ?_⟩
    have ht_odd : Odd t := odd_of_mem_A_of_odd hc_odd ht
    obtain ⟨s, rfl⟩ := ht_odd
    have h4_eq : (4 : ZMod q) = (2 : ZMod q) ^ 2 := by norm_num
    have hsplit : (2 : ZMod q) ^ (2 * s + 1) * (c : ZMod q)⁻¹ =
        (4 : ZMod q) ^ s * ((2 : ZMod q) * (c : ZMod q)⁻¹) := by
      rw [pow_add, pow_mul, pow_one, ← h4_eq]
      ring
    rw [orderOf_dvd_iff_pow_eq_one, hsplit, mul_pow, ← pow_mul, mul_comm s m, pow_mul,
      orderOf_dvd_iff_pow_eq_one.mp h4m, one_pow, one_mul,
      orderOf_dvd_iff_pow_eq_one.mp h2cm]

/-- **Sharp Odd-Base Order-Based Power Transfer (Infinitude):**
Under the same hypotheses as `odd_order_power_transfer_mem_A`,
`(solutionSet c).Infinite → (solutionSet (c ^ m)).Infinite`. -/
theorem odd_order_power_transfer_infinite {c : ℤ} (hc_odd : c % 2 = 1)
    {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hord : ∀ q : ℕ, q.Prime → q ∣ m →
      ¬ (q : ℤ) ∣ c ∧ orderOf (4 : ZMod q) ∣ m ∧
        orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m)
    (hinf : (solutionSet c).Infinite) :
    (solutionSet (c ^ m)).Infinite := by
  have hc_ne1 : c ≠ 1 := by
    rintro rfl
    exact hinf solutionSet_one_finite
  have hcm_ne1 : c ^ m ≠ 1 := by
    intro h1
    have habs : c.natAbs ^ m = 1 := by rw [← Int.natAbs_pow, h1]; rfl
    have habs1 : c.natAbs = 1 := (Nat.pow_eq_one.mp habs).resolve_right hm_pos.ne'
    rcases Int.natAbs_eq c with hpos | hneg
    · exact hc_ne1 (by omega)
    · have hc_m1 : c = -1 := by omega
      rw [hc_m1, hm_odd.neg_one_pow] at h1
      omega
  rw [solutionSet_eq_A hc_ne1] at hinf
  rw [solutionSet_eq_A hcm_ne1]
  have hf_inj : Set.InjOn (fun t => m * t) (A c) :=
    fun _ _ _ _ hxy => Nat.mul_left_cancel hm_pos hxy
  refine (hinf.image hf_inj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact odd_order_power_transfer_mem_A hc_odd hm_pos hm_odd hord ht

/-- Convenience `c % 6 = 5` form of `odd_order_power_transfer_infinite`
(automatically discharges `q = 3`). -/
theorem mod_six_eq_five_order_power_transfer_infinite {c : ℤ} (hc6 : c % 6 = 5)
    {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hord : ∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ m →
      ¬ (q : ℤ) ∣ c ∧ orderOf (4 : ZMod q) ∣ m ∧
        orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m)
    (hinf : (solutionSet c).Infinite) :
    (solutionSet (c ^ m)).Infinite := by
  refine odd_order_power_transfer_infinite (by omega) hm_pos hm_odd ?_ hinf
  intro q hq hqm
  by_cases hq3 : q = 3
  · subst hq3
    have hc_mod3 : (c : ZMod 3) = 2 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (c - 2) 3).2 (by omega : (3 : ℤ) ∣ c - 2)
      push_cast at hz
      exact sub_eq_zero.mp hz
    have h4_ord : orderOf (4 : ZMod 3) = 1 := by
      rw [orderOf_eq_one_iff]; decide
    have h2c_ord : orderOf ((2 : ZMod 3) * (c : ZMod 3)⁻¹) = 1 := by
      rw [hc_mod3, orderOf_eq_one_iff]
      exact mul_inv_cancel₀ (by decide : (2 : ZMod 3) ≠ 0)
    refine ⟨by omega, ?_, ?_⟩
    · rw [h4_ord]; exact one_dvd m
    · rw [h2c_ord]; exact one_dvd m
  · exact hord q hq hq3 hqm

/-! ## 2. Exact Odd-Base Saturation & `c ≡ 1, 3 (mod 6)` Obstructions -/

/-- Exact iff: `odd_order_power_transfer_mem_A` holds iff `m` is odd and the sharp
order divisibility condition holds for ALL odd `t`. -/
theorem odd_order_power_transfer_iff_forall_odd {c : ℤ} (hc_odd : c % 2 = 1)
    {m : ℕ} (_hm_pos : 0 < m) :
    (Odd m ∧ ∀ q : ℕ, q.Prime → q ∣ m →
      ¬ (q : ℤ) ∣ c ∧ orderOf (4 : ZMod q) ∣ m ∧
        orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m) ↔
    ((2 ∣ m → Even c) ∧
      ∀ t : ℕ, Odd t → ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ m →
        ¬ (q : ℤ) ∣ c ∧ orderOf ((2 : ZMod q) ^ t * (c : ZMod q)⁻¹) ∣ m) := by
  constructor
  · rintro ⟨hm_odd, hord⟩
    refine ⟨fun h2 => by exfalso; obtain ⟨u, hu⟩ := hm_odd; omega, ?_⟩
    intro t ht q hq _hq2 hqm
    obtain ⟨hqc, h4m, h2cm⟩ := hord q hq hqm
    refine ⟨hqc, ?_⟩
    obtain ⟨s, rfl⟩ := ht
    have h4_eq : (4 : ZMod q) = (2 : ZMod q) ^ 2 := by norm_num
    have hsplit : (2 : ZMod q) ^ (2 * s + 1) * (c : ZMod q)⁻¹ =
        (4 : ZMod q) ^ s * ((2 : ZMod q) * (c : ZMod q)⁻¹) := by
      rw [pow_add, pow_mul, pow_one, ← h4_eq]; ring
    rw [orderOf_dvd_iff_pow_eq_one, hsplit, mul_pow, ← pow_mul, mul_comm s m, pow_mul,
      orderOf_dvd_iff_pow_eq_one.mp h4m, one_pow, one_mul,
      orderOf_dvd_iff_pow_eq_one.mp h2cm]
  · rintro ⟨h2c, hall⟩
    have hm_odd : Odd m := by
      by_contra hnot
      have h2m : 2 ∣ m := Nat.not_odd_iff_even.mp hnot |>.two_dvd
      obtain ⟨s, hs⟩ := h2c h2m
      omega
    refine ⟨hm_odd, fun q hq hqm => ?_⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨u, hu⟩ := hm_odd
      omega
    obtain ⟨hqc, h1⟩ := hall 1 (by decide) q hq hq2 hqm
    obtain ⟨_, h3⟩ := hall 3 (by decide) q hq hq2 hqm
    rw [pow_one] at h1
    refine ⟨hqc, ?_, h1⟩
    have : Fact q.Prime := ⟨hq⟩
    have hqc0 : (c : ZMod q) ≠ 0 := fun hz =>
      hqc ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).1 hz)
    have h2ne0 : (2 : ZMod q) ≠ 0 := fun hz => hq2 (by
      have hh := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using hz)
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hh)
    have hunit : (2 : ZMod q) * (c : ZMod q)⁻¹ ≠ 0 := mul_ne_zero h2ne0 (inv_ne_zero hqc0)
    have hpow3 : ((2 : ZMod q) ^ 3 * (c : ZMod q)⁻¹) ^ m = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp h3
    have hpow1 : ((2 : ZMod q) * (c : ZMod q)⁻¹) ^ m = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp h1
    have h4_eq : (4 : ZMod q) * ((2 : ZMod q) * (c : ZMod q)⁻¹) =
        (2 : ZMod q) ^ 3 * (c : ZMod q)⁻¹ := by ring
    rw [orderOf_dvd_iff_pow_eq_one]
    have hmul : (4 : ZMod q) ^ m * ((2 : ZMod q) * (c : ZMod q)⁻¹) ^ m = 1 := by
      rw [← mul_pow, h4_eq, hpow3]
    rwa [hpow1, mul_one] at hmul

/-- Any `m > 1` satisfying the sharp odd-base transfer hypotheses forces `3 ∣ m ∧ c % 6 = 5`
(explaining why `c ≡ 1, 3 (mod 6)` admits no nontrivial sharp odd-order transfer). -/
theorem odd_order_power_transfer_forces_mod_six_eq_five {c : ℤ} (hc_odd : c % 2 = 1)
    {m : ℕ} (hm_gt : 1 < m) (hm_odd : Odd m)
    (hord : ∀ q : ℕ, q.Prime → q ∣ m →
      ¬ (q : ℤ) ∣ c ∧ orderOf (4 : ZMod q) ∣ m ∧
        orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m) :
    3 ∣ m ∧ c % 6 = 5 := by
  let q := m.minFac
  have hqp : q.Prime := Nat.minFac_prime hm_gt.ne'
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hq2 : q ≠ 2 := by
    rintro h2
    have h2m : 2 ∣ m := h2 ▸ hqm
    obtain ⟨u, hu⟩ := hm_odd
    omega
  obtain ⟨hqc, h4m, h2cm⟩ := hord q hqp hqm
  have : Fact q.Prime := ⟨hqp⟩
  have h4ne0 : (4 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).1 (by simpa using h0)
    have h4eq : (4 : ℕ) = 2 ^ 2 := by norm_num
    have h2dvd : q ∣ 2 := hqp.dvd_of_dvd_pow (h4eq ▸ hd)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2dvd)
  have h4_dvd_q1 : orderOf (4 : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h4ne0
  have hcop : Nat.Coprime (q - 1) m := coprime_sub_one_of_minFac_eq rfl hm_gt
  have h4_eq1 : orderOf (4 : ZMod q) = 1 :=
    Nat.dvd_one.mp (hcop.coprime_dvd_left h4_dvd_q1 |>.dvd_of_dvd_mul_left
      (by simpa using h4m.trans (dvd_mul_right m 1)))
  have h4z : (4 : ZMod q) = 1 := by
    have hp := pow_orderOf_eq_one (4 : ZMod q)
    rwa [h4_eq1, pow_one] at hp
  have hq_dvd_3 : q ∣ 3 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hsub : (4 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h4z
    rw [show (3 : ℕ) = 4 - 1 by norm_num, Nat.cast_sub (by norm_num)]
    simpa using hsub
  have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp hq_dvd_3
  have h3m : 3 ∣ m := hq3 ▸ hqm
  rw [hq3] at h2cm
  have hc3_ne0 : (c : ZMod 3) ≠ 0 := fun hz =>
    (hq3 ▸ hqc) ((ZMod.intCast_zmod_eq_zero_iff_dvd c 3).1 hz)
  have h2c_ne0 : ((2 : ZMod 3) * (c : ZMod 3)⁻¹) ≠ 0 :=
    mul_ne_zero (by decide) (inv_ne_zero hc3_ne0)
  have h2c_dvd2 : orderOf ((2 : ZMod 3) * (c : ZMod 3)⁻¹) ∣ 2 :=
    ZMod.orderOf_dvd_card_sub_one h2c_ne0
  have hcop2m : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by obtain ⟨u, hu⟩ := hm_odd; omega
  have h2c_eq1 : orderOf ((2 : ZMod 3) * (c : ZMod 3)⁻¹) = 1 :=
    Nat.dvd_one.mp (Nat.dvd_gcd h2c_dvd2 h2cm |>.trans (by rw [hcop2m]))
  have h2c_val : (2 : ZMod 3) * (c : ZMod 3)⁻¹ = 1 := by
    have hp := pow_orderOf_eq_one ((2 : ZMod 3) * (c : ZMod 3)⁻¹)
    rwa [h2c_eq1, pow_one] at hp
  have hc_val3 : (c : ZMod 3) = 2 := by
    have heq := congrArg (· * (c : ZMod 3)) h2c_val
    simpa [mul_assoc, inv_mul_cancel₀ hc3_ne0] using heq.symm
  have h3_dvd_c2 : (3 : ℤ) ∣ c - 2 := by
    have hz : ((c - 2 : ℤ) : ZMod 3) = 0 := by
      push_cast
      rw [hc_val3, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c - 2) 3).1 hz
  exact ⟨h3m, by omega⟩

/-- Witness-level obstruction for universal power transfer on odd `c` (`m > 1`):
`∀ t ∈ A c, m * t ∈ A (c^m)` forces `Odd m`, `(m.minFac : ℤ) ∣ 2 - c`, `¬ (m.minFac : ℤ) ∣ c`,
and `orderOf (2 : ZMod m.minFac) ∣ t - 1` for EVERY `t ∈ A c`. -/
theorem odd_universal_transfer_obstruction {c : ℤ} (hc_odd : c % 2 = 1)
    {m : ℕ} (hm_gt : 1 < m)
    (huniv : ∀ t : ℕ, t ∈ A c → m * t ∈ A (c ^ m)) :
    Odd m ∧ (m.minFac : ℤ) ∣ 2 - c ∧ ¬ (m.minFac : ℤ) ∣ c ∧
      ∀ t : ℕ, t ∈ A c → orderOf (2 : ZMod m.minFac) ∣ t - 1 := by
  have hc0 : c ≠ 0 := by omega
  have hm_pos : 0 < m := by omega
  have h1A : 1 ∈ A c := ⟨by norm_num, by simp⟩
  have hm1 := (exact_power_transfer_mem_A_iff hc0 h1A hm_pos).mp (huniv 1 h1A)
  have hm_odd : Odd m := by
    by_contra hnot
    have h2m : 2 ∣ m := (Nat.not_odd_iff_even.mp hnot).two_dvd
    obtain ⟨s, hs⟩ := hm1.1 h2m
    omega
  let q := m.minFac
  have hqp : q.Prime := Nat.minFac_prime hm_gt.ne'
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hq2 : q ≠ 2 := by
    rintro h2
    have h2m : 2 ∣ m := h2 ▸ hqm
    obtain ⟨u, hu⟩ := hm_odd; omega
  have : Fact q.Prime := ⟨hqp⟩
  have hcop : Nat.Coprime (q - 1) m := coprime_sub_one_of_minFac_eq rfl hm_gt
  have ht_ord1 : ∀ t : ℕ, t ∈ A c →
      ¬ (q : ℤ) ∣ c ∧ orderOf ((2 : ZMod q) ^ t * (c : ZMod q)⁻¹) = 1 := by
    intro t ht
    have hmt := (exact_power_transfer_mem_A_iff hc0 ht hm_pos).mp (huniv t ht)
    obtain ⟨hqc, hord_dvd⟩ := hmt.2 q hqp hq2 hqm
    refine ⟨hqc, ?_⟩
    have : Fact q.Prime := ⟨hqp⟩
    have hqc0 : (c : ZMod q) ≠ 0 := fun hz =>
      hqc ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).1 hz)
    have h2ne0 : (2 : ZMod q) ≠ 0 := fun hz => hq2 (by
      have hh := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using hz)
      exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hh)
    have hbase_ne0 : (2 : ZMod q) ^ t * (c : ZMod q)⁻¹ ≠ 0 :=
      mul_ne_zero (pow_ne_zero t h2ne0) (inv_ne_zero hqc0)
    have hdvd_q1 : orderOf ((2 : ZMod q) ^ t * (c : ZMod q)⁻¹) ∣ q - 1 :=
      ZMod.orderOf_dvd_card_sub_one hbase_ne0
    exact Nat.dvd_one.mp (Nat.dvd_gcd hdvd_q1 hord_dvd |>.trans (by rw [hcop]))
  obtain ⟨hqc, h1_ord⟩ := ht_ord1 1 h1A
  have h1_val : (2 : ZMod q) * (c : ZMod q)⁻¹ = 1 := by
    have hp := pow_orderOf_eq_one ((2 : ZMod q) ^ 1 * (c : ZMod q)⁻¹)
    rw [h1_ord, pow_one] at hp
    simpa using hp
  have hqc0 : (c : ZMod q) ≠ 0 := fun hz =>
    hqc ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).1 hz)
  have hc_eq2 : (c : ZMod q) = 2 := by
    have heq := congrArg (· * (c : ZMod q)) h1_val
    simpa [mul_assoc, inv_mul_cancel₀ hqc0] using heq.symm
  have hq_dvd_2c : (q : ℤ) ∣ 2 - c := by
    have hz : ((2 - c : ℤ) : ZMod q) = 0 := by
      push_cast
      rw [hc_eq2, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (2 - c) q).1 hz
  refine ⟨hm_odd, hq_dvd_2c, hqc, fun t ht => ?_⟩
  obtain ⟨_, ht_ord⟩ := ht_ord1 t ht
  have ht_val : (2 : ZMod q) ^ t * (c : ZMod q)⁻¹ = 1 := by
    have hp := pow_orderOf_eq_one ((2 : ZMod q) ^ t * (c : ZMod q)⁻¹)
    rwa [ht_ord, pow_one] at hp
  have ht_pos : 1 ≤ t := ht.1
  have h2ne0 : (2 : ZMod q) ≠ 0 := fun hz => hq2 (by
    have hh := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using hz)
    exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hh)
  have h2t : (2 : ZMod q) ^ t = 2 := by
    have heq := congrArg (· * (c : ZMod q)) ht_val
    have h2inv : (2 : ZMod q)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne0
    simpa [mul_assoc, h2inv, hc_eq2] using heq
  have h2t1 : (2 : ZMod q) ^ (t - 1) = 1 := by
    have hsplit : (2 : ZMod q) ^ (t - 1) * 2 = 1 * 2 := by
      calc (2 : ZMod q) ^ (t - 1) * 2 = (2 : ZMod q) ^ t := by
            rw [← pow_succ, Nat.sub_add_cancel ht_pos]
        _ = 1 * 2 := by rw [one_mul, h2t]
    exact mul_right_cancel₀ h2ne0 hsplit
  exact orderOf_dvd_iff_pow_eq_one.mpr h2t1

/-- Unconditional `c = 3` obstruction: for `m ≥ 1`, `m ∈ A (3 ^ m) → m = 1`.
Hence no `m > 1` satisfies `∀ t ∈ A 3, m * t ∈ A (3 ^ m)`. -/
theorem three_base_no_nontrivial_power_transfer {m : ℕ} (hm_pos : 0 < m)
    (hm : m ∈ A ((3 : ℤ) ^ m)) : m = 1 := by
  by_contra hne
  have hm_gt : 1 < m := by omega
  have h3odd : Odd ((3 : ℤ) ^ m) := (by decide : Odd (3 : ℤ)).pow
  obtain ⟨s, hs⟩ := h3odd
  have h3mod : ((3 : ℤ) ^ m) % 2 = 1 := by rw [hs]; omega
  have hm_odd : Odd m := odd_of_mem_A_of_odd h3mod hm
  let q := m.minFac
  have hqp : q.Prime := Nat.minFac_prime hm_gt.ne'
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hq2 : q ≠ 2 := by
    rintro h2
    have h2m : 2 ∣ m := h2 ▸ hqm
    obtain ⟨u, hu⟩ := hm_odd; omega
  have hqm_dvd : (q : ℤ) ∣ (2 : ℤ) ^ m - (3 : ℤ) ^ m :=
    (Int.natCast_dvd_natCast.mpr hqm).trans hm.2
  have hq3 : q ≠ 3 := by
    intro hq3eq
    have h3_dvd_2m : (3 : ℤ) ∣ (2 : ℤ) ^ m := by
      have h3m : (3 : ℤ) ∣ (3 : ℤ) ^ m := dvd_pow_self _ hm_pos.ne'
      have hqm_dvd3 : (3 : ℤ) ∣ (2 : ℤ) ^ m - (3 : ℤ) ^ m := by
        rwa [hq3eq] at hqm_dvd
      simpa using dvd_add hqm_dvd3 h3m
    have h3_nat : 3 ∣ 2 ^ m := by exact_mod_cast h3_dvd_2m
    have := Nat.prime_three.dvd_of_dvd_pow h3_nat
    omega
  have : Fact q.Prime := ⟨hqp⟩
  have h3ne0 : (3 : ZMod q) ≠ 0 := fun hz => hq3 (by
    have hh := (ZMod.natCast_eq_zero_iff 3 q).1 (by simpa using hz)
    exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp hh)
  have h2ne0 : (2 : ZMod q) ≠ 0 := fun hz => hq2 (by
    have hh := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using hz)
    exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hh)
  have hz : (((2 : ℤ) ^ m - (3 : ℤ) ^ m : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ m - (3 : ℤ) ^ m) q).2 hqm_dvd
  push_cast at hz
  have hpow_eq : (2 : ZMod q) ^ m = (3 : ZMod q) ^ m := sub_eq_zero.mp hz
  have hpow_unit : ((2 : ZMod q) * (3 : ZMod q)⁻¹) ^ m = 1 := by
    rw [mul_pow, hpow_eq, inv_pow, mul_inv_cancel₀ (pow_ne_zero m h3ne0)]
  have hord_dvd_m : orderOf ((2 : ZMod q) * (3 : ZMod q)⁻¹) ∣ m :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow_unit
  have hord_dvd_q1 : orderOf ((2 : ZMod q) * (3 : ZMod q)⁻¹) ∣ q - 1 :=
    ZMod.orderOf_dvd_card_sub_one (mul_ne_zero h2ne0 (inv_ne_zero h3ne0))
  have hcop : Nat.Coprime (q - 1) m := coprime_sub_one_of_minFac_eq rfl hm_gt
  have hord1 : orderOf ((2 : ZMod q) * (3 : ZMod q)⁻¹) = 1 :=
    Nat.dvd_one.mp (Nat.dvd_gcd hord_dvd_q1 hord_dvd_m |>.trans (by rw [hcop]))
  have h23 : (2 : ZMod q) * (3 : ZMod q)⁻¹ = 1 := by
    have hp := pow_orderOf_eq_one ((2 : ZMod q) * (3 : ZMod q)⁻¹)
    rwa [hord1, pow_one] at hp
  have h2_eq_3 : (2 : ZMod q) = 3 := by
    have heq := congrArg (· * (3 : ZMod q)) h23
    simpa [mul_assoc, inv_mul_cancel₀ h3ne0] using heq
  have hq_dvd1 : q ∣ 1 := by
    have hsub : ((1 : ℕ) : ZMod q) = 0 := by
      have h : (3 : ZMod q) - 2 = 0 := sub_eq_zero.mpr h2_eq_3.symm
      norm_num at h
    exact (ZMod.natCast_eq_zero_iff 1 q).1 hsub
  exact hqp.not_dvd_one hq_dvd1

/-! ## 3. Even-Base Saturation, Sign Collapse, and Gap-Prime Transfer -/

/-- Exact iff sharpness of `even_order_power_transfer_mem_A`:
when `Even c` (`c ≠ 0`), universal transfer `∀ t ∈ A c, m * t ∈ A (c^m)` is equivalent to
the `ord_p(2) ∣ m ∧ ord_p(c) ∣ m` condition. -/
theorem even_universal_power_transfer_iff {c : ℤ} (hc_even : Even c) (hc0 : c ≠ 0)
    {m : ℕ} (hm_pos : 0 < m) :
    (∀ t : ℕ, t ∈ A c → m * t ∈ A (c ^ m)) ↔
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
        ¬ (p : ℤ) ∣ c ∧ orderOf (2 : ZMod p) ∣ m ∧ orderOf (c : ZMod p) ∣ m := by
  constructor
  · intro huniv p hp hp2 hpm
    have h1A : 1 ∈ A c := ⟨by norm_num, by simp⟩
    have h2A : 2 ∈ A c := ⟨by norm_num, by
      obtain ⟨s, hs⟩ := hc_even
      refine ⟨2 - s, ?_⟩
      omega⟩
    have h1m := (exact_power_transfer_mem_A_iff hc0 h1A hm_pos).mp (huniv 1 h1A)
    have h2m := (exact_power_transfer_mem_A_iff hc0 h2A hm_pos).mp (huniv 2 h2A)
    obtain ⟨hpc, hord1⟩ := h1m.2 p hp hp2 hpm
    obtain ⟨_, hord2⟩ := h2m.2 p hp hp2 hpm
    refine ⟨hpc, ?_, ?_⟩
    · have hp1 : ((2 : ZMod p) * (c : ZMod p)⁻¹) ^ m = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by simpa using hord1)
      have hp2m : ((2 : ZMod p) ^ 2 * (c : ZMod p)⁻¹) ^ m = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hord2
      have h2_eq : (2 : ZMod p) * ((2 : ZMod p) * (c : ZMod p)⁻¹) =
          (2 : ZMod p) ^ 2 * (c : ZMod p)⁻¹ := by ring
      rw [orderOf_dvd_iff_pow_eq_one]
      have hmul : (2 : ZMod p) ^ m * ((2 : ZMod p) * (c : ZMod p)⁻¹) ^ m = 1 := by
        rw [← mul_pow, h2_eq, hp2m]
      rwa [hp1, mul_one] at hmul
    · have hp1 : ((2 : ZMod p) * (c : ZMod p)⁻¹) ^ m = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by simpa using hord1)
      have hp2m : ((2 : ZMod p) ^ 2 * (c : ZMod p)⁻¹) ^ m = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hord2
      have h2m_eq : (2 : ZMod p) ^ m = 1 := by
        have h2_eq : (2 : ZMod p) * ((2 : ZMod p) * (c : ZMod p)⁻¹) =
            (2 : ZMod p) ^ 2 * (c : ZMod p)⁻¹ := by ring
        have hmul : (2 : ZMod p) ^ m * ((2 : ZMod p) * (c : ZMod p)⁻¹) ^ m = 1 := by
          rw [← mul_pow, h2_eq, hp2m]
        rwa [hp1, mul_one] at hmul
      have : Fact p.Prime := ⟨hp⟩
      have hpc0 : (c : ZMod p) ≠ 0 := fun hz =>
        hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 hz)
      have hmul_c : ((2 : ZMod p) * (c : ZMod p)⁻¹) * (c : ZMod p) = (2 : ZMod p) := by
        rw [mul_assoc, inv_mul_cancel₀ hpc0, mul_one]
      rw [orderOf_dvd_iff_pow_eq_one]
      have heq : 1 * (c : ZMod p) ^ m = 1 := by
        calc 1 * (c : ZMod p) ^ m
            = ((2 : ZMod p) * (c : ZMod p)⁻¹) ^ m * (c : ZMod p) ^ m := by rw [hp1]
          _ = (((2 : ZMod p) * (c : ZMod p)⁻¹) * (c : ZMod p)) ^ m := by rw [← mul_pow]
          _ = (2 : ZMod p) ^ m := by rw [hmul_c]
          _ = 1 := h2m_eq
      simpa using heq
  · intro hord t ht
    exact even_order_power_transfer_mem_A hc_even hc0 hm_pos hord ht

/-- Every `m > 1` passing `even_order_power_transfer` forces `Even m` and `0 < c ^ m`
(so even negative seeds never transfer to negative targets for `m > 1`). -/
theorem even_order_power_transfer_forces_even_m {c : ℤ} (_hc_even : Even c) (hc0 : c ≠ 0)
    {m : ℕ} (hm_gt : 1 < m)
    (hord : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
      ¬ (p : ℤ) ∣ c ∧ orderOf (2 : ZMod p) ∣ m ∧ orderOf (c : ZMod p) ∣ m) :
    Even m ∧ 0 < c ^ m := by
  have hm_even : Even m := by
    by_contra hnot
    have hm_odd : Odd m := Nat.not_even_iff_odd.mp hnot
    let q := m.minFac
    have hqp : q.Prime := Nat.minFac_prime hm_gt.ne'
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hq2 : q ≠ 2 := by
      rintro h2
      have h2m : 2 ∣ m := h2 ▸ hqm
      obtain ⟨u, hu⟩ := hm_odd; omega
    obtain ⟨_, h2m, _⟩ := hord q hqp hq2 hqm
    have : Fact q.Prime := ⟨hqp⟩
    have h2ne0 : (2 : ZMod q) ≠ 0 := fun hz => hq2 (by
      have hh := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using hz)
      exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hh)
    have hord_q1 : orderOf (2 : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0
    have hcop : Nat.Coprime (q - 1) m := coprime_sub_one_of_minFac_eq rfl hm_gt
    have hord1 : orderOf (2 : ZMod q) = 1 :=
      Nat.dvd_one.mp (Nat.dvd_gcd hord_q1 h2m |>.trans (by rw [hcop]))
    have h21 : (2 : ZMod q) = 1 := by
      have hp := pow_orderOf_eq_one (2 : ZMod q)
      rwa [hord1, pow_one] at hp
    have hq_dvd1 : q ∣ 1 := by
      have hsub : ((1 : ℕ) : ZMod q) = 0 := by
        have h : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h21
        norm_num at h
      exact (ZMod.natCast_eq_zero_iff 1 q).1 hsub
    exact hqp.not_dvd_one hq_dvd1
  refine ⟨hm_even, ?_⟩
  obtain ⟨r, hr⟩ := hm_even
  rw [show m = 2 * r by omega, pow_mul]
  have hsq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
  exact pow_pos hsq_pos r

/-- Multi-step composition closure: two consecutive `even_order_power_transfer` steps
`c → c^{m₁} → (c^{m₁})^{m₂}` collapse into a single step at `m₁ * m₂`. -/
theorem even_order_power_transfer_mul_closed {c : ℤ} {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (_hm₂ : 0 < m₂)
    (h₁ : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m₁ →
      ¬ (p : ℤ) ∣ c ∧ orderOf (2 : ZMod p) ∣ m₁ ∧ orderOf (c : ZMod p) ∣ m₁)
    (h₂ : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m₂ →
      ¬ (p : ℤ) ∣ c ^ m₁ ∧ orderOf (2 : ZMod p) ∣ m₂ ∧
        orderOf ((c ^ m₁ : ℤ) : ZMod p) ∣ m₂) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m₁ * m₂ →
      ¬ (p : ℤ) ∣ c ∧ orderOf (2 : ZMod p) ∣ m₁ * m₂ ∧ orderOf (c : ZMod p) ∣ m₁ * m₂ := by
  intro p hp hp2 hpm
  rcases hp.dvd_mul.mp hpm with h1 | h2
  · obtain ⟨hpc, h2d, hcd⟩ := h₁ p hp hp2 h1
    exact ⟨hpc, h2d.trans (dvd_mul_right m₁ m₂), hcd.trans (dvd_mul_right m₁ m₂)⟩
  · obtain ⟨hpcm, h2d, hcm_d⟩ := h₂ p hp hp2 h2
    have hpc : ¬ (p : ℤ) ∣ c := fun hdiv =>
      hpcm (hdiv.trans (dvd_pow_self c hm₁.ne'))
    refine ⟨hpc, h2d.trans (dvd_mul_left m₂ m₁), ?_⟩
    rw [orderOf_dvd_iff_pow_eq_one]
    have hpow := orderOf_dvd_iff_pow_eq_one.mp hcm_d
    simpa [pow_mul] using hpow

/-- Gap-prime power-transfer characterization (completing Bridge docstring item 5):
for odd prime `ℓ ∣ 2 - k`, `r ≥ 1`, `t ∈ A k`:
`ℓ^r * t ∈ A (k ^ (ℓ^r)) ↔ orderOf (2 : ZMod ℓ) ∣ t - 1`. -/
theorem gap_prime_power_transfer_iff {k : ℤ} (hk0 : k ≠ 0) {ℓ r t : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hr : 1 ≤ r)
    (hdvd : (ℓ : ℤ) ∣ 2 - k) (ht : t ∈ A k) :
    ℓ ^ r * t ∈ A (k ^ (ℓ ^ r)) ↔ orderOf (2 : ZMod ℓ) ∣ t - 1 := by
  have hm_pos : 0 < ℓ ^ r := pow_pos hℓ.pos r
  rw [exact_power_transfer_mem_A_iff hk0 ht hm_pos]
  have hnot2 : ¬ 2 ∣ ℓ ^ r := fun h => by
    have h2ℓ : 2 ∣ ℓ := Nat.prime_two.dvd_of_dvd_pow h
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h2ℓ).symm
  have hℓk : ¬ (ℓ : ℤ) ∣ k := not_int_prime_dvd_of_dvd_two_sub hℓ hℓ2 hdvd
  have hk_eq2 : (k : ZMod ℓ) = 2 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 - k) ℓ).2 hdvd
    push_cast at hz
    exact (sub_eq_zero.mp hz).symm
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h2ne0 : (2 : ZMod ℓ) ≠ 0 := fun hz => hℓ2 (by
    have hh := (ZMod.natCast_eq_zero_iff 2 ℓ).1 (by simpa using hz)
    exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hh)
  have hpow_base : (2 : ZMod ℓ) ^ t * (k : ZMod ℓ)⁻¹ = (2 : ZMod ℓ) ^ (t - 1) := by
    have ht1 : 1 ≤ t := ht.1
    rw [hk_eq2]
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ h2ne0, mul_one]
  constructor
  · rintro ⟨_, hfor⟩
    have hℓ_dvd : ℓ ∣ ℓ ^ r := dvd_pow_self ℓ (by omega)
    obtain ⟨_, hord_dvd⟩ := hfor ℓ hℓ hℓ2 hℓ_dvd
    rw [hpow_base] at hord_dvd
    have hord_dvd_ell1 : orderOf ((2 : ZMod ℓ) ^ (t - 1)) ∣ ℓ - 1 :=
      ZMod.orderOf_dvd_card_sub_one (pow_ne_zero (t - 1) h2ne0)
    have hcop_ell : Nat.Coprime (ℓ - 1) (ℓ ^ r) := by
      refine (Nat.Coprime.symm (hℓ.coprime_iff_not_dvd.mpr fun h => ?_)).pow_right r
      have hle := Nat.le_of_dvd (by have := hℓ.two_le; omega) h
      have := hℓ.two_le
      omega
    have hord1 : orderOf ((2 : ZMod ℓ) ^ (t - 1)) = 1 :=
      Nat.dvd_one.mp (Nat.dvd_gcd hord_dvd_ell1 hord_dvd |>.trans (by rw [hcop_ell]))
    have h2t1 : (2 : ZMod ℓ) ^ (t - 1) = 1 := by
      have hp := pow_orderOf_eq_one ((2 : ZMod ℓ) ^ (t - 1))
      rwa [hord1, pow_one] at hp
    exact orderOf_dvd_iff_pow_eq_one.mpr h2t1
  · intro hord_t1
    refine ⟨fun h2 => absurd h2 hnot2, ?_⟩
    intro p hp hp2 hpm
    have hpℓ : p = ℓ := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow hpm)
    subst hpℓ
    refine ⟨hℓk, ?_⟩
    rw [hpow_base, orderOf_dvd_iff_pow_eq_one.mp hord_t1, orderOf_one]
    exact one_dvd _

/-- **Two explicit solutions from a prime dividing `2 - k`:**
if `ℓ` is an odd prime, `ℓ ∣ 2 - k`, `k ≠ 0`, and `r ≥ 1`, then both `ℓ^r` and `ℓ^(r+1)`
belong to `A (k ^ (ℓ^r))` (and both exceed `1`). This is the multiplicity corollary of
`gap_prime_power_transfer_iff`. -/
theorem gap_prime_pow_two_mem_A {k : ℤ} (hk0 : k ≠ 0) {ℓ r : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hr : 1 ≤ r) (hdvd : (ℓ : ℤ) ∣ 2 - k) :
    1 < ℓ ^ r ∧ 1 < ℓ ^ (r + 1) ∧ ℓ ^ r ≠ ℓ ^ (r + 1) ∧
      ℓ ^ r ∈ A (k ^ (ℓ ^ r)) ∧ ℓ ^ (r + 1) ∈ A (k ^ (ℓ ^ r)) := by
  have h1A : 1 ∈ A k := ⟨by norm_num, by simp⟩
  have hℓA : ℓ ∈ A k := (prime_mem_A_iff hℓ).mpr hdvd
  have h1mem : ℓ ^ r ∈ A (k ^ (ℓ ^ r)) := by
    have h := (gap_prime_power_transfer_iff hk0 hℓ hℓ2 hr hdvd h1A).mpr (by simp)
    simpa using h
  have hℓmem : ℓ ^ (r + 1) ∈ A (k ^ (ℓ ^ r)) := by
    have h := (gap_prime_power_transfer_iff hk0 hℓ hℓ2 hr hdvd hℓA).mpr ?_
    · simpa [pow_succ] using h
    · have : Fact ℓ.Prime := ⟨hℓ⟩
      exact ZMod.orderOf_dvd_card_sub_one (by
        intro h0
        have h2ℓ : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).1 (by simpa using h0)
        exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2ℓ))
  have hgt : 1 < ℓ ^ r := one_lt_pow₀ hℓ.one_lt (by omega)
  have hgt' : 1 < ℓ ^ (r + 1) := one_lt_pow₀ hℓ.one_lt (by omega)
  have hne : ℓ ^ r ≠ ℓ ^ (r + 1) := by
    intro h
    have h' : ℓ ^ r * 1 = ℓ ^ r * ℓ := by simpa [pow_succ] using h
    have h1ℓ : 1 = ℓ := Nat.mul_left_cancel (pow_pos hℓ.pos r) h'
    exact hℓ.ne_one h1ℓ.symm
  exact ⟨hgt, hgt', hne, h1mem, hℓmem⟩

/-- Explicit `p = 3`, `q = 5` CRT family for `k = 2 + 3^m` with `m ≡ 0 (mod 4)`:
both `3` and `15` lie in `A (2 + 3^m)`. (Here `k ≡ 5 (mod 6)`, so this is outside the
prime-power gap; it is included because the prompt asks specifically about `2 ± 3^m`.) -/
theorem fifteen_mem_A_two_add_three_pow (t : ℕ) :
    3 ∈ A (2 + (3 : ℤ) ^ (4 + 4 * t)) ∧ 15 ∈ A (2 + (3 : ℤ) ^ (4 + 4 * t)) := by
  have hres := crt_prime_pair_gap_family_signed_mem_A (σ := 1) (p := 3) (q := 5) (e₀ := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t
  dsimp at hres
  have hexp : 4 + (5 - 1) * t = 4 + 4 * t := by ring
  rw [hexp] at hres
  exact ⟨by simpa using hres.2.2.2.1,
    by simpa [show 3 * 5 = 15 by norm_num] using hres.2.2.2.2⟩

/-- Explicit `p = 3`, `q = 5` CRT family for `k = 2 - 3^m` with `m ≡ 2 (mod 4)`:
both `3` and `15` lie in `A (2 - 3^m)`. Again `k ≡ 5 (mod 6)`. -/
theorem fifteen_mem_A_two_sub_three_pow (t : ℕ) :
    3 ∈ A (2 - (3 : ℤ) ^ (2 + 4 * t)) ∧ 15 ∈ A (2 - (3 : ℤ) ^ (2 + 4 * t)) := by
  have hres := crt_prime_pair_gap_family_signed_mem_A (σ := -1) (p := 3) (q := 5) (e₀ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t
  dsimp at hres
  have hexp : 2 + (5 - 1) * t = 2 + 4 * t := by ring
  rw [hexp] at hres
  have hk : (2 : ℤ) + (-1 : ℤ) * (3 : ℤ) ^ (2 + 4 * t) = 2 - (3 : ℤ) ^ (2 + 4 * t) := by
    ring
  rw [hk] at hres
  exact ⟨hres.2.2.2.1, by simpa [show 3 * 5 = 15 by norm_num] using hres.2.2.2.2⟩

/-! ## 4. Concrete Separations Outside `mod_six_eq_five_pow_quad_chain_infinite` -/

/-- Concrete separation at `c = -91`, `m = 657 = 3^2 * 73`:
`(73 - 1)/2 = 36` is even and does NOT divide `657`, yet `ord_73(4) = 9 ∣ 657`
and `ord_73(2 * (-91)⁻¹) = 3 ∣ 657`. -/
theorem neg_ninety_one_pow_657_infinite
    (hinf : (solutionSet (-91)).Infinite) :
    (solutionSet ((-91 : ℤ) ^ 657)).Infinite := by
  refine mod_six_eq_five_order_power_transfer_infinite (c := -91) (m := 657)
    (by decide) (by decide) (by decide) ?_ hinf
  intro q hq hq3 hqm
  have hq73 : q = 73 := by
    have hfac : 657 = 3 ^ 2 * 73 := by norm_num
    rw [hfac] at hqm
    rcases hq.dvd_mul.mp hqm with h3 | h73
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)) hq3
    · exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 73)).mp h73
  subst hq73
  refine ⟨by decide, ?_, ?_⟩
  · rw [orderOf_dvd_iff_pow_eq_one]; decide
  · rw [orderOf_dvd_iff_pow_eq_one]
    have hbase : (2 * ((-91 : ℤ) : ZMod 73)⁻¹) = 8 := by
      have : Fact (Nat.Prime 73) := ⟨by decide⟩
      have ha0 : ((-91 : ℤ) : ZMod 73) ≠ 0 := by
        intro h
        have hdvd : (73 : ℤ) ∣ -91 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-91) 73).1 h
        norm_num at hdvd
      have h91 : ((-91 : ℤ) : ZMod 73) = 55 := by
        change ((-91 : ℤ) : ZMod 73) = ((55 : ℤ) : ZMod 73)
        rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
        norm_num
      rw [h91]
      have h55 : (55 : ZMod 73) ≠ 0 := by
        intro h
        have hdvd : (73 : ℤ) ∣ 55 := (ZMod.intCast_zmod_eq_zero_iff_dvd 55 73).1 h
        norm_num at hdvd
      have h8a : (8 : ZMod 73) * 55 = 2 := by
        change ((8 : ℕ) : ZMod 73) * ((55 : ℕ) : ZMod 73) = ((2 : ℕ) : ZMod 73)
        rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      calc 2 * (55 : ZMod 73)⁻¹
          = ((8 : ZMod 73) * 55) * (55 : ZMod 73)⁻¹ := by rw [h8a]
        _ = 8 * ((55 : ZMod 73) * (55 : ZMod 73)⁻¹) := by ring
        _ = 8 := by rw [mul_inv_cancel₀ h55, mul_one]
    rw [hbase]
    have h9 : (8 : ZMod 73) ^ 9 = 1 := by decide
    rw [show 657 = 9 * 73 by norm_num, pow_mul, h9, one_pow]

/-- Concrete separation at `c = 53`, `m = 5414031 = 3^2 * 7 * 19 * 4523`:
`(4523 - 1)/2 = 2261 = 7 * 17 * 19` is blocked from all quadratic chains by `17`,
yet `ord_4523(4) = ord_4523(2 * 53⁻¹) = 133 = 7 * 19 ∣ 5414031`. -/
theorem fifty_three_pow_5414031_infinite
    (hinf : (solutionSet 53).Infinite) :
    (solutionSet ((53 : ℤ) ^ 5414031)).Infinite := by
  refine mod_six_eq_five_order_power_transfer_infinite (c := 53) (m := 5414031)
    (by decide) (by decide) (by decide) ?_ hinf
  intro q hq hq3 hqm
  have hfac : 5414031 = 3 ^ 2 * (7 * (19 * 4523)) := by norm_num
  rw [hfac] at hqm
  rcases hq.dvd_mul.mp hqm with h3 | hrest
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)) hq3
  · rcases hq.dvd_mul.mp hrest with h7 | hrest2
    · have hq7 : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h7
      subst hq7
      refine ⟨by decide, ?_, ?_⟩
      · rw [orderOf_dvd_iff_pow_eq_one]; decide
      · rw [orderOf_dvd_iff_pow_eq_one]
        have h53_ne0 : ((53 : ℤ) : ZMod 7) ≠ 0 := by clear * -; decide
        have hmul : (4 : ZMod 7) * ((53 : ℤ) : ZMod 7) = 2 := by clear * -; decide
        have hinv : (2 : ZMod 7) * ((53 : ℤ) : ZMod 7)⁻¹ = 4 := by
          haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
          calc (2 : ZMod 7) * ((53 : ℤ) : ZMod 7)⁻¹
              = ((4 : ZMod 7) * ((53 : ℤ) : ZMod 7)) * ((53 : ℤ) : ZMod 7)⁻¹ := by rw [hmul]
            _ = 4 * (((53 : ℤ) : ZMod 7) * ((53 : ℤ) : ZMod 7)⁻¹) := by ring
            _ = 4 := by rw [mul_inv_cancel₀ h53_ne0, mul_one]
        rw [hinv]
        have h3 : (4 : ZMod 7) ^ 3 = 1 := by clear * -; decide
        rw [show 5414031 = 3 * 1804677 by norm_num, pow_mul, h3, one_pow]
    · rcases hq.dvd_mul.mp hrest2 with h19 | h4523
      · have hq19 : q = 19 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 19)).mp h19
        subst hq19
        refine ⟨by decide, ?_, ?_⟩
        · rw [orderOf_dvd_iff_pow_eq_one]; decide
        · rw [orderOf_dvd_iff_pow_eq_one]
          have h53_ne0 : ((53 : ℤ) : ZMod 19) ≠ 0 := by clear * -; decide
          have hmul : (9 : ZMod 19) * ((53 : ℤ) : ZMod 19) = 2 := by clear * -; decide
          have hinv : (2 : ZMod 19) * ((53 : ℤ) : ZMod 19)⁻¹ = 9 := by
            haveI : Fact (Nat.Prime 19) := ⟨by decide⟩
            calc (2 : ZMod 19) * ((53 : ℤ) : ZMod 19)⁻¹
                = ((9 : ZMod 19) * ((53 : ℤ) : ZMod 19)) * ((53 : ℤ) : ZMod 19)⁻¹ := by rw [hmul]
              _ = 9 * (((53 : ℤ) : ZMod 19) * ((53 : ℤ) : ZMod 19)⁻¹) := by ring
              _ = 9 := by rw [mul_inv_cancel₀ h53_ne0, mul_one]
          rw [hinv]
          have h9 : (9 : ZMod 19) ^ 9 = 1 := by clear * -; decide
          rw [show 5414031 = 9 * 601559 by norm_num, pow_mul, h9, one_pow]
      · have hq4523 : q = 4523 :=
          (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4523)).mp h4523
        subst hq4523
        refine ⟨by decide, ?_, ?_⟩
        · rw [orderOf_dvd_iff_pow_eq_one]
          have h19 : (4 : ZMod 4523) ^ 19 = 4187 := by clear * -; decide
          have h7 : (4187 : ZMod 4523) ^ 7 = 1 := by clear * -; decide
          have h133 : (4 : ZMod 4523) ^ 133 = 1 := by
            rw [show (133 : ℕ) = 19 * 7 by norm_num, pow_mul, h19, h7]
          rw [show 5414031 = 133 * 40707 by norm_num, pow_mul, h133, one_pow]
        · rw [orderOf_dvd_iff_pow_eq_one]
          have h53_ne0 : ((53 : ℤ) : ZMod 4523) ≠ 0 := by clear * -; decide
          have hmul : (4011 : ZMod 4523) * ((53 : ℤ) : ZMod 4523) = 2 := by clear * -; decide
          have hinv : (2 : ZMod 4523) * ((53 : ℤ) : ZMod 4523)⁻¹ = 4011 := by
            haveI : Fact (Nat.Prime 4523) := ⟨by norm_num⟩
            calc (2 : ZMod 4523) * ((53 : ℤ) : ZMod 4523)⁻¹
                = ((4011 : ZMod 4523) * ((53 : ℤ) : ZMod 4523)) *
                    ((53 : ℤ) : ZMod 4523)⁻¹ := by rw [hmul]
              _ = 4011 * (((53 : ℤ) : ZMod 4523) * ((53 : ℤ) : ZMod 4523)⁻¹) := by ring
              _ = 4011 := by rw [mul_inv_cancel₀ h53_ne0, mul_one]
          rw [hinv]
          have h19 : (4011 : ZMod 4523) ^ 19 = 4187 := by clear * -; decide
          have h7 : (4187 : ZMod 4523) ^ 7 = 1 := by clear * -; decide
          have h133 : (4011 : ZMod 4523) ^ 133 = 1 := by
            rw [show (133 : ℕ) = 19 * 7 by norm_num, pow_mul, h19, h7]
          rw [show 5414031 = 133 * 40707 by norm_num, pow_mul, h133, one_pow]

end ProofGen.Erdos479
