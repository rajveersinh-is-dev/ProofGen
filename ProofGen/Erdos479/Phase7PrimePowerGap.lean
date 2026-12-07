module

public import ProofGen.Erdos479.Phase6PrimePowerGap

/-!
# Erdős Problem 479: Phase 7 — Prime-Power Gap Classification & Generalized Power Transfers

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 7 Track B theorems:

1. **Complete Prime-Power Gap Classification & `gcd(n, 6) = 1` Law:**
   - `gap_coprime_six_mem_A`: for EVERY `k` with `k % 6 = 1 ∨ k % 6 = 3` (in particular the
     entire prime-power gap `|2 - k| = p^e` with `p ≥ 5`), every `n ∈ A k` satisfies
     `Nat.Coprime n 6`.
   - `gap_four_way_classification`: exact 4-case disjoint classification of the `p ≥ 5`
     prime-power gap across signs `±` and `k % 6 ∈ {1, 3}`.
2. **Three-Witness Arithmetic Progressions in Both Gap Residue Classes:**
   - `three_sols_two_sub_five_pow_mod_144`: for `m % 144 = 28`, `(2 - 5^m) % 6 = 1` and
     `5, 85, 185 ∈ A (2 - 5^m)`.
   - `three_sols_two_add_five_pow_mod_592`: for `m % 592 = 36`, `(2 + 5^m) % 6 = 3` and
     `5, 85, 745 ∈ A (2 + 5^m)`.
     (Note: these cover infinite families of gap parameters `k`, NOT fixed-`k` infinitude.)
3. **Generalized Power Transfers (Beyond `(c ≡ 5 mod 6, 3^r)` and Beyond `p - 1 ∣ m`):**
   - `mod_six_eq_five_pow_quad_chain_mem_A` & `mod_six_eq_five_pow_quad_chain_infinite`:
     for `c % 6 = 5` and any odd `m ≥ 1` where every prime `q ∣ m` (`q ≠ 3`) satisfies
     `¬ (q : ℤ) ∣ c`, `(q - 1) / 2 ∣ m`, and `((2 * c : ℤ) : ZMod q) ^ ((q - 1) / 2) = 1`,
     `(solutionSet c).Infinite → (solutionSet (c ^ m)).Infinite`.
   - `mod_six_eq_five_pow_three_mul_seven_infinite`: explicit instantiation `m = 3^r * 7^a`.
   - `even_order_power_transfer_mem_A` & `even_order_power_transfer_infinite`:
     sharp order-based even-base transfer requiring `orderOf (2 : ZMod p) ∣ m ∧
     orderOf (c : ZMod p) ∣ m` instead of `p - 1 ∣ m`.
4. **Impossibility of Negative-Target Direct Multiplicative Infinitude Transfer:**
   - `finite_neg_power_transfer_domain`: for EVERY `c ≠ 0` and EVERY `m ≥ 1`,
     `{t : ℕ | t ∈ A c ∧ m * t ∈ A (-(c ^ m))}.Finite` (bounded by `c.natAbs`).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Prime-Power Gap Coprimality & 4-Way Classification -/

/-- Every `n ∈ A k` for `k % 6 = 1 ∨ k % 6 = 3` (including the entire prime-power gap)
satisfies `Nat.Coprime n 6` (`¬ 2 ∣ n` and `¬ 3 ∣ n`). -/
theorem gap_coprime_six_mem_A {k : ℤ} (hk6 : k % 6 = 1 ∨ k % 6 = 3)
    {n : ℕ} (hn : n ∈ A k) : Nat.Coprime n 6 := by
  have hk_odd : k % 2 = 1 := by rcases hk6 with h1 | h3 <;> omega
  have hn_odd : Odd n := odd_of_mem_A_of_odd hk_odd hn
  have hnot2 : ¬ 2 ∣ n := by
    intro h2
    obtain ⟨t, ht⟩ := hn_odd
    omega
  have hnot3 : ¬ 3 ∣ n := by
    rcases hk6 with h1 | h3
    · exact three_not_dvd_mem_A_of_mod_six_eq_one h1 hn
    · exact not_dvd_of_mem_A_of_odd_prime_dvd_k Nat.prime_three (by decide)
        (by omega : (3 : ℤ) ∣ k) hn
  rw [Nat.Coprime]
  by_contra hne1
  have hg_pos : 0 < Nat.gcd n 6 := Nat.gcd_pos_of_pos_right n (by decide)
  let q := (Nat.gcd n 6).minFac
  have hq : q.Prime := Nat.minFac_prime hne1
  have hqg : q ∣ Nat.gcd n 6 := Nat.minFac_dvd _
  have hqn : q ∣ n := hqg.trans (Nat.gcd_dvd_left n 6)
  have hq6 : q ∣ 6 := hqg.trans (Nat.gcd_dvd_right n 6)
  have hq23 : q = 2 ∨ q = 3 := by
    have h23 : q ∣ 2 * 3 := hq6
    rcases hq.dvd_mul.mp h23 with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
  rcases hq23 with h2 | h3
  · exact hnot2 (h2 ▸ hqn)
  · exact hnot3 (h3 ▸ hqn)

/-- Complete 4-case disjoint classification of the `p ≥ 5` prime-power gap
`(k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs`. -/
theorem gap_four_way_classification (k : ℤ) :
    ((k % 6 = 1 ∨ k % 6 = 3) ∧ IsPrimePow (2 - k).natAbs) ↔
      ∃ p e : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 ≤ e ∧
        ((k = 2 - (p : ℤ) ^ e ∧ k % 6 = 1 ∧ (p % 6 = 1 ∨ (p % 6 = 5 ∧ Even e))) ∨
         (k = 2 + (p : ℤ) ^ e ∧ k % 6 = 1 ∧ p % 6 = 5 ∧ Odd e) ∨
         (k = 2 + (p : ℤ) ^ e ∧ k % 6 = 3 ∧ (p % 6 = 1 ∨ (p % 6 = 5 ∧ Even e))) ∨
         (k = 2 - (p : ℤ) ^ e ∧ k % 6 = 3 ∧ p % 6 = 5 ∧ Odd e)) := by
  rw [gap_iff_abs_two_sub_eq_prime_pow_ge_five]
  constructor
  · rintro ⟨p, e, hp, hp5, he, hpe⟩
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hp_not3 : ¬ 3 ∣ p := fun h3 => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
      omega
    have hp_mod6 : p % 6 = 1 ∨ p % 6 = 5 := by
      have h3m : p % 3 ≠ 0 := fun h => hp_not3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have hpe_mod6 : (p ^ e) % 6 = 1 ∨ (p ^ e) % 6 = 5 := by
      rcases hp_mod6 with h1 | h5
      · left; rw [Nat.pow_mod, h1, one_pow]; norm_num
      · rcases Nat.even_or_odd e with ⟨t, ht⟩ | ⟨t, ht⟩
        · left
          rw [ht, ← two_mul, pow_mul, Nat.pow_mod, show p ^ 2 % 6 = 1 by
            have : p = 6 * (p / 6) + 5 := by omega
            rw [this]; ring_nf; omega, one_pow]; norm_num
        · right
          rw [ht, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, show p ^ 2 % 6 = 1 by
            have : p = 6 * (p / 6) + 5 := by omega
            rw [this]; ring_nf; omega, one_pow, h5]; norm_num
    refine ⟨p, e, hp, hp5, he, ?_⟩
    rcases Int.natAbs_eq (2 - k) with hpos | hneg
    · have hk_eq : k = 2 - (p : ℤ) ^ e := by
        have h1 : (2 : ℤ) - k = ((p ^ e : ℕ) : ℤ) := by rw [← hpe]; exact hpos
        push_cast at h1; omega
      rcases hp_mod6 with h1 | h5
      · have hpe1 : (p ^ e) % 6 = 1 := by rw [Nat.pow_mod, h1, one_pow]; norm_num
        have hk1 : k % 6 = 1 := by
          have h1z : ((p : ℤ) ^ e) % 6 = 1 := by exact_mod_cast hpe1
          omega
        exact Or.inl ⟨hk_eq, hk1, Or.inl h1⟩
      · rcases Nat.even_or_odd e with heven | hodd
        · obtain ⟨t, ht⟩ := heven
          have hpe1 : (p ^ e) % 6 = 1 := by
            rw [ht, ← two_mul, pow_mul, Nat.pow_mod, show p ^ 2 % 6 = 1 by
              have : p = 6 * (p / 6) + 5 := by omega
              rw [this]; ring_nf; omega, one_pow]; norm_num
          have hk1 : k % 6 = 1 := by
            have h1z : ((p : ℤ) ^ e) % 6 = 1 := by exact_mod_cast hpe1
            omega
          exact Or.inl ⟨hk_eq, hk1, Or.inr ⟨h5, ⟨t, ht⟩⟩⟩
        · obtain ⟨t, ht⟩ := hodd
          have hpe5 : (p ^ e) % 6 = 5 := by
            rw [ht, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, show p ^ 2 % 6 = 1 by
              have : p = 6 * (p / 6) + 5 := by omega
              rw [this]; ring_nf; omega, one_pow, h5]; norm_num
          have hk3 : k % 6 = 3 := by
            have h5z : ((p : ℤ) ^ e) % 6 = 5 := by exact_mod_cast hpe5
            omega
          exact Or.inr (Or.inr (Or.inr ⟨hk_eq, hk3, h5, ⟨t, ht⟩⟩))
    · have hk_eq : k = 2 + (p : ℤ) ^ e := by
        have h1 : -(2 - k) = ((p ^ e : ℕ) : ℤ) := by rw [← hpe]; omega
        push_cast at h1; omega
      rcases hp_mod6 with h1 | h5
      · have hpe1 : (p ^ e) % 6 = 1 := by rw [Nat.pow_mod, h1, one_pow]; norm_num
        have hk3 : k % 6 = 3 := by
          have h1z : ((p : ℤ) ^ e) % 6 = 1 := by exact_mod_cast hpe1
          omega
        exact Or.inr (Or.inr (Or.inl ⟨hk_eq, hk3, Or.inl h1⟩))
      · rcases Nat.even_or_odd e with heven | hodd
        · obtain ⟨t, ht⟩ := heven
          have hpe1 : (p ^ e) % 6 = 1 := by
            rw [ht, ← two_mul, pow_mul, Nat.pow_mod, show p ^ 2 % 6 = 1 by
              have : p = 6 * (p / 6) + 5 := by omega
              rw [this]; ring_nf; omega, one_pow]; norm_num
          have hk3 : k % 6 = 3 := by
            have h1z : ((p : ℤ) ^ e) % 6 = 1 := by exact_mod_cast hpe1
            omega
          exact Or.inr (Or.inr (Or.inl ⟨hk_eq, hk3, Or.inr ⟨h5, ⟨t, ht⟩⟩⟩))
        · obtain ⟨t, ht⟩ := hodd
          have hpe5 : (p ^ e) % 6 = 5 := by
            rw [ht, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, show p ^ 2 % 6 = 1 by
              have : p = 6 * (p / 6) + 5 := by omega
              rw [this]; ring_nf; omega, one_pow, h5]; norm_num
          have hk1 : k % 6 = 1 := by
            have h5z : ((p : ℤ) ^ e) % 6 = 5 := by exact_mod_cast hpe5
            omega
          exact Or.inr (Or.inl ⟨hk_eq, hk1, h5, ⟨t, ht⟩⟩)
  · rintro ⟨p, e, hp, hp5, he, hcases⟩
    refine ⟨p, e, hp, hp5, he, ?_⟩
    rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [show (2 : ℤ) - (2 - (p : ℤ) ^ e) = ((p ^ e : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
    · rw [show (2 : ℤ) - (2 + (p : ℤ) ^ e) = -((p ^ e : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    · rw [show (2 : ℤ) - (2 + (p : ℤ) ^ e) = -((p ^ e : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    · rw [show (2 : ℤ) - (2 - (p : ℤ) ^ e) = ((p ^ e : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]

/-! ## 2. Three-Witness Arithmetic Progressions in Both Gap Residue Classes -/

/-- Three distinct solutions `> 1` (`5, 85, 185`) across the `k ≡ 1 (mod 6)` gap family
`k = 2 - 5^m` with `m % 144 = 28`. (Parameter-family multiplicity, not fixed-`k` infinitude.) -/
theorem three_sols_two_sub_five_pow_mod_144 {m : ℕ} (hm : m % 144 = 28) :
    (2 - (5 : ℤ) ^ m) % 6 = 1 ∧
      5 ∈ A (2 - (5 : ℤ) ^ m) ∧ 85 ∈ A (2 - (5 : ℤ) ^ m) ∧ 185 ∈ A (2 - (5 : ℤ) ^ m) := by
  have hm16 : m % 16 = 12 := by omega
  obtain ⟨hmod6, h5, h85⟩ := eighty_five_mem_A_two_sub_five_pow hm16
  have hres := crt_prime_pair_gap_family_signed_mem_A (σ := -1) (p := 5) (q := 37) (e₀ := 28)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m / 36)
  have hm_eq : m = 28 + (37 - 1) * (m / 36) := by omega
  have h5_eq : (2 : ℤ) + (-1 : ℤ) * (5 : ℤ) ^ (28 + (37 - 1) * (m / 36)) = 2 - (5 : ℤ) ^ m := by
    rw [← hm_eq]; ring
  dsimp at hres
  rw [h5_eq] at hres
  exact ⟨hmod6, h5, h85, by simpa [show 5 * 37 = 185 by norm_num] using hres.2.2.2.2⟩

/-- Three distinct solutions `> 1` (`5, 85, 745`) across the `k ≡ 3 (mod 6)` gap family
`k = 2 + 5^m` with `m % 592 = 36`. (Parameter-family multiplicity, not fixed-`k` infinitude.) -/
theorem three_sols_two_add_five_pow_mod_592 {m : ℕ} (hm : m % 592 = 36) :
    (2 + (5 : ℤ) ^ m) % 6 = 3 ∧
      5 ∈ A (2 + (5 : ℤ) ^ m) ∧ 85 ∈ A (2 + (5 : ℤ) ^ m) ∧ 745 ∈ A (2 + (5 : ℤ) ^ m) := by
  have hmod6 : (2 + (5 : ℤ) ^ m) % 6 = 3 := by
    have hm_even : m = 2 * (m / 2) := by omega
    rw [hm_even]
    have h25 : ((5 : ℤ) ^ 2) ^ (m / 2) ≡ 1 ^ (m / 2) [ZMOD 6] :=
      Int.ModEq.pow (m / 2) (by decide : (5 : ℤ) ^ 2 ≡ 1 [ZMOD 6])
    rw [one_pow] at h25
    have h6 : (6 : ℤ) ∣ (5 : ℤ) ^ (2 * (m / 2)) - 1 := by rw [pow_mul]; exact h25.symm.dvd
    obtain ⟨t, ht⟩ := h6
    have h5m : (5 : ℤ) ^ (2 * (m / 2)) = 6 * t + 1 := by linarith
    rw [h5m]; omega
  have hres1 := crt_prime_pair_gap_family_signed_mem_A (σ := 1) (p := 5) (q := 17) (e₀ := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m / 16)
  have hm_eq1 : m = 4 + (17 - 1) * (m / 16) := by omega
  have h5_eq1 : (2 : ℤ) + (1 : ℤ) * (5 : ℤ) ^ (4 + (17 - 1) * (m / 16)) = 2 + (5 : ℤ) ^ m := by
    rw [← hm_eq1]; ring
  dsimp at hres1
  rw [h5_eq1] at hres1
  have hres2 := crt_prime_pair_gap_family_signed_mem_A (σ := 1) (p := 5) (q := 149) (e₀ := 36)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (m / 148)
  have hm_eq2 : m = 36 + (149 - 1) * (m / 148) := by omega
  have h5_eq2 : (2 : ℤ) + (1 : ℤ) * (5 : ℤ) ^ (36 + (149 - 1) * (m / 148)) = 2 + (5 : ℤ) ^ m := by
    rw [← hm_eq2]; ring
  dsimp at hres2
  rw [h5_eq2] at hres2
  exact ⟨hmod6, hres1.2.2.2.1, hres1.2.2.2.2,
    by simpa [show 5 * 149 = 745 by norm_num] using hres2.2.2.2.2⟩

/-! ## 3. Generalized Power Transfers & Negative-Transfer Impossibility -/

/-- **Generalized `c ≡ 5 (mod 6)` Quadratic-Chain Power Transfer:**
For `c % 6 = 5` and ANY odd `m ≥ 1` such that every prime `q ∣ m` with `q ≠ 3` satisfies
`¬ (q : ℤ) ∣ c`, `(q - 1) / 2 ∣ m`, and `((2 * c : ℤ) : ZMod q) ^ ((q - 1) / 2) = 1`,
every `t ∈ A c` satisfies `m * t ∈ A (c ^ m)`. -/
theorem mod_six_eq_five_pow_quad_chain_mem_A {c : ℤ} (hc6 : c % 6 = 5)
    {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hquad : ∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ m →
      ¬ (q : ℤ) ∣ c ∧ (q - 1) / 2 ∣ m ∧
        ((2 * c : ℤ) : ZMod q) ^ ((q - 1) / 2) = 1)
    {t : ℕ} (ht : t ∈ A c) :
    m * t ∈ A (c ^ m) := by
  have hc0 : c ≠ 0 := by omega
  refine (exact_power_transfer_mem_A_iff hc0 ht hm_pos).mpr ⟨?_, ?_⟩
  · intro h2m
    exfalso
    obtain ⟨u, hu⟩ := hm_odd
    omega
  · intro q hq hq2 hqm
    by_cases hq3 : q = 3
    · subst hq3
      refine ⟨by omega, ?_⟩
      have hc_odd : c % 2 = 1 := by omega
      have ht_odd : Odd t := odd_of_mem_A_of_odd hc_odd ht
      have hc_mod3 : (c : ZMod 3) = 2 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (c - 2) 3).2 (by omega : (3 : ℤ) ∣ c - 2)
        push_cast at hz
        exact sub_eq_zero.mp hz
      have h2t_mod3 : (2 : ZMod 3) ^ t = 2 := by
        obtain ⟨s, rfl⟩ := ht_odd
        rw [pow_add, pow_mul, pow_one, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
      have hinv : ((2 : ZMod 3) ^ t * (c : ZMod 3)⁻¹) = 1 := by
        have h2ne3 : (2 : ZMod 3) ≠ 0 := by decide
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        rw [h2t_mod3, hc_mod3]
        exact mul_inv_cancel₀ h2ne3
      rw [hinv, orderOf_one]
      exact one_dvd _
    · obtain ⟨hqc, hhalf_dvd, hleg⟩ := hquad q hq hq3 hqm
      refine ⟨hqc, ?_⟩
      have : Fact q.Prime := ⟨hq⟩
      have hc_odd : c % 2 = 1 := by omega
      have ht_odd : Odd t := odd_of_mem_A_of_odd hc_odd ht
      obtain ⟨s, rfl⟩ := ht_odd
      have h2ne0 : (2 : ZMod q) ≠ 0 := fun h0 => hq2 (by
        have := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h0)
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
      have hcne0 : (c : ZMod q) ≠ 0 := fun h0 =>
        hqc ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).1 h0)
      have hbase_ne0 : (2 : ZMod q) ^ s * (c : ZMod q)⁻¹ ≠ 0 :=
        mul_ne_zero (pow_ne_zero s h2ne0) (inv_ne_zero hcne0)
      have hsplit : (2 : ZMod q) ^ (2 * s + 1) * (c : ZMod q)⁻¹ =
          ((2 * c : ℤ) : ZMod q) * ((2 : ZMod q) ^ s * (c : ZMod q)⁻¹) ^ 2 := by
        push_cast
        have hmul_c : (c : ZMod q) * (c : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hcne0
        calc (2 : ZMod q) ^ (2 * s + 1) * (c : ZMod q)⁻¹
            = (2 : ZMod q) * (((2 : ZMod q) ^ s) ^ 2 * (c : ZMod q)⁻¹) := by
              rw [pow_add, mul_comm 2 s, pow_mul, pow_one]; ring
          _ = (2 : ZMod q) * ((c : ZMod q) * (c : ZMod q)⁻¹) *
                (((2 : ZMod q) ^ s) ^ 2 * (c : ZMod q)⁻¹) := by rw [hmul_c, mul_one]
          _ = (2 * (c : ZMod q)) * ((2 : ZMod q) ^ s * (c : ZMod q)⁻¹) ^ 2 := by ring
      have hq_odd : Odd q := hq.odd_of_ne_two hq2
      have hq_sub : 2 * ((q - 1) / 2) = q - 1 := by
        obtain ⟨u, hu⟩ := hq_odd
        omega
      have hpow_half : ((2 : ZMod q) ^ (2 * s + 1) * (c : ZMod q)⁻¹) ^ ((q - 1) / 2) = 1 := by
        rw [hsplit, mul_pow, hleg, one_mul, ← pow_mul, hq_sub]
        exact ZMod.pow_card_sub_one_eq_one hbase_ne0
      exact (orderOf_dvd_iff_pow_eq_one.mpr hpow_half).trans hhalf_dvd

/-- **Generalized `c ≡ 5 (mod 6)` Quadratic-Chain Infinitude Transfer:**
Strictly extends `mod_six_eq_five_pow_three_pow_infinite` from `m = 3^r` to arbitrary
quadratic-residue odd chains (e.g. `3^r * 7^a`, `3^r * 19^b`, `3^r * 7^a * 43^c`). -/
theorem mod_six_eq_five_pow_quad_chain_infinite {c : ℤ} (hc6 : c % 6 = 5)
    {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hquad : ∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ m →
      ¬ (q : ℤ) ∣ c ∧ (q - 1) / 2 ∣ m ∧
        ((2 * c : ℤ) : ZMod q) ^ ((q - 1) / 2) = 1)
    (hinf : (solutionSet c).Infinite) :
    (solutionSet (c ^ m)).Infinite := by
  have hc_ne1 : c ≠ 1 := by omega
  have hcm_mod6 : (c ^ m) % 6 = 5 := by
    have hmod : c ^ m ≡ 5 ^ m [ZMOD 6] :=
      Int.ModEq.pow m (by rw [Int.modEq_iff_dvd]; omega)
    have h5_pow : (5 : ℤ) ^ m ≡ 5 [ZMOD 6] := by
      obtain ⟨s, hs⟩ := hm_odd
      rw [hs, pow_add, pow_mul, pow_one]
      have h25 : ((5 : ℤ) ^ 2) ^ s ≡ 1 ^ s [ZMOD 6] :=
        Int.ModEq.pow s (by decide : (5 : ℤ) ^ 2 ≡ 1 [ZMOD 6])
      rw [one_pow] at h25
      simpa [one_mul] using h25.mul_right 5
    have h6 : (6 : ℤ) ∣ c ^ m - 5 := (hmod.trans h5_pow).symm.dvd
    omega
  have hcm_ne1 : c ^ m ≠ 1 := by omega
  rw [solutionSet_eq_A hc_ne1] at hinf
  rw [solutionSet_eq_A hcm_ne1]
  have hf_inj : Set.InjOn (fun t => m * t) (A c) :=
    fun x _ y _ hxy => Nat.mul_left_cancel hm_pos hxy
  refine (hinf.image hf_inj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact mod_six_eq_five_pow_quad_chain_mem_A hc6 hm_pos hm_odd hquad ht

/-- Explicit instantiation of `mod_six_eq_five_pow_quad_chain_infinite` at `m = 3^r * 7^a`
(`r ≥ 1`): if `c % 6 = 5`, `¬ (7 : ℤ) ∣ c`, and `((2 * c : ℤ) : ZMod 7) ^ 3 = 1`, then
`(solutionSet c).Infinite → (solutionSet (c ^ (3 ^ r * 7 ^ a))).Infinite`. -/
theorem mod_six_eq_five_pow_three_mul_seven_infinite {c : ℤ} (hc6 : c % 6 = 5)
    (hc7 : ¬ (7 : ℤ) ∣ c) (hleg7 : ((2 * c : ℤ) : ZMod 7) ^ 3 = 1)
    {r a : ℕ} (hr : 1 ≤ r) (hinf : (solutionSet c).Infinite) :
    (solutionSet (c ^ (3 ^ r * 7 ^ a))).Infinite := by
  have hm_pos : 0 < 3 ^ r * 7 ^ a := by positivity
  have hm_odd : Odd (3 ^ r * 7 ^ a) := ((by decide : Odd 3).pow).mul ((by decide : Odd 7).pow)
  refine mod_six_eq_five_pow_quad_chain_infinite hc6 hm_pos hm_odd ?_ hinf
  intro q hq hq3 hqm
  rcases hq.dvd_mul.mp hqm with hq3' | hq7'
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hq3')) hq3
  · have hq7 : q = 7 :=
      (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hq7')
    subst hq7
    refine ⟨hc7, ?_, hleg7⟩
    have h3_dvd : 3 ∣ 3 ^ r := dvd_pow_self 3 (by omega)
    exact h3_dvd.trans (dvd_mul_right _ _)

/-- **Sharp Order-Based Even-Base Power Transfer:**
For `Even c` (`c ≠ 0`) and `1 ≤ m`, if every odd prime `p ∣ m` satisfies `¬ (p : ℤ) ∣ c`,
`orderOf (2 : ZMod p) ∣ m`, and `orderOf (c : ZMod p) ∣ m` (strictly weaker than `p - 1 ∣ m`),
then every `t ∈ A c` satisfies `m * t ∈ A (c ^ m)`. -/
theorem even_order_power_transfer_mem_A {c : ℤ} (hc_even : Even c) (hc0 : c ≠ 0)
    {m : ℕ} (hm : 1 ≤ m)
    (hord : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
      ¬ (p : ℤ) ∣ c ∧ orderOf (2 : ZMod p) ∣ m ∧ orderOf (c : ZMod p) ∣ m)
    {t : ℕ} (ht : t ∈ A c) :
    m * t ∈ A (c ^ m) := by
  refine (exact_power_transfer_mem_A_iff hc0 ht hm).mpr ⟨fun _ => hc_even, ?_⟩
  intro p hp hp2 hpm
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hpc, h2m, hcm⟩ := hord p hp hp2 hpm
  refine ⟨hpc, ?_⟩
  rw [orderOf_dvd_iff_pow_eq_one, mul_pow, ← pow_mul, mul_comm t m, pow_mul,
    orderOf_dvd_iff_pow_eq_one.mp h2m, one_pow, one_mul, inv_pow,
    orderOf_dvd_iff_pow_eq_one.mp hcm, inv_one]

/-- Sharp order-based even-base infinitude transfer:
`(solutionSet c).Infinite → (solutionSet (c ^ m)).Infinite`. -/
theorem even_order_power_transfer_infinite {c : ℤ} (hc_even : Even c) (hc0 : c ≠ 0)
    {m : ℕ} (hm : 1 ≤ m)
    (hord : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m →
      ¬ (p : ℤ) ∣ c ∧ orderOf (2 : ZMod p) ∣ m ∧ orderOf (c : ZMod p) ∣ m)
    (hinf : (solutionSet c).Infinite) :
    (solutionSet (c ^ m)).Infinite := by
  have hc_ne1 : c ≠ 1 := by obtain ⟨s, hs⟩ := hc_even; omega
  have hcm_even : Even (c ^ m) := hc_even.pow_of_ne_zero (by omega)
  have hcm_ne1 : c ^ m ≠ 1 := by obtain ⟨s, hs⟩ := hcm_even; omega
  rw [solutionSet_eq_A hc_ne1] at hinf
  rw [solutionSet_eq_A hcm_ne1]
  have hf_inj : Set.InjOn (fun t => m * t) (A c) :=
    fun x _ y _ hxy => Nat.mul_left_cancel hm hxy
  refine (hinf.image hf_inj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact even_order_power_transfer_mem_A hc_even hc0 hm hord ht

/-- **Impossibility of Negative-Target Direct Multiplicative Infinitude Transfer:**
For EVERY `c ≠ 0` and EVERY `m ≥ 1`, `{t ∈ A c | m * t ∈ A (-(c ^ m))}` is FINITE
(explicitly bounded by `c.natAbs`). Hence `(A c).Infinite` can never yield `(A (-(c^m))).Infinite`
via the multiplicative map `t ↦ m * t`. -/
theorem finite_neg_power_transfer_domain {c : ℤ} (hc0 : c ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    { t : ℕ | t ∈ A c ∧ m * t ∈ A (-(c ^ m)) }.Finite := by
  refine (Set.finite_Iic c.natAbs).subset ?_
  intro t ⟨ht, hmt⟩
  change t ≤ c.natAbs
  obtain ⟨⟨s, rfl⟩, _⟩ := (exact_neg_power_transfer_mem_A_iff hc0 ht hm).mp hmt
  have h2s_dvd_c : ((2 ^ s : ℕ) : ℤ) ∣ c := two_pow_dvd_k_of_mem_A ht dvd_rfl
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp (by simpa using h2s_dvd_c))

end ProofGen.Erdos479
