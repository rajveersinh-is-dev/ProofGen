module

public import ProofGen.Erdos479.Phase8TransferGraph
public import ProofGen.Erdos479.Phase8SeedAndObstructions

/-!
# Erdős Problem 479: Phase 9 — Transfer-Graph Rigidity & Sharp Extensions

Copyright (c) 2026 ProofGen Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

This module formalizes Phase 9 Track D transfer-graph extensions and impossibility theorems:

1. **Global Target Rigidity (`multiplicative_target_rigidity`):**
   - `multiplicative_target_rigidity`: for ALL `c, k : ℤ` and `m : ℕ` with `k ≠ c ^ m`,
     `{ t : ℕ | t ∈ A c ∧ m * t ∈ A k }.Finite` (explicit bound `(c^m - k).natAbs`).
   - `no_multiplicative_transfer_from_known_to_remaining`: no multiplicative map `t ↦ m * t`
     on any subset of `A c` (`c ∈ {0, -1, 1} ∪ {±2^i}`) can enter `K_remaining`.
   - `finite_neg_target_multiplicative_domain`: for `c ≠ 0` and `1 ≤ m`,
     `{ t : ℕ | t ∈ A c ∧ m * t ∈ A (-c) }.Finite`.
2. **Exponential-Affine / Alekseyev Rigidity & Sign-Flipping Twin:**
   - `alekseyev_sub_target_rigidity` and `alekseyev_add_target_rigidity`: general Alekseyev maps
     `t ↦ a * (2^t ∓ 1)` cannot enter `K_remaining` from any `A c`.
   - `alekseyev_add_sign_flip_mem_A`: `+1` Alekseyev twin (`c ≥ -1` odd, `t ∈ A c →
     2^t + 1 ∈ A (-((2 : ℤ) ^ (c + 1).toNat))`).
3. **Sharp Odd-Base Saturation, Closure, Parity & Seed Obstructions:**
   - `mod_six_eq_five_universal_power_transfer_iff`: exact `iff` for `c % 6 = 5` universal
     transfer (`Odd m` explicit).
   - `odd_order_power_transfer_mul_closed`: composition collapse under `odd_order_power_transfer`.
   - `odd_order_power_transfer_prime_four_order_odd`: `Odd (orderOf (4 : ZMod q))` (ruling out
     all primes `q ≡ 5 (mod 8)`).
   - `odd_dvd_two_sub_power_transfer_iff`: composite generalization of `gap_prime_power_transfer_iff`.
   - `twenty_one_no_nontrivial_universal_transfer`: no `m > 1` transfers all `t ∈ A 21` to `A (21^m)`.
   - `finite_seed_transfer_per_target_le_one`: finite seed sets yield at most `S.card` elements per target.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. Global Multiplicative Target Rigidity -/

/-- **Global Multiplicative Target Rigidity:**
For ANY `c, k : ℤ` and `m : ℕ` with `k ≠ c ^ m`, `{ t : ℕ | t ∈ A c ∧ m * t ∈ A k }.Finite`
(explicitly bounded by `(c ^ m - k).natAbs`). Applies to every subset of `A c`. -/
theorem multiplicative_target_rigidity {c k : ℤ} {m : ℕ} (hk : k ≠ c ^ m) :
    { t : ℕ | t ∈ A c ∧ m * t ∈ A k }.Finite := by
  refine (Set.finite_Iic (c ^ m - k).natAbs).subset ?_
  intro t ⟨ht, hmt⟩
  change t ≤ (c ^ m - k).natAbs
  have hmod_t : (2 : ℤ) ^ t ≡ c [ZMOD (t : ℤ)] := (Int.modEq_iff_dvd.mpr ht.2).symm
  have hpow_t : (2 : ℤ) ^ (m * t) ≡ c ^ m [ZMOD (t : ℤ)] := by
    rw [mul_comm m t, pow_mul]
    exact hmod_t.pow m
  have ht_dvd_mt : (t : ℤ) ∣ ((m * t : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_left t m)
  have hmod_k : (2 : ℤ) ^ (m * t) ≡ k [ZMOD (t : ℤ)] :=
    (Int.modEq_iff_dvd.mpr (ht_dvd_mt.trans hmt.2)).symm
  have hdvd : (t : ℤ) ∣ c ^ m - k := (hpow_t.symm.trans hmod_k).symm.dvd
  have hne : c ^ m - k ≠ 0 := sub_ne_zero.mpr hk.symm
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natCast_dvd.mp (by simpa using hdvd))

/-- **No Multiplicative Exit From Known Domain Into `K_remaining`:**
For every `c` in `{0, -1, 1} ∪ {±2^i : i ≥ 1}` and every `k ∈ K_remaining`,
every `m : ℕ` has only finitely many `t ∈ A c` with `m * t ∈ A k`. -/
theorem no_multiplicative_transfer_from_known_to_remaining {c k : ℤ} (m : ℕ)
    (hc : c = 0 ∨ c = -1 ∨ c = 1 ∨ (∃ i : ℕ, 1 ≤ i ∧ c = (2 : ℤ) ^ i) ∨
      (∃ i : ℕ, 1 ≤ i ∧ c = -((2 : ℤ) ^ i)))
    (hk0 : k ≠ 0) (hkm1 : k ≠ -1) (hk1 : k ≠ 1)
    (hk2p : ∀ i : ℕ, 1 ≤ i → k ≠ (2 : ℤ) ^ i)
    (hk2n : ∀ i : ℕ, 1 ≤ i → k ≠ -((2 : ℤ) ^ i)) :
    { t : ℕ | t ∈ A c ∧ m * t ∈ A k }.Finite := by
  refine multiplicative_target_rigidity ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa using hk1
  · rcases hc with rfl | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · simpa [hm0] using hk0
    · rcases Nat.even_or_odd m with hev | hodd
      · rw [hev.neg_one_pow]; exact hk1
      · rw [hodd.neg_one_pow]; exact hkm1
    · simpa using hk1
    · rw [← pow_mul]
      exact hk2p (i * m) (Nat.mul_pos hi (Nat.pos_of_ne_zero hm0))
    · rcases Nat.even_or_odd m with hev | hodd
      · rw [hev.neg_pow, ← pow_mul]
        exact hk2p (i * m) (Nat.mul_pos hi (Nat.pos_of_ne_zero hm0))
      · rw [hodd.neg_pow, ← pow_mul]
        exact hk2n (i * m) (Nat.mul_pos hi (Nat.pos_of_ne_zero hm0))

/-- For every `c ≠ 0` and `m ≥ 1`, `{ t : ℕ | t ∈ A c ∧ m * t ∈ A (-c) }.Finite`. -/
theorem finite_neg_target_multiplicative_domain {c : ℤ} (hc0 : c ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    { t : ℕ | t ∈ A c ∧ m * t ∈ A (-c) }.Finite := by
  by_cases hc1 : c = 1
  · subst hc1
    exact (Set.finite_singleton 1).subset fun t ht => Set.mem_singleton_iff.mpr (mem_A_one_iff.mp ht.1)
  · by_cases hcm1 : c = -1
    · subst hcm1
      rcases Nat.even_or_odd m with hev | hodd
      · refine (Set.finite_singleton 1).subset fun t ht => ?_
        have hm_eq1 : m * t = 1 := mem_A_one_iff.mp (by simpa using ht.2)
        have ht_dvd1 : t ∣ 1 := hm_eq1 ▸ dvd_mul_left t m
        exact Set.mem_singleton_iff.mpr (Nat.dvd_one.mp ht_dvd1)
      · refine multiplicative_target_rigidity ?_
        rw [hodd.neg_one_pow]
        omega
    · refine multiplicative_target_rigidity ?_
      intro heq
      have habs : c.natAbs = c.natAbs ^ m := by
        have h := congrArg Int.natAbs heq
        simpa [Int.natAbs_pow] using h
      rcases eq_or_ne m 1 with rfl | hm_ne1
      · rw [pow_one] at heq; exact absurd heq (by omega)
      · have hgt : 1 < c.natAbs := by
          rcases Int.natAbs_eq c with h | h <;> omega
        have hlt : c.natAbs < c.natAbs ^ m := by
          calc c.natAbs = c.natAbs ^ 1 := (pow_one _).symm
            _ < c.natAbs ^ m := Nat.pow_lt_pow_right hgt (by omega)
        omega

/-! ## 2. Alekseyev `∓ 1` Target Rigidity & `+1` Sign-Flipping Twin -/

/-- **Alekseyev `-1` Target Rigidity:**
For every `c : ℤ`, `a : ℕ`, and `k` not of the form `2^i`, `{ t : ℕ | t ∈ A c ∧ a * (2^t - 1) ∈ A k }.Finite`. -/
theorem alekseyev_sub_target_rigidity {c k : ℤ} (a : ℕ) (hk2p : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) :
    { t : ℕ | t ∈ A c ∧ a * (2 ^ t - 1) ∈ A k }.Finite := by
  by_cases ha0 : a = 0
  · subst ha0
    have hemp : { t : ℕ | t ∈ A c ∧ 0 * (2 ^ t - 1) ∈ A k } = ∅ := by
      ext t; simp [A]
    rw [hemp]; exact Set.finite_empty
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  let T0 : ℕ := c.natAbs + 2
  have hfin0 : (Set.Iic T0).Finite := Set.finite_Iic T0
  let B : ℕ := max (2 ^ (a * (c - 1).toNat) + k.natAbs) (k.natAbs * 2 ^ (a * (1 - c).toNat) + 1)
  refine (hfin0.union (Set.finite_Iic B)).subset ?_
  intro t ⟨ht, hmt⟩
  by_cases ht0 : t ≤ T0
  · exact Or.inl ht0
  · right
    change t ≤ B
    have ht_gt : T0 < t := by omega
    have ht_pos : 1 ≤ t := ht.1
    let M : ℕ := 2 ^ t - 1
    have h2t_ge : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
    have hM_pos : 0 < M := by dsimp [M]; omega
    have hM_ge_t : t ≤ M := by
      have h1 : t < 2 ^ t := Nat.lt_pow_self (by decide : 1 < 2)
      dsimp [M]; omega
    have hM_dvd_mem : (M : ℤ) ∣ (2 : ℤ) ^ (a * M) - k := by
      have h1 : (M : ℤ) ∣ ((a * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_left M a)
      exact h1.trans hmt.2
    have h2t_mod_M : (2 : ℤ) ^ t ≡ 1 [ZMOD (M : ℤ)] := by
      refine (Int.modEq_iff_dvd.mpr ?_).symm
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
      have hM_eq : (M : ℤ) = (2 : ℤ) ^ t - 1 := by dsimp [M]; rw [Nat.cast_sub h1]; norm_cast
      rw [hM_eq]
    have ht_dvd_c : (t : ℤ) ∣ (2 : ℤ) ^ t - c := ht.2
    have hM_eqZ : (M : ℤ) = (2 : ℤ) ^ t - 1 := by
      dsimp [M]; rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]; norm_cast
    have ht_dvd_M : (t : ℤ) ∣ (M : ℤ) - (c - 1) := by
      have heq : (M : ℤ) - (c - 1) = (2 : ℤ) ^ t - c := by rw [hM_eqZ]; ring
      rwa [heq]
    obtain ⟨qZ, hqZ⟩ := ht_dvd_M
    have hM_ge_abs : (c.natAbs + 1 : ℤ) < (M : ℤ) := by
      have hlt : t + 1 ≤ 2 ^ t := Nat.lt_pow_self (by decide : 1 < 2) (n := t)
      have h2t_Z : (t : ℤ) + 1 ≤ (2 : ℤ) ^ t := by exact_mod_cast hlt
      have hc_le : (c.natAbs + 2 : ℤ) < (t : ℤ) := by exact_mod_cast ht_gt
      omega
    rcases le_or_gt 1 c with hc1 | hc0
    · -- c ≥ 1: d = a * (c - 1).toNat, a * M = (a * qZ) * t + d with qZ ≥ 0
      have hq_nonneg : 0 ≤ qZ := by
        have hdiff_pos : 0 ≤ (M : ℤ) - (c - 1) := by omega
        have ht_posZ : (0 : ℤ) < t := Int.natCast_pos.mpr ht_pos
        nlinarith
      let q : ℕ := qZ.toNat
      have hq_cast : (q : ℤ) = qZ := Int.toNat_of_nonneg hq_nonneg
      let d : ℕ := a * (c - 1).toNat
      have hd_cast : (d : ℤ) = (a : ℤ) * (c - 1) := by
        dsimp [d]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
      have hexp : a * M = t * (a * q) + d := by
        zify
        have h1 : (M : ℤ) - (c - 1) = (t : ℤ) * (q : ℤ) := by rw [hq_cast]; exact hqZ
        calc (a : ℤ) * (M : ℤ) = (a : ℤ) * ((M : ℤ) - (c - 1)) + (a : ℤ) * (c - 1) := by ring
          _ = (a : ℤ) * ((t : ℤ) * (q : ℤ)) + (d : ℤ) := by rw [h1, hd_cast]
          _ = (t : ℤ) * ((a : ℤ) * (q : ℤ)) + (d : ℤ) := by ring
      have h2_pow : (2 : ℤ) ^ (a * M) ≡ (2 : ℤ) ^ d [ZMOD (M : ℤ)] := by
        rw [hexp, pow_add, pow_mul]
        have h1 := (h2t_mod_M.pow (a * q)).mul_right ((2 : ℤ) ^ d)
        simpa [one_pow, one_mul] using h1
      have hM_dvd_dk : (M : ℤ) ∣ (2 : ℤ) ^ d - k :=
        (h2_pow.symm.trans (Int.modEq_iff_dvd.mpr hM_dvd_mem).symm).symm.dvd
      have hne0 : (2 : ℤ) ^ d - k ≠ 0 := fun h0 => hk2p d (sub_eq_zero.mp h0).symm
      have hM_le : M ≤ ((2 : ℤ) ^ d - k).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp (by simpa using hM_dvd_dk))
      have habs : ((2 : ℤ) ^ d - k).natAbs ≤ 2 ^ d + k.natAbs := by
        have htri := Int.natAbs_sub_le ((2 : ℤ) ^ d) k
        have h2d : ((2 : ℤ) ^ d).natAbs = 2 ^ d := by norm_cast
        omega
      have hle_B : M ≤ B := le_trans (hM_le.trans habs) (le_max_left _ _)
      exact hM_ge_t.trans hle_B
    · -- c ≤ 0: d = a * (1 - c).toNat ≥ 1, a * M + d = (a * qZ) * t with qZ ≥ 1
      have hq_nonneg : 0 ≤ qZ := by
        have hdiff_pos : 0 ≤ (M : ℤ) - (c - 1) := by omega
        have ht_posZ : (0 : ℤ) < t := Int.natCast_pos.mpr ht_pos
        nlinarith
      let q : ℕ := qZ.toNat
      have hq_cast : (q : ℤ) = qZ := Int.toNat_of_nonneg hq_nonneg
      let d : ℕ := a * (1 - c).toNat
      have hd_pos : 1 ≤ d := by
        have h1c : 1 ≤ (1 - c).toNat := by omega
        exact Nat.mul_pos ha_pos h1c
      have hd_cast : (d : ℤ) = (a : ℤ) * (1 - c) := by
        dsimp [d]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
      have hexp : a * M + d = t * (a * q) := by
        zify
        have h1 : (M : ℤ) - (c - 1) = (t : ℤ) * (q : ℤ) := by rw [hq_cast]; exact hqZ
        calc (a : ℤ) * (M : ℤ) + (d : ℤ) = (a : ℤ) * ((M : ℤ) - (c - 1)) := by
              rw [hd_cast]; ring
          _ = (t : ℤ) * ((a : ℤ) * (q : ℤ)) := by rw [h1]; ring
      have h2_mul : (2 : ℤ) ^ (a * M + d) ≡ 1 [ZMOD (M : ℤ)] := by
        rw [hexp, pow_mul]
        simpa [one_pow] using h2t_mod_M.pow (a * q)
      have h2_mem : (2 : ℤ) ^ (a * M) ≡ k [ZMOD (M : ℤ)] :=
        (Int.modEq_iff_dvd.mpr hM_dvd_mem).symm
      have hk_mul : k * (2 : ℤ) ^ d ≡ 1 [ZMOD (M : ℤ)] := by
        have h1 := h2_mem.mul_right ((2 : ℤ) ^ d)
        rw [← pow_add] at h1
        exact h1.symm.trans h2_mul
      have hM_dvd_kd : (M : ℤ) ∣ k * (2 : ℤ) ^ d - 1 := hk_mul.symm.dvd
      have hne0 : k * (2 : ℤ) ^ d - 1 ≠ 0 := by
        intro h0
        have h1 : k * (2 : ℤ) ^ d = 1 := sub_eq_zero.mp h0
        have h2d_even : (2 : ℤ) ∣ (2 : ℤ) ^ d := dvd_pow_self 2 (by omega)
        have h2_dvd1 : (2 : ℤ) ∣ 1 := h1 ▸ dvd_mul_of_dvd_right h2d_even k
        omega
      have hM_le : M ≤ (k * (2 : ℤ) ^ d - 1).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp (by simpa using hM_dvd_kd))
      have habs : (k * (2 : ℤ) ^ d - 1).natAbs ≤ k.natAbs * 2 ^ d + 1 := by
        have htri := Int.natAbs_sub_le (k * (2 : ℤ) ^ d) 1
        have hkd : (k * (2 : ℤ) ^ d).natAbs = k.natAbs * 2 ^ d := by
          rw [Int.natAbs_mul]; norm_cast
        omega
      have hle_B : M ≤ B := le_trans (hM_le.trans habs) (le_max_right _ _)
      exact hM_ge_t.trans hle_B

/-- **Alekseyev `+1` Target Rigidity:**
For every `c : ℤ`, `a : ℕ`, and `k` not of the form `± 2^i`, `{ t : ℕ | t ∈ A c ∧ a * (2^t + 1) ∈ A k }.Finite`. -/
theorem alekseyev_add_target_rigidity {c k : ℤ} (a : ℕ)
    (hk2p : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk2n : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i)) :
    { t : ℕ | t ∈ A c ∧ a * (2 ^ t + 1) ∈ A k }.Finite := by
  by_cases ha0 : a = 0
  · subst ha0
    have hemp : { t : ℕ | t ∈ A c ∧ 0 * (2 ^ t + 1) ∈ A k } = ∅ := by
      ext t; simp [A]
    rw [hemp]; exact Set.finite_empty
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  let T0 : ℕ := c.natAbs + 2
  have hfin0 : (Set.Iic T0).Finite := Set.finite_Iic T0
  let B : ℕ := max (2 ^ (a * (c + 1).toNat) + k.natAbs) (k.natAbs * 2 ^ (a * (-1 - c).toNat) + 1)
  refine (hfin0.union (Set.finite_Iic B)).subset ?_
  intro t ⟨ht, hmt⟩
  by_cases ht0 : t ≤ T0
  · exact Or.inl ht0
  · right
    change t ≤ B
    have ht_gt : T0 < t := by omega
    have ht_pos : 1 ≤ t := ht.1
    let M : ℕ := 2 ^ t + 1
    have hM_ge_t : t ≤ M := by
      have h1 : t < 2 ^ t := Nat.lt_pow_self (by decide : 1 < 2)
      dsimp [M]; omega
    have hM_dvd_mem : (M : ℤ) ∣ (2 : ℤ) ^ (a * M) - k := by
      have h1 : (M : ℤ) ∣ ((a * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_left M a)
      exact h1.trans hmt.2
    have h2t_mod_M : (2 : ℤ) ^ t ≡ -1 [ZMOD (M : ℤ)] := by
      refine (Int.modEq_iff_dvd.mpr ?_).symm
      have hM_eq : (M : ℤ) = (2 : ℤ) ^ t + 1 := rfl
      rw [hM_eq]
      exact ⟨1, by ring⟩
    have hM_eqZ : (M : ℤ) = (2 : ℤ) ^ t + 1 := rfl
    have ht_dvd_M : (t : ℤ) ∣ (M : ℤ) - (c + 1) := by
      have heq : (M : ℤ) - (c + 1) = (2 : ℤ) ^ t - c := by rw [hM_eqZ]; ring
      rw [heq]; exact ht.2
    obtain ⟨qZ, hqZ⟩ := ht_dvd_M
    have hM_ge_abs : (c.natAbs + 1 : ℤ) < (M : ℤ) := by
      have hlt : t + 1 ≤ 2 ^ t := Nat.lt_pow_self (by decide : 1 < 2) (n := t)
      have h2t_Z : (t : ℤ) + 1 ≤ (2 : ℤ) ^ t := by exact_mod_cast hlt
      have hc_le : (c.natAbs + 2 : ℤ) < (t : ℤ) := by exact_mod_cast ht_gt
      omega
    rcases le_or_gt (-1) c with hc_ge | hc_lt
    · -- c ≥ -1: d = a * (c + 1).toNat, a * M = t * (a * q) + d
      have hq_nonneg : 0 ≤ qZ := by
        have hdiff_pos : 0 ≤ (M : ℤ) - (c + 1) := by omega
        have ht_posZ : (0 : ℤ) < t := Int.natCast_pos.mpr ht_pos
        nlinarith
      let q : ℕ := qZ.toNat
      have hq_cast : (q : ℤ) = qZ := Int.toNat_of_nonneg hq_nonneg
      let d : ℕ := a * (c + 1).toNat
      have hd_cast : (d : ℤ) = (a : ℤ) * (c + 1) := by
        dsimp [d]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
      have hexp : a * M = t * (a * q) + d := by
        zify
        have h1 : (M : ℤ) - (c + 1) = (t : ℤ) * (q : ℤ) := by rw [hq_cast]; exact hqZ
        calc (a : ℤ) * (M : ℤ) = (a : ℤ) * ((M : ℤ) - (c + 1)) + (a : ℤ) * (c + 1) := by ring
          _ = (a : ℤ) * ((t : ℤ) * (q : ℤ)) + (d : ℤ) := by rw [h1, hd_cast]
          _ = (t : ℤ) * ((a : ℤ) * (q : ℤ)) + (d : ℤ) := by ring
      have h2_pow : (2 : ℤ) ^ (a * M) ≡ (-1 : ℤ) ^ (a * q) * (2 : ℤ) ^ d [ZMOD (M : ℤ)] := by
        rw [hexp, pow_add, pow_mul]
        exact (h2t_mod_M.pow (a * q)).mul_right ((2 : ℤ) ^ d)
      have hM_dvd_dk : (M : ℤ) ∣ (-1 : ℤ) ^ (a * q) * (2 : ℤ) ^ d - k :=
        (h2_pow.symm.trans (Int.modEq_iff_dvd.mpr hM_dvd_mem).symm).symm.dvd
      have hne0 : (-1 : ℤ) ^ (a * q) * (2 : ℤ) ^ d - k ≠ 0 := by
        intro h0
        have heq : k = (-1 : ℤ) ^ (a * q) * (2 : ℤ) ^ d := (sub_eq_zero.mp h0).symm
        rcases Nat.even_or_odd (a * q) with haq_ev | haq_od
        · rw [haq_ev.neg_one_pow, one_mul] at heq; exact hk2p d heq
        · rw [haq_od.neg_one_pow, neg_one_mul] at heq; exact hk2n d heq
      have hM_le : M ≤ ((-1 : ℤ) ^ (a * q) * (2 : ℤ) ^ d - k).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp (by simpa using hM_dvd_dk))
      have habs : ((-1 : ℤ) ^ (a * q) * (2 : ℤ) ^ d - k).natAbs ≤ 2 ^ d + k.natAbs := by
        have htri := Int.natAbs_sub_le ((-1 : ℤ) ^ (a * q) * (2 : ℤ) ^ d) k
        have hmul : ((-1 : ℤ) ^ (a * q) * (2 : ℤ) ^ d).natAbs = 2 ^ d := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
        omega
      have hle_B : M ≤ B := le_trans (hM_le.trans habs) (le_max_left _ _)
      exact hM_ge_t.trans hle_B
    · -- c ≤ -2: d = a * (-1 - c).toNat ≥ 1, a * M + d = t * (a * q)
      have hq_nonneg : 0 ≤ qZ := by
        have hdiff_pos : 0 ≤ (M : ℤ) - (c + 1) := by omega
        have ht_posZ : (0 : ℤ) < t := Int.natCast_pos.mpr ht_pos
        nlinarith
      let q : ℕ := qZ.toNat
      have hq_cast : (q : ℤ) = qZ := Int.toNat_of_nonneg hq_nonneg
      let d : ℕ := a * (-1 - c).toNat
      have hd_pos : 1 ≤ d := Nat.mul_pos ha_pos (by omega)
      have hd_cast : (d : ℤ) = (a : ℤ) * (-1 - c) := by
        dsimp [d]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
      have hexp : a * M + d = t * (a * q) := by
        zify
        have h1 : (M : ℤ) - (c + 1) = (t : ℤ) * (q : ℤ) := by rw [hq_cast]; exact hqZ
        calc (a : ℤ) * (M : ℤ) + (d : ℤ) = (a : ℤ) * ((M : ℤ) - (c + 1)) := by
              rw [hd_cast]; ring
          _ = (t : ℤ) * ((a : ℤ) * (q : ℤ)) := by rw [h1]; ring
      have h2_mul : (2 : ℤ) ^ (a * M + d) ≡ (-1 : ℤ) ^ (a * q) [ZMOD (M : ℤ)] := by
        rw [hexp, pow_mul]
        exact h2t_mod_M.pow (a * q)
      have h2_mem : (2 : ℤ) ^ (a * M) ≡ k [ZMOD (M : ℤ)] :=
        (Int.modEq_iff_dvd.mpr hM_dvd_mem).symm
      have hk_mul : k * (2 : ℤ) ^ d ≡ (-1 : ℤ) ^ (a * q) [ZMOD (M : ℤ)] := by
        have h1 := h2_mem.mul_right ((2 : ℤ) ^ d)
        rw [← pow_add] at h1
        exact h1.symm.trans h2_mul
      have hM_dvd_kd : (M : ℤ) ∣ k * (2 : ℤ) ^ d - (-1 : ℤ) ^ (a * q) := hk_mul.symm.dvd
      have hne0 : k * (2 : ℤ) ^ d - (-1 : ℤ) ^ (a * q) ≠ 0 := by
        intro h0
        have h1 : k * (2 : ℤ) ^ d = (-1 : ℤ) ^ (a * q) := sub_eq_zero.mp h0
        have h2d_even : (2 : ℤ) ∣ (2 : ℤ) ^ d := dvd_pow_self 2 (by omega)
        have h2_dvd1 : (2 : ℤ) ∣ (-1 : ℤ) ^ (a * q) := h1 ▸ dvd_mul_of_dvd_right h2d_even k
        rcases Nat.even_or_odd (a * q) with haq_ev | haq_od
        · rw [haq_ev.neg_one_pow] at h2_dvd1; omega
        · rw [haq_od.neg_one_pow] at h2_dvd1; omega
      have hM_le : M ≤ (k * (2 : ℤ) ^ d - (-1 : ℤ) ^ (a * q)).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp (by simpa using hM_dvd_kd))
      have habs : (k * (2 : ℤ) ^ d - (-1 : ℤ) ^ (a * q)).natAbs ≤ k.natAbs * 2 ^ d + 1 := by
        have htri := Int.natAbs_sub_le (k * (2 : ℤ) ^ d) ((-1 : ℤ) ^ (a * q))
        have hkd : (k * (2 : ℤ) ^ d).natAbs = k.natAbs * 2 ^ d := by
          rw [Int.natAbs_mul]; norm_cast
        have h1 : ((-1 : ℤ) ^ (a * q)).natAbs = 1 := by
          rw [Int.natAbs_pow]; norm_num
        omega
      have hle_B : M ≤ B := le_trans (hM_le.trans habs) (le_max_right _ _)
      exact hM_ge_t.trans hle_B

/-- **`+1` Alekseyev Sign-Flipping Twin (Defined on `K_remaining`):**
If `c ≥ -1` is odd and `t ∈ A c`, then `2^t + 1 ∈ A (-((2 : ℤ) ^ (c + 1).toNat))`. -/
theorem alekseyev_add_sign_flip_mem_A {c : ℤ} (hc_odd : c % 2 = 1) (hc_ge : -1 ≤ c)
    {t : ℕ} (ht : t ∈ A c) :
    2 ^ t + 1 ∈ A (-((2 : ℤ) ^ (c + 1).toNat)) := by
  have ht_odd : Odd t := odd_of_mem_A_of_odd hc_odd ht
  let M : ℕ := 2 ^ t + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨hM_pos, ?_⟩
  have hM_odd : Odd M := by
    obtain ⟨u, hu⟩ := ht_odd
    have h2t_even : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
    obtain ⟨s, hs⟩ := h2t_even
    exact ⟨s, by dsimp [M]; omega⟩
  have hcop2M : Nat.Coprime 2 M :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by obtain ⟨s, hs⟩ := hM_odd; omega
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  have h2_unit : IsUnit (2 : ZMod M) := (ZMod.isUnit_iff_coprime 2 M).mpr hcop2M
  obtain ⟨u2, hu2⟩ := h2_unit
  have hM_eqZ : (M : ℤ) = (2 : ℤ) ^ t + 1 := rfl
  have ht_dvd_M : (t : ℤ) ∣ (M : ℤ) - (c + 1) := by
    have heq : (M : ℤ) - (c + 1) = (2 : ℤ) ^ t - c := by rw [hM_eqZ]; ring
    rw [heq]; exact ht.2
  obtain ⟨qZ, hqZ⟩ := ht_dvd_M
  have hqZ_odd : Odd qZ := by
    have hM_int_odd : (M : ℤ) % 2 = 1 := by obtain ⟨s, hs⟩ := hM_odd; omega
    have hc1_even : (c + 1) % 2 = 0 := by omega
    have hdiff_odd : ((M : ℤ) - (c + 1)) % 2 = 1 := by omega
    rw [hqZ] at hdiff_odd
    have ht_int_odd : (t : ℤ) % 2 = 1 := by obtain ⟨u, hu⟩ := ht_odd; omega
    rcases Int.emod_two_eq_zero_or_one qZ with hq_mod | hq_mod
    · rw [Int.mul_emod, ht_int_odd, hq_mod] at hdiff_odd; simp at hdiff_odd
    · exact ⟨(qZ - 1) / 2, by omega⟩
  have hu2_t : u2 ^ t = (-1 : (ZMod M)ˣ) := by
    ext
    simp only [Units.val_pow_eq_pow_val, hu2, Units.val_neg, Units.val_one]
    have hz : (((2 : ℤ) ^ t + 1 : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 ⟨1, by rw [hM_eqZ]; ring⟩
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hu2_zpow : u2 ^ (M : ℤ) = -((u2 ^ (c + 1).toNat : (ZMod M)ˣ)) := by
    have hM_split : (M : ℤ) = ((c + 1).toNat : ℤ) + (t : ℤ) * qZ := by
      have hc1 : ((c + 1).toNat : ℤ) = c + 1 := Int.toNat_of_nonneg (by omega)
      linarith
    have hneg1 : (-1 : (ZMod M)ˣ) ^ qZ = -1 := by
      obtain ⟨k, rfl⟩ := hqZ_odd
      rw [zpow_add, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq,
        neg_mul_neg, one_mul, one_zpow, zpow_one, one_mul]
    rw [hM_split, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, hu2_t, hneg1, mul_neg_one]
  have hz : (((2 : ℤ) ^ M - (-((2 : ℤ) ^ (c + 1).toNat)) : ℤ) : ZMod M) = 0 := by
    push_cast
    have hval := congrArg (fun x : (ZMod M)ˣ => (x : ZMod M)) hu2_zpow
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, hu2, Units.val_neg] at hval
    rw [hval, sub_neg_eq_add, neg_add_cancel]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 hz

/-! ## 3. Sharp Odd-Base Universal Transfer, Closure, & Seed Obstructions -/

/-- **Exact `iff` for `c % 6 = 5` Universal Power Transfer:**
Completes Phase 8's `odd_order_power_transfer_iff_forall_odd` over `t ∈ A c` directly
(note `Odd m` cannot be dropped, else `m = 2` passes vacuously). -/
theorem mod_six_eq_five_universal_power_transfer_iff {c : ℤ} (hc6 : c % 6 = 5)
    {m : ℕ} (hm_pos : 0 < m) :
    (∀ t : ℕ, t ∈ A c → m * t ∈ A (c ^ m)) ↔
      Odd m ∧ ∀ q : ℕ, q.Prime → q ∣ m →
        ¬ (q : ℤ) ∣ c ∧ orderOf (4 : ZMod q) ∣ m ∧
          orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m := by
  have hc_odd : c % 2 = 1 := by omega
  have hc0 : c ≠ 0 := by omega
  constructor
  · intro huniv
    have h1A : 1 ∈ A c := ⟨by norm_num, by simp⟩
    have h3A : 3 ∈ A c := ⟨by decide, by
      have h3 : (3 : ℤ) ∣ (2 : ℤ) ^ 3 - c := by omega
      exact h3⟩
    have hm1 := (exact_power_transfer_mem_A_iff hc0 h1A hm_pos).mp (huniv 1 h1A)
    have hm3 := (exact_power_transfer_mem_A_iff hc0 h3A hm_pos).mp (huniv 3 h3A)
    have hm_odd : Odd m := by
      by_contra hnot
      have h2m : 2 ∣ m := (Nat.not_odd_iff_even.mp hnot).two_dvd
      obtain ⟨s, hs⟩ := hm1.1 h2m
      omega
    refine ⟨hm_odd, fun q hq hqm => ?_⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨u, hu⟩ := hm_odd; omega
    obtain ⟨hqc, hord1⟩ := hm1.2 q hq hq2 hqm
    obtain ⟨_, hord3⟩ := hm3.2 q hq hq2 hqm
    refine ⟨hqc, ?_, by simpa using hord1⟩
    have : Fact q.Prime := ⟨hq⟩
    have hp1 : ((2 : ZMod q) * (c : ZMod q)⁻¹) ^ m = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (by simpa using hord1)
    have hp3 : ((2 : ZMod q) ^ 3 * (c : ZMod q)⁻¹) ^ m = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hord3
    have h4_eq : (4 : ZMod q) * ((2 : ZMod q) * (c : ZMod q)⁻¹) =
        (2 : ZMod q) ^ 3 * (c : ZMod q)⁻¹ := by ring
    rw [orderOf_dvd_iff_pow_eq_one]
    have hmul : (4 : ZMod q) ^ m * ((2 : ZMod q) * (c : ZMod q)⁻¹) ^ m = 1 := by
      rw [← mul_pow, h4_eq, hp3]
    rwa [hp1, mul_one] at hmul
  · rintro ⟨hm_odd, hord⟩ t ht
    exact odd_order_power_transfer_mem_A hc_odd hm_pos hm_odd hord ht

/-- **Composition Closure of `odd_order_power_transfer`:**
Counterpart to `even_order_power_transfer_mul_closed`: two consecutive odd-order transfers
`c → c^{m₁} → (c^{m₁})^{m₂}` collapse into a single step at `m₁ * m₂`. -/
theorem odd_order_power_transfer_mul_closed {c : ℤ} {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (_hm₂ : 0 < m₂) (hm₁_odd : Odd m₁)
    (h₁ : ∀ q : ℕ, q.Prime → q ∣ m₁ →
      ¬ (q : ℤ) ∣ c ∧ orderOf (4 : ZMod q) ∣ m₁ ∧
        orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m₁)
    (h₂ : ∀ q : ℕ, q.Prime → q ∣ m₂ →
      ¬ (q : ℤ) ∣ c ^ m₁ ∧ orderOf (4 : ZMod q) ∣ m₂ ∧
        orderOf ((2 : ZMod q) * ((c ^ m₁ : ℤ) : ZMod q)⁻¹) ∣ m₂) :
    ∀ q : ℕ, q.Prime → q ∣ m₁ * m₂ →
      ¬ (q : ℤ) ∣ c ∧ orderOf (4 : ZMod q) ∣ m₁ * m₂ ∧
        orderOf ((2 : ZMod q) * (c : ZMod q)⁻¹) ∣ m₁ * m₂ := by
  intro q hq hqm
  rcases hq.dvd_mul.mp hqm with h1 | h2
  · obtain ⟨hqc, h4d, h2cd⟩ := h₁ q hq h1
    exact ⟨hqc, h4d.trans (dvd_mul_right m₁ m₂), h2cd.trans (dvd_mul_right m₁ m₂)⟩
  · obtain ⟨hqcm, h4d, h2cm⟩ := h₂ q hq h2
    have hqc : ¬ (q : ℤ) ∣ c := fun hd => hqcm (hd.trans (dvd_pow_self c hm₁.ne'))
    refine ⟨hqc, h4d.trans (dvd_mul_left m₂ m₁), ?_⟩
    obtain ⟨u, hu⟩ := hm₁_odd
    have h4m2 : (4 : ZMod q) ^ m₂ = 1 := orderOf_dvd_iff_pow_eq_one.mp h4d
    have h2cm2 : ((2 : ZMod q) * ((c ^ m₁ : ℤ) : ZMod q)⁻¹) ^ m₂ = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp h2cm
    have : Fact q.Prime := ⟨hq⟩
    have hqc0 : (c : ZMod q) ≠ 0 := fun hz =>
      hqc ((ZMod.intCast_zmod_eq_zero_iff_dvd c q).1 hz)
    have hpow_c : ((c ^ m₁ : ℤ) : ZMod q) = (c : ZMod q) ^ m₁ := by push_cast; rfl
    rw [hpow_c] at h2cm2
    have hsplit : ((2 : ZMod q) * (c : ZMod q)⁻¹) ^ (m₁ * m₂) =
        ((4 : ZMod q) ^ m₂) ^ u * ((2 : ZMod q) * ((c : ZMod q) ^ m₁)⁻¹) ^ m₂ := by
      have h4_eq : (4 : ZMod q) = (2 : ZMod q) ^ 2 := by norm_num
      have h2pow : (2 : ZMod q) ^ (m₁ * m₂) = ((4 : ZMod q) ^ m₂) ^ u * (2 : ZMod q) ^ m₂ := by
        rw [hu, add_mul, one_mul, pow_add, h4_eq, ← pow_mul, ← pow_mul]
        congr 2
        ring
      have hcpow : (c : ZMod q)⁻¹ ^ (m₁ * m₂) = ((c : ZMod q) ^ m₁)⁻¹ ^ m₂ := by
        rw [inv_pow (c : ZMod q) (m₁ * m₂), inv_pow ((c : ZMod q) ^ m₁) m₂, pow_mul]
      rw [mul_pow, h2pow, hcpow, mul_assoc, ← mul_pow]
    rw [orderOf_dvd_iff_pow_eq_one, hsplit, h4m2, one_pow, one_mul, h2cm2]

/-- Every prime `q ∣ m` in `odd_order_power_transfer` satisfies `Odd (orderOf (4 : ZMod q))`
(equivalently `¬ 4 ∣ orderOf (2 : ZMod q)`, excluding all primes `q ≡ 5 (mod 8)`). -/
theorem odd_order_power_transfer_prime_four_order_odd {m q : ℕ} (hm_odd : Odd m)
    (h4m : orderOf (4 : ZMod q) ∣ m) :
    Odd (orderOf (4 : ZMod q)) := by
  obtain ⟨t, ht⟩ := h4m
  rw [ht] at hm_odd
  exact (Nat.odd_mul.mp hm_odd).1

/-- Composite generalization of `gap_prime_power_transfer_iff`:
for odd `m ≥ 1` with `(m : ℤ) ∣ 2 - k` and `t ∈ A k`,
`m * t ∈ A (k ^ m) ↔ ∀ p, p.Prime → p ∣ m → orderOf (2 : ZMod p) ∣ m * (t - 1)`. -/
theorem odd_dvd_two_sub_power_transfer_iff {k : ℤ} (hk0 : k ≠ 0) {m t : ℕ}
    (hm_pos : 0 < m) (hm_odd : Odd m) (hdvd : (m : ℤ) ∣ 2 - k) (ht : t ∈ A k) :
    m * t ∈ A (k ^ m) ↔
      ∀ p : ℕ, p.Prime → p ∣ m → orderOf (2 : ZMod p) ∣ m * (t - 1) := by
  rw [exact_power_transfer_mem_A_iff hk0 ht hm_pos]
  have hnot2 : ¬ 2 ∣ m := fun h => by obtain ⟨u, hu⟩ := hm_odd; omega
  have ht1 : 1 ≤ t := ht.1
  constructor
  · rintro ⟨_, hfor⟩ p hp hpm
    have hp2 : p ≠ 2 := fun h2 => hnot2 (h2 ▸ hpm)
    have hpdvd : (p : ℤ) ∣ 2 - k := (Int.natCast_dvd_natCast.mpr hpm).trans hdvd
    have hk_eq2 : (k : ZMod p) = 2 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 - k) p).2 hpdvd
      push_cast at hz
      exact (sub_eq_zero.mp hz).symm
    have : Fact p.Prime := ⟨hp⟩
    have h2ne0 : (2 : ZMod p) ≠ 0 := fun hz => hp2 (by
      have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
    obtain ⟨_, hord_dvd⟩ := hfor p hp hp2 hpm
    have hpow_base : (2 : ZMod p) ^ t * (k : ZMod p)⁻¹ = (2 : ZMod p) ^ (t - 1) := by
      rw [hk_eq2]
      conv_lhs => rw [show t = (t - 1) + 1 by omega]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ h2ne0, mul_one]
    rw [hpow_base] at hord_dvd
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm m (t - 1), pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd
  · intro hall
    refine ⟨fun h2 => absurd h2 hnot2, fun p hp hp2 hpm => ?_⟩
    have hpdvd : (p : ℤ) ∣ 2 - k := (Int.natCast_dvd_natCast.mpr hpm).trans hdvd
    have hpk : ¬ (p : ℤ) ∣ k := not_int_prime_dvd_of_dvd_two_sub hp hp2 hpdvd
    have hk_eq2 : (k : ZMod p) = 2 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 - k) p).2 hpdvd
      push_cast at hz
      exact (sub_eq_zero.mp hz).symm
    have : Fact p.Prime := ⟨hp⟩
    have h2ne0 : (2 : ZMod p) ≠ 0 := fun hz => hp2 (by
      have hh := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
    have hpow_base : (2 : ZMod p) ^ t * (k : ZMod p)⁻¹ = (2 : ZMod p) ^ (t - 1) := by
      rw [hk_eq2]
      conv_lhs => rw [show t = (t - 1) + 1 by omega]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ h2ne0, mul_one]
    refine ⟨hpk, ?_⟩
    rw [hpow_base, orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm (t - 1) m]
    exact orderOf_dvd_iff_pow_eq_one.mp (hall p hp hpm)

/-- **`k = 21` Universal Transfer Obstruction (Connecting Phase 8's `3175999 ∈ A 21`):**
No `m > 1` satisfies `∀ t ∈ A 21, m * t ∈ A (21 ^ m)`. -/
theorem twenty_one_no_nontrivial_universal_transfer {m : ℕ} (hm : 1 < m) :
    ¬ (∀ t : ℕ, t ∈ A 21 → m * t ∈ A ((21 : ℤ) ^ m)) := by
  intro huniv
  obtain ⟨hm_odd, hmin_dvd, _, hord⟩ :=
    odd_universal_transfer_obstruction (c := 21) (by decide) hm huniv
  let q := m.minFac
  have hqp : q.Prime := Nat.minFac_prime hm.ne'
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hq2 : q ≠ 2 := by
    rintro h2
    have h2m : 2 ∣ m := h2 ▸ hqm
    obtain ⟨u, hu⟩ := hm_odd; omega
  have hq19 : q = 19 := by
    have h19 : q ∣ 19 := Int.natCast_dvd.mp (by simpa [show (2 : ℤ) - 21 = -19 by norm_num] using hmin_dvd)
    exact (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 19)).mp h19
  have hmem3175999 : 3175999 ∈ A 21 := gap_twenty_one_second_witness.2.1
  have hdvd_ord := hord 3175999 hmem3175999
  rw [show m.minFac = 19 from hq19] at hdvd_ord
  have hpow : (2 : ZMod 19) ^ 3175998 = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_ord
  have h18 : (2 : ZMod 19) ^ 18 = 1 := by clear * -; decide
  have hval : (2 : ZMod 19) ^ 3175998 = 7 := by
    rw [show (3175998 : ℕ) = 18 * 176444 + 6 by norm_num, pow_add, pow_mul, h18,
      one_pow, one_mul]
    clear * -; decide
  rw [hval] at hpow
  revert hpow; decide

/-- Any finite seed set `S ⊆ A c` (`c ∉ {-1, 0, 1}`) produces at most finitely many (`≤ S.card`)
solutions in `A k` for any fixed target `k` via multiplicative power transfers `(m ≥ 1, c^m = k)`. -/
theorem finite_seed_transfer_per_target_le_one {c k : ℤ} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (S : Finset ℕ) :
    { n : ℕ | ∃ m t : ℕ, 1 ≤ m ∧ c ^ m = k ∧ t ∈ S ∧ n = m * t }.Finite := by
  have hsub : { n : ℕ | ∃ m t : ℕ, 1 ≤ m ∧ c ^ m = k ∧ t ∈ S ∧ n = m * t } ⊆
      (Set.Iic (k.natAbs * (S.sup id))).image id := by
    intro n ⟨m, t, hm, hcm, htS, hnm⟩
    refine ⟨m * t, ?_, hnm.symm⟩
    change m * t ≤ k.natAbs * (S.sup id)
    have ht_le : t ≤ S.sup id := Finset.le_sup (f := id) htS
    have hm_le : m ≤ k.natAbs := by
      have hc_gt1 : 1 < c.natAbs := by rcases Int.natAbs_eq c with h | h <;> omega
      have hk_abs : c.natAbs ^ m = k.natAbs := by rw [← Int.natAbs_pow, hcm]
      have hm_lt : m < c.natAbs ^ m := Nat.lt_pow_self hc_gt1
      omega
    exact Nat.mul_le_mul hm_le ht_le
  exact (Set.finite_Iic _).image id |>.subset hsub

end ProofGen.Erdos479
