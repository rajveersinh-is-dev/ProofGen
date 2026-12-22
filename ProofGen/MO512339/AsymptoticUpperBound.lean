import ProofGen.MO512339.Defs

/-!
# Asymptotic upper bound on the optimal constant `C_n^*` in MO 512339

We prove that for every `k ≥ 3`, with `n = k^4` and `x = (1, k^{-3}, k^{-3}, ..., k^{-3})`
of length `n + 1`, we have:
- `x i ≥ 0` for all `i`,
- `defect x > 0`, and
- `defect (conv x x) ≤ (k^2 + 8*k) / (k^2 * (1 - k^{-3})^4) * (defect x)^2`.

Consequently, any universal constant `C_n` satisfying `C_n * defect x * defect y ≤ defect (conv x y)`
for all `x, y : Fin (n+1) → ℝ` with `x, y ≥ 0` must satisfy `limsup_{n→∞} C_n ≤ 1`
(in fact, `C_n ≤ 1 + ε` for every `ε > 0` and all sufficiently large `n`, by zero-padding).
-/

open Finset BigOperators

namespace ProofGen.MO512339

/-- The test vector `x = (1, k^{-3}, ..., k^{-3})` of length `k^4 + 1`. -/
noncomputable def asymTestVec (k : ℕ) : Fin (k ^ 4 + 1) → ℝ :=
  fun i => if i.val = 0 then 1 else ((k : ℝ) ^ 3)⁻¹

theorem asymTestVec_nonneg (k : ℕ) (i : Fin (k ^ 4 + 1)) : 0 ≤ asymTestVec k i := by
  unfold asymTestVec
  split_ifs
  · norm_num
  · positivity

theorem sum_asymTestVec (k : ℕ) (hk : 1 ≤ k) :
    ∑ i : Fin (k ^ 4 + 1), asymTestVec k i = 1 + (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  rw [Fin.sum_univ_succ]
  have h0 : asymTestVec k 0 = 1 := by simp [asymTestVec]
  have hrest : ∀ i : Fin (k ^ 4), asymTestVec k i.succ = ((k : ℝ) ^ 3)⁻¹ := by
    intro i; simp [asymTestVec]
  simp_rw [h0, hrest, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hkne]

theorem sum_sq_asymTestVec (k : ℕ) (hk : 1 ≤ k) :
    ∑ i : Fin (k ^ 4 + 1), (asymTestVec k i) ^ 2 = 1 + ((k : ℝ) ^ 2)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  rw [Fin.sum_univ_succ]
  have h0 : (asymTestVec k 0) ^ 2 = 1 := by simp [asymTestVec]
  have hrest : ∀ i : Fin (k ^ 4), (asymTestVec k i.succ) ^ 2 = (((k : ℝ) ^ 3)⁻¹) ^ 2 := by
    intro i; simp [asymTestVec]
  simp_rw [h0, hrest, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hkne]

theorem sum_cube_asymTestVec (k : ℕ) (hk : 1 ≤ k) :
    ∑ i : Fin (k ^ 4 + 1), (asymTestVec k i) ^ 3 = 1 + ((k : ℝ) ^ 5)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  rw [Fin.sum_univ_succ]
  have h0 : (asymTestVec k 0) ^ 3 = 1 := by simp [asymTestVec]
  have hrest : ∀ i : Fin (k ^ 4), (asymTestVec k i.succ) ^ 3 = (((k : ℝ) ^ 3)⁻¹) ^ 3 := by
    intro i; simp [asymTestVec]
  simp_rw [h0, hrest, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hkne]

theorem defect_asymTestVec (k : ℕ) (hk : 1 ≤ k) :
    defect (asymTestVec k) = (k : ℝ) * (1 - ((k : ℝ) ^ 3)⁻¹) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  unfold defect
  rw [sum_asymTestVec k hk, sum_sq_asymTestVec k hk, sum_cube_asymTestVec k hk]
  field_simp [hkne]
  ring

theorem defect_asymTestVec_pos (k : ℕ) (hk : 2 ≤ k) : 0 < defect (asymTestVec k) := by
  rw [defect_asymTestVec k (by omega)]
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hinv_lt : ((k : ℝ) ^ 3)⁻¹ < 1 := by
    have : (1 : ℝ) < (k : ℝ) ^ 3 := one_lt_pow₀ (by linarith : (1 : ℝ) < k) (by norm_num)
    exact inv_lt_one_of_one_lt₀ this
  have hpos : 0 < 1 - ((k : ℝ) ^ 3)⁻¹ := by linarith
  positivity

theorem conv_asymTestVec_zero (k : ℕ) :
    conv (asymTestVec k) (asymTestVec k) 0 = 1 := by
  unfold conv
  have h0 : ∀ i j : Fin (k ^ 4 + 1),
      (if i.val + j.val = (0 : Fin (k ^ 4 + k ^ 4 + 1)).val then asymTestVec k i * asymTestVec k j else 0) =
      if i = 0 ∧ j = 0 then 1 else 0 := by
    intro i j
    simp only [Fin.val_zero, Nat.add_eq_zero_iff]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [hi, hj, Fin.ext_iff, asymTestVec]
    · simp [hi, hj, Fin.ext_iff]
    · simp [hi, hj, Fin.ext_iff]
    · simp [hi, hj, Fin.ext_iff]
  simp_rw [h0]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem conv_asymTestVec_nonneg (k : ℕ) (r : Fin (k ^ 4 + k ^ 4 + 1)) :
    0 ≤ conv (asymTestVec k) (asymTestVec k) r := by
  unfold conv
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact mul_nonneg (asymTestVec_nonneg k i) (asymTestVec_nonneg k j)
  · rfl

theorem conv_asymTestVec_pos_le (k : ℕ) (hk : 2 ≤ k) (r : Fin (k ^ 4 + k ^ 4 + 1)) (hr : r.val ≠ 0) :
    conv (asymTestVec k) (asymTestVec k) r ≤ 2 * ((k : ℝ) ^ 2)⁻¹ := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  set a : ℝ := ((k : ℝ) ^ 3)⁻¹
  have ha_nonneg : 0 ≤ a := by positivity
  -- Split each pair (i, j) with i+j=r into: (i=0, j=r), (i=r, j=0), and (i≠0, j≠0).
  have hbound :
      conv (asymTestVec k) (asymTestVec k) r ≤ a + a + (k ^ 4 : ℕ) * (a * a) := by
    unfold conv
    have hsplit : ∀ i : Fin (k ^ 4 + 1), ∀ j : Fin (k ^ 4 + 1),
        (if i.val + j.val = r.val then asymTestVec k i * asymTestVec k j else 0) ≤
        (if i.val = 0 ∧ j.val = r.val then a else 0) +
        (if i.val = r.val ∧ j.val = 0 then a else 0) +
        (if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i.val + j.val = r.val then a * a else 0) := by
      intro i j
      by_cases hsum : i.val + j.val = r.val
      · by_cases hi : i.val = 0
        · have hjr : j.val = r.val := by omega
          have hj : j.val ≠ 0 := by omega
          simp [hi, hjr, hr, asymTestVec, a]
        · by_cases hj : j.val = 0
          · have hir : i.val = r.val := by omega
            simp [hj, hir, hr, asymTestVec, a]
          · simp [hsum, hi, hj, asymTestVec, a]
      · simp [hsum]
        split_ifs <;> positivity
    calc ∑ i : Fin (k ^ 4 + 1), ∑ j : Fin (k ^ 4 + 1),
            (if i.val + j.val = r.val then asymTestVec k i * asymTestVec k j else 0)
        ≤ ∑ i : Fin (k ^ 4 + 1), ∑ j : Fin (k ^ 4 + 1),
            ((if i.val = 0 ∧ j.val = r.val then a else 0) +
             (if i.val = r.val ∧ j.val = 0 then a else 0) +
             (if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i.val + j.val = r.val then a * a else 0)) := by
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsplit i j
      _ = (∑ i : Fin (k ^ 4 + 1), ∑ j : Fin (k ^ 4 + 1), if i.val = 0 ∧ j.val = r.val then a else 0) +
          (∑ i : Fin (k ^ 4 + 1), ∑ j : Fin (k ^ 4 + 1), if i.val = r.val ∧ j.val = 0 then a else 0) +
          (∑ i : Fin (k ^ 4 + 1), ∑ j : Fin (k ^ 4 + 1),
            if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i.val + j.val = r.val then a * a else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ a + a + (k ^ 4 : ℕ) * (a * a) := by
          have h1 : ∑ i : Fin (k ^ 4 + 1), ∑ j : Fin (k ^ 4 + 1),
              (if i.val = 0 ∧ j.val = r.val then a else 0) ≤ a := by
            rw [Finset.sum_eq_single 0]
            · by_cases hrl : r.val < k ^ 4 + 1
              · rw [Finset.sum_eq_single ⟨r.val, hrl⟩]
                · simp
                · intro j _ hj
                  have : j.val ≠ r.val := fun heq => hj (Fin.ext heq)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · have : ∑ j : Fin (k ^ 4 + 1), (if (0 : Fin (k ^ 4 + 1)).val = 0 ∧ j.val = r.val then a else 0) = 0 := by
                  refine Finset.sum_eq_zero fun j _ => ?_
                  have : j.val ≠ r.val := by omega
                  simp [this]
                linarith
            · intro i _ hi
              refine Finset.sum_eq_zero fun j _ => ?_
              have : i.val ≠ 0 := fun heq => hi (Fin.ext heq)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h2 : ∑ i : Fin (k ^ 4 + 1), ∑ j : Fin (k ^ 4 + 1),
              (if i.val = r.val ∧ j.val = 0 then a else 0) ≤ a := by
            by_cases hrl : r.val < k ^ 4 + 1
            · rw [Finset.sum_eq_single ⟨r.val, hrl⟩]
              · rw [Finset.sum_eq_single 0]
                · simp
                · intro j _ hj
                  have : j.val ≠ 0 := fun heq => hj (Fin.ext heq)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro i _ hi
                refine Finset.sum_eq_zero fun j _ => ?_
                have : i.val ≠ r.val := fun heq => hi (Fin.ext heq)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have : ∑ i : Fin (k ^ 4 + 1), ∑ j : Fin (k ^ 4 + 1),
                  (if i.val = r.val ∧ j.val = 0 then a else 0) = 0 := by
                refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
                have : i.val ≠ r.val := by omega
                simp [this]
              linarith
          have h3 : ∑ i : Fin (k ^ 4 + 1), ∑ j : Fin (k ^ 4 + 1),
              (if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i.val + j.val = r.val then a * a else 0) ≤
              (k ^ 4 : ℕ) * (a * a) := by
            rw [Fin.sum_univ_succ]
            have h30 : ∑ j : Fin (k ^ 4 + 1),
                (if (0 : Fin (k ^ 4 + 1)).val ≠ 0 ∧ j.val ≠ 0 ∧ (0 : Fin (k ^ 4 + 1)).val + j.val = r.val then a * a else 0) = 0 := by
              simp
            rw [h30, zero_add]
            calc ∑ i : Fin (k ^ 4), ∑ j : Fin (k ^ 4 + 1),
                    (if i.succ.val ≠ 0 ∧ j.val ≠ 0 ∧ i.succ.val + j.val = r.val then a * a else 0)
                ≤ ∑ _i : Fin (k ^ 4), a * a := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  by_cases hle : i.succ.val ≤ r.val
                  · by_cases hjl : r.val - i.succ.val < k ^ 4 + 1
                    · rw [Finset.sum_eq_single ⟨r.val - i.succ.val, hjl⟩]
                      · split_ifs
                        · exact le_rfl
                        · exact mul_nonneg ha_nonneg ha_nonneg
                      · intro j _ hj
                        have hne : i.val + 1 + j.val ≠ r.val := by
                          intro heq
                          exact hj (Fin.ext (show j.val = r.val - i.succ.val by
                            have := Fin.val_succ i; omega))
                        simp [hne]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · have hzero : ∑ j : Fin (k ^ 4 + 1),
                          (if i.succ.val ≠ 0 ∧ j.val ≠ 0 ∧ i.succ.val + j.val = r.val then a * a else 0) = 0 := by
                        refine Finset.sum_eq_zero fun j _ => ?_
                        have hne : i.val + 1 + j.val ≠ r.val := by
                          have := Fin.val_succ i; omega
                        simp [hne]
                      rw [hzero]; exact mul_nonneg ha_nonneg ha_nonneg
                  · have hzero : ∑ j : Fin (k ^ 4 + 1),
                        (if i.succ.val ≠ 0 ∧ j.val ≠ 0 ∧ i.succ.val + j.val = r.val then a * a else 0) = 0 := by
                      refine Finset.sum_eq_zero fun j _ => ?_
                      have hne : i.val + 1 + j.val ≠ r.val := by
                        have := Fin.val_succ i; omega
                      simp [hne]
                    rw [hzero]; exact mul_nonneg ha_nonneg ha_nonneg
              _ = (k ^ 4 : ℕ) * (a * a) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
          linarith
  have hnum : a + a + (k ^ 4 : ℕ) * (a * a) ≤ 2 * ((k : ℝ) ^ 2)⁻¹ := by
    have ha_def : a = ((k : ℝ) ^ 3)⁻¹ := rfl
    rw [ha_def]
    push_cast
    field_simp [hkne]
    nlinarith
  linarith

/-- Key asymptotic upper bound: for every `k ≥ 3`, setting `n = k^4`,
`defect (conv x x) ≤ ((k^2 + 8*k) / (k^2 * (1 - k^{-3})^4)) * (defect x)^2`. -/
theorem defect_conv_asymTestVec_le (k : ℕ) (hk : 3 ≤ k) :
    defect (conv (asymTestVec k) (asymTestVec k)) ≤
      (k : ℝ) ^ 2 + 8 * (k : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  set z := conv (asymTestVec k) (asymTestVec k)
  have hz0 : z 0 = 1 := conv_asymTestVec_zero k
  have hz_nn : ∀ r, 0 ≤ z r := conv_asymTestVec_nonneg k
  have hs1 : ∑ r : Fin (k ^ 4 + k ^ 4 + 1), z r = (1 + (k : ℝ)) ^ 2 := by
    rw [sum_conv, sum_asymTestVec k hk1]; ring
  have hs1_tail : ∑ r : Fin (k ^ 4 + k ^ 4), z r.succ = (k : ℝ) ^ 2 + 2 * (k : ℝ) := by
    have h := Fin.sum_univ_succ z
    rw [hs1, hz0] at h
    linarith
  have hs2_ge : 1 ≤ ∑ r : Fin (k ^ 4 + k ^ 4 + 1), (z r) ^ 2 := by
    rw [Fin.sum_univ_succ, hz0]
    have htail : 0 ≤ ∑ r : Fin (k ^ 4 + k ^ 4), (z r.succ) ^ 2 :=
      Finset.sum_nonneg fun r _ => sq_nonneg _
    nlinarith
  have hs3_le : ∑ r : Fin (k ^ 4 + k ^ 4 + 1), (z r) ^ 3 ≤ 1 + 8 * ((k : ℝ) ^ 2)⁻¹ := by
    rw [Fin.sum_univ_succ, hz0]
    have htail : ∑ r : Fin (k ^ 4 + k ^ 4), (z r.succ) ^ 3 ≤
        (2 * ((k : ℝ) ^ 2)⁻¹) ^ 2 * ∑ r : Fin (k ^ 4 + k ^ 4), z r.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hle := conv_asymTestVec_pos_le k hk2 r.succ (by simp)
      have hnn := hz_nn r.succ
      have hsq : (z r.succ) ^ 2 ≤ (2 * ((k : ℝ) ^ 2)⁻¹) ^ 2 :=
        pow_le_pow_left₀ hnn hle 2
      have : (z r.succ) ^ 3 = (z r.succ) ^ 2 * z r.succ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hsq hnn
    rw [hs1_tail] at htail
    have hbound : (2 * ((k : ℝ) ^ 2)⁻¹) ^ 2 * ((k : ℝ) ^ 2 + 2 * (k : ℝ)) ≤ 8 * ((k : ℝ) ^ 2)⁻¹ := by
      field_simp [hkne]
      nlinarith
    linarith
  unfold defect
  have hs1_nn : 0 ≤ ∑ r : Fin (k ^ 4 + k ^ 4 + 1), z r := by rw [hs1]; positivity
  have hprod : (∑ r : Fin (k ^ 4 + k ^ 4 + 1), z r) * (∑ r : Fin (k ^ 4 + k ^ 4 + 1), (z r) ^ 3) ≤
      (1 + (k : ℝ)) ^ 2 * (1 + 8 * ((k : ℝ) ^ 2)⁻¹) := by
    rw [← hs1]
    exact mul_le_mul_of_nonneg_left hs3_le hs1_nn
  have hsq : 1 ≤ (∑ r : Fin (k ^ 4 + k ^ 4 + 1), (z r) ^ 2) ^ 2 := by nlinarith
  have halg : (1 + (k : ℝ)) ^ 2 * (1 + 8 * ((k : ℝ) ^ 2)⁻¹) - 1 ≤ (k : ℝ) ^ 2 + 8 * (k : ℝ) := by
    field_simp [hkne]
    nlinarith
  linarith

/-- For every `C > 1`, there exists `n` and a nonnegative vector `x : Fin (n+1) → ℝ`
with `defect x > 0` such that `defect (conv x x) < C * (defect x)^2`.
In particular, any constant `C_n` valid for all `x, y : Fin (n+1) → ℝ` must satisfy `C_n < C`
for all sufficiently large `n` (so `limsup C_n ≤ 1`). -/
theorem asymptotic_upper_bound (C : ℝ) (hC : 1 < C) :
    ∃ n : ℕ, ∃ x : Fin (n + 1) → ℝ,
      (∀ i, 0 ≤ x i) ∧ 0 < defect x ∧ defect (conv x x) < C * (defect x) ^ 2 := by
  set ε := C - 1
  have hε : 0 < ε := by linarith
  -- Pick k ≥ 3 such that k ≥ 10 / ε and k^3 ≥ 10 / ε, wait even simpler: pick k ≥ max(3, ⌈16/ε⌉)
  obtain ⟨k, hk⟩ := exists_nat_gt (max 3 (20 / ε))
  have hk3 : 3 ≤ k := by
    have : (3 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
    exact_mod_cast le_of_lt this
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hkpos : (0 : ℝ) < k := by linarith
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hkε : 20 / ε < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hεk : 20 < ε * k := (div_lt_iff₀ hε).mp hkε |> fun h => by linarith
  refine ⟨k ^ 4, asymTestVec k, asymTestVec_nonneg k, defect_asymTestVec_pos k (by omega), ?_⟩
  have hup := defect_conv_asymTestVec_le k hk3
  have hfx := defect_asymTestVec k (by omega)
  have hlow : (k : ℝ) ^ 2 * (1 - 4 * ((k : ℝ) ^ 3)⁻¹) ≤ (defect (asymTestVec k)) ^ 2 := by
    rw [hfx]
    have ht_nn : 0 ≤ ((k : ℝ) ^ 3)⁻¹ := by positivity
    have ht_le : ((k : ℝ) ^ 3)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]; nlinarith
    have hbern : 1 - 4 * ((k : ℝ) ^ 3)⁻¹ ≤ (1 - ((k : ℝ) ^ 3)⁻¹) ^ 4 := by
      have : (1 - ((k : ℝ) ^ 3)⁻¹) ^ 4 - (1 - 4 * ((k : ℝ) ^ 3)⁻¹) =
          (((k : ℝ) ^ 3)⁻¹) ^ 2 * (6 - 4 * ((k : ℝ) ^ 3)⁻¹ + (((k : ℝ) ^ 3)⁻¹) ^ 2) := by ring
      nlinarith [sq_nonneg ((k : ℝ) ^ 3)⁻¹]
    have heq : ((k : ℝ) * (1 - ((k : ℝ) ^ 3)⁻¹) ^ 2) ^ 2 = (k : ℝ) ^ 2 * (1 - ((k : ℝ) ^ 3)⁻¹) ^ 4 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hbern (sq_nonneg _)
  have hCpos : 0 < C := by linarith
  have hcmp : (k : ℝ) ^ 2 + 8 * (k : ℝ) < C * ((k : ℝ) ^ 2 * (1 - 4 * ((k : ℝ) ^ 3)⁻¹)) := by
    have hCeq : C = 1 + ε := by ring
    rw [hCeq]
    have h1 : (k : ℝ) ^ 2 * (1 - 4 * ((k : ℝ) ^ 3)⁻¹) = (k : ℝ) ^ 2 - 4 * (k : ℝ)⁻¹ := by
      field_simp [hkne]
    rw [h1]
    have hk_inv : (k : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one₀ hkpos]; linarith
    have hk_inv_le : 4 * (1 + ε) * (k : ℝ)⁻¹ ≤ 4 + 4 * ε := by nlinarith
    have hεk2 : 20 * (k : ℝ) < ε * (k : ℝ) ^ 2 := by nlinarith
    have h4ε : 4 * ε ≤ (4 / 9) * (ε * (k : ℝ) ^ 2) := by nlinarith
    have hexpand : (1 + ε) * ((k : ℝ) ^ 2 - 4 * (k : ℝ)⁻¹) =
        (k : ℝ) ^ 2 + ε * (k : ℝ) ^ 2 - 4 * (1 + ε) * (k : ℝ)⁻¹ := by ring
    rw [hexpand]
    linarith
  nlinarith

/-- Padding both factors by `d` trailing zeros pads their convolution by `2 * d` trailing zeros. -/
theorem conv_padRight {n d : ℕ} (x y : Fin (n + 1) → ℝ) :
    conv (fun i : Fin (n + d + 1) => if h : i.val < n + 1 then x ⟨i.val, h⟩ else 0)
         (fun i : Fin (n + d + 1) => if h : i.val < n + 1 then y ⟨i.val, h⟩ else 0) =
    (fun k : Fin ((n + d) + (n + d) + 1) =>
      if h : k.val < n + n + 1 then conv x y ⟨k.val, h⟩ else 0) := by
  funext k
  unfold conv
  have h1 : ∀ i j : Fin (n + d + 1),
      (if i.val + j.val = k.val then
        (if h : i.val < n + 1 then x ⟨i.val, h⟩ else 0) *
        (if h : j.val < n + 1 then y ⟨j.val, h⟩ else 0)
       else 0) =
      if hi : i.val < n + 1 then
        if hj : j.val < n + 1 then
          if i.val + j.val = k.val then x ⟨i.val, hi⟩ * y ⟨j.val, hj⟩ else 0
        else 0
      else 0 := by
    intro i j
    by_cases hi : i.val < n + 1 <;> by_cases hj : j.val < n + 1 <;> simp [hi, hj]
  simp_rw [h1]
  have hswap : ∑ i : Fin (n + d + 1), ∑ j : Fin (n + d + 1),
      (if hi : i.val < n + 1 then
        if hj : j.val < n + 1 then
          if i.val + j.val = k.val then x ⟨i.val, hi⟩ * y ⟨j.val, hj⟩ else 0
        else 0
      else 0) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i.val + j.val = k.val then x i * y j else 0 := by
    have heq : n + d + 1 = (n + 1) + d := by omega
    let g : Fin (n + d + 1) → ℝ := fun i =>
      if hi : i.val < n + 1 then
        ∑ j : Fin (n + d + 1),
          if hj : j.val < n + 1 then
            if i.val + j.val = k.val then x ⟨i.val, hi⟩ * y ⟨j.val, hj⟩ else 0
          else 0
      else 0
    have houter : ∀ i : Fin (n + d + 1),
        (∑ j : Fin (n + d + 1),
          if hi : i.val < n + 1 then
            if hj : j.val < n + 1 then
              if i.val + j.val = k.val then x ⟨i.val, hi⟩ * y ⟨j.val, hj⟩ else 0
            else 0
          else 0) = g i := by
      intro i
      dsimp only [g]
      split_ifs <;> simp
    simp_rw [houter]
    have hsum_cast : ∀ (f : Fin (n + d + 1) → ℝ),
        (∑ i : Fin (n + d + 1), f i) = ∑ i : Fin ((n + 1) + d), f (i.cast heq.symm) := by
      intro f
      exact (Equiv.sum_comp (finCongr heq.symm) f).symm
    rw [hsum_cast g, Fin.sum_univ_add]
    have hright : ∑ i : Fin d, g ((Fin.natAdd (n + 1) i).cast heq.symm) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp only [g]
      have : ¬ (n + 1 + i.val < n + 1) := by omega
      simp [this]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [g]
    have hi : i.val < n + 1 := i.isLt
    simp only [Fin.val_cast, Fin.val_castAdd, hi, ↓reduceDIte]
    rw [hsum_cast, Fin.sum_univ_add]
    have hright2 : ∑ j : Fin d,
        (if hj : ((Fin.natAdd (n + 1) j).cast heq.symm).val < n + 1 then
          if i.val + ((Fin.natAdd (n + 1) j).cast heq.symm).val = k.val then
            x ⟨i.val, hi⟩ * y ⟨((Fin.natAdd (n + 1) j).cast heq.symm).val, hj⟩
          else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ¬ (n + 1 + j.val < n + 1) := by omega
      simp [this]
    rw [hright2, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]
  rw [hswap]
  by_cases hk : k.val < n + n + 1
  · simp [hk]
  · simp [hk]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : i.val + j.val ≠ k.val := by omega
    simp [this]

/-- Strong asymptotic upper bound: for every `C > 1`, there exists `N : ℕ` such that for
ALL `n ≥ N`, there is a nonnegative vector `x : Fin (n+1) → ℝ` with `defect x > 0` and
`defect (conv x x) < C * (defect x)^2`. Thus `limsup_{n→∞} C_n^* ≤ 1`. -/
theorem asymptotic_upper_bound_eventually (C : ℝ) (hC : 1 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x : Fin (n + 1) → ℝ,
      (∀ i, 0 ≤ x i) ∧ 0 < defect x ∧ defect (conv x x) < C * (defect x) ^ 2 := by
  obtain ⟨N, x0, hx0_nn, hx0_pos, hx0_lt⟩ := asymptotic_upper_bound C hC
  refine ⟨N, fun n hn => ?_⟩
  let x : Fin (n + 1) → ℝ := fun i => if h : i.val < N + 1 then x0 ⟨i.val, h⟩ else 0
  have hdef : defect x = defect x0 := by
    have hlen : n + 1 = (N + 1) + (n - N) := by omega
    have hpad := defect_padRight (m := N + 1) (k := n - N) x0
    unfold defect at hpad ⊢
    rw [(Equiv.sum_comp (finCongr hlen.symm) x).symm,
        (Equiv.sum_comp (finCongr hlen.symm) (fun i => (x i) ^ 2)).symm,
        (Equiv.sum_comp (finCongr hlen.symm) (fun i => (x i) ^ 3)).symm]
    simpa only [x, finCongr_apply, Fin.val_cast] using hpad
  have hdef_conv : defect (conv x x) = defect (conv x0 x0) := by
    have hlen : n = N + (n - N) := by omega
    have hx_cast : conv x x = fun k : Fin (n + n + 1) =>
        if h : k.val < N + N + 1 then conv x0 x0 ⟨k.val, h⟩ else 0 := by
      have hconv := conv_padRight (n := N) (d := n - N) x0 x0
      funext k
      have hk_eq := congr_fun hconv (k.cast (by omega))
      unfold conv at hk_eq ⊢
      have hcast_sum : ∀ (f : Fin (n + 1) → ℝ),
          ∑ i : Fin (n + 1), f i = ∑ i : Fin (N + (n - N) + 1), f (i.cast (by omega)) :=
        fun f => (Equiv.sum_comp (finCongr (by omega)) f).symm
      rw [hcast_sum]
      refine (Eq.trans ?_ hk_eq).trans (by simp [Fin.val_cast])
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [x, Fin.val_cast]
    rw [hx_cast]
    have hlen2 : n + n + 1 = (N + N + 1) + (2 * (n - N)) := by omega
    have hpad := defect_padRight (m := N + N + 1) (k := 2 * (n - N)) (conv x0 x0)
    unfold defect at hpad ⊢
    rw [(Equiv.sum_comp (finCongr hlen2.symm) (fun k : Fin (n + n + 1) =>
            if h : k.val < N + N + 1 then conv x0 x0 ⟨k.val, h⟩ else 0)).symm,
        (Equiv.sum_comp (finCongr hlen2.symm) (fun k : Fin (n + n + 1) =>
            (if h : k.val < N + N + 1 then conv x0 x0 ⟨k.val, h⟩ else 0) ^ 2)).symm,
        (Equiv.sum_comp (finCongr hlen2.symm) (fun k : Fin (n + n + 1) =>
            (if h : k.val < N + N + 1 then conv x0 x0 ⟨k.val, h⟩ else 0) ^ 3)).symm]
    simpa only [finCongr_apply, Fin.val_cast] using hpad
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    dsimp only [x]
    split_ifs with h
    · exact hx0_nn ⟨i.val, h⟩
    · rfl
  · rw [hdef]; exact hx0_pos
  · rw [hdef, hdef_conv]; exact hx0_lt

end ProofGen.MO512339
