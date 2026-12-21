## 1. `brun_weighted_single_block_bounds`

```lean
import Mathlib
open Finset BigOperators
variable {α : Type*} [DecidableEq α]

noncomputable def T (p : α → ℚ) (R : Finset α) (K : ℕ) : ℚ :=
  ∑ B ∈ R.powerset.filter (fun B => K ≤ B.card),
    (-1 : ℚ) ^ (B.card - K) * ∏ q ∈ B, p q

noncomputable def e (p : α → ℚ) (R : Finset α) (K : ℕ) : ℚ :=
  ∑ B ∈ R.powerset.filter (fun B => B.card = K), ∏ q ∈ B, p q

lemma T_insert_succ (p : α → ℚ) {r : α} {R : Finset α} (hr : r ∉ R) (K : ℕ) :
    T p (insert r R) (K + 1) = T p R (K + 1) + p r * T p R K
  -- sum_powerset_insert, prod_insert, pow_succ, Nat.succ_sub

lemma e_insert_succ (p : α → ℚ) {r : α} {R : Finset α} (hr : r ∉ R) (K : ℕ) :
    e p (insert r R) (K + 1) = e p R (K + 1) + p r * e p R K
  -- same split, card_insert_of_not_mem

lemma T_zero (p : α → ℚ) (R : Finset α) :
    T p R 0 = ∏ q ∈ R, (1 - p q)
  -- induction on R: T (insert r R) 0 = (1 - p r) * T R 0

theorem brun_weighted_single_block_bounds (p : α → ℚ) (R : Finset α) (K : ℕ)
    (hp : ∀ q ∈ R, 0 ≤ p q ∧ p q ≤ 1) :
    0 ≤ T p R K ∧ T p R K ≤ e p R K := by
  revert K
  refine Finset.induction (motive := fun R => ∀ K, 0 ≤ T p R K ∧ T p R K ≤ e p R K)
    ?empty ?insert R
  · -- empty: T ∅ K = e ∅ K = if K = 0 then 1 else 0
    intro K; split_ifs <;> norm_num [T, e]
  · intro r R hr ih K
    have hp' : ∀ q ∈ R, 0 ≤ p q ∧ p q ≤ 1 := fun q hq => hp q (mem_insert_of_mem hq)
    have hpr := hp r (mem_insert_self r R)
    cases K with
    | zero =>
        -- T R 0 = ∏ (1 - p) ∈ [0,1], e R 0 = 1
        refine ⟨?_, ?_⟩ <;> rw [T_zero]
        · exact prod_nonneg fun q hq =>
            sub_nonneg.mpr (hp' q hq).2
        · refine le_trans (prod_le_one ... ) ?_  -- (1 - p q) ≤ 1, prod ≤ 1 = e R 0
          simp [e]
    | succ K =>
        rw [T_insert_succ hr, e_insert_succ hr]
        obtain ⟨h1, h2⟩ := ih (K + 1)
        obtain ⟨h3, h4⟩ := ih K
        exact ⟨ add_nonneg h1 (mul_nonneg hpr.1 h3),
          add_le_add h2 (mul_le_mul_of_nonneg_left h4 hpr.1) ⟩
```

## 2. `brun_esym_le_pow_div_fact`

```lean
lemma e_succ_mul (p : α → ℚ) (R : Finset α) (K : ℕ) :
    ((K + 1 : ℕ) : ℚ) * e p R (K + 1) = ∑ q ∈ R, p q * e p (R.erase q) K
  -- count pairs (q, B) with q ∉ B, card B = K

lemma e_mono (p : α → ℚ) (hp : ∀ q, 0 ≤ p q) {R₁ R₂ : Finset α}
    (h : R₁ ⊆ R₂) (K : ℕ) : e p R₁ K ≤ e p R₂ K
  -- powerset_mono, sum_le_sum_of_subset_of_nonneg, prod_nonneg

theorem brun_esym_le_pow_div_fact (p : α → ℚ) (R : Finset α) (K : ℕ)
    (hp : ∀ q ∈ R, 0 ≤ p q) :
    (Nat.factorial K : ℚ) * e p R K ≤ (∑ q ∈ R, p q) ^ K := by
  induction K with
  | zero => simp [e]
  | succ K ih =>
    induction R using Finset.induction with
    | empty => simp [e]
    | insert r R hr ihR =>
      -- key: (K+1) * e (insert r R) (K+1) ≤ (∑ p) * e (insert r R) K
      -- e_succ_mul + e_mono (erase q ⊆ R) + sum_mul
      -- factorial_succ, pow_succ, ih, ihR, mul_le_mul_of_nonneg_left
      ...
```

## 3. `effective_small_r_bound_ineq`

```lean
theorem effective_small_r_bound_ineq (r0 : ℕ) (c : ℚ) (hc : 0 < c) (L : ℚ)
    (hL : 2 * (3 ^ r0 : ℚ) / c ≤ L) :
    (1 / 2) * L * c ≥ (3 ^ r0 : ℚ) := by
  have h1 : 2 * (3 ^ r0 : ℚ) ≤ L * c := by
    have h := mul_le_mul_of_nonneg_right hL (le_of_lt hc)
    rwa [div_mul_cancel₀ _ (ne_of_gt hc)] at h
  have h2 : (1 / 2) * (2 * (3 ^ r0 : ℚ)) ≤ (1 / 2) * (L * c) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h3 : (1 / 2) * (2 * (3 ^ r0 : ℚ)) = (3 ^ r0 : ℚ) := by ring
  have h4 : (1 / 2) * (L * c) = (1 / 2) * L * c := by ring
  linarith
```

## 4. `pow_order_two_three_five_mod_thirteen`

```lean
theorem pow_order_two_three_five_mod_thirteen (b c : ℕ) :
    (2 * 3 ^ b * 5 ^ c) ^ 2 + 4 ≡ 4 * 9 ^ b * (12 : ℕ) ^ c + 4 [MOD 13] := by
  have h25 : (25 : ℕ) ≡ 12 [MOD 13] := by decide
  have h9 : 4 * 9 ^ b ≡ 4 * 9 ^ b [MOD 13] := rfl
  have hmul : 4 * 9 ^ b * 25 ^ c ≡ 4 * 9 ^ b * 12 ^ c [MOD 13] :=
    h9.mul (h25.pow c)
  have hkey : (2 * 3 ^ b * 5 ^ c) ^ 2 = 4 * 9 ^ b * 25 ^ c := by ring
  rw [hkey]
  exact hmul.add (show (4 : ℕ) ≡ 4 [MOD 13] from rfl)
```

**Summary.** (1) and (2) are blueprints: exact recursion/base lemmas plus the induction skeleton; (3) and (4) are complete. Lemma (4) reduces to `25 ≡ 12 [MOD 13]`, and every step uses only `decide`, `Nat.ModEq.pow/mul/add`, `ring`, `linarith` — no `sorry`, no `native_decide`.