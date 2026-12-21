Scope: OEIS A109905 only. Blueprints below; lemma names are from Mathlib v4.36.0 and marked where a signature check is wise (no tools were used).

```lean
import Mathlib
open Set

-- 1
lemma rpow_neg_anti {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hs : 0 < s) :
    b ^ (-s) < a ^ (-s) := by
  have hb : 0 < b := ha.trans hab
  have hp : a ^ s < b ^ s := Real.rpow_lt_rpow ha.le hab hs
  have hi := inv_lt_inv_of_lt (Real.rpow_pos_of_pos hb s) hp
  rwa [Real.rpow_neg ha.ne', Real.rpow_neg hb.ne']

theorem chi4_pair_pos (s : ℝ) (hs : 0 < s) (k : ℕ) :
    0 < ((4 * k + 1 : ℕ) : ℝ) ^ (-s) - ((4 * k + 3 : ℕ) : ℝ) ^ (-s) := by
  have ha : 0 < ((4 * k + 1 : ℕ) : ℝ) := by positivity
  have hab : ((4 * k + 1 : ℕ) : ℝ) < ((4 * k + 3 : ℕ) : ℝ) := by
    have : (4 * k + 1 : ℕ) < 4 * k + 3 := by omega
    exact_mod_cast this
  have := rpow_neg_anti ha hab hs
  linarith

-- 2
lemma pair_anti (s : ℝ) (hs : 0 < s) :
    StrictAntiOn (fun x : ℝ => x ^ (-s) - (x + 2) ^ (-s)) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    have h2 : x + 2 ≠ 0 := by linarith [hx.out]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).sub
      ((Real.hasDerivAt_rpow_const (Or.inl h2)).comp x (hasDerivAt_add_const 2 x)))
  · intro x hx
    have hp : (x + 2) ^ (-(s + 1)) < x ^ (-(s + 1)) :=
      rpow_neg_anti hx (by linarith [hx.out]) (by linarith)
    have h : (-s) * (x ^ (-s - 1) - (x + 2) ^ (-s - 1)) < 0 := by
      rw [show -s - 1 = -(s + 1) by ring]
      exact mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hp)
    simpa only [mul_sub] using h

theorem chi8_quad_pos (s : ℝ) (hs : 0 < s) (k : ℕ) :
    0 < (((8 * k + 1 : ℕ) : ℝ) ^ (-s) - ((8 * k + 3 : ℕ) : ℝ) ^ (-s))
      - (((8 * k + 5 : ℕ) : ℝ) ^ (-s) - ((8 * k + 7 : ℕ) : ℝ) ^ (-s)) := by
  have h := pair_anti s hs (show (0:ℝ) < 8 * k + 1 by positivity)
    (show (0:ℝ) < 8 * k + 5 by positivity) (by
      have : 8 * k + 1 < 8 * k + 5 := by omega
      exact_mod_cast this)
  norm_num at h
  push_cast at h ⊢
  linarith

-- 3
theorem card_filter_mod_eq (q r M : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 M).filter (fun k => k % q = r)).card ≤ M / q + 1 := by
  refine Finset.card_le_card_of_injOn (t := Finset.Icc 0 (M / q))
    (fun k : ℕ => k / q) ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hk.1.2⟩
  · intro k hk k' hk' h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk hk'
    have hkq : k = q * (k / q) + r := by
      have := Nat.div_add_mod k q; omega
    have hkq' : k' = q * (k' / q) + r := by
      have := Nat.div_add_mod k' q; omega
    rw [hkq, hkq', h]

theorem card_dvd_P_le_interval_bound {P : ℕ → ℕ → ℕ} {n q : ℕ} (hq : 0 < q)
    (hroots : ∃ r₁ r₂, ∀ k ∈ Finset.Icc 1 (n / 2), q ∣ P n k →
      k % q = r₁ ∨ k % q = r₂) :
    ((Finset.Icc 1 (n / 2)).filter (fun k => q ∣ P n k)).card
      ≤ 2 * (n / (2 * q) + 1) := by
  obtain ⟨r₁, r₂, hr⟩ := hroots
  have hsub : (Finset.Icc 1 (n / 2)).filter (fun k => q ∣ P n k) ⊆
      ((Finset.Icc 1 (n / 2)).filter (fun k => k % q = r₁)) ∪
      ((Finset.Icc 1 (n / 2)).filter (fun k => k % q = r₂)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
    rcases hr k hk.1 hk.2 with h | h
    exacts [Or.inl ⟨hk.1, h⟩, Or.inr ⟨hk.1, h⟩]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ (n / 2 / q + 1) + (n / 2 / q + 1) :=
        add_le_add (card_filter_mod_eq q r₁ _ hq) (card_filter_mod_eq q r₂ _ hq)
    _ = 2 * (n / (2 * q) + 1) := by rw [Nat.div_div_eq_div_mul]; ring

-- 4
theorem union_bound_covering_tradeoff (S Q_ram Q_small Q_large : Finset ℕ)
    (hit : ℕ → Finset ℕ) (N : ℕ)
    (hsub : S ⊆ Q_ram.biUnion (hit N) ∪ Q_small.biUnion (hit N) ∪
      Q_large.biUnion (hit N))
    (hram : ∀ q ∈ Q_ram, (hit N q).card ≤ N / (2 * q) + 1)
    (hsmall : ∀ q ∈ Q_small, (hit N q).card ≤ 2 * (N / (2 * q) + 1))
    (hlarge : ∀ q ∈ Q_large, (hit N q).card ≤ 2) :
    S.card ≤ (∑ q ∈ Q_ram, (N / (2 * q) + 1))
      + (∑ q ∈ Q_small, 2 * (N / (2 * q) + 1)) + 2 * Q_large.card := by
  have h1 : (Q_ram.biUnion (hit N)).card ≤ ∑ q ∈ Q_ram, (N / (2 * q) + 1) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum hram)
  have h2 : (Q_small.biUnion (hit N)).card ≤ ∑ q ∈ Q_small, 2 * (N / (2 * q) + 1) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum hsmall)
  have h3 : (Q_large.biUnion (hit N)).card ≤ 2 * Q_large.card := by
    calc _ ≤ ∑ q ∈ Q_large, 2 := Finset.card_biUnion_le.trans (Finset.sum_le_sum hlarge)
      _ = 2 * Q_large.card := by simp [Finset.sum_const, mul_comm]
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ + _ + _ := by
        have := Finset.card_union_le (Q_ram.biUnion (hit N) ∪ Q_small.biUnion (hit N))
          (Q_large.biUnion (hit N))
        have := Finset.card_union_le (Q_ram.biUnion (hit N)) (Q_small.biUnion (hit N))
        omega
    _ ≤ _ := by linarith
```

Summary:
1. `chi4_pair_pos` reduces to antitonicity of `x ↦ x ^ (-s)` for `s > 0` (`rpow_neg_anti`), no extra hypotheses.
2. `chi8_quad_pos` follows from strict antitonicity of `g x = x ^ (-s) - (x + 2) ^ (-s)` on `(0, ∞)`, proved by a negative derivative; evaluate at `8k+1 < 8k+5`.
3. `card_filter_mod_eq` injects a residue class into `Icc 0 (M/q)` via `k ↦ k / q`; `card_dvd_P_le_interval_bound` applies it to two classes, using `n/2/q = n/(2*q)`.
4. `union_bound_covering_tradeoff` is the union bound plus `card_biUnion_le` and the three per-family cardinality hypotheses; all arithmetic is `omega`/`linarith` over `ℕ`.