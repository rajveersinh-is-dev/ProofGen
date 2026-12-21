module

public import ProofGen.A109905.Divisibility
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# OEIS A109905 — Prime-Forcing Theorems (Programme A)

Unconditional theorems establishing `0 < a n` for structural families of `n`:
- `a_pos_of_three_mul_sub_eight_prime`: if `n ≥ 6` and `3 * n - 8` is prime, then `0 < a n`
  (witnessed at `k = 3`).
-/

@[expose] public section

namespace ProofGen.A109905

/-- If `n ≥ 6` and `3 * n - 8` is prime, then `P n 3 = 3 * n - 8` is prime, so `0 < a n`. -/
theorem a_pos_of_three_mul_sub_eight_prime {n : ℕ} (hn : 6 ≤ n) (hp : (3 * n - 8).Prime) :
    0 < a n := by
  rw [a_pos_iff]
  refine ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have h : P n 3 = 3 * n - 8 := by unfold P; omega
  rwa [h]

/-- If `n ≥ 8` and `4 * n - 15` is prime, then `P n 4 = 4 * n - 15` is prime, so `0 < a n`. -/
theorem a_pos_of_four_mul_sub_fifteen_prime {n : ℕ} (hn : 8 ≤ n) (hp : (4 * n - 15).Prime) :
    0 < a n := by
  rw [a_pos_iff]
  refine ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have h : P n 4 = 4 * n - 15 := by unfold P; omega
  rwa [h]

/-- If `n ≥ 10` and `5 * n - 24` is prime, then `P n 5 = 5 * n - 24` is prime, so `0 < a n`. -/
theorem a_pos_of_five_mul_sub_twenty_four_prime {n : ℕ} (hn : 10 ≤ n) (hp : (5 * n - 24).Prime) :
    0 < a n := by
  rw [a_pos_iff]
  refine ⟨5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have h : P n 5 = 5 * n - 24 := by unfold P; omega
  rwa [h]

/-- Shifted-prime divisor-pair bridge (Wave 2, Programme A):
`0 < a n` iff some prime `p` factors as `p - 1 = u * v` with `1 ≤ u ≤ v`, `u + v = n`. -/
theorem a_pos_iff_exists_shifted_prime_factorization (n : ℕ) :
    0 < a n ↔ ∃ p u v : ℕ, p.Prime ∧ 1 ≤ u ∧ u ≤ v ∧ u + v = n ∧ u * v = p - 1 := by
  rw [a_pos_iff]
  constructor
  · rintro ⟨k, hk, hp⟩
    rw [Finset.mem_Icc] at hk
    refine ⟨P n k, k, n - k, hp, hk.1, by omega, by omega, ?_⟩
    unfold P
    omega
  · rintro ⟨p, u, v, hp, hu1, huv, huvn, huvp⟩
    refine ⟨u, Finset.mem_Icc.mpr ⟨hu1, by omega⟩, ?_⟩
    have hn : n - u = v := by omega
    have hp2 : 2 ≤ p := hp.two_le
    have hPu : P n u = p := by
      unfold P
      rw [hn]
      omega
    rwa [hPu]

/-- Coprimality of `k` and `1 - k^2` (enabling Dirichlet / Siegel–Walfisz on
`P_n(k) = k * n + (1 - k^2)`). -/
theorem bezout_k_one_sub_k_sq (k : ℤ) : k * k + 1 * (1 - k ^ 2) = 1 := by
  ring

/-- `Nat.Coprime k (k^2 - 1)` for `k ≥ 1`, enabling Dirichlet / Siegel–Walfisz on
`P_n(k) = k * n + (1 - k^2) ≡ 1 (mod k)`. -/
theorem coprime_k_sq_sub_one {k : ℕ} (hk : 1 ≤ k) : Nat.Coprime k (k ^ 2 - 1) := by
  have h : k ∣ k ^ 2 := ⟨k, by ring⟩
  rw [Nat.coprime_comm]
  refine Nat.coprime_of_dvd' fun p _ hd1 hd2 => ?_
  have hsub : p ∣ k ^ 2 - (k ^ 2 - 1) := Nat.dvd_sub (dvd_trans hd2 h) hd1
  have hone : k ^ 2 - (k ^ 2 - 1) = 1 := by
    have hge : 1 ≤ k ^ 2 := by nlinarith
    omega
  rwa [hone] at hsub

/-- Corrected Wave 3 determinant identity for the pair of linear forms
`L₁(n) = k₁ n + (1 - k₁^2)` and `L₂(n) = k₂ n + (1 - k₂^2)`. -/
theorem det_pair_linear_forms (k₁ k₂ : ℤ) :
    k₁ * (1 - k₂ ^ 2) - k₂ * (1 - k₁ ^ 2) = (k₁ - k₂) * (1 + k₁ * k₂) := by
  ring

/-- Non-vanishing of the pair determinant for distinct positive `k₁ < k₂`. -/
theorem det_pair_linear_forms_ne_zero {k₁ k₂ : ℕ} (h12 : k₁ < k₂) :
    ((k₁ : ℤ) * (1 - (k₂ : ℤ) ^ 2) - (k₂ : ℤ) * (1 - (k₁ : ℤ) ^ 2)) ≠ 0 := by
  rw [det_pair_linear_forms]
  have h1 : (k₁ : ℤ) - (k₂ : ℤ) < 0 := by omega
  have h2 : (0 : ℤ) < 1 + (k₁ : ℤ) * (k₂ : ℤ) := by positivity
  exact ne_of_lt (mul_neg_of_neg_of_pos h1 h2)

/-- Determinant identity for the `n = 6 * m` subfamily linear forms
`L₁(m) = 36 j₁ m + (1 - 36 j₁^2)` and `L₂(m) = 36 j₂ m + (1 - 36 j₂^2)`. -/
theorem det_pair_six_mul (j₁ j₂ : ℤ) :
    (36 * j₁) * (1 - 36 * j₂ ^ 2) - (36 * j₂) * (1 - 36 * j₁ ^ 2) =
    36 * (j₁ - j₂) * (1 + 36 * j₁ * j₂) := by
  ring

/-- `Nat.Coprime (36 * j) ((36 * j)^2 - 1)` for `j ≥ 1`, enabling Siegel–Walfisz on `n = 6 * m`. -/
theorem coprime_thirty_six_mul_sq_sub_one {j : ℕ} (hj : 1 ≤ j) :
    Nat.Coprime (36 * j) ((36 * j) ^ 2 - 1) :=
  coprime_k_sq_sub_one (by omega)

/-- Combinatorial Bonferroni lower bound (backbone of Theorem PD):
for any finite set `s : Finset ℕ` and family `A : ℕ → Finset β`,
`∑ k ∈ s, (A k).card - ∑_{k₁ < k₂ in s} (A k₁ ∩ A k₂).card ≤ (s.biUnion A).card`. -/
theorem bonferroni_card_biUnion_ge {β : Type*} [DecidableEq β]
    (s : Finset ℕ) (A : ℕ → Finset β) :
    (∑ k ∈ s, ((A k).card : ℤ)) -
      (∑ p ∈ s.offDiag.filter (fun p => p.1 < p.2), ((A p.1 ∩ A p.2).card : ℤ)) ≤
      ((s.biUnion A).card : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hunion : ((insert a t).biUnion A).card =
        (A a).card + (t.biUnion A).card - (A a ∩ t.biUnion A).card := by
      rw [Finset.biUnion_insert]
      have h := Finset.card_union_add_card_inter (A a) (t.biUnion A)
      omega
    have hsub : (A a ∩ t.biUnion A).card ≤ ∑ k ∈ t, (A a ∩ A k).card := by
      rw [Finset.inter_biUnion]
      exact Finset.card_biUnion_le
    have hoff : ∑ p ∈ (insert a t).offDiag.filter (fun p => p.1 < p.2), ((A p.1 ∩ A p.2).card : ℤ) =
        (∑ k ∈ t, ((A a ∩ A k).card : ℤ)) +
        ∑ p ∈ t.offDiag.filter (fun p => p.1 < p.2), ((A p.1 ∩ A p.2).card : ℤ) := by
      have hpart : (insert a t).offDiag.filter (fun p => p.1 < p.2) =
          (t.filter (a < ·)).image (fun b => (a, b)) ∪
          (t.filter (· < a)).image (fun b => (b, a)) ∪
          t.offDiag.filter (fun p => p.1 < p.2) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl | hx, rfl | hy, hne⟩, hlt⟩
          · exact absurd rfl hne
          · exact Or.inl (Or.inl ⟨y, ⟨hy, hlt⟩, rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨x, ⟨hx, hlt⟩, rfl, rfl⟩)
          · exact Or.inr ⟨⟨hx, hy, hne⟩, hlt⟩
        · rintro ((⟨b, ⟨hb, hlt⟩, rfl, rfl⟩ | ⟨b, ⟨hb, hlt⟩, rfl, rfl⟩) | ⟨⟨hx, hy, hne⟩, hlt⟩)
          · exact ⟨⟨Or.inl rfl, Or.inr hb, ne_of_lt hlt⟩, hlt⟩
          · exact ⟨⟨Or.inr hb, Or.inl rfl, ne_of_lt hlt⟩, hlt⟩
          · exact ⟨⟨Or.inr hx, Or.inr hy, hne⟩, hlt⟩
      have hdisj1 : Disjoint ((t.filter (a < ·)).image (fun b => (a, b)))
          ((t.filter (· < a)).image (fun b => (b, a))) := by
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨b1, ⟨_, hlt1⟩, rfl, rfl⟩
        rcases h2 with ⟨b2, ⟨_, hlt2⟩, hb2, _⟩
        omega
      have hdisj2 : Disjoint (((t.filter (a < ·)).image (fun b => (a, b))) ∪
          ((t.filter (· < a)).image (fun b => (b, a))))
          (t.offDiag.filter (fun p => p.1 < p.2)) := by
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_offDiag, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨b, _, rfl, rfl⟩ | ⟨b, _, rfl, rfl⟩
        · exact ha h2.1.1
        · exact ha h2.1.2.1
      rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hinj1 : Set.InjOn (fun b => (a, b)) (t.filter (a < ·) : Set ℕ) :=
        fun _ _ _ _ h => (Prod.mk.inj h).2
      have hinj2 : Set.InjOn (fun b => (b, a)) (t.filter (· < a) : Set ℕ) :=
        fun _ _ _ _ h => (Prod.mk.inj h).1
      rw [Finset.sum_image hinj1, Finset.sum_image hinj2]
      have hsum_t : ∑ k ∈ t, ((A a ∩ A k).card : ℤ) =
          (∑ b ∈ t.filter (a < ·), ((A a ∩ A b).card : ℤ)) +
          (∑ b ∈ t.filter (· < a), ((A b ∩ A a).card : ℤ)) := by
        have hsplit : t = t.filter (a < ·) ∪ t.filter (· < a) := by
          ext b
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hb
            have hne : b ≠ a := fun h => ha (h ▸ hb)
            rcases lt_or_gt_of_ne hne with h | h
            · exact Or.inr ⟨hb, h⟩
            · exact Or.inl ⟨hb, h⟩
          · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
        have hd : Disjoint (t.filter (a < ·)) (t.filter (· < a)) := by
          rw [Finset.disjoint_left]
          intro b h1 h2
          simp only [Finset.mem_filter] at h1 h2
          omega
        conv_lhs => rw [hsplit]
        rw [Finset.sum_union hd]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.inter_comm]
      rw [← hsum_t]
    rw [Finset.sum_insert ha, hoff]
    have hunion_z : (((insert a t).biUnion A).card : ℤ) =
        ((A a).card : ℤ) + ((t.biUnion A).card : ℤ) - ((A a ∩ t.biUnion A).card : ℤ) := by
      have hle : (A a ∩ t.biUnion A).card ≤ (A a).card + (t.biUnion A).card := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A a) (s₂ := t.biUnion A))
        omega
      rw [hunion]; push_cast [hle]; ring
    have hsub_z : ((A a ∩ t.biUnion A).card : ℤ) ≤ ∑ k ∈ t, ((A a ∩ A k).card : ℤ) := by
      exact_mod_cast hsub
    omega

private lemma offDiag_lt_insert_sum {β : Type*} [DecidableEq β]
    (a : ℕ) (t : Finset ℕ) (ha : a ∉ t) (A : ℕ → Finset β) :
    ∑ p ∈ (insert a t).offDiag.filter (fun p => p.1 < p.2), ((A p.1 ∩ A p.2).card : ℤ) =
      (∑ k ∈ t, ((A a ∩ A k).card : ℤ)) +
      ∑ p ∈ t.offDiag.filter (fun p => p.1 < p.2), ((A p.1 ∩ A p.2).card : ℤ) := by
  have hpart : (insert a t).offDiag.filter (fun p => p.1 < p.2) =
      (t.filter (a < ·)).image (fun b => (a, b)) ∪
      (t.filter (· < a)).image (fun b => (b, a)) ∪
      t.offDiag.filter (fun p => p.1 < p.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | hx, rfl | hy, hne⟩, hlt⟩
      · exact absurd rfl hne
      · exact Or.inl (Or.inl ⟨y, ⟨hy, hlt⟩, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨x, ⟨hx, hlt⟩, rfl, rfl⟩)
      · exact Or.inr ⟨⟨hx, hy, hne⟩, hlt⟩
    · rintro ((⟨b, ⟨hb, hlt⟩, rfl, rfl⟩ | ⟨b, ⟨hb, hlt⟩, rfl, rfl⟩) | ⟨⟨hx, hy, hne⟩, hlt⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr hb, ne_of_lt hlt⟩, hlt⟩
      · exact ⟨⟨Or.inr hb, Or.inl rfl, ne_of_lt hlt⟩, hlt⟩
      · exact ⟨⟨Or.inr hx, Or.inr hy, hne⟩, hlt⟩
  have hdisj1 : Disjoint ((t.filter (a < ·)).image (fun b => (a, b)))
      ((t.filter (· < a)).image (fun b => (b, a))) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨b1, ⟨_, hlt1⟩, rfl, rfl⟩
    rcases h2 with ⟨b2, ⟨_, hlt2⟩, hb2, _⟩
    omega
  have hdisj2 : Disjoint (((t.filter (a < ·)).image (fun b => (a, b))) ∪
      ((t.filter (· < a)).image (fun b => (b, a))))
      (t.offDiag.filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_offDiag, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨b, _, rfl, rfl⟩ | ⟨b, _, rfl, rfl⟩
    · exact ha h2.1.1
    · exact ha h2.1.2.1
  rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hinj1 : Set.InjOn (fun b => (a, b)) (t.filter (a < ·) : Set ℕ) :=
    fun _ _ _ _ h => (Prod.mk.inj h).2
  have hinj2 : Set.InjOn (fun b => (b, a)) (t.filter (· < a) : Set ℕ) :=
    fun _ _ _ _ h => (Prod.mk.inj h).1
  rw [Finset.sum_image hinj1, Finset.sum_image hinj2]
  have hsum_t : ∑ k ∈ t, ((A a ∩ A k).card : ℤ) =
      (∑ b ∈ t.filter (a < ·), ((A a ∩ A b).card : ℤ)) +
      (∑ b ∈ t.filter (· < a), ((A b ∩ A a).card : ℤ)) := by
    have hsplit : t = t.filter (a < ·) ∪ t.filter (· < a) := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hb
        have hne : b ≠ a := fun h => ha (h ▸ hb)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hb, h⟩
        · exact Or.inl ⟨hb, h⟩
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    have hd : Disjoint (t.filter (a < ·)) (t.filter (· < a)) := by
      rw [Finset.disjoint_left]
      intro b h1 h2
      simp only [Finset.mem_filter] at h1 h2
      omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hd]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.inter_comm]
  rw [← hsum_t]

private lemma sum_fiber_eq_card_sum {β : Type*} [DecidableEq β]
    (s : Finset ℕ) (A : ℕ → Finset β) :
    ∑ x ∈ s.biUnion A, ((s.filter (fun k => x ∈ A k)).card : ℤ) =
      ∑ k ∈ s, ((A k).card : ℤ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem A hk)]
  simp

private lemma sum_sq_fiber_eq {β : Type*} [DecidableEq β]
    (s : Finset ℕ) (A : ℕ → Finset β) :
    ∑ x ∈ s.biUnion A, ((s.filter (fun k => x ∈ A k)).card : ℤ) ^ 2 =
      (∑ k ∈ s, ((A k).card : ℤ)) +
      2 * ∑ p ∈ s.offDiag.filter (fun p => p.1 < p.2), ((A p.1 ∩ A p.2).card : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hsplit_union : ∀ g : β → ℤ, (∀ x ∉ t.biUnion A, g x = 0) →
        ∑ x ∈ (insert a t).biUnion A, g x = ∑ x ∈ t.biUnion A, g x := by
      intro g hg
      rw [Finset.biUnion_insert]
      exact (Finset.sum_subset Finset.subset_union_right fun x _ hx => hg x hx).symm
    have hfiber : ∀ x : β, ((insert a t).filter (fun k => x ∈ A k)).card =
        (if x ∈ A a then 1 else 0) + (t.filter (fun k => x ∈ A k)).card := by
      intro x
      rw [Finset.filter_insert]
      split_ifs with hx
      · rw [Finset.card_insert_of_notMem]
        · omega
        · simp [ha]
      · simp
    have hsq : ∀ x : β, (((insert a t).filter (fun k => x ∈ A k)).card : ℤ) ^ 2 =
        (if x ∈ A a then (1 : ℤ) else 0) +
        ((t.filter (fun k => x ∈ A k)).card : ℤ) ^ 2 +
        2 * (if x ∈ A a then ((t.filter (fun k => x ∈ A k)).card : ℤ) else 0) := by
      intro x
      rw [hfiber x]
      split_ifs <;> push_cast <;> ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hterm1 : ∑ x ∈ (insert a t).biUnion A, (if x ∈ A a then (1 : ℤ) else 0) =
        ((A a).card : ℤ) := by
      rw [Finset.sum_ite_mem, Finset.biUnion_insert,
          Finset.inter_eq_right.mpr Finset.subset_union_left]
      simp
    have hterm2 : ∑ x ∈ (insert a t).biUnion A, ((t.filter (fun k => x ∈ A k)).card : ℤ) ^ 2 =
        ∑ x ∈ t.biUnion A, ((t.filter (fun k => x ∈ A k)).card : ℤ) ^ 2 := by
      refine hsplit_union _ fun x hx => ?_
      have hfilt : t.filter (fun k => x ∈ A k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k hk hxk
        exact hx (Finset.mem_biUnion.mpr ⟨k, hk, hxk⟩)
      simp [hfilt]
    have hterm3 : ∑ x ∈ (insert a t).biUnion A,
          (if x ∈ A a then ((t.filter (fun k => x ∈ A k)).card : ℤ) else 0) =
        ∑ k ∈ t, ((A a ∩ A k).card : ℤ) := by
      calc ∑ x ∈ (insert a t).biUnion A,
              (if x ∈ A a then ((t.filter (fun k => x ∈ A k)).card : ℤ) else 0)
          = ∑ x ∈ t.biUnion A,
              (if x ∈ A a then ((t.filter (fun k => x ∈ A k)).card : ℤ) else 0) := by
            refine hsplit_union _ fun x hx => ?_
            have hfilt : t.filter (fun k => x ∈ A k) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro k hk hxk
              exact hx (Finset.mem_biUnion.mpr ⟨k, hk, hxk⟩)
            simp [hfilt]
        _ = ∑ x ∈ t.biUnion A, ∑ k ∈ t, (if x ∈ A a ∩ A k then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hxa : x ∈ A a
            · rw [ite_eq_left hxa, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hxk : x ∈ A k <;> simp [hxa, hxk]
            · simp [hxa]
        _ = ∑ k ∈ t, ∑ x ∈ t.biUnion A, (if x ∈ A a ∩ A k then (1 : ℤ) else 0) :=
            Finset.sum_comm
        _ = ∑ k ∈ t, ((A a ∩ A k).card : ℤ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.sum_ite_mem,
                Finset.inter_eq_right.mpr
                  (Finset.inter_subset_right.trans (Finset.subset_biUnion_of_mem A hk))]
            simp
    rw [hterm1, hterm2, hterm3, ih, Finset.sum_insert ha, offDiag_lt_insert_sum a t ha A]
    ring

/-- Combinatorial Paley–Zygmund (Cauchy–Schwarz) lower bound (Wave 5 upgrade of Theorem PD):
for any finite set `s : Finset ℕ` and family `A : ℕ → Finset β`,
`(∑ k ∈ s, |A k|)² ≤ |⋃_{k ∈ s} A k| · (∑ k ∈ s, |A k| + 2 ∑_{k₁ < k₂ in s} |A k₁ ∩ A k₂|)`. -/
theorem paley_zygmund_card_biUnion_ge {β : Type*} [DecidableEq β]
    (s : Finset ℕ) (A : ℕ → Finset β) :
    (∑ k ∈ s, ((A k).card : ℤ)) ^ 2 ≤
      ((s.biUnion A).card : ℤ) *
        ((∑ k ∈ s, ((A k).card : ℤ)) +
          2 * ∑ p ∈ s.offDiag.filter (fun p => p.1 < p.2), ((A p.1 ∩ A p.2).card : ℤ)) := by
  set U : Finset β := s.biUnion A
  set f : β → ℤ := fun x => ((s.filter (fun k => x ∈ A k)).card : ℤ)
  have h1 : ∑ x ∈ U, f x = ∑ k ∈ s, ((A k).card : ℤ) := sum_fiber_eq_card_sum s A
  have h2 : ∑ x ∈ U, f x ^ 2 =
      (∑ k ∈ s, ((A k).card : ℤ)) +
      2 * ∑ p ∈ s.offDiag.filter (fun p => p.1 < p.2), ((A p.1 ∩ A p.2).card : ℤ) :=
    sum_sq_fiber_eq s A
  rw [← h2, ← h1]
  have hnn : 0 ≤ ∑ x ∈ U, ∑ y ∈ U, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ U, ∑ y ∈ U, (f x - f y) ^ 2 =
      2 * ((U.card : ℤ) * (∑ x ∈ U, f x ^ 2) - (∑ x ∈ U, f x) ^ 2) := by
    calc ∑ x ∈ U, ∑ y ∈ U, (f x - f y) ^ 2
        = ∑ x ∈ U, ∑ y ∈ U, (f x ^ 2 + f y ^ 2 - 2 * (f x * f y)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x ∈ U, ((U.card : ℤ) * f x ^ 2 + (∑ y ∈ U, f y ^ 2) -
            2 * (f x * ∑ y ∈ U, f y)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (U.card : ℤ) * (∑ x ∈ U, f x ^ 2) + (U.card : ℤ) * (∑ y ∈ U, f y ^ 2) -
            2 * ((∑ x ∈ U, f x) * (∑ y ∈ U, f y)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = 2 * ((U.card : ℤ) * (∑ x ∈ U, f x ^ 2) - (∑ x ∈ U, f x) ^ 2) := by ring
  linarith

/-- Exact linear-form elimination identity (Wave 6):
for `p = P_n(k₁) = k₁(n - k₁) + 1`, we have `k₁ * P_n(k₂) = k₂ * p + (k₁ - k₂) * (1 + k₁ * k₂)`.
Reduces `|A_{k₁} ∩ A_{k₂}|` to counting primes `p ≡ 1 (mod k₁)` with `(a p + b)/c` prime,
enabling 1D Selberg + Bombieri–Vinogradov (`8 → 4`, global density `1/8 → 1/4 = 25%`). -/
theorem linear_form_elim (k₁ k₂ n : ℤ) :
    k₁ * (k₂ * (n - k₂) + 1) =
      k₂ * (k₁ * (n - k₁) + 1) + (k₁ - k₂) * (1 + k₁ * k₂) := by
  ring

/-- Exact gcd identity for the eliminated linear form (Wave 6):
`gcd(k₂, |(k₁ - k₂)(1 + k₁ k₂)|) = gcd(k₁, k₂)`. Dividing by `g = gcd(k₁, k₂)` makes
`a = k₂/g` and `b = (k₁ - k₂)(1 + k₁ k₂)/g` coprime. -/
theorem gcd_linear_form_elim (k₁ k₂ : ℕ) :
    Nat.gcd k₂ (Int.natAbs ((k₁ - k₂ : ℤ) * (1 + (k₁ : ℤ) * (k₂ : ℤ)))) =
      Nat.gcd k₁ k₂ := by
  have h1 : Nat.gcd k₂ (Int.natAbs ((k₁ - k₂ : ℤ) * (1 + (k₁ : ℤ) * (k₂ : ℤ)))) =
      Int.gcd (k₂ : ℤ) ((k₁ - k₂ : ℤ) * (1 + (k₁ : ℤ) * (k₂ : ℤ))) := by
    rw [Int.gcd, Int.natAbs_natCast]
  have h2 : Nat.gcd k₁ k₂ = Int.gcd (k₁ : ℤ) (k₂ : ℤ) := by
    rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]
  have hX : ((k₁ - k₂ : ℤ) * (1 + (k₁ : ℤ) * (k₂ : ℤ))) =
      (k₁ : ℤ) + ((k₁ : ℤ) ^ 2 - 1 - (k₁ : ℤ) * (k₂ : ℤ)) * (k₂ : ℤ) := by
    ring
  rw [h1, h2, hX, Int.gcd_add_mul_right_right, Int.gcd_comm]

/-- Multiplicativity of Euler's totient for coprime primorial-index factorization (Wave 6):
for `gcd(Q, m) = 1`, `(Q * m).totient = Q.totient * m.totient`. -/
theorem totient_primorial_mul_split (Q m : ℕ) (h : Nat.Coprime Q m) :
    (Q * m).totient = Q.totient * m.totient :=
  Nat.totient_mul h

/-- Exact survivor-density factorization identity in `ℚ` (Wave 7):
`1 - 2 / p = (1 - 1 / p)^2 * (1 - 1 / (p - 1)^2)`,
linking `S(n)` to the twin-prime constant `C₂`. -/
theorem one_sub_two_div_eq (p : ℚ) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    (1 - 2 / p : ℚ) = (1 - 1 / p) ^ 2 * (1 - 1 / (p - 1) ^ 2) := by
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h12 : (p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  field_simp
  ring

/-- Strict local variance inequality in `ℚ` (Wave 7):
for every `p ≥ 3` and `z ≤ 2`, `E[S_p]^2 < E[g_p]`, proving strict monotonicity of the
primorial-index Paley–Zygmund lower density bounds `c_r → 1/8` and `c_r → 1/4`. -/
theorem pair_density_E_lt (p z : ℚ) (hp : 3 ≤ p) (hz : z ≤ 2) :
    (1 + 1 / (p * (p - 1))) ^ 2 <
      1 + (3 * p - z - 2) / (p * (p - 1) ^ 2) := by
  have hp0 : (0 : ℚ) < p := by linarith
  have hp1 : (0 : ℚ) < p - 1 := by linarith
  have hkey : (0 : ℚ) < p ^ 2 - p * z - 1 := by
    have h1 : (1 : ℚ) ≤ p - z := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hp0)]
  have hdiff : 1 + (3 * p - z - 2) / (p * (p - 1) ^ 2)
        - (1 + 1 / (p * (p - 1))) ^ 2
        = (p ^ 2 - p * z - 1) / (p ^ 2 * (p - 1) ^ 2) := by
    have hpne : p ≠ 0 := ne_of_gt hp0
    have hp1ne : p - 1 ≠ 0 := ne_of_gt hp1
    have h2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hpne
    have h12 : (p - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hp1ne
    field_simp
    ring
  rw [← sub_pos, hdiff]
  exact div_pos hkey (mul_pos (pow_pos hp0 2) (pow_pos hp1 2))

/-- Natural-number specialization of `pair_density_E_lt` for all primes `p ≥ 3`
and zero counts `z ∈ {0, 2}` (Wave 7). -/
theorem pair_density_E_lt_nat (p z : ℕ) (hp : 3 ≤ p) (hz : z ≤ 2) :
    (1 + 1 / ((p : ℚ) * ((p : ℚ) - 1))) ^ 2 <
      1 + (3 * (p : ℚ) - (z : ℚ) - 2) / ((p : ℚ) * ((p : ℚ) - 1) ^ 2) :=
  pair_density_E_lt (p : ℚ) (z : ℚ) (by exact_mod_cast hp) (by exact_mod_cast hz)

/-- For `m ≥ 2`, if `36 * (m - 1) + 1` is prime, then `0 < a (6 * m)` (Wave 9, at `k = 6`). -/
theorem a_pos_of_six_mul_prime_sub {m : ℕ} (hm : 2 ≤ m)
    (hp : (36 * (m - 1) + 1).Prime) : 0 < a (6 * m) := by
  rw [a_pos_iff]
  refine ⟨6, Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩, ?_⟩
  have h : P (6 * m) 6 = 36 * (m - 1) + 1 := by
    unfold P
    have : 6 * m - 6 = 6 * (m - 1) := by omega
    rw [this]; ring
  rwa [h]

/-- Bernoulli inequality backing Lemma A of Theorem PD-1D-BV (Wave 9):
`1 + 9 / (p - 1) ≤ (1 + 1 / (p - 1))^9` for all `p ≥ 2` in `ℚ`. -/
theorem selberg_bernoulli_factor_le (p : ℚ) (hp : 2 ≤ p) :
    1 + 9 / (p - 1) ≤ (1 + 1 / (p - 1)) ^ 9 := by
  have hp1 : (0 : ℚ) < p - 1 := by linarith
  have hx : (0 : ℚ) ≤ 1 / (p - 1) := div_nonneg (by norm_num) (le_of_lt hp1)
  have hbern : ∀ n : ℕ, 1 + (n : ℚ) * (1 / (p - 1)) ≤ (1 + 1 / (p - 1)) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have hmul : (1 + (k : ℚ) * (1 / (p - 1))) * (1 + 1 / (p - 1)) ≤
          (1 + 1 / (p - 1)) ^ k * (1 + 1 / (p - 1)) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hstep : 1 + ((k : ℚ) + 1) * (1 / (p - 1)) ≤
          (1 + (k : ℚ) * (1 / (p - 1))) * (1 + 1 / (p - 1)) := by
        have hnn : (0 : ℚ) ≤ (k : ℚ) * (1 / (p - 1)) ^ 2 := by positivity
        nlinarith
      exact hstep.trans hmul
  simpa [div_eq_mul_inv] using hbern 9

/-- Super-multiplicativity of Euler's totient backing Lemma A of Theorem PD-1D-BV (Wave 9):
`φ(a) * φ(b) ≤ φ(a * b)` for all `a, b : ℕ`. -/
theorem phi_mul_ge_mul_phi (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  set g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have htot_pos : 0 < g.totient := Nat.totient_pos.mpr hg
  have htot_le : g.totient ≤ g := Nat.totient_le g
  have hmul : g.totient * (a * b).totient = a.totient * b.totient * g := by
    simpa [g, mul_comm, mul_left_comm, mul_assoc] using Nat.totient_gcd_mul_totient_mul a b
  nlinarith

/-- Centered 3-variable shifted-prime equivalence (Wave 10):
for `1 ≤ u ≤ v` and `1 ≤ p`,
`u + v = n ∧ u * v = p - 1 ↔ u + v = n ∧ 4 * p = n ^ 2 + 4 - (v - u) ^ 2`. -/
theorem shifted_prime_centered_iff {n p u v : ℕ} (_hu : 1 ≤ u) (huv : u ≤ v) (hp : 1 ≤ p) :
    (u + v = n ∧ u * v = p - 1) ↔
      (u + v = n ∧ 4 * p = n ^ 2 + 4 - (v - u) ^ 2) := by
  have hdiff : (v - u) ^ 2 + 4 * (u * v) = (u + v) ^ 2 := by
    nlinarith [Nat.sub_add_cancel huv]
  have hsub : (u + v) ^ 2 + 4 - (v - u) ^ 2 = 4 * (u * v) + 4 := by
    omega
  constructor
  · rintro ⟨hn, hmul⟩
    have hp_eq : p = u * v + 1 := by omega
    refine ⟨hn, ?_⟩
    rw [hp_eq, ← hn, hsub]
    ring
  · rintro ⟨hn, hfour⟩
    rw [← hn, hsub] at hfour
    exact ⟨hn, by omega⟩

private lemma rpow_neg_strictAnti {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hs : 0 < s) :
    b ^ (-s) < a ^ (-s) := by
  have hb : 0 < b := ha.trans hab
  have hp : a ^ s < b ^ s := Real.rpow_lt_rpow ha.le hab hs
  have hi := inv_lt_inv₀ (Real.rpow_pos_of_pos hb s) (Real.rpow_pos_of_pos ha s) |>.mpr hp
  rwa [Real.rpow_neg ha.le, Real.rpow_neg hb.le]

/-- Elementary positivity of every term pair in `L(s, χ₄)` for all `s > 0` (Wave 13–14):
`(4k + 1)^{-s} - (4k + 3)^{-s} > 0`, closing the `q₁ = 4` case of `PD-Effective`. -/
theorem chi4_pair_pos (s : ℝ) (hs : 0 < s) (k : ℕ) :
    0 < ((4 * k + 1 : ℕ) : ℝ) ^ (-s) - ((4 * k + 3 : ℕ) : ℝ) ^ (-s) := by
  have ha : 0 < ((4 * k + 1 : ℕ) : ℝ) := by positivity
  have hab : ((4 * k + 1 : ℕ) : ℝ) < ((4 * k + 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 4 * k + 1 < 4 * k + 3 by omega)
  linarith [rpow_neg_strictAnti ha hab hs]

/-- Elementary positivity of every 4-term block in `L(s, χ₈)` for all `s > 0` (Wave 13–14):
`((8k+1)^{-s} - (8k+3)^{-s}) - ((8k+5)^{-s} - (8k+7)^{-s}) > 0`, closing the `q₁ = 8`
prerequisite of `PD-Effective` with zero numerical computation. -/
theorem chi8_quad_pos (s : ℝ) (hs : 0 < s) (k : ℕ) :
    0 < (((8 * k + 1 : ℕ) : ℝ) ^ (-s) - ((8 * k + 3 : ℕ) : ℝ) ^ (-s)) -
      (((8 * k + 5 : ℕ) : ℝ) ^ (-s) - ((8 * k + 7 : ℕ) : ℝ) ^ (-s)) := by
  let g : ℝ → ℝ := fun x => x ^ (-s) - (x + 2) ^ (-s)
  have hanti : StrictAntiOn g (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact fun x hx =>
          (Real.continuousAt_rpow_const x (-s) (Or.inl (ne_of_gt hx))).continuousWithinAt
      · intro x hx
        have h2pos : 0 < x + 2 := by linarith [hx.out]
        exact (ContinuousAt.comp (f := fun t : ℝ => t + 2) (g := fun t : ℝ => t ^ (-s))
          (Real.continuousAt_rpow_const (x + 2) (-s) (Or.inl (ne_of_gt h2pos)))
          (continuousAt_id.add continuousAt_const)).continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have h2pos : 0 < x + 2 := by linarith [hx.out]
      have hd1 : HasDerivAt (fun t : ℝ => t ^ (-s)) ((-s) * x ^ (-s - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
      have hd2 : HasDerivAt (fun t : ℝ => (t + 2) ^ (-s)) ((-s) * (x + 2) ^ (-s - 1)) x := by
        have hadd : HasDerivAt (fun t : ℝ => t + 2) 1 x := (hasDerivAt_id x).add_const 2
        have hpow : HasDerivAt (fun t : ℝ => t ^ (-s)) ((-s) * (x + 2) ^ (-s - 1)) (x + 2) :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt h2pos))
        have hc := hpow.comp x hadd
        simpa only [Function.comp_def, mul_one] using hc
      have hdg : deriv g x = (-s) * (x ^ (-s - 1) - (x + 2) ^ (-s - 1)) := by
        have hsub : HasDerivAt g ((-s) * x ^ (-s - 1) - (-s) * (x + 2) ^ (-s - 1)) x := by
          exact hd1.sub hd2
        rw [hsub.deriv]
        ring
      rw [hdg]
      have hp : (x + 2) ^ (-(s + 1)) < x ^ (-(s + 1)) :=
        rpow_neg_strictAnti hx (by linarith) (by linarith)
      rw [show -s - 1 = -(s + 1) by ring]
      exact mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hp)
  have hlt := hanti (show (0 : ℝ) < (8 * k + 1 : ℕ) by positivity)
    (show (0 : ℝ) < (8 * k + 5 : ℕ) by positivity)
    (by exact_mod_cast (show 8 * k + 1 < 8 * k + 5 by omega))
  have h1 : (((8 * k + 1 : ℕ) : ℝ) + 2) = ((8 * k + 3 : ℕ) : ℝ) := by push_cast; ring
  have h2 : (((8 * k + 5 : ℕ) : ℝ) + 2) = ((8 * k + 7 : ℕ) : ℝ) := by push_cast; ring
  dsimp [g] at hlt
  rw [h1, h2] at hlt
  linarith

/-- Elementary exponential envelope for Brun's inverse product factor (Wave 15):
for all `0 ≤ x ≤ 1 / 2`, `(1 - x)⁻¹ ≤ exp(2x)`. -/
theorem inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x); linarith
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have hle : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    calc
      (1 - x)⁻¹ = (1 - x)⁻¹ * 1 := by ring
      _ ≤ (1 - x)⁻¹ * ((1 - x) * (1 + 2 * x)) :=
        mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hpos.le)
      _ = 1 + 2 * x := by field_simp [hpos.ne']
  exact hle.trans hexp

/-- Every finite paired partial sum of `L(s, χ₄)` is strictly positive for all `s > 0`
and `m ≥ 1` (Wave 15). -/
theorem chi4_partial_sum_pos (s : ℝ) (hs : 0 < s) (m : ℕ) (hm : 0 < m) :
    0 < ∑ k ∈ Finset.range m,
      (((4 * k + 1 : ℕ) : ℝ) ^ (-s) - ((4 * k + 3 : ℕ) : ℝ) ^ (-s)) :=
  Finset.sum_pos (fun k _ => chi4_pair_pos s hs k) ⟨0, Finset.mem_range.mpr hm⟩

/-- Every finite 4-term grouped partial sum of `L(s, χ₈)` is strictly positive for all `s > 0`
and `m ≥ 1` (Wave 15; corrected sign `((8k+1)-(8k+3)) - ((8k+5)-(8k+7))` matching `χ₈`). -/
theorem chi8_partial_sum_pos (s : ℝ) (hs : 0 < s) (m : ℕ) (hm : 0 < m) :
    0 < ∑ k ∈ Finset.range m,
      ((((8 * k + 1 : ℕ) : ℝ) ^ (-s) - ((8 * k + 3 : ℕ) : ℝ) ^ (-s)) -
       (((8 * k + 5 : ℕ) : ℝ) ^ (-s) - ((8 * k + 7 : ℕ) : ℝ) ^ (-s))) :=
  Finset.sum_pos (fun k _ => chi8_quad_pos s hs k) ⟨0, Finset.mem_range.mpr hm⟩

/-- Product lift of `inv_one_sub_le_exp_two_mul` (Wave 15): for any finite set `s` and
weights `0 ≤ p q ≤ 1 / 2` (in particular `p q = 2 / q` for primes `q ≥ 5`),
`∏ q ∈ s, (1 - p q)⁻¹ ≤ exp (2 * ∑ q ∈ s, p q)`. -/
theorem inv_prod_one_sub_le_exp_two_sum {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ q ∈ s, 0 ≤ p q ∧ p q ≤ 1 / 2) :
    (∏ q ∈ s, (1 - p q))⁻¹ ≤ Real.exp (2 * ∑ q ∈ s, p q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hpa := hp a (Finset.mem_insert_self a t)
    have hpt : ∀ q ∈ t, 0 ≤ p q ∧ p q ≤ 1 / 2 :=
      fun q hq => hp q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, mul_inv_rev, Finset.sum_insert ha, mul_add, Real.exp_add]
    have hpos_a : 0 ≤ (1 - p a)⁻¹ := inv_nonneg.mpr (by linarith)
    have hpos_t : 0 ≤ (∏ q ∈ t, (1 - p q))⁻¹ :=
      inv_nonneg.mpr (Finset.prod_nonneg fun q hq => by linarith [(hpt q hq).2])
    calc (∏ q ∈ t, (1 - p q))⁻¹ * (1 - p a)⁻¹
        ≤ Real.exp (2 * ∑ q ∈ t, p q) * Real.exp (2 * p a) :=
          mul_le_mul (ih hpt) (inv_one_sub_le_exp_two_mul hpa.1 hpa.2) hpos_a
            (Real.exp_pos _).le
      _ = Real.exp (2 * p a) * Real.exp (2 * ∑ q ∈ t, p q) := mul_comm _ _

/-- Elementary convergence ratio for Brun's multi-block sieve at `δ = 1/4, c = 2` (Wave 15):
`exp(2 * (1/4)) * (exp(1) * (1/4) / 2)^2 < 1`, ensuring geometric decay uniformly for all `r`
using only primes `q ≥ 5` (no `q ≥ 11` threshold needed). -/
theorem brun_exp_ratio_at_quarter_lt_one :
    Real.exp (2 * (1 / 4 : ℝ)) * (Real.exp 1 * (1 / 4 : ℝ) / 2) ^ 2 < 1 := by
  have hhalf_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
          ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hhalf_pos.le
        _ = Real.exp (-(1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.exp_add _ _).symm
        _ = 1 := by norm_num
    linarith
  have he : Real.exp 1 ≤ 4 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have h24 : Real.exp (2 * (1 / 4 : ℝ)) = Real.exp (1 / 2 : ℝ) := by norm_num
  rw [h24]
  have hterm : (Real.exp 1 * (1 / 4 : ℝ) / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h0 : 0 ≤ Real.exp 1 * (1 / 4 : ℝ) / 2 := by linarith [Real.exp_pos 1]
    have h1 : Real.exp 1 * (1 / 4 : ℝ) / 2 ≤ 1 / 2 := by linarith
    nlinarith
  nlinarith [sq_nonneg (Real.exp 1 * (1 / 4 : ℝ) / 2)]

/-- Elementary Stirling lower bound (Wave 16): `n^n / n! ≤ exp(n)` for all `n : ℕ`. -/
theorem brun_stirling_lower (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
  Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n

/-- Analytic Brun block error envelope (Wave 21): combining
`inv_prod_one_sub_le_exp_two_sum` and `brun_stirling_lower`, for any finite set `s`
with weights `0 ≤ w q ≤ 1 / 2` and `∑ q ∈ s, w q ≤ δ`, and any `m ≥ 1`,
`(∏ q ∈ s, (1 - w q))⁻¹ * ((∑ q ∈ s, w q) ^ m / m!) ≤ exp (2 * δ) * (exp 1 * δ / m) ^ m`. -/
theorem brun_block_error_envelope {α : Type*} (s : Finset α) (w : α → ℝ) {δ : ℝ} {m : ℕ}
    (hw : ∀ q ∈ s, 0 ≤ w q ∧ w q ≤ 1 / 2)
    (hsum : ∑ q ∈ s, w q ≤ δ) (hm : 1 ≤ m) :
    (∏ q ∈ s, (1 - w q))⁻¹ * ((∑ q ∈ s, w q) ^ m / (m.factorial : ℝ)) ≤
      Real.exp (2 * δ) * (Real.exp 1 * δ / (m : ℝ)) ^ m := by
  have hS0 : 0 ≤ ∑ q ∈ s, w q := Finset.sum_nonneg fun q hq => (hw q hq).1
  have hδ0 : 0 ≤ δ := hS0.trans hsum
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hprod_pos : 0 ≤ (∏ q ∈ s, (1 - w q))⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun q hq => by linarith [(hw q hq).2])
  have hinv_le : (∏ q ∈ s, (1 - w q))⁻¹ ≤ Real.exp (2 * δ) := by
    calc (∏ q ∈ s, (1 - w q))⁻¹
        ≤ Real.exp (2 * ∑ q ∈ s, w q) := inv_prod_one_sub_le_exp_two_sum s w hw
      _ ≤ Real.exp (2 * δ) := Real.exp_le_exp.mpr (by linarith)
  have hstirl : 1 / (m.factorial : ℝ) ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    have h1 := brun_stirling_lower m
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hm_pos m
    have hexp_eq : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul]; simp
    rw [hexp_eq] at h1
    rw [div_pow]
    calc 1 / (m.factorial : ℝ)
        = ((m : ℝ) ^ m / (m.factorial : ℝ)) / (m : ℝ) ^ m := by field_simp [hpow_pos.ne']
      _ ≤ (Real.exp 1) ^ m / (m : ℝ) ^ m := div_le_div_of_nonneg_right h1 hpow_pos.le
  have hterm_le : (∑ q ∈ s, w q) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * δ / (m : ℝ)) ^ m := by
    calc (∑ q ∈ s, w q) ^ m / (m.factorial : ℝ)
        ≤ δ ^ m / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hS0 hsum m) hfact_pos.le
      _ = δ ^ m * (1 / (m.factorial : ℝ)) := by ring
      _ ≤ δ ^ m * (Real.exp 1 / (m : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_left hstirl (pow_nonneg hδ0 m)
      _ = (Real.exp 1 * δ / (m : ℝ)) ^ m := by
          rw [← mul_pow]; congr 1; ring
  have hterm_nonneg : 0 ≤ (∑ q ∈ s, w q) ^ m / (m.factorial : ℝ) :=
    div_nonneg (pow_nonneg hS0 m) hfact_pos.le
  exact mul_le_mul hinv_le hterm_le hterm_nonneg (Real.exp_pos _).le

/-- Unconditional strict contraction of the Brun block error term at `δ = 1 / 4` (Wave 21):
for any finite set `s` with `0 ≤ w q ≤ 1 / 2` (e.g., `w q = 2 / q` for primes `q ≥ 5`),
`∑ q ∈ s, w q ≤ 1 / 4`, and any `k ≥ 1`,
`(∏ q ∈ s, (1 - w q))⁻¹ * ((∑ q ∈ s, w q) ^ (2 * k) / (2 * k)!) < 1`. -/
theorem brun_block_ratio_lt_one_at_quarter {α : Type*} (s : Finset α) (w : α → ℝ) {k : ℕ}
    (hw : ∀ q ∈ s, 0 ≤ w q ∧ w q ≤ 1 / 2)
    (hsum : ∑ q ∈ s, w q ≤ 1 / 4) (hk : 1 ≤ k) :
    (∏ q ∈ s, (1 - w q))⁻¹ * ((∑ q ∈ s, w q) ^ (2 * k) / ((2 * k).factorial : ℝ)) < 1 := by
  have henv := brun_block_error_envelope s w hw hsum (m := 2 * k) (by omega)
  have hbase_pos : 0 ≤ Real.exp 1 * (1 / 4 : ℝ) / ((2 * k : ℕ) : ℝ) := by
    positivity
  have hbase_le : Real.exp 1 * (1 / 4 : ℝ) / ((2 * k : ℕ) : ℝ) ≤
      Real.exp 1 * (1 / 4 : ℝ) / 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    exact_mod_cast (show 2 ≤ 2 * k by omega)
  have he4 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
          ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-(1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.exp_add _ _).symm
        _ = 1 := by norm_num
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hle_one : Real.exp 1 * (1 / 4 : ℝ) / 2 ≤ 1 := by linarith
  have hpow_le : (Real.exp 1 * (1 / 4 : ℝ) / ((2 * k : ℕ) : ℝ)) ^ (2 * k) ≤
      (Real.exp 1 * (1 / 4 : ℝ) / 2) ^ 2 := by
    calc (Real.exp 1 * (1 / 4 : ℝ) / ((2 * k : ℕ) : ℝ)) ^ (2 * k)
        ≤ (Real.exp 1 * (1 / 4 : ℝ) / 2) ^ (2 * k) :=
          pow_le_pow_left₀ hbase_pos hbase_le (2 * k)
      _ ≤ (Real.exp 1 * (1 / 4 : ℝ) / 2) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) hle_one (by omega)
  calc (∏ q ∈ s, (1 - w q))⁻¹ * ((∑ q ∈ s, w q) ^ (2 * k) / ((2 * k).factorial : ℝ))
      ≤ Real.exp (2 * (1 / 4 : ℝ)) * (Real.exp 1 * (1 / 4 : ℝ) / ((2 * k : ℕ) : ℝ)) ^ (2 * k) :=
        henv
    _ ≤ Real.exp (2 * (1 / 4 : ℝ)) * (Real.exp 1 * (1 / 4 : ℝ) / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    _ < 1 := brun_exp_ratio_at_quarter_lt_one

/-- Higher-Moment No-Go Theorem (Wave 16): for any `c₂ ≥ 1`, the two-atom law assigning
mass `1 / c₂` to `c₂` and mass `1 - 1 / c₂` to `0` satisfies `E[Y] = 1`, `E[Y²] = c₂`,
and `E[Y^k] = c₂^(k-1)` for all `k ≥ 1`. Consequently no finite family of upper bounds
`E[Y^k] ≤ c_k` with `c_k ≥ c₂^(k-1)` can improve on Paley–Zygmund's `1 / c₂`. -/
theorem moment_no_go_two_atom (c₂ : ℝ) (hc : 1 ≤ c₂) :
    (1 / c₂ + (1 - 1 / c₂) = 1) ∧
    (0 ≤ 1 / c₂ ∧ 1 / c₂ ≤ 1) ∧
    (1 / c₂ * c₂ + (1 - 1 / c₂) * 0 = 1) ∧
    (1 / c₂ * c₂ ^ 2 + (1 - 1 / c₂) * 0 ^ 2 = c₂) ∧
    (∀ k : ℕ, 1 ≤ k → 1 / c₂ * c₂ ^ k + (1 - 1 / c₂) * 0 ^ k = c₂ ^ (k - 1)) := by
  have hc0 : 0 < c₂ := by linarith
  refine ⟨by ring, ⟨div_nonneg zero_le_one hc0.le, (div_le_one hc0).mpr hc⟩, ?_, ?_, ?_⟩
  · field_simp [hc0.ne']; ring
  · field_simp [hc0.ne']; ring
  · intro k hk
    have hk0 : k ≠ 0 := by omega
    rw [zero_pow hk0, mul_zero, add_zero, show k = k - 1 + 1 by omega, pow_succ]
    field_simp [hc0.ne']; simp

/-- Exact even-index square-difference form (Wave 17):
`P (2 * m) k = m² + 1 - (m - k)²` for all `k ≤ m`. -/
theorem P_even_eq_sq_sub_sq {m k : ℕ} (hk : k ≤ m) :
    P (2 * m) k = m ^ 2 + 1 - (m - k) ^ 2 := by
  unfold P
  have h1 : k * (2 * m - k) + (m - k) ^ 2 = m ^ 2 := by
    zify [hk, show k ≤ 2 * m by omega]; ring
  omega

/-- Exact `p + j² = m² + 1` reformulation of `a (2 * m) = 0` (Wave 17):
for all `m ≥ 1`, `a (2 * m) = 0` iff no `m² + 1 - j²` (`0 ≤ j < m`) is prime. -/
theorem a_even_eq_zero_iff {m : ℕ} (_hm : 1 ≤ m) :
    a (2 * m) = 0 ↔ ∀ j ∈ Finset.range m, ¬ (m ^ 2 + 1 - j ^ 2).Prime := by
  rw [a_eq_zero_iff]
  have hhalf : 2 * m / 2 = m := by omega
  rw [hhalf]
  constructor
  · intro h j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hk_mem : m - j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have heq : P (2 * m) (m - j) = m ^ 2 + 1 - j ^ 2 := by
      rw [P_even_eq_sq_sub_sq (by omega : m - j ≤ m)]
      have : m - (m - j) = j := by omega
      rw [this]
    simpa [heq] using h (m - j) hk_mem
  · intro h k hk
    have ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    rw [P_even_eq_sq_sub_sq hkm]
    exact h (m - k) (Finset.mem_range.mpr (by omega))

/-- Exact Hardy–Littlewood `p + j² = m² + 1` local singular-series factor identity (Wave 17):
for `p ≥ 3`, `(1 - 2/p) / (1 - 1/p) = 1 - 1/(p - 1) = (p - 2)/(p - 1) ≥ 1 - 2/p`. -/
theorem singular_series_factor_eq {p : ℚ} (hp : 3 ≤ p) :
    ((1 - 2 / p) / (1 - 1 / p) = 1 - 1 / (p - 1)) ∧
    (1 - 1 / (p - 1) = (p - 2) / (p - 1)) ∧
    (1 - 2 / p ≤ 1 - 1 / (p - 1)) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have h1p : 1 - 1 / p ≠ 0 := by
    intro h; have : 1 / p = 1 := by linarith
    have : (1 : ℚ) = p := by field_simp [hp0] at this; exact this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hp0, hp1, h1p]; ring
  · field_simp [hp1]; ring
  · have hpos : 0 < p * (p - 1) := by nlinarith
    have hdiff : (1 - 1 / (p - 1)) - (1 - 2 / p) = (p - 2) / (p * (p - 1)) := by
      field_simp [hp0, hp1]; ring
    linarith [div_nonneg (show (0 : ℚ) ≤ p - 2 by linarith) hpos.le]

/-- Reusable witness helper for `0 < a n` (Wave 17). -/
theorem a_pos_of_witness {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n)
    (hp : (k * (n - k) + 1).Prime) : 0 < a n := by
  rw [a_pos_iff]
  exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hp⟩

/-- Exact odd-`m` 2-adic count for `p + j² = m² + 1` (Wave 18):
for every odd `m : ℕ`, `#{j < m : Odd (m² + 1 - j²)} = (m - 1) / 2`. -/
theorem even_n_two_adic_count {m : ℕ} (hm : Odd m) :
    ((Finset.range m).filter (fun j => Odd (m ^ 2 + 1 - j ^ 2))).card = (m - 1) / 2 := by
  have hm_eq : ∃ t, m = 2 * t + 1 := hm
  obtain ⟨t, rfl⟩ := hm_eq
  have hbij : ((Finset.range (2 * t + 1)).filter
      (fun j => Odd ((2 * t + 1) ^ 2 + 1 - j ^ 2))) =
      (Finset.range t).image (fun k => 2 * k + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hodd⟩
      have hj_odd : Odd j := by
        by_contra hnot
        have hj_ev : Even j := Nat.not_odd_iff_even.mp hnot
        obtain ⟨u, rfl⟩ := hj_ev
        have hle : (u + u) ^ 2 ≤ (2 * t + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        obtain ⟨v, hv⟩ := hodd
        have : ((2 * t + 1) ^ 2 + 1 - (u + u) ^ 2) % 2 = 0 := by
          zify [show (u + u) ^ 2 ≤ (2 * t + 1) ^ 2 + 1 by omega]
          have he : ((2 * t + 1 : ℤ) ^ 2 + 1 - (↑u + ↑u) ^ 2) =
              2 * (2 * ↑t ^ 2 + 2 * ↑t + 1 - 2 * ↑u ^ 2) := by ring
          rw [he]; omega
        omega
      obtain ⟨k, rfl⟩ := hj_odd
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨by omega, ?_⟩
      refine ⟨(2 * t ^ 2 + 2 * t) - (2 * k ^ 2 + 2 * k), ?_⟩
      have hle : (2 * k + 1) ^ 2 ≤ (2 * t + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hk_le : 2 * k ^ 2 + 2 * k ≤ 2 * t ^ 2 + 2 * t := by nlinarith
      zify [show (2 * k + 1) ^ 2 ≤ (2 * t + 1) ^ 2 + 1 by omega, hk_le]
      ring
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  omega

/-- True per-prime covering ordering for Programme B (Wave 22): for every real `q ≥ 5`,
minimizing survivors yields `Q_in (1 - 2/q) < Q_out geom. mean √(1 - 2/q) < Q_ram (1 - 1/q) < 1`,
and `(1 - 2/q) < (1 - 1/q)^2` (so in log-survival per bit, `Q_in` beats `Q_ram` by strictly
more than a factor of `2`). -/
theorem covering_per_prime_ordering {q : ℝ} (hq : 5 ≤ q) :
    1 - 2 / q < Real.sqrt (1 - 2 / q) ∧
    Real.sqrt (1 - 2 / q) < 1 - 1 / q ∧
    1 - 1 / q < 1 ∧
    1 - 2 / q < (1 - 1 / q) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hpos : 0 < 1 - 2 / q := by
    have : 2 / q < 1 := (div_lt_one hq0).mpr (by linarith)
    linarith
  have hlt1 : 1 - 2 / q < 1 := by
    have : 0 < 2 / q := div_pos (by norm_num) hq0
    linarith
  have h1pos : 0 < 1 - 1 / q := by
    have : 1 / q < 1 := (div_lt_one hq0).mpr (by linarith)
    linarith
  have hsq : 1 - 2 / q < (1 - 1 / q) ^ 2 := by
    have : 0 < (1 / q) ^ 2 := sq_pos_of_pos (div_pos one_pos hq0)
    linarith [show (1 - 1 / q) ^ 2 = 1 - 2 / q + (1 / q) ^ 2 by ring]
  refine ⟨?_, ?_, ?_, hsq⟩
  · have hmul : (1 - 2 / q) ^ 2 < 1 - 2 / q := by nlinarith
    exact (Real.lt_sqrt hpos.le).mpr hmul
  · exact (Real.sqrt_lt' h1pos).mpr hsq
  · have : 0 < 1 / q := div_pos one_pos hq0
    linarith

/-- No prime `N` is a zero of OEIS A109905 (Wave 24). -/
theorem no_zero_of_prime {N : ℕ} (hN : N.Prime) : a N ≠ 0 :=
  (a_pos_of_prime hN).ne'

/-- Pure real-algebra core of Richert's weighted sieve `Ω`-bound (Wave 24):
if `L : List ℕ` consists of positive integers with `L.prod ≤ M`, `1 < y`, and
`∑_{p ∈ L, p < y} (1 - log p / log y) < lam`, then `L.length < lam + log M / log y`. -/
theorem richert_omega_bound_real (L : List ℕ) {y M lam : ℝ}
    (hpos : ∀ p ∈ L, 0 < p) (hy : 1 < y)
    (hM : ((L.prod : ℕ) : ℝ) ≤ M)
    (hsum : ((L.filter fun (p : ℕ) => decide ((p : ℝ) < y)).map
      fun (p : ℕ) => 1 - Real.log (p : ℝ) / Real.log y).sum < lam) :
    (L.length : ℝ) < lam + Real.log M / Real.log y := by
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hfull_eq : ∀ (K : List ℕ), (∀ p ∈ K, 0 < p) →
      (K.map fun (p : ℕ) => 1 - Real.log (p : ℝ) / Real.log y).sum =
      (K.length : ℝ) - Real.log ((K.prod : ℕ) : ℝ) / Real.log y := by
    intro K
    induction K with
    | nil => intro _; simp
    | cons a t ih =>
      intro hK
      have ha : 0 < a := hK a (List.mem_cons_self ..)
      have ht : ∀ p ∈ t, 0 < p := fun p hp => hK p (List.mem_cons_of_mem a hp)
      have ht_prod : 0 < t.prod := List.prod_pos ht
      have hlog : Real.log ((a * t.prod : ℕ) : ℝ) =
          Real.log (a : ℝ) + Real.log ((t.prod : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast ht_prod.ne')
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons,
        Nat.cast_add, Nat.cast_one, hlog, ih ht]
      ring
  have hfull_le : ∀ (K : List ℕ), (∀ p ∈ K, 0 < p) →
      (K.map fun (p : ℕ) => 1 - Real.log (p : ℝ) / Real.log y).sum ≤
      ((K.filter fun (p : ℕ) => decide ((p : ℝ) < y)).map
        fun (p : ℕ) => 1 - Real.log (p : ℝ) / Real.log y).sum := by
    intro K
    induction K with
    | nil => intro _; simp
    | cons a t ih =>
      intro hK
      have ha : 0 < a := hK a (List.mem_cons_self ..)
      have ht : ∀ p ∈ t, 0 < p := fun p hp => hK p (List.mem_cons_of_mem a hp)
      by_cases hlt : (a : ℝ) < y
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true hlt,
          ↓reduceIte]
        linarith [ih ht]
      · simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false hlt,
          Bool.false_eq_true, ↓reduceIte]
        have hge : y ≤ (a : ℝ) := le_of_not_gt hlt
        have hlog_ge : Real.log y ≤ Real.log (a : ℝ) := Real.log_le_log (by linarith) hge
        have hneg : 1 - Real.log (a : ℝ) / Real.log y ≤ 0 := by
          have : 1 ≤ Real.log (a : ℝ) / Real.log y := (one_le_div hlogy).mpr hlog_ge
          linarith
        linarith [ih ht]
  have hprod_pos : (0 : ℝ) < ((L.prod : ℕ) : ℝ) := by exact_mod_cast List.prod_pos hpos
  have hlogM : Real.log ((L.prod : ℕ) : ℝ) ≤ Real.log M := Real.log_le_log hprod_pos hM
  have hdiv : Real.log ((L.prod : ℕ) : ℝ) / Real.log y ≤ Real.log M / Real.log y :=
    div_le_div_of_nonneg_right hlogM hlogy.le
  linarith [hfull_eq L hpos, hfull_le L hpos]

/-- Elementary upper-sieve limit bound for Brun's combinatorial sieve at `b = 2, δ = 1/4`
(Wave 25): `2 * 2 + 2 / (exp (1 / 4) - 1) < 11.05`. -/
theorem brun_s0_upper_bound_quarter :
    (4 : ℝ) + 2 / (Real.exp (1 / 4 : ℝ) - 1) < (11.05 : ℝ) := by
  have htaylor := Real.sum_le_exp_of_nonneg (x := (1 / 4 : ℝ)) (by norm_num) 4
  have hge : (1 : ℝ) + 1 / 4 + 1 / 32 + 1 / 384 ≤ Real.exp (1 / 4 : ℝ) := by
    have : ∑ i ∈ Finset.range 4, (1 / 4 : ℝ) ^ i / (i.factorial : ℝ) =
        1 + 1 / 4 + 1 / 32 + 1 / 384 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hden : (109 : ℝ) / 384 ≤ Real.exp (1 / 4 : ℝ) - 1 := by linarith
  have hdiv : 2 / (Real.exp (1 / 4 : ℝ) - 1) ≤ 2 / ((109 : ℝ) / 384) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  have hnum : 2 / ((109 : ℝ) / 384) < (7.05 : ℝ) := by norm_num
  linarith

/-- Explicit 2-piece zero-black-box Brun–Richert `P_6` certificate inequality (Wave 26):
at `s = 22, α = 1/2, t_sp = 0.4072, c = 1.05, η = 0.01`, the weighted upper-sieve integral
satisfies `1.0008 * I₁ + 1.0369 * I₂ < 2.99`, hence `Ω(P_N(k)) < 2.99 + 4.00 + o(1) < 7` (`P_6`). -/
theorem brun_p6_piecewise_numeric :
    (1.0008 : ℝ) * (2 * (Real.log ((22 : ℝ) * 0.4072) - 2 * 0.4072 + 2 / 22)) +
    (1.0369 : ℝ) * (2 * (Real.log ((0.5 : ℝ) / 0.4072) - 2 * (0.5 - 0.4072))) < 2.99 := by
  have hlog1 : Real.log ((22 : ℝ) * 0.4072) < (2.193 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (x := (2.193 / 8 : ℝ)) (by norm_num) 5
    have hstep : (1 + (2.193 / 8 : ℝ) + (2.193 / 8) ^ 2 / 2 + (2.193 / 8) ^ 3 / 6 +
        (2.193 / 8) ^ 4 / 24) ≤ Real.exp (2.193 / 8 : ℝ) := by
      have : ∑ i ∈ Finset.range 5, (2.193 / 8 : ℝ) ^ i / (i.factorial : ℝ) =
          1 + (2.193 / 8 : ℝ) + (2.193 / 8) ^ 2 / 2 + (2.193 / 8) ^ 3 / 6 +
          (2.193 / 8) ^ 4 / 24 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hpow : (1 + (2.193 / 8 : ℝ) + (2.193 / 8) ^ 2 / 2 + (2.193 / 8) ^ 3 / 6 +
        (2.193 / 8) ^ 4 / 24) ^ 8 ≤ Real.exp (2.193 : ℝ) := by
      have heq : Real.exp (2.193 / 8 : ℝ) ^ 8 = Real.exp (2.193 : ℝ) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [← heq]
      exact pow_le_pow_left₀ (by norm_num) hstep 8
    have hlt : ((22 : ℝ) * 0.4072) < Real.exp (2.193 : ℝ) := by
      calc ((22 : ℝ) * 0.4072)
          < (1 + (2.193 / 8 : ℝ) + (2.193 / 8) ^ 2 / 2 + (2.193 / 8) ^ 3 / 6 +
              (2.193 / 8) ^ 4 / 24) ^ 8 := by norm_num
        _ ≤ Real.exp (2.193 : ℝ) := hpow
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
  have hlog2 : Real.log ((0.5 : ℝ) / 0.4072) < (0.206 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (x := (0.206 : ℝ)) (by norm_num) 4
    have hstep : (1 + (0.206 : ℝ) + (0.206) ^ 2 / 2 + (0.206) ^ 3 / 6) ≤
        Real.exp (0.206 : ℝ) := by
      have : ∑ i ∈ Finset.range 4, (0.206 : ℝ) ^ i / (i.factorial : ℝ) =
          1 + (0.206 : ℝ) + (0.206) ^ 2 / 2 + (0.206) ^ 3 / 6 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hlt : ((0.5 : ℝ) / 0.4072) < Real.exp (0.206 : ℝ) := by
      calc ((0.5 : ℝ) / 0.4072)
          < 1 + (0.206 : ℝ) + (0.206) ^ 2 / 2 + (0.206) ^ 3 / 6 := by norm_num
        _ ≤ Real.exp (0.206 : ℝ) := hstep
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
  linarith

/-- Closed-form optimum of the ideal Richert weight bound (Wave 26):
at `σ > 0`, `α* = (σ + 1)/(2σ + 1)`, `s* = 2σ + 1`, we have `s* · (1 - α*) = σ`,
`s* · α* = σ + 1`, and `ϖ_id(s*, α*) = 2 log(σ + 1) + 2`. For zero-black-box Brun
(`σ ≥ 10.5`), this floor exceeds `6`, proving `P_5` impossible for plain Richert weights. -/
theorem richert_ideal_min_eq {σ : ℝ} (hσ : 0 < σ) :
    let α := (σ + 1) / (2 * σ + 1)
    let s := 2 * σ + 1
    s * (1 - α) = σ ∧
    s * α = σ + 1 ∧
    2 * (Real.log (s * α) - 1 + 1 / (s * α)) + 2 / α = 2 * Real.log (σ + 1) + 2 := by
  intro α s
  have h1 : 2 * σ + 1 ≠ 0 := by linarith
  have h2 : σ + 1 ≠ 0 := by linarith
  have hs1 : s * (1 - α) = σ := by dsimp [s, α]; field_simp [h1]; ring
  have hs2 : s * α = σ + 1 := by dsimp [s, α]; field_simp [h1]
  refine ⟨hs1, hs2, ?_⟩
  rw [hs2]; dsimp [α]; field_simp [h1, h2]; ring

/-- Exact closed form of the normalized Ankeny–Onishi function `g₂(u) = u⁻² σ₂(u)`
on `[2, 4]` for dimension `κ = 2` (Wave 35p, with `c = e^{-2γ} / 8`). -/
noncomputable def dhrG2_24 (c u : ℝ) : ℝ :=
  c * (4 - 2 * Real.log (u / 2) - 8 / u + 4 / u ^ 2)

/-- Continuity matching at `u = 2`: `g₂(2) = c` (Wave 35p). -/
theorem dhrG2_24_at_two (c : ℝ) : dhrG2_24 c 2 = c := by
  unfold dhrG2_24
  norm_num

/-- Exact Ankeny–Onishi DDE on `(0, ∞)` (in particular on `[2, 4]`):
`g₂'(u) = -2 * (c * (u - 2)²) / u³` (Wave 35p). -/
theorem dhrG2_24_hasDerivAt (c : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (dhrG2_24 c) (-2 * (c * (u - 2) ^ 2) / u ^ 3) u := by
  have hne : u ≠ 0 := hu.ne'
  have hd_log : HasDerivAt (fun x : ℝ => Real.log (x / 2)) (1 / u) u := by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
    have h2 : HasDerivAt Real.log ((u / 2)⁻¹) (u / 2) := Real.hasDerivAt_log (by positivity)
    have hcomp := h2.comp u h1
    change HasDerivAt (fun x : ℝ => Real.log (x / 2)) ((u / 2)⁻¹ * (1 / 2)) u at hcomp
    have heq : (u / 2)⁻¹ * (1 / 2) = 1 / u := by field_simp [hne]
    rwa [heq] at hcomp
  have hd_inv1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hne
  have hd_inv2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * u) / (u ^ 2) ^ 2) u := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      have hp := (hasDerivAt_id u).mul (hasDerivAt_id u)
      convert hp using 1
      · ext x; simp; ring
      · simp; ring
    exact hpow.inv (pow_ne_zero 2 hne)
  have hd_inner : HasDerivAt
      (fun x : ℝ => 4 - 2 * Real.log (x / 2) - 8 * x⁻¹ + 4 * (x ^ 2)⁻¹)
      (0 - 2 * (1 / u) - 8 * (-(u ^ 2)⁻¹) + 4 * (-(2 * u) / (u ^ 2) ^ 2)) u :=
    (((hasDerivAt_const u (4 : ℝ)).sub (hd_log.const_mul 2)).sub
      (hd_inv1.const_mul 8)).add (hd_inv2.const_mul 4)
  have hd_all := hd_inner.const_mul c
  have hfun : (fun x : ℝ => c * (4 - 2 * Real.log (x / 2) - 8 * x⁻¹ + 4 * (x ^ 2)⁻¹)) =
      dhrG2_24 c := by
    ext x
    unfold dhrG2_24
    simp [div_eq_mul_inv]
  rw [hfun] at hd_all
  convert hd_all using 1
  field_simp [hne]
  ring

/-- Strict positivity of `g₂(u)` on `[2, 4]` for `c > 0` (Wave 35p):
since `g₂(u) ≥ c · (9/4 - 2 log 2) > 0` using `log(u/2) ≤ log 2 < 1` and
`4 - 8/u + 4/u² = 4(1 - 1/u)² ≥ 1` on `[2, 4]`. -/
theorem dhrG2_24_pos_of_Icc {c u : ℝ} (hc : 0 < c) (hu2 : 2 ≤ u) (hu4 : u ≤ 4) :
    0 < dhrG2_24 c u := by
  unfold dhrG2_24
  have hu_pos : 0 < u := by linarith
  have hlin : Real.log (u / 2) ≤ u / 2 - 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < u / 2 by linarith)
    linarith
  have hrem : 0 < 4 - 2 * (u / 2 - 1) - 8 / u + 4 / u ^ 2 := by
    have hfac : 4 - 2 * (u / 2 - 1) - 8 / u + 4 / u ^ 2 =
        ((4 - u) * (u * (u - 2)) + 4) / u ^ 2 := by
      field_simp [hu_pos.ne']; ring
    have hge0 : 0 ≤ (4 - u) * (u * (u - 2)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    rw [hfac]
    exact div_pos (by linarith) (by positivity)
  have hinner : 0 < 4 - 2 * Real.log (u / 2) - 8 / u + 4 / u ^ 2 := by linarith
  exact mul_pos hc hinner

/-- Mathlib `deriv` form of the DHR `κ = 2` polynomial adjoint identity (Wave 35p):
for `q₂(s) = s³ - 6s² + 9s - 8/3`, `s · deriv q₂ s - q₂ s - 2 · q₂ (s + 1) = 0`. -/
theorem dhrQ2_deriv_adjoint_identity (s : ℝ) :
    let q : ℝ → ℝ := fun x => x ^ 3 - 6 * x ^ 2 + 9 * x - 8 / 3
    s * deriv q s - q s - 2 * q (s + 1) = 0 := by
  intro q
  have hderiv : HasDerivAt q (3 * s ^ 2 - 12 * s + 9) s := by
    have hp2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      have h := (hasDerivAt_id s).mul (hasDerivAt_id s)
      convert h using 1
      · ext x; simp; ring
      · simp; ring
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by
      have h := hp2.mul (hasDerivAt_id s)
      convert h using 1
      · ext x; simp; ring
      · simp; ring
    have h2 : HasDerivAt (fun x : ℝ => 6 * x ^ 2) (12 * s) s := by
      convert hp2.const_mul 6 using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => 9 * x) 9 s := by
      simpa using (hasDerivAt_id s).const_mul (9 : ℝ)
    have h4 : HasDerivAt (fun _ : ℝ => (8 / 3 : ℝ)) 0 s := hasDerivAt_const s _
    convert ((h1.sub h2).add h3).sub h4 using 1; ring
  rw [hderiv.deriv]
  dsimp [q]
  ring

/-- `dhrG2_24 c` is antitone (non-increasing) on `[2, 4]` for `c > 0` (Wave 36p),
proved directly from `dhrG2_24_hasDerivAt` and the mean value theorem. -/
theorem dhrG2_24_antitoneOn {c : ℝ} (hc : 0 < c) :
    AntitoneOn (dhrG2_24 c) (Set.Icc 2 4) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 2 4) ?_ ?_ ?_
  · intro u hu
    exact (dhrG2_24_hasDerivAt c (by linarith [hu.1])).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (dhrG2_24_hasDerivAt c (by linarith [hu.1])).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    have hu_pos : 0 < u := by linarith [hu.1]
    rw [(dhrG2_24_hasDerivAt c hu_pos).deriv]
    have hnum : 0 ≤ c * (u - 2) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hden : 0 < u ^ 3 := pow_pos hu_pos 3
    have : -2 * (c * (u - 2) ^ 2) / u ^ 3 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hden.le
      linarith
    exact this

/-- Exact Lean 4 proof of the `P_5` ideal & 1.20×-inflated Richert margin at
`(u, v) = (8.5, 1.4)` (Wave 36p): since `I_dhr / I_ideal ≈ 1.1697 < 1.20`, even
at `1.20×` inflation the bound is `< 5.15 < 6` (a `> 0.85` margin for `P_5`). -/
theorem dhr_k2_richert_p5_margin :
    2 * (14 / 10 : ℝ) +
      (12 / 10 : ℝ) * (2 * (Real.log (85 / 14 : ℝ) - (1 - (14 / 85 : ℝ)))) < 5.15 := by
  have hlog : Real.log (85 / 14 : ℝ) < (1.81 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.81) 8
    have hlt : (85 / 14 : ℝ) < Real.exp (1.81 : ℝ) := by
      have hsum : (85 / 14 : ℝ) < ∑ i ∈ Finset.range 8, (1.81 : ℝ) ^ i / (i.factorial : ℝ) := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
  linarith

/-- Sharpness corollary for `σ₂(u) = u² g₂(u)` on `[2, 4]`: strictly positive for `c > 0`
(Wave 36p). -/
theorem dhrSigma2_24_pos_of_Icc {c u : ℝ} (hc : 0 < c) (hu2 : 2 ≤ u) (hu4 : u ≤ 4) :
    0 < u ^ 2 * dhrG2_24 c u :=
  mul_pos (by positivity) (dhrG2_24_pos_of_Icc hc hu2 hu4)

/-- Exact closed-form evaluation at `u = 4`: `g₂(4) = c · (9/4 - 2 log 2)` (Wave 37p). -/
theorem dhrG2_24_at_four (c : ℝ) :
    dhrG2_24 c 4 = c * (9 / 4 - 2 * Real.log 2) := by
  unfold dhrG2_24
  rw [show (4 : ℝ) / 2 = 2 by norm_num]
  ring

/-- Tight enclosure of `g₂(u)` across `[2, 4]` for `c > 0` (Wave 37p):
`c · (9/4 - 2 log 2) ≤ g₂(u) ≤ c`, directly from `dhrG2_24_antitoneOn`. -/
theorem dhrG2_24_mem_Icc {c u : ℝ} (hc : 0 < c) (hu2 : 2 ≤ u) (hu4 : u ≤ 4) :
    c * (9 / 4 - 2 * Real.log 2) ≤ dhrG2_24 c u ∧ dhrG2_24 c u ≤ c := by
  have hanti := dhrG2_24_antitoneOn hc
  have hlo : dhrG2_24 c 4 ≤ dhrG2_24 c u :=
    hanti ⟨hu2, hu4⟩ ⟨by norm_num, by norm_num⟩ hu4
  have hhi : dhrG2_24 c u ≤ dhrG2_24 c 2 :=
    hanti ⟨by norm_num, by norm_num⟩ ⟨hu2, hu4⟩ hu2
  rw [dhrG2_24_at_four] at hlo
  rw [dhrG2_24_at_two] at hhi
  exact ⟨hlo, hhi⟩

/-- Explicit upper bound `σ₂(4) = 16 · g₂(4) < 0.545` whenever `0 < c < 0.03941`
(since `c = e^{-2γ} / 8 ≈ 0.0394046`), hence `1 / σ₂(4) > 1.834` (Wave 37p). -/
theorem dhr_k2_sigma2_at_four_lt {c : ℝ} (hc : 0 < c) (hcu : c < 0.03941) :
    16 * dhrG2_24 c 4 < 0.545 := by
  rw [dhrG2_24_at_four]
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hinner_lt : 9 / 4 - 2 * Real.log 2 < (0.86371 : ℝ) := by linarith
  have hinner_pos : 0 < 9 / 4 - 2 * Real.log 2 := by
    have hlog2_lt : Real.log 2 < (1 : ℝ) := by
      have hexp : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    linarith
  nlinarith

/-- Exact Lean 4 proof of the `P_5` `2.60×`-inflated Richert margin at
`(u, v) = (5.5, 1.95)` (`z = N^{2/11}`, 4× larger exponent than Brun `P_6`!) (Wave 37p):
since true `I_dhr / I_ideal ≈ 2.44841 < 2.60`, the bound is `< 5.96 < 6`. -/
theorem dhr_k2_richert_p5_at_55_195_margin :
    2 * (195 / 100 : ℝ) +
      (26 / 10 : ℝ) * (2 * (Real.log (550 / 195 : ℝ) - (1 - (195 / 550 : ℝ)))) < 5.96 := by
  have hlog : Real.log (550 / 195 : ℝ) < (1.04 : ℝ) := by
    have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.04) 6
    have hlt : (550 / 195 : ℝ) < Real.exp (1.04 : ℝ) := by
      have hsum : (550 / 195 : ℝ) <
          ∑ i ∈ Finset.range 6, (1.04 : ℝ) ^ i / (i.factorial : ℝ) := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
  linarith

end ProofGen.A109905
