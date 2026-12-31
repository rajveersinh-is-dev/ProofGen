/-
# Gurvich–Naumova multiplicity problem — formal core

Formalizes the core of the Gurvich–Naumova paper (arXiv:2508.00946v3, as
summarized in the task): partitions of `[n] = {1, …, n}` into "good" parts
(nonempty, at most 3 elements, sum a power of 3), the small-sum classification
(Lemma 2), the two explicit partitions of `[3^t - 6]`, the upper-half
structural fact (Lemma 1(i)), and — subject to the counting argument in
`theorem_two` — the multiplicity-two result `f (3^t - 6) = 2` for `t ≥ 3`,
together with the small cases `f 1 = f 2 = f 3 = f 4 = 1` and disjointness
of the exceptional sets `N1`, `N2`.

IMPORTANT POSITIVITY REMARK. As literally stated without hypotheses, the
small-sum classification is false: `0` may occur, e.g. `{{0,1,2},{3}}` is a
good partition of `{0,1,2,3}` whose sum is `6`. The paper works inside
positive integers, so Lemma 2 below carries the hypothesis
`∀ x ∈ U, 0 < x`. All applications satisfy it.

NOT formalized here (do not claim): the full classification asserting
`f n ≥ 3` outside `N1 ∪ N2`, and existence of a good partition for every
`n ≥ 1`. Those rely on Bhattacharjee–Bhattacharya results cited in the
paper, which are not reproduced in this file.
-/

import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

namespace ProofGen.GurvichNaumova

/-- A finite set of naturals is *good* if it is nonempty, has at most three
elements, and its elements sum to a power of three. -/
def GoodPart (A : Finset ℕ) : Prop :=
  A.Nonempty ∧ A.card ≤ 3 ∧ ∃ q : ℕ, ∑ x ∈ A, x = 3 ^ q

/-- `P` is a good partition of `S`: every part is good, parts are pairwise
disjoint, and their union is `S`. -/
def IsGoodPartition (S : Finset ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ P, GoodPart A) ∧ (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
    P.biUnion id = S

open scoped Classical in
/-- The finset of good partitions of `[n] = {1, …, n}`. -/
noncomputable def goodPartitions (n : ℕ) : Finset (Finset (Finset ℕ)) :=
  ((Finset.Icc 1 n).powerset.powerset).filter
    (fun P => IsGoodPartition (Finset.Icc 1 n) P)

/-- `f n` is the number of good partitions of `[n]`. -/
noncomputable def f (n : ℕ) : ℕ := (goodPartitions n).card

theorem mem_goodPartitions {n : ℕ} {P : Finset (Finset ℕ)} :
    P ∈ goodPartitions n ↔
      P ⊆ (Finset.Icc 1 n).powerset ∧ IsGoodPartition (Finset.Icc 1 n) P := by
  simp [goodPartitions]

/-! ## Basic facts about partitions -/

theorem part_subset {S : Finset ℕ} {P : Finset (Finset ℕ)} {A : Finset ℕ}
    (hP : IsGoodPartition S P) (hA : A ∈ P) : A ⊆ S := by
  intro x hx
  have hx' : x ∈ P.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
  rwa [hP.2.2] at hx'

theorem exists_part_of_mem {S : Finset ℕ} {P : Finset (Finset ℕ)} {x : ℕ}
    (hP : IsGoodPartition S P) (hx : x ∈ S) : ∃ A ∈ P, x ∈ A := by
  have hx' : x ∈ P.biUnion id := by rwa [hP.2.2]
  exact Finset.mem_biUnion.mp hx'

theorem part_eq_of_mem_mem {S : Finset ℕ} {P : Finset (Finset ℕ)} {A B : Finset ℕ}
    {x : ℕ} (hP : IsGoodPartition S P) (hA : A ∈ P) (hB : B ∈ P)
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hne
  exact (Finset.disjoint_left.mp (hP.2.1 A hA B hB hne)) hxA hxB

theorem sum_eq_sum_parts {S : Finset ℕ} {P : Finset (Finset ℕ)}
    (hP : IsGoodPartition S P) :
    ∑ x ∈ S, x = ∑ A ∈ P, ∑ x ∈ A, x := by
  rw [← hP.2.2]
  apply Finset.sum_biUnion
  intro A hA B hB hne
  exact hP.2.1 A (Finset.mem_coe.mp hA) B (Finset.mem_coe.mp hB) hne

theorem sum_part_le {S : Finset ℕ} {P : Finset (Finset ℕ)} {A : Finset ℕ}
    (hP : IsGoodPartition S P) (hA : A ∈ P) : ∑ x ∈ A, x ≤ ∑ x ∈ S, x :=
  Finset.sum_le_sum_of_subset_of_nonneg (part_subset hP hA)
    (fun x _ _ => Nat.zero_le x)

theorem elem_le_sum {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    x ≤ ∑ y ∈ A, y :=
  Finset.single_le_sum (fun i _ => Nat.zero_le i) hx

theorem mem_goodPartitions_iff {n : ℕ} {P : Finset (Finset ℕ)} :
    P ∈ goodPartitions n ↔ IsGoodPartition (Finset.Icc 1 n) P := by
  rw [mem_goodPartitions]
  constructor
  · exact fun h => h.2
  · intro hP
    refine ⟨?_, hP⟩
    intro A hA
    rw [Finset.mem_powerset]
    exact part_subset hP hA

theorem mem_goodPartitions_of_isGood {n : ℕ} {P : Finset (Finset ℕ)}
    (hP : IsGoodPartition (Finset.Icc 1 n) P) : P ∈ goodPartitions n :=
  mem_goodPartitions_iff.mpr hP

/-- Three distinct good partitions force `3 ≤ f n`. -/
theorem card_le_of_goodPartitions {n : ℕ} {P₁ P₂ P₃ : Finset (Finset ℕ)}
    (h₁ : IsGoodPartition (Finset.Icc 1 n) P₁)
    (h₂ : IsGoodPartition (Finset.Icc 1 n) P₂)
    (h₃ : IsGoodPartition (Finset.Icc 1 n) P₃)
    (h₁₂ : P₁ ≠ P₂) (h₁₃ : P₁ ≠ P₃) (h₂₃ : P₂ ≠ P₃) : 3 ≤ f n := by
  have hsub : ({P₁, P₂, P₃} : Finset (Finset (Finset ℕ))) ⊆ goodPartitions n := by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact mem_goodPartitions_of_isGood h₁
    · exact mem_goodPartitions_of_isGood h₂
    · exact mem_goodPartitions_of_isGood h₃
  have hcard : ({P₁, P₂, P₃} : Finset (Finset (Finset ℕ))).card = 3 :=
    Finset.card_eq_three.mpr ⟨P₁, P₂, P₃, h₁₂, h₁₃, h₂₃, rfl⟩
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact hle

/-- If `P₁ ≠ P₂` are good partitions of `[n]` and there are no others,
then `f n = 2`. -/
theorem f_eq_two_of {n : ℕ} {P₁ P₂ : Finset (Finset ℕ)}
    (h₁ : IsGoodPartition (Finset.Icc 1 n) P₁)
    (h₂ : IsGoodPartition (Finset.Icc 1 n) P₂) (hne : P₁ ≠ P₂)
    (honly : ∀ P, IsGoodPartition (Finset.Icc 1 n) P → P = P₁ ∨ P = P₂) :
    f n = 2 := by
  have hset : goodPartitions n = {P₁, P₂} := by
    ext P
    rw [mem_goodPartitions_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hP; exact honly P hP
    · rintro (rfl | rfl)
      · exact h₁
      · exact h₂
  unfold f
  rw [hset, Finset.card_pair hne]

/-- If `P₁` is the unique good partition of `[n]`, then `f n = 1`. -/
theorem f_eq_one_of {n : ℕ} {P₁ : Finset (Finset ℕ)}
    (h₁ : IsGoodPartition (Finset.Icc 1 n) P₁)
    (honly : ∀ P, IsGoodPartition (Finset.Icc 1 n) P → P = P₁) :
    f n = 1 := by
  have hset : goodPartitions n = {P₁} := by
    ext P
    rw [mem_goodPartitions_iff]
    simp only [Finset.mem_singleton]
    constructor
    · intro hP; exact honly P hP
    · rintro rfl; exact h₁
  unfold f
  rw [hset, Finset.card_singleton]

/-! ## Powers of three and small-sum classifications of parts -/

theorem pow3_eq_of_le_fifteen {q : ℕ} (h : 3 ^ q ≤ 15) :
    3 ^ q = 1 ∨ 3 ^ q = 3 ∨ 3 ^ q = 9 := by
  have hq : q ≤ 2 := by
    by_contra hc
    have hc' : 2 < q := by omega
    have hle : 3 ^ 3 ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) hc'
    norm_num at hle
    omega
  interval_cases q <;> simp

theorem pow3_eq_of_le_six {q : ℕ} (h : 3 ^ q ≤ 6) :
    3 ^ q = 1 ∨ 3 ^ q = 3 := by
  have hq : q ≤ 1 := by
    by_contra hc
    have hc' : 1 < q := by omega
    have hle : 3 ^ 2 ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) hc'
    norm_num at hle
    omega
  interval_cases q <;> simp

theorem eq_singleton_one_of_sum_eq_one {A : Finset ℕ}
    (hpos : ∀ x ∈ A, 0 < x) (hsum : ∑ x ∈ A, x = 1) : A = {1} := by
  have hne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨a, ha⟩ := hne
  have ha1 : a = 1 := by
    have h1 := hpos a ha
    have h2 := elem_le_sum ha
    omega
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hx
    have h1 := hpos x hx
    have h2 := elem_le_sum hx
    omega
  · intro hx
    subst hx
    rw [← ha1]
    exact ha

theorem eq_of_sum_eq_three {A : Finset ℕ}
    (hpos : ∀ x ∈ A, 0 < x) (hcard : A.card ≤ 3)
    (hsum : ∑ x ∈ A, x = 3) : A = {3} ∨ A = {1, 2} := by
  have hne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  have hcardpos : 0 < A.card := Finset.card_pos.mpr hne
  have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Finset.sum_singleton] at hsum
    exact Or.inl (by rw [hsum])
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.sum_pair hab] at hsum
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hdisj : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr rfl
    · exact Or.inr (Finset.pair_comm 2 1)
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
    have hsum' : a + b + c = 3 := by
      have hmem_a : a ∉ ({b, c} : Finset ℕ) := by simp [hab, hac]
      have hmem_b : b ∉ ({c} : Finset ℕ) := by simp [hbc]
      rw [Finset.sum_insert hmem_a, Finset.sum_insert hmem_b,
        Finset.sum_singleton] at hsum
      omega
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hcc : 0 < c := hpos c (by simp)
    omega

theorem eq_of_sum_eq_nine_ge_four {A : Finset ℕ}
    (hge : ∀ x ∈ A, 4 ≤ x) (hcard : A.card ≤ 3)
    (hsum : ∑ x ∈ A, x = 9) : A = {9} ∨ A = {4, 5} := by
  have hne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  have hcardpos : 0 < A.card := Finset.card_pos.mpr hne
  have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Finset.sum_singleton] at hsum
    exact Or.inl (by rw [hsum])
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.sum_pair hab] at hsum
    have ha : 4 ≤ a := hge a (by simp)
    have hb : 4 ≤ b := hge b (by simp)
    have hdisj : (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := by omega
    rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr rfl
    · exact Or.inr (Finset.pair_comm 5 4)
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
    have hsum' : a + b + c = 9 := by
      have hmem_a : a ∉ ({b, c} : Finset ℕ) := by simp [hab, hac]
      have hmem_b : b ∉ ({c} : Finset ℕ) := by simp [hbc]
      rw [Finset.sum_insert hmem_a, Finset.sum_insert hmem_b,
        Finset.sum_singleton] at hsum
      omega
    have ha : 4 ≤ a := hge a (by simp)
    have hb : 4 ≤ b := hge b (by simp)
    have hcc : 4 ≤ c := hge c (by simp)
    omega

/-! ## Lemma 2: small-sum classifications -/

theorem sum_parts_le_of_subset {Q' T : Finset (Finset ℕ)} {b : ℕ}
    (hsub : Q' ⊆ T) (hT : ∑ A ∈ T, ∑ x ∈ A, x ≤ b) :
    ∑ A ∈ Q', ∑ x ∈ A, x ≤ b :=
  le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _A _ _ => Nat.zero_le _)) hT

/-- Lemma 2(a): a good partition of a positive set of sum `6` is uniquely
`{{1,2},{3}}` on `{1,2,3}`. -/
theorem lemma2_sum_six {U : Finset ℕ} {Q : Finset (Finset ℕ)}
    (hpos : ∀ x ∈ U, 0 < x) (hQ : IsGoodPartition U Q)
    (hsum : ∑ x ∈ U, x = 6) : U = {1, 2, 3} ∧ Q = {{1, 2}, {3}} := by
  have hposA : ∀ A ∈ Q, ∀ x ∈ A, 0 < x :=
    fun A hA x hx => hpos x (part_subset hQ hA hx)
  have hclass : ∀ A ∈ Q, A = {1} ∨ A = {3} ∨ A = {1, 2} := by
    intro A hA
    obtain ⟨-, hcard, q, hq⟩ := hQ.1 A hA
    have hle : ∑ x ∈ A, x ≤ 6 := by
      have h1 := sum_part_le hQ hA
      omega
    have hpow : 3 ^ q = 1 ∨ 3 ^ q = 3 :=
      pow3_eq_of_le_six (by omega)
    rcases hpow with h | h
    · exact Or.inl (eq_singleton_one_of_sum_eq_one (hposA A hA) (by omega))
    · have hsum3 : ∑ x ∈ A, x = 3 := by omega
      rcases eq_of_sum_eq_three (hposA A hA) hcard hsum3 with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
  have hsumQ : ∑ A ∈ Q, ∑ x ∈ A, x = 6 :=
    (sum_eq_sum_parts hQ).symm.trans hsum
  have h1U : 1 ∈ U := by
    by_contra h1
    have hsub : Q ⊆ {{3}} := by
      intro A hA
      rcases hclass A hA with rfl | rfl | rfl
      · exact absurd (part_subset hQ hA (by simp)) h1
      · simp
      · exact absurd (part_subset hQ hA (by simp)) h1
    have hle := sum_parts_le_of_subset hsub (Q' := Q) (b := 3) (by decide)
    omega
  obtain ⟨A₁, hA₁Q, h1A₁⟩ := exists_part_of_mem hQ h1U
  have hA₁ : A₁ = {1} ∨ A₁ = {1, 2} := by
    rcases hclass A₁ hA₁Q with h | h | h
    · exact Or.inl h
    · subst h
      simp at h1A₁
    · exact Or.inr h
  have hsplit := Finset.add_sum_erase Q (fun A => ∑ x ∈ A, x) hA₁Q
  rcases hA₁ with hA₁eq | hA₁eq
  · -- Case A₁ = {1}: everything else is {3}, total at most 4 < 6.
    exfalso
    have hsub : Q.erase A₁ ⊆ {{3}} := by
      intro B hB
      obtain ⟨hBne, hBQ⟩ := Finset.mem_erase.mp hB
      rcases hclass B hBQ with hBs | hBs | hBs
      · exact absurd (by rw [hBs, hA₁eq]) hBne
      · rw [hBs]; simp
      · subst hBs
        subst hA₁eq
        exact absurd (Finset.disjoint_left.mp
          (hQ.2.1 {1, 2} hBQ {1} hA₁Q (by decide))
          (show (1 : ℕ) ∈ ({1, 2} : Finset ℕ) by simp)
            (show (1 : ℕ) ∈ ({1} : Finset ℕ) by simp)) (by simp)
    have hle := sum_parts_le_of_subset hsub (Q' := Q.erase A₁) (b := 3) (by decide)
    have hsumA₁ : ∑ x ∈ A₁, x = 1 := by rw [hA₁eq]; simp
    omega
  · -- Case A₁ = {1,2}: the remaining part must be {3}.
    have hsumA₁ : ∑ x ∈ A₁, x = 3 := by rw [hA₁eq]; decide
    have hsumErase : ∑ A ∈ Q.erase A₁, ∑ x ∈ A, x = 3 := by omega
    have hEraseNe : (Q.erase A₁).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro h
      rw [h] at hsumErase
      simp at hsumErase
    obtain ⟨B, hB⟩ := hEraseNe
    obtain ⟨hBne, hBQ⟩ := Finset.mem_erase.mp hB
    have hBeq : B = {3} := by
      rcases hclass B hBQ with hBs | hBs | hBs
      · subst hBs
        subst hA₁eq
        exact absurd (Finset.disjoint_left.mp
          (hQ.2.1 {1, 2} hA₁Q {1} hBQ (by decide))
          (show (1 : ℕ) ∈ ({1, 2} : Finset ℕ) by simp)
            (show (1 : ℕ) ∈ ({1} : Finset ℕ) by simp)) (by simp)
      · exact hBs
      · exact absurd (by rw [hBs, hA₁eq]) hBne
    have hsub : Q.erase A₁ ⊆ {{3}} := by
      intro C hC
      obtain ⟨hCne, hCQ⟩ := Finset.mem_erase.mp hC
      rcases hclass C hCQ with hCs | hCs | hCs
      · subst hCs
        subst hA₁eq
        exact absurd (Finset.disjoint_left.mp
          (hQ.2.1 {1, 2} hA₁Q {1} hCQ (by decide))
          (show (1 : ℕ) ∈ ({1, 2} : Finset ℕ) by simp)
            (show (1 : ℕ) ∈ ({1} : Finset ℕ) by simp)) (by simp)
      · rw [hCs]; simp
      · exact absurd (by rw [hCs, hA₁eq]) hCne
    have herase : Q.erase A₁ = {{3}} :=
      Finset.Subset.antisymm hsub
        (Finset.singleton_subset_iff.mpr (hBeq ▸ hB))
    have hQeq : Q = {{1, 2}, {3}} := by
      rw [← Finset.insert_erase hA₁Q, herase, hA₁eq]
    have hUeq : U = {1, 2, 3} := by
      rw [← hQ.2.2, hQeq]
      decide
    exact ⟨hUeq, hQeq⟩

/-- Lemma 2(b): a good partition of a positive set of sum `15` is one of
the two listed configurations. -/
theorem lemma2_sum_fifteen {U : Finset ℕ} {Q : Finset (Finset ℕ)}
    (hpos : ∀ x ∈ U, 0 < x) (hQ : IsGoodPartition U Q)
    (hsum : ∑ x ∈ U, x = 15) :
    (U = {1, 2, 3, 4, 5} ∧ Q = {{1, 2}, {3}, {4, 5}}) ∨
      (U = {1, 2, 3, 9} ∧ Q = {{1, 2}, {3}, {9}}) := by
  have hposA : ∀ A ∈ Q, ∀ x ∈ A, 0 < x :=
    fun A hA x hx => hpos x (part_subset hQ hA hx)
  have hclass : ∀ A ∈ Q, A = {1} ∨ A = {3} ∨ A = {1, 2} ∨ ∑ x ∈ A, x = 9 := by
    intro A hA
    obtain ⟨-, hcard, q, hq⟩ := hQ.1 A hA
    have hle : ∑ x ∈ A, x ≤ 15 := by
      have h1 := sum_part_le hQ hA
      omega
    have hpow := pow3_eq_of_le_fifteen (show 3 ^ q ≤ 15 by omega)
    rcases hpow with h | h | h
    · exact Or.inl (eq_singleton_one_of_sum_eq_one (hposA A hA) (by omega))
    · have hsum3 : ∑ x ∈ A, x = 3 := by omega
      rcases eq_of_sum_eq_three (hposA A hA) hcard hsum3 with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  have hsumQ : ∑ A ∈ Q, ∑ x ∈ A, x = 15 :=
    (sum_eq_sum_parts hQ).symm.trans hsum
  have hex9 : ∃ A ∈ Q, ∑ x ∈ A, x = 9 := by
    by_contra hnot
    have hsub : Q ⊆ {{1}, {3}, {1, 2}} := by
      intro A hA
      rcases hclass A hA with rfl | rfl | rfl | h9
      · simp
      · simp
      · simp
      · exact absurd ⟨A, hA, h9⟩ hnot
    have hle := sum_parts_le_of_subset hsub (Q' := Q) (b := 7) (by decide)
    omega
  obtain ⟨A₉, hA₉Q, hA₉sum⟩ := hex9
  have hA₉sub : A₉ ⊆ U := part_subset hQ hA₉Q
  -- The remaining parts partition `U \ A₉`, of sum `15 - 9 = 6`.
  have hQ' : IsGoodPartition (U \ A₉) (Q.erase A₉) := by
    refine ⟨fun A hA => hQ.1 A (Finset.mem_erase.mp hA).2,
      fun A hA B hB hne => hQ.2.1 A (Finset.mem_erase.mp hA).2 B
        (Finset.mem_erase.mp hB).2 hne, ?_⟩
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨A, ⟨hAne, hAQ⟩, hxA⟩
      refine ⟨part_subset hQ hAQ hxA, ?_⟩
      intro hxA₉
      exact Finset.disjoint_left.mp (hQ.2.1 A hAQ A₉ hA₉Q hAne) hxA hxA₉
    · rintro ⟨hxU, hxA₉⟩
      obtain ⟨A, hAQ, hxA⟩ := exists_part_of_mem hQ hxU
      refine ⟨A, ⟨?_, hAQ⟩, hxA⟩
      rintro rfl
      exact hxA₉ hxA
  have hsum' : ∑ x ∈ U \ A₉, x = 6 := by
    have hsd : (∑ x ∈ U \ A₉, x) + ∑ x ∈ A₉, x = ∑ x ∈ U, x :=
      Finset.sum_sdiff hA₉sub
    omega
  have hpos' : ∀ x ∈ U \ A₉, 0 < x :=
    fun x hx => hpos x (Finset.mem_sdiff.mp hx).1
  obtain ⟨hUdiff, hQ'eq⟩ := lemma2_sum_six hpos' hQ' hsum'
  -- `A₉` is disjoint from `{1,2}` and `{3}`, hence its elements are `≥ 4`.
  have h12e : ({1, 2} : Finset ℕ) ∈ Q.erase A₉ := by rw [hQ'eq]; simp
  have h12Q : ({1, 2} : Finset ℕ) ∈ Q := (Finset.mem_erase.mp h12e).2
  have h12ne : ({1, 2} : Finset ℕ) ≠ A₉ := (Finset.mem_erase.mp h12e).1
  have h3e : ({3} : Finset ℕ) ∈ Q.erase A₉ := by rw [hQ'eq]; simp
  have h3Q : ({3} : Finset ℕ) ∈ Q := (Finset.mem_erase.mp h3e).2
  have h3ne : ({3} : Finset ℕ) ≠ A₉ := (Finset.mem_erase.mp h3e).1
  have hA₉ne12 : A₉ ≠ {1, 2} := fun h => h12ne h.symm
  have hA₉ne3 : A₉ ≠ {3} := fun h => h3ne h.symm
  have hge4 : ∀ x ∈ A₉, 4 ≤ x := by
    intro x hx
    have hxpos : 0 < x := hpos x (hA₉sub hx)
    have hx1 : x ≠ 1 := by
      rintro rfl
      exact Finset.disjoint_left.mp (hQ.2.1 A₉ hA₉Q {1, 2} h12Q hA₉ne12)
        hx (by simp)
    have hx2 : x ≠ 2 := by
      rintro rfl
      exact Finset.disjoint_left.mp (hQ.2.1 A₉ hA₉Q {1, 2} h12Q hA₉ne12)
        hx (by simp)
    have hx3 : x ≠ 3 := by
      rintro rfl
      exact Finset.disjoint_left.mp (hQ.2.1 A₉ hA₉Q {3} h3Q hA₉ne3)
        hx (by simp)
    omega
  have hA₉card : A₉.card ≤ 3 := (hQ.1 A₉ hA₉Q).2.1
  rcases eq_of_sum_eq_nine_ge_four hge4 hA₉card hA₉sum with hA₉eq | hA₉eq
  · -- `A₉ = {9}`
    have hUeq : U = {1, 2, 3, 9} := by
      rw [← Finset.sdiff_union_of_subset hA₉sub, hUdiff, hA₉eq]
      decide
    have hQeq : Q = {{1, 2}, {3}, {9}} := by
      rw [← Finset.insert_erase hA₉Q, hQ'eq, hA₉eq]
      ext B
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact Or.inr ⟨hUeq, hQeq⟩
  · -- `A₉ = {4,5}`
    have hUeq : U = {1, 2, 3, 4, 5} := by
      rw [← Finset.sdiff_union_of_subset hA₉sub, hUdiff, hA₉eq]
      decide
    have hQeq : Q = {{1, 2}, {3}, {4, 5}} := by
      rw [← Finset.insert_erase hA₉Q, hQ'eq, hA₉eq]
      ext B
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact Or.inl ⟨hUeq, hQeq⟩

/-! ## Explicit partitions of `[3^t - 6]` -/

/-- The first explicit partition of `[T-6]`: base parts `{{1,2},{3},{4,5}}`
together with the pairs `{x, T-x}` for `6 ≤ x ≤ (T-1)/2`. -/
def explicitP1 (T : ℕ) : Finset (Finset ℕ) :=
  {{1, 2}, {3}, {4, 5}} ∪
    (Finset.Icc 6 ((T - 1) / 2)).image (fun x => {x, T - x})

/-- The second explicit partition of `[T-6]`: the pair at `x = 9` is replaced
by `{9}` and `{4,5,T-9}`. -/
def explicitP2 (T : ℕ) : Finset (Finset ℕ) :=
  {{1, 2}, {3}, {9}, {4, 5, T - 9}} ∪
    ((Finset.Icc 6 ((T - 1) / 2)).erase 9).image (fun x => {x, T - x})

theorem goodPart_pair {T t x : ℕ} (hT : T = 3 ^ t) (hxT : x ≤ T)
    (hne : x ≠ T - x) : GoodPart {x, T - x} := by
  refine ⟨⟨x, by simp⟩, by simp [Finset.card_pair hne], ⟨t, ?_⟩⟩
  rw [Finset.sum_pair hne, ← hT]
  omega

theorem goodPart_one_two : GoodPart {1, 2} :=
  ⟨⟨1, by simp⟩, by decide, ⟨1, by decide⟩⟩

theorem goodPart_three : GoodPart {3} :=
  ⟨⟨3, by simp⟩, by decide, ⟨1, by decide⟩⟩

theorem goodPart_four_five : GoodPart {4, 5} :=
  ⟨⟨4, by simp⟩, by decide, ⟨2, by decide⟩⟩

theorem goodPart_nine : GoodPart {9} :=
  ⟨⟨9, by simp⟩, by decide, ⟨2, by decide⟩⟩

theorem goodPart_four_five_sub {T t : ℕ} (hT : T = 3 ^ t) (hTge : 27 ≤ T) :
    GoodPart {4, 5, T - 9} := by
  have h45 : (4 : ℕ) ≠ 5 := by norm_num
  have h4T : (4 : ℕ) ≠ T - 9 := by omega
  have h5T : (5 : ℕ) ≠ T - 9 := by omega
  have hcard : ({4, 5, T - 9} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨4, 5, T - 9, h45, h4T, h5T, rfl⟩
  refine ⟨⟨4, by simp⟩, by omega, ⟨t, ?_⟩⟩
  have hmem4 : (4 : ℕ) ∉ ({5, T - 9} : Finset ℕ) := by simp [h45, h4T]
  have hmem5 : (5 : ℕ) ∉ ({T - 9} : Finset ℕ) := by simp [h5T]
  rw [Finset.sum_insert hmem4, Finset.sum_insert hmem5, Finset.sum_singleton,
    ← hT]
  omega

theorem pair_disjoint_pair {T M x y : ℕ} (hT : T = 2 * M + 1)
    (hx6 : 6 ≤ x) (hxM : x ≤ M) (hy6 : 6 ≤ y) (hyM : y ≤ M)
    (hne : ({x, T - x} : Finset ℕ) ≠ {y, T - y}) :
    Disjoint ({x, T - x} : Finset ℕ) {y, T - y} := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h | h
  · exact hne (by rw [h])
  · omega
  · omega
  · have hxy : x = y := by omega
    exact hne (by rw [hxy])

theorem pair_disjoint_of_forall_lt_left {T M x : ℕ} {A : Finset ℕ}
    (hT : T = 2 * M + 1) (hx6 : 6 ≤ x) (hxM : x ≤ M)
    (hA : ∀ a ∈ A, a < 6) : Disjoint {x, T - x} A := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have ha6 : 6 ≤ a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  have := hA a hb
  omega

theorem pair_disjoint_of_forall_lt_right {T M x : ℕ} {A : Finset ℕ}
    (hT : T = 2 * M + 1) (hx6 : 6 ≤ x) (hxM : x ≤ M)
    (hA : ∀ a ∈ A, a < 6) : Disjoint A {x, T - x} :=
  disjoint_comm.mp (pair_disjoint_of_forall_lt_left hT hx6 hxM hA)

theorem pair_disjoint_singleton_nine {T M x : ℕ}
    (hT : T = 2 * M + 1) (hxM : x ≤ M) (hx9 : x ≠ 9) (hM9 : 9 ≤ M) :
    Disjoint ({x, T - x} : Finset ℕ) {9} := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  subst hb
  rcases ha with h | h <;> omega

theorem pair_disjoint_triple {T M x : ℕ}
    (hT : T = 2 * M + 1) (hx6 : 6 ≤ x) (hxM : x ≤ M) (hx9 : x ≠ 9)
    (hM9 : 9 ≤ M) : Disjoint ({x, T - x} : Finset ℕ) {4, 5, T - 9} := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h | h | h <;> omega

/-- Existence of the two explicit partitions gives `2 ≤ f n` style bounds. -/
theorem two_le_of_goodPartitions {n : ℕ} {P₁ P₂ : Finset (Finset ℕ)}
    (h₁ : IsGoodPartition (Finset.Icc 1 n) P₁)
    (h₂ : IsGoodPartition (Finset.Icc 1 n) P₂) (hne : P₁ ≠ P₂) :
    2 ≤ f n := by
  have hsub : ({P₁, P₂} : Finset (Finset (Finset ℕ))) ⊆ goodPartitions n := by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact mem_goodPartitions_of_isGood h₁
    · exact mem_goodPartitions_of_isGood h₂
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hle
  exact hle

/-- Auxiliary arithmetic: for `T = 3^t` with `t ≥ 3`, writing `T = 2M+1`
gives `M = (T-1)/2 ≥ 13`. This is packaged here for reuse. -/
theorem exists_M_of_pow3 {t T : ℕ} (ht : 3 ≤ t) (hT : T = 3 ^ t) :
    ∃ M : ℕ, T = 2 * M + 1 ∧ (T - 1) / 2 = M ∧ 13 ≤ M ∧ 27 ≤ T := by
  have hTge : 3 ^ 3 ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  norm_num at hTge
  have hodd : Odd T := by
    rw [hT]
    exact (by decide : Odd (3 : ℕ)).pow
  obtain ⟨M, hM⟩ := hodd
  refine ⟨M, hM, by omega, by omega, by omega⟩

theorem explicitP1_good {t T : ℕ} (ht : 3 ≤ t) (hT : T = 3 ^ t) :
    IsGoodPartition (Finset.Icc 1 (T - 6)) (explicitP1 T) := by
  obtain ⟨M, hM, hMeq, hMge, hTge⟩ := exists_M_of_pow3 ht hT
  have hT3 : T = 3 ^ t := hT
  unfold explicitP1
  rw [hMeq]
  refine ⟨?_, ?_, ?_⟩
  · -- every part is good
    intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact goodPart_one_two
      · exact goodPart_three
      · exact goodPart_four_five
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
      simp only [Finset.mem_Icc] at hx
      exact goodPart_pair hT3 (by omega) (by omega)
  · -- parts are pairwise disjoint
    intro A hA B hB hneAB
    rcases Finset.mem_union.mp hA with hA | hA
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · rcases Finset.mem_union.mp hB with hB | hB
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl
          · exact (hneAB rfl).elim
          · decide
          · decide
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
          simp only [Finset.mem_Icc] at hy
          exact pair_disjoint_of_forall_lt_right hM hy.1 hy.2
            (by intro a ha; simp at ha; omega)
      · rcases Finset.mem_union.mp hB with hB | hB
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl
          · decide
          · exact (hneAB rfl).elim
          · decide
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
          simp only [Finset.mem_Icc] at hy
          exact pair_disjoint_of_forall_lt_right hM hy.1 hy.2
            (by intro a ha; simp at ha; omega)
      · rcases Finset.mem_union.mp hB with hB | hB
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl
          · decide
          · decide
          · exact (hneAB rfl).elim
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
          simp only [Finset.mem_Icc] at hy
          exact pair_disjoint_of_forall_lt_right hM hy.1 hy.2
            (by intro a ha; simp at ha; omega)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
      simp only [Finset.mem_Icc] at hx
      rcases Finset.mem_union.mp hB with hB | hB
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with rfl | rfl | rfl
        · exact pair_disjoint_of_forall_lt_left hM hx.1 hx.2
            (by intro a ha; simp at ha; omega)
        · exact pair_disjoint_of_forall_lt_left hM hx.1 hx.2
            (by intro a ha; simp at ha; omega)
        · exact pair_disjoint_of_forall_lt_left hM hx.1 hx.2
            (by intro a ha; simp at ha; omega)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
        simp only [Finset.mem_Icc] at hy
        exact pair_disjoint_pair hM hx.1 hx.2 hy.1 hy.2 hneAB
  · -- the parts cover `[1, T-6]`
    ext y
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_Icc]
    constructor
    · rintro ⟨A, hA, hyA⟩
      rcases Finset.mem_union.mp hA with hA | hA
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl <;> simp at hyA <;> omega
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
        simp only [Finset.mem_Icc] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        rcases hyA with rfl | rfl <;> omega
    · rintro ⟨hy1, hyT⟩
      by_cases hy5 : y ≤ 5
      · interval_cases y
        · exact ⟨{1, 2}, by simp, by simp⟩
        · exact ⟨{1, 2}, by simp, by simp⟩
        · exact ⟨{3}, by simp, by simp⟩
        · exact ⟨{4, 5}, by simp, by simp⟩
        · exact ⟨{4, 5}, by simp, by simp⟩
      · by_cases hyM : y ≤ M
        · exact ⟨{y, T - y}, Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (by simp only [Finset.mem_Icc]; omega)),
            by simp⟩
        · have hxIcc : T - y ∈ Finset.Icc 6 M := by
            simp only [Finset.mem_Icc]
            omega
          exact ⟨{T - y, T - (T - y)}, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hxIcc),
              by simp [show T - (T - y) = y by omega]⟩

theorem explicitP2_good {t T : ℕ} (ht : 3 ≤ t) (hT : T = 3 ^ t) :
    IsGoodPartition (Finset.Icc 1 (T - 6)) (explicitP2 T) := by
  obtain ⟨M, hM, hMeq, hMge, hTge⟩ := exists_M_of_pow3 ht hT
  have hT3 : T = 3 ^ t := hT
  unfold explicitP2
  rw [hMeq]
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · exact goodPart_one_two
      · exact goodPart_three
      · exact goodPart_nine
      · exact goodPart_four_five_sub hT3 hTge
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
      simp only [Finset.mem_erase, Finset.mem_Icc] at hx
      exact goodPart_pair hT3 (by omega) (by omega)
  · intro A hA B hB hneAB
    have hdisj_triple_left : ∀ C : Finset ℕ, C = {1, 2} ∨ C = {3} ∨ C = {9} →
        Disjoint {4, 5, T - 9} C := by
      intro C hC
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases hC with rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb <;>
        rcases hb with rfl | rfl | rfl <;> omega
    have hdisj_triple_right : ∀ C : Finset ℕ, C = {1, 2} ∨ C = {3} ∨ C = {9} →
        Disjoint C {4, 5, T - 9} := by
      intro C hC
      exact disjoint_comm.mp (hdisj_triple_left C hC)
    rcases Finset.mem_union.mp hA with hA | hA
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · rcases Finset.mem_union.mp hB with hB | hB
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl | rfl
          · exact (hneAB rfl).elim
          · decide
          · decide
          · exact hdisj_triple_right {1, 2} (Or.inl rfl)
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
          simp only [Finset.mem_erase, Finset.mem_Icc] at hy
          exact pair_disjoint_of_forall_lt_right hM hy.2.1 hy.2.2
            (by intro a ha; simp at ha; omega)
      · rcases Finset.mem_union.mp hB with hB | hB
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl | rfl
          · decide
          · exact (hneAB rfl).elim
          · decide
          · exact hdisj_triple_right {3} (Or.inr (Or.inl rfl))
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
          simp only [Finset.mem_erase, Finset.mem_Icc] at hy
          exact pair_disjoint_of_forall_lt_right hM hy.2.1 hy.2.2
            (by intro a ha; simp at ha; omega)
      · rcases Finset.mem_union.mp hB with hB | hB
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl | rfl
          · decide
          · decide
          · exact (hneAB rfl).elim
          · exact hdisj_triple_right {9} (Or.inr (Or.inr rfl))
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
          simp only [Finset.mem_erase, Finset.mem_Icc] at hy
          exact disjoint_comm.mp
            (pair_disjoint_singleton_nine hM hy.2.2 hy.1 (by omega))
      · rcases Finset.mem_union.mp hB with hB | hB
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl | rfl
          · exact hdisj_triple_left {1, 2} (Or.inl rfl)
          · exact hdisj_triple_left {3} (Or.inr (Or.inl rfl))
          · exact hdisj_triple_left {9} (Or.inr (Or.inr rfl))
          · exact (hneAB rfl).elim
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
          simp only [Finset.mem_erase, Finset.mem_Icc] at hy
          exact disjoint_comm.mp
            (pair_disjoint_triple hM hy.2.1 hy.2.2 hy.1 (by omega))
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
      simp only [Finset.mem_erase, Finset.mem_Icc] at hx
      rcases Finset.mem_union.mp hB with hB | hB
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with rfl | rfl | rfl | rfl
        · exact pair_disjoint_of_forall_lt_left hM hx.2.1 hx.2.2
            (by intro a ha; simp at ha; omega)
        · exact pair_disjoint_of_forall_lt_left hM hx.2.1 hx.2.2
            (by intro a ha; simp at ha; omega)
        · exact pair_disjoint_singleton_nine hM hx.2.2 hx.1 (by omega)
        · exact pair_disjoint_triple hM hx.2.1 hx.2.2 hx.1 (by omega)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
        simp only [Finset.mem_erase, Finset.mem_Icc] at hy
        exact pair_disjoint_pair hM hx.2.1 hx.2.2 hy.2.1 hy.2.2 hneAB
  · ext y
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_Icc]
    constructor
    · rintro ⟨A, hA, hyA⟩
      rcases Finset.mem_union.mp hA with hA | hA
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyA <;>
          rcases hyA with rfl | rfl | rfl <;> omega
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
        simp only [Finset.mem_erase, Finset.mem_Icc] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        rcases hyA with rfl | rfl <;> omega
    · rintro ⟨hy1, hyT⟩
      by_cases hy5 : y ≤ 5
      · interval_cases y
        · exact ⟨{1, 2}, by simp, by simp⟩
        · exact ⟨{1, 2}, by simp, by simp⟩
        · exact ⟨{3}, by simp, by simp⟩
        · exact ⟨{4, 5, T - 9}, by simp, by simp⟩
        · exact ⟨{4, 5, T - 9}, by simp, by simp⟩
      · by_cases hy9 : y = 9
        · subst hy9
          exact ⟨{9}, by simp, by simp⟩
        · by_cases hyT9 : y = T - 9
          · subst hyT9
            exact ⟨{4, 5, T - 9}, by simp, by simp⟩
          · by_cases hyM : y ≤ M
            · have hyIcc : y ∈ (Finset.Icc 6 M).erase 9 := by
                simp only [Finset.mem_erase, Finset.mem_Icc]
                omega
              exact ⟨{y, T - y}, Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ hyIcc), by simp⟩
            · have hxIcc : T - y ∈ (Finset.Icc 6 M).erase 9 := by
                simp only [Finset.mem_erase, Finset.mem_Icc]
                refine ⟨?_, by omega, by omega⟩
                intro h
                apply hyT9
                omega
              exact ⟨{T - y, T - (T - y)}, Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ hxIcc),
                  by simp [show T - (T - y) = y by omega]⟩

theorem explicitP1_ne_explicitP2 {t T : ℕ} (ht : 3 ≤ t) (hT : T = 3 ^ t) :
    explicitP1 T ≠ explicitP2 T := by
  obtain ⟨M, hM, hMeq, hMge, hTge⟩ := exists_M_of_pow3 ht hT
  intro hEq
  have h9 : ({9} : Finset ℕ) ∈ explicitP1 T := by
    rw [hEq]
    simp [explicitP2]
  rw [explicitP1, hMeq] at h9
  rcases Finset.mem_union.mp h9 with h9 | h9
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h9
    rcases h9 with h | h | h
    · exact (by decide : ({9} : Finset ℕ) ≠ {1, 2}) h
    · exact (by decide : ({9} : Finset ℕ) ≠ {3}) h
    · exact (by decide : ({9} : Finset ℕ) ≠ {4, 5}) h
  · obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp h9
    simp only [Finset.mem_Icc] at hx
    have hne : x ≠ T - x := by omega
    have hcard := congrArg Finset.card hxp
    simp [Finset.card_pair hne] at hcard

theorem two_le_f_sub_six {t : ℕ} (ht : 3 ≤ t) : 2 ≤ f (3 ^ t - 6) := by
  apply two_le_of_goodPartitions (P₁ := explicitP1 (3 ^ t))
    (P₂ := explicitP2 (3 ^ t))
  · exact explicitP1_good ht rfl
  · exact explicitP2_good ht rfl
  · exact explicitP1_ne_explicitP2 ht rfl

/-! ## Lemma 1(i): upper-half structural fact -/

/-- Lemma 1(i), specialized form: in a good partition of
`[1,M] ∪ H` where `M = (T-1)/2`, `T = 3^t`, every `h ∈ H` lies in a unique
part, that part sums to `T`, has 2 or 3 elements, and all its other
elements lie in `[1,M]` (so no part contains two elements of `H`). -/
theorem upper_half_part {t T : ℕ} (ht : 2 ≤ t) (hT : T = 3 ^ t)
    {D : Finset ℕ} {Q : Finset (Finset ℕ)}
    (hQ : IsGoodPartition
      (Finset.Icc 1 ((T - 1) / 2) ∪
        (Finset.Icc (((T - 1) / 2) + 1) (T - 1) \
          D.image (fun d => T - d))) Q) :
    ∀ h ∈ (Finset.Icc (((T - 1) / 2) + 1) (T - 1) \
        D.image (fun d => T - d)),
      ∃! A : Finset ℕ, A ∈ Q ∧ h ∈ A ∧ (∑ x ∈ A, x = T) ∧
        (∀ y ∈ A, y ≠ h → y ∈ Finset.Icc 1 ((T - 1) / 2)) ∧
        (A.card = 2 ∨ A.card = 3) := by
  set M := (T - 1) / 2 with hMdef
  have hTge : 9 ≤ T := by
    rw [hT]
    have h1 : 3 ^ 2 ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    norm_num at h1 ⊢
    exact h1
  have hodd : Odd T := by
    rw [hT]
    exact (by decide : Odd (3 : ℕ)).pow
  obtain ⟨k, hk⟩ := hodd
  have hMk : M = k := by omega
  subst hMk
  have hM : T = 2 * M + 1 := hk
  intro h hh
  have hhIcc : M + 1 ≤ h ∧ h ≤ T - 1 := by
    have h1 := (Finset.mem_sdiff.mp hh).1
    simpa [Finset.mem_Icc] using h1
  have hhS : h ∈ Finset.Icc 1 M ∪
      (Finset.Icc (M + 1) (T - 1) \ D.image (fun d => T - d)) :=
    Finset.mem_union_right _ hh
  obtain ⟨A, hAQ, hhA⟩ := exists_part_of_mem hQ hhS
  have hAsub : A ⊆ Finset.Icc 1 M ∪
      (Finset.Icc (M + 1) (T - 1) \ D.image (fun d => T - d)) :=
    part_subset hQ hAQ
  obtain ⟨hAne, hAcard, q, hq⟩ := hQ.1 A hAQ
  have hElem_le : ∀ y ∈ A, y ≤ T - 1 := by
    intro y hy
    rcases Finset.mem_union.mp (hAsub hy) with hyL | hyH
    · simp only [Finset.mem_Icc] at hyL
      omega
    · have h1 := (Finset.mem_sdiff.mp hyH).1
      simp only [Finset.mem_Icc] at h1
      omega
  have hsum_upper : ∑ x ∈ A, x ≤ 3 * (T - 1) := by
    have h1 := Finset.sum_le_card_nsmul A (fun x => x) (T - 1)
      (fun y hy => hElem_le y hy)
    simp only [smul_eq_mul] at h1
    have h2 : A.card * (T - 1) ≤ 3 * (T - 1) :=
      Nat.mul_le_mul_right _ hAcard
    omega
  have hsum_ge : h ≤ ∑ x ∈ A, x := elem_le_sum hhA
  have hqt : q = t := by
    rcases lt_trichotomy q t with hlt | heq | hgt
    · exfalso
      have hle1 : 3 ^ q ≤ 3 ^ (t - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hTu : T = 3 * 3 ^ (t - 1) := by
        conv_lhs => rw [hT]
        nth_rewrite 1 [show t = (t - 1) + 1 by omega]
        rw [pow_succ']
      have hu : 1 ≤ 3 ^ (t - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    · exact heq
    · exfalso
      have hle1 : 3 ^ (t + 1) ≤ 3 ^ q :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hTu : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [pow_succ]; ring
      omega
  have hsumT : ∑ x ∈ A, x = T := by rw [hq, hqt, ← hT]
  have hother : ∀ y ∈ A, y ≠ h → y ∈ Finset.Icc 1 M := by
    intro y hy hyh
    rcases Finset.mem_union.mp (hAsub hy) with hyL | hyH
    · exact hyL
    · exfalso
      have hyIcc : M + 1 ≤ y := by
        have h1 := (Finset.mem_sdiff.mp hyH).1
        simp only [Finset.mem_Icc] at h1
        omega
      have hsubpair : ({h, y} : Finset ℕ) ⊆ A := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hhA
        · exact hy
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsubpair
        (s := ({h, y} : Finset ℕ)) (f := fun x => x)
        (fun z _ _ => Nat.zero_le z)
      rw [Finset.sum_pair (Ne.symm hyh)] at hle
      omega
  have hcard23 : A.card = 2 ∨ A.card = 3 := by
    have hposcard : 0 < A.card := Finset.card_pos.mpr hAne
    have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases hcases with hc | hc | hc
    · exfalso
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      simp only [Finset.mem_singleton] at hhA
      subst hhA
      simp only [Finset.sum_singleton] at hsumT
      omega
    · exact Or.inl hc
    · exact Or.inr hc
  refine ⟨A, ⟨hAQ, hhA, hsumT, hother, hcard23⟩, ?_⟩
  intro B hB
  exact part_eq_of_mem_mem hQ hB.1 hAQ hB.2.1 hhA

/-! ## Small cases `f 1 = f 2 = f 3 = f 4 = 1` -/

theorem goodPart_one : GoodPart {1} :=
  ⟨⟨1, by simp⟩, by decide, ⟨0, by decide⟩⟩

theorem goodPart_two_three_four : GoodPart {2, 3, 4} :=
  ⟨⟨2, by simp⟩, by decide, ⟨2, by decide⟩⟩

theorem isGood_partition_singleton {S A : Finset ℕ} (hA : GoodPart A)
    (hcov : ({A} : Finset (Finset ℕ)).biUnion id = S) :
    IsGoodPartition S {A} := by
  refine ⟨?_, ?_, hcov⟩
  · intro B hB
    simp only [Finset.mem_singleton] at hB
    subst hB
    exact hA
  · intro B hB C hC hne
    simp only [Finset.mem_singleton] at hB hC
    subst hB
    subst hC
    exact (hne rfl).elim

theorem isGood_partition_pair {S A B : Finset ℕ} (hA : GoodPart A)
    (hB : GoodPart B) (hne : A ≠ B) (hdisj : Disjoint A B)
    (hcov : ({A, B} : Finset (Finset ℕ)).biUnion id = S) :
    IsGoodPartition S {A, B} := by
  refine ⟨?_, ?_, hcov⟩
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact hA
    · exact hB
  · intro C hC D hD hneCD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · exact (hneCD rfl).elim
    · exact hdisj
    · exact disjoint_comm.mp hdisj
    · exact (hneCD rfl).elim

theorem eq_singleton_of_subset_singleton {B : Finset ℕ} {c : ℕ}
    (hsub : B ⊆ {c}) (hne : B.Nonempty) : B = {c} := by
  obtain ⟨b, hb⟩ := hne
  have hbc : b = c := Finset.mem_singleton.mp (hsub hb)
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hx
    exact Finset.mem_singleton.mp (hsub hx)
  · intro hx
    subst hx
    rw [← hbc]
    exact hb

theorem f_one : f 1 = 1 := by
  apply f_eq_one_of (P₁ := {{1}})
  · exact isGood_partition_singleton goodPart_one (by decide)
  · intro P hP
    have hS : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    have hall : ∀ A ∈ P, A = {1} := by
      intro A hA
      apply eq_singleton_of_subset_singleton _ (hP.1 A hA).1
      intro x hx
      have hxS := part_subset hP hA hx
      rw [hS] at hxS
      exact hxS
    ext B
    simp only [Finset.mem_singleton]
    constructor
    · intro hB
      exact hall B hB
    · rintro rfl
      obtain ⟨A, hA, h1A⟩ := exists_part_of_mem hP (by decide : (1 : ℕ) ∈ Finset.Icc 1 1)
      rw [hall A hA] at hA
      exact hA

theorem f_two : f 2 = 1 := by
  apply f_eq_one_of (P₁ := {{1, 2}})
  · exact isGood_partition_singleton goodPart_one_two (by decide)
  · intro P hP
    have hS : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hposA : ∀ A ∈ P, ∀ x ∈ A, 0 < x := by
      intro A hA x hx
      have hxS := part_subset hP hA hx
      rw [hS] at hxS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl <;> norm_num
    have hclass : ∀ A ∈ P, A = {1} ∨ A = {3} ∨ A = {1, 2} := by
      intro A hA
      obtain ⟨-, hcard, q, hq⟩ := hP.1 A hA
      have hle : ∑ x ∈ A, x ≤ 3 := by
        have h1 := sum_part_le hP hA
        rw [hS] at h1
        have h2 : ∑ x ∈ ({1, 2} : Finset ℕ), x = 3 := by decide
        omega
      have hpow : 3 ^ q = 1 ∨ 3 ^ q = 3 :=
        pow3_eq_of_le_six (by omega)
      rcases hpow with h | h
      · exact Or.inl (eq_singleton_one_of_sum_eq_one (hposA A hA) (by omega))
      · have hsum3 : ∑ x ∈ A, x = 3 := by omega
        rcases eq_of_sum_eq_three (hposA A hA) hcard hsum3 with h1 | h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
    have h12P : ({1, 2} : Finset ℕ) ∈ P := by
      obtain ⟨A, hA, h2A⟩ := exists_part_of_mem hP (by decide : (2 : ℕ) ∈ Finset.Icc 1 2)
      rcases hclass A hA with h | h | h
      · subst h
        simp at h2A
      · subst h
        simp at h2A
      · rw [h] at h2A
        exact h ▸ hA
    ext B
    simp only [Finset.mem_singleton]
    constructor
    · intro hB
      rcases hclass B hB with h | h | h
      · subst h
        exact absurd (Finset.disjoint_left.mp
          (hP.2.1 {1, 2} h12P {1} hB (by decide))
          (show (1 : ℕ) ∈ ({1, 2} : Finset ℕ) by simp)
          (show (1 : ℕ) ∈ ({1} : Finset ℕ) by simp)) (by simp)
      · subst h
        have hBsub := part_subset hP hB
        rw [hS] at hBsub
        have : (3 : ℕ) ∈ ({1, 2} : Finset ℕ) := hBsub (by simp)
        simp at this
      · exact h
    · rintro rfl
      exact h12P

theorem f_three : f 3 = 1 := by
  apply f_eq_one_of (P₁ := {{1, 2}, {3}})
  · exact isGood_partition_pair goodPart_one_two goodPart_three (by decide)
      (by decide) (by decide)
  · intro P hP
    have hpos : ∀ x ∈ Finset.Icc 1 3, 0 < x := by
      intro x hx
      simp only [Finset.mem_Icc] at hx
      omega
    have hsum : ∑ x ∈ Finset.Icc 1 3, x = 6 := by decide
    exact (lemma2_sum_six hpos hP hsum).2

theorem f_four : f 4 = 1 := by
  apply f_eq_one_of (P₁ := {{1}, {2, 3, 4}})
  · exact isGood_partition_pair goodPart_one goodPart_two_three_four (by decide)
      (by decide) (by decide)
  · intro P hP
    have hS : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
    have hposA : ∀ A ∈ P, ∀ x ∈ A, 0 < x := by
      intro A hA x hx
      have hxS := part_subset hP hA hx
      rw [hS] at hxS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases hxS with rfl | rfl | rfl | rfl <;> norm_num
    -- the part containing 4 is {2,3,4}
    have h234P : ({2, 3, 4} : Finset ℕ) ∈ P := by
      obtain ⟨A, hA, h4A⟩ := exists_part_of_mem hP (by decide : (4 : ℕ) ∈ Finset.Icc 1 4)
      obtain ⟨-, hcard, q, hq⟩ := hP.1 A hA
      have hle : ∑ x ∈ A, x ≤ 10 := by
        have h1 := sum_part_le hP hA
        have h2 : ∑ x ∈ Finset.Icc 1 4, x = 10 := by decide
        omega
      have hpow := pow3_eq_of_le_fifteen (show 3 ^ q ≤ 15 by omega)
      have hsum9 : ∑ x ∈ A, x = 9 := by
        have hge := elem_le_sum h4A
        rcases hpow with h | h | h <;> omega
      have hAeq : A = {2, 3, 4} := by
        have hRsum : ∑ x ∈ A.erase 4, x = 5 := by
          have h1 := Finset.add_sum_erase A (fun x => x) h4A
          omega
        have hRsub : A.erase 4 ⊆ ({1, 2, 3} : Finset ℕ) := by
          intro x hx
          have hxA : x ∈ A := Finset.mem_of_mem_erase hx
          have hx4 : x ≠ 4 := (Finset.mem_erase.mp hx).1
          have hxS := part_subset hP hA hxA
          rw [hS] at hxS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxS ⊢
          rcases hxS with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hx4
        have hRcard : (A.erase 4).card ≤ 2 := by
          rw [Finset.card_erase_of_mem h4A]
          omega
        have hReq : A.erase 4 = {2, 3} := by
          have hRne : (A.erase 4).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            rintro h
            rw [h] at hRsum
            simp at hRsum
          have hRpos : ∀ x ∈ A.erase 4, 0 < x :=
            fun x hx => hposA A hA x (Finset.mem_of_mem_erase hx)
          have hcases : (A.erase 4).card = 1 ∨ (A.erase 4).card = 2 := by
            have h1 : 0 < (A.erase 4).card := Finset.card_pos.mpr hRne
            omega
          rcases hcases with hc | hc
          · exfalso
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
            rw [ha] at hRsum
            simp only [Finset.sum_singleton] at hRsum
            have ha_mem : a ∈ A.erase 4 := by rw [ha]; simp
            have haS : a ∈ ({1, 2, 3} : Finset ℕ) := hRsub ha_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at haS
            omega
          · obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.mp hc
            have hsumab : a + b = 5 := by
              rw [hR, Finset.sum_pair hab] at hRsum
              exact hRsum
            have haS : a ∈ A.erase 4 := by rw [hR]; simp
            have hbS : b ∈ A.erase 4 := by rw [hR]; simp
            have ha3 : a ∈ ({1, 2, 3} : Finset ℕ) := hRsub haS
            have hb3 : b ∈ ({1, 2, 3} : Finset ℕ) := hRsub hbS
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha3 hb3
            have ha1 : 0 < a := hRpos a haS
            have hb1 : 0 < b := hRpos b hbS
            have hdisj : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by omega
            rw [hR]
            rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Finset.pair_comm 3 2
        rw [← Finset.insert_erase h4A, hReq]
        decide
      rw [hAeq] at hA
      exact hA
    have hall : ∀ B ∈ P, B = {1} ∨ B = {2, 3, 4} := by
      intro B hB
      by_cases hBeq : B = {2, 3, 4}
      · exact Or.inr hBeq
      · left
        apply eq_singleton_of_subset_singleton _ (hP.1 B hB).1
        intro x hxB
        have hxS := part_subset hP hB hxB
        rw [hS] at hxS
        have hx234 : x ∉ ({2, 3, 4} : Finset ℕ) := by
          intro hx234
          exact Finset.disjoint_left.mp
            (hP.2.1 B hB {2, 3, 4} h234P hBeq) hxB hx234
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS ⊢
        rcases hxS with rfl | rfl | rfl | rfl
        · exact rfl
        · simp at hx234
        · simp at hx234
        · simp at hx234
    have h1P : ({1} : Finset ℕ) ∈ P := by
      obtain ⟨A, hA, h1A⟩ := exists_part_of_mem hP (by decide : (1 : ℕ) ∈ Finset.Icc 1 4)
      rcases hall A hA with h | h
      · rw [h] at hA
        exact hA
      · rw [h] at h1A
        simp at h1A
    ext B
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hB
      exact hall B hB
    · rintro (rfl | rfl)
      · exact h1P
      · exact h234P

/-! ## The exceptional sets `N1`, `N2` are disjoint -/

/-- Membership predicate for `N1` (as a `Prop`, avoiding set-builder issues
with subtraction). -/
def InN1 (n : ℕ) : Prop :=
  (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) ∨
    ∃ t : ℕ, 2 ≤ t ∧ (n = 3 ^ t - 4 ∨ n = 3 ^ t - 2 ∨ n = 3 ^ t - 1 ∨
      n = 3 ^ t ∨ n = 3 ^ t + 1 ∨ n = 3 ^ t + 2 ∨ n = 3 ^ t + 3 ∨
      n = 3 ^ t + 5)

/-- Membership predicate for `N2`. -/
def InN2 (n : ℕ) : Prop :=
  n = 13 ∨ (∃ t : ℕ, 2 ≤ t ∧ n = 3 ^ t - 3) ∨
    (∃ t : ℕ, 3 ≤ t ∧ n = 3 ^ t - 6)

theorem nine_le_pow3_of_two_le {t : ℕ} (h : 2 ≤ t) : 9 ≤ 3 ^ t := by
  calc (9 : ℕ) = 3 ^ 2 := by norm_num
    _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) h

theorem twentyseven_le_pow3_of_three_le {t : ℕ} (h : 3 ≤ t) : 27 ≤ 3 ^ t := by
  calc (27 : ℕ) = 3 ^ 3 := by norm_num
    _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) h

theorem not_inN1_and_inN2 (n : ℕ) : ¬ (InN1 n ∧ InN2 n) := by
  rintro ⟨h1, h2⟩
  rcases h1 with hsmall | ⟨s, hs, hoff1⟩
  · -- small `n ≤ 4` cannot lie in `N2`
    have hnle : n ≤ 4 := by
      rcases hsmall with rfl | rfl | rfl | rfl <;> norm_num
    rcases h2 with hn13 | ⟨t, ht, htn⟩ | ⟨t, ht, htn⟩
    · omega
    · have h9 := nine_le_pow3_of_two_le ht
      omega
    · have h27 := twentyseven_le_pow3_of_three_le ht
      omega
  · -- main case: `n = 3^s + offset`, offset in `{-4,-2,-1,0,1,2,3,5}`
    have hs9 : 9 ≤ 3 ^ s := nine_le_pow3_of_two_le hs
    have hb1 : 3 ^ s ≤ n + 4 ∧ n ≤ 3 ^ s + 5 := by
      rcases hoff1 with h | h | h | h | h | h | h | h <;> omega
    have h2' : n = 13 ∨ ∃ t : ℕ, 2 ≤ t ∧ (n = 3 ^ t - 3 ∨ n = 3 ^ t - 6) := by
      rcases h2 with h | ⟨t, ht, htn⟩ | ⟨t, ht, htn⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, Or.inl htn⟩
      · exact Or.inr ⟨t, by omega, Or.inr htn⟩
    rcases h2' with hn13 | ⟨t, ht, hoff2⟩
    · -- `n = 13`: then `s = 2`, and `13` is not one of the offsets at `9`
      subst hn13
      have hsle2 : s ≤ 2 := by
        by_contra hc
        have hs3 : 3 ≤ s := by omega
        have h27 := twentyseven_le_pow3_of_three_le hs3
        omega
      have hseq : s = 2 := by omega
      subst hseq
      rcases hoff1 with h | h | h | h | h | h | h | h <;> norm_num at h
    · have ht9 : 9 ≤ 3 ^ t := nine_le_pow3_of_two_le ht
      have hb2 : 3 ^ t ≤ n + 6 ∧ n ≤ 3 ^ t := by
        rcases hoff2 with h | h <;> omega
      have hst : s = t := by
        rcases lt_trichotomy s t with hlt | heq | hgt
        · exfalso
          have hpow : 3 ^ (s + 1) ≤ 3 ^ t :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpow' : 3 ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ]; ring
          omega
        · exact heq
        · exfalso
          have hpow : 3 ^ (t + 1) ≤ 3 ^ s :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpow' : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [pow_succ]; ring
          omega
      subst hst
      rcases hoff1 with h | h | h | h | h | h | h | h <;>
        rcases hoff2 with h2 | h2 <;> omega

/-! ## Theorem 2: uniqueness for `[3^t - 6]` -/

theorem goodPartition_sub_six_cases {t T : ℕ} (ht : 3 ≤ t) (hT : T = 3 ^ t)
    {Q : Finset (Finset ℕ)} (hQ : IsGoodPartition (Finset.Icc 1 (T - 6)) Q) :
    Q = explicitP1 T ∨ Q = explicitP2 T := by
  classical
  obtain ⟨M, hM, hMeq, hMge, hTge⟩ := exists_M_of_pow3 ht hT
  set H : Finset ℕ := Finset.Icc (M + 1) (T - 6) with hHdef
  set L : Finset ℕ := Finset.Icc 1 M with hLdef
  have hHmem : ∀ h : ℕ, h ∈ H ↔ M + 1 ≤ h ∧ h ≤ T - 6 := by
    intro h
    rw [hHdef]
    exact Finset.mem_Icc
  have hLmem : ∀ y : ℕ, y ∈ L ↔ 1 ≤ y ∧ y ≤ M := by
    intro y
    rw [hLdef]
    exact Finset.mem_Icc
  -- The abstract upper half for `D = [1,5]` is `[M+1, T-6]`
  have hHeq : (Finset.Icc (((T - 1) / 2) + 1) (T - 1) \
        (Finset.Icc 1 5).image (fun d => T - d)) =
      Finset.Icc (M + 1) (T - 6) := by
    rw [hMeq]
    ext h
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hh1, hh2⟩, hnot⟩
      refine ⟨hh1, ?_⟩
      by_contra hgt
      apply hnot
      exact ⟨T - h, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨hh1, hh2⟩
      refine ⟨⟨hh1, by omega⟩, ?_⟩
      rintro ⟨d, hd, hdh⟩
      omega
  have hSeq : Finset.Icc 1 ((T - 1) / 2) ∪
        (Finset.Icc (((T - 1) / 2) + 1) (T - 1) \
          (Finset.Icc 1 5).image (fun d => T - d)) =
      Finset.Icc 1 (T - 6) := by
    rw [hHeq, hMeq]
    ext y
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hQarg : IsGoodPartition
      (Finset.Icc 1 ((T - 1) / 2) ∪
        (Finset.Icc (((T - 1) / 2) + 1) (T - 1) \
          (Finset.Icc 1 5).image (fun d => T - d))) Q := by
    rw [hSeq]
    exact hQ
  have hstruct := upper_half_part (by omega) hT hQarg
  rw [hHeq, hMeq, ← hHdef, ← hLdef] at hstruct
  -- choose, for each `h ∈ H`, its part
  have hex : ∀ h : ℕ, ∃ A : Finset ℕ, h ∈ H → (A ∈ Q ∧ h ∈ A ∧
      (∑ x ∈ A, x = T) ∧ (∀ y ∈ A, y ≠ h → y ∈ L) ∧
      (A.card = 2 ∨ A.card = 3)) := by
    intro h
    by_cases hh : h ∈ H
    · obtain ⟨A, hA⟩ := (hstruct h hh).exists
      exact ⟨A, fun _ => hA⟩
    · exact ⟨∅, fun hh' => absurd hh' hh⟩
  choose partOf hpart using hex
  set LQ : Finset (Finset ℕ) := Q.filter (fun A => Disjoint A H) with hLQdef
  set U : Finset ℕ := LQ.biUnion id with hUdef
  have hmemLQ : ∀ A : Finset ℕ, A ∈ LQ ↔ A ∈ Q ∧ Disjoint A H := by
    intro A
    rw [hLQdef]
    exact Finset.mem_filter
  have hF3 : ∀ A ∈ Q, A ∈ LQ ∨ ∃ h ∈ H, A = partOf h := by
    intro A hAQ
    by_cases hdisj : Disjoint A H
    · exact Or.inl ((hmemLQ A).mpr ⟨hAQ, hdisj⟩)
    · right
      have hexists : ∃ h : ℕ, h ∈ A ∧ h ∈ H := by
        by_contra hc
        apply hdisj
        rw [Finset.disjoint_left]
        intro y hyA hyH
        exact hc ⟨y, hyA, hyH⟩
      obtain ⟨h, hhA, hhH⟩ := hexists
      exact ⟨h, hhH,
        part_eq_of_mem_mem hQ hAQ (hpart h hhH).1 hhA (hpart h hhH).2.1⟩
  have hUsubL : U ⊆ L := by
    intro y hy
    rw [hUdef] at hy
    obtain ⟨A, hALQ, hyA⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hAQ, hAdisj⟩ := (hmemLQ A).mp hALQ
    have hyS := part_subset hQ hAQ hyA
    have hynotH : y ∉ H := fun hyH => Finset.disjoint_left.mp hAdisj hyA hyH
    have hyb := Finset.mem_Icc.mp hyS
    have hyHb := (hHmem y).not.mp hynotH
    rw [hLmem]
    omega
  have hQLQ : IsGoodPartition U LQ := by
    refine ⟨fun A hA => hQ.1 A ((hmemLQ A).mp hA).1,
      fun A hA B hB hne => hQ.2.1 A ((hmemLQ A).mp hA).1 B
        ((hmemLQ B).mp hB).1 hne, ?_⟩
    rw [hUdef]
  have hsumRest : ∀ h ∈ H, ∑ x ∈ (partOf h).erase h, x = T - h := by
    intro h hh
    have h1 := Finset.add_sum_erase (partOf h) (fun x => x) (hpart h hh).2.1
    have h2 := (hpart h hh).2.2.1
    omega
  have hcardRest12 : ∀ h ∈ H,
      ((partOf h).erase h).card = 1 ∨ ((partOf h).erase h).card = 2 := by
    intro h hh
    have hc := (hpart h hh).2.2.2.2
    have hce := Finset.card_erase_of_mem (hpart h hh).2.1
    rcases hc with hc | hc <;> omega
  have hpairwise : Set.PairwiseDisjoint (↑H)
      (fun h => (partOf h).erase h) := by
    intro h1 hh1 h2 hh2 hne
    have hh1' : h1 ∈ H := Finset.mem_coe.mp hh1
    have hh2' : h2 ∈ H := Finset.mem_coe.mp hh2
    show Disjoint ((partOf h1).erase h1) ((partOf h2).erase h2)
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hy1P := Finset.mem_of_mem_erase hy1
    have hy2P := Finset.mem_of_mem_erase hy2
    have heq := part_eq_of_mem_mem hQ (hpart h1 hh1').1 (hpart h2 hh2').1
      hy1P hy2P
    have hh1mem : h1 ∈ partOf h2 := heq ▸ (hpart h1 hh1').2.1
    have h1L := (hpart h2 hh2').2.2.2.1 h1 hh1mem hne
    have hb1 := (hHmem h1).mp hh1'
    have hb2 := (hLmem h1).mp h1L
    omega
  have hdisjU : Disjoint U (H.biUnion (fun h => (partOf h).erase h)) := by
    rw [Finset.disjoint_left]
    intro y hyU hyB
    rw [hUdef] at hyU
    obtain ⟨A, hALQ, hyA⟩ := Finset.mem_biUnion.mp hyU
    obtain ⟨h, hhH, hyR⟩ := Finset.mem_biUnion.mp hyB
    obtain ⟨hAQ, hAdisj⟩ := (hmemLQ A).mp hALQ
    have hyP := Finset.mem_of_mem_erase hyR
    have hne : A ≠ partOf h := by
      intro heq
      have hhA : h ∈ A := heq ▸ (hpart h hhH).2.1
      exact Finset.disjoint_left.mp hAdisj hhA hhH
    exact Finset.disjoint_left.mp
      (hQ.2.1 A hAQ (partOf h) (hpart h hhH).1 hne) hyA hyP
  have hLdecomp : L = U ∪ H.biUnion (fun h => (partOf h).erase h) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · intro hyL
      have hyb := (hLmem y).mp hyL
      have hyS : y ∈ Finset.Icc 1 (T - 6) := by
        rw [Finset.mem_Icc]
        omega
      obtain ⟨A, hAQ, hyA⟩ := exists_part_of_mem hQ hyS
      rcases hF3 A hAQ with hALQ | ⟨h, hhH, hAeq⟩
      · left
        rw [hUdef]
        exact Finset.mem_biUnion.mpr ⟨A, hALQ, hyA⟩
      · right
        refine ⟨h, hhH, Finset.mem_erase.mpr ⟨?_, hAeq ▸ hyA⟩⟩
        have hb := (hHmem h).mp hhH
        omega
    · rintro (hyU | ⟨h, hhH, hyR⟩)
      · exact hUsubL hyU
      · exact (hpart h hhH).2.2.2.1 y (Finset.mem_of_mem_erase hyR)
          (Finset.mem_erase.mp hyR).1
  have hsumL : ∑ y ∈ L, y =
      ∑ y ∈ U, y + ∑ h ∈ H, ∑ x ∈ (partOf h).erase h, x := by
    calc ∑ y ∈ L, y = ∑ y ∈ U ∪ H.biUnion (fun h => (partOf h).erase h), y := by
          rw [hLdecomp]
      _ = ∑ y ∈ U, y + ∑ y ∈ H.biUnion (fun h => (partOf h).erase h), y :=
          Finset.sum_union hdisjU
      _ = ∑ y ∈ U, y + ∑ h ∈ H, ∑ x ∈ (partOf h).erase h, x := by
          rw [Finset.sum_biUnion hpairwise]
  have himageEq : H.image (fun h => T - h) = Finset.Icc 6 M := by
    rw [hHdef]
    ext d
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨h, ⟨hh1, hh2⟩, rfl⟩
      constructor <;> omega
    · rintro ⟨hd6, hdM⟩
      exact ⟨T - d, ⟨by omega, by omega⟩, by omega⟩
  have hsumHij : ∑ h ∈ H, (T - h) = ∑ d ∈ Finset.Icc 6 M, d := by
    rw [← himageEq, Finset.sum_image (s := H) (g := fun h => T - h) (by
        intro x hx y hy hxy
        have hbx := (hHmem x).mp (Finset.mem_coe.mp hx)
        have hby := (hHmem y).mp (Finset.mem_coe.mp hy)
        dsimp only at hxy
        omega)]
  have hsplitEq : (Finset.Icc 1 5 ∪ Finset.Icc 6 M) = L := by
    rw [hLdef]
    ext y
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisjSplit : Disjoint (Finset.Icc 1 5) (Finset.Icc 6 M) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_Icc] at ha hb
    omega
  have hsum15 : ∑ y ∈ Finset.Icc 1 5, y = 15 := by decide
  have hsumLsplit : ∑ y ∈ L, y = 15 + ∑ d ∈ Finset.Icc 6 M, d := by
    calc ∑ y ∈ L, y = ∑ y ∈ Finset.Icc 1 5 ∪ Finset.Icc 6 M, y := by
          rw [hsplitEq]
      _ = ∑ y ∈ Finset.Icc 1 5, y + ∑ d ∈ Finset.Icc 6 M, d :=
          Finset.sum_union hdisjSplit
      _ = 15 + ∑ d ∈ Finset.Icc 6 M, d := by rw [hsum15]
  have hsumU : ∑ y ∈ U, y = 15 := by
    have h1 : ∑ h ∈ H, ∑ x ∈ (partOf h).erase h, x =
        ∑ d ∈ Finset.Icc 6 M, d :=
      (Finset.sum_congr rfl hsumRest).trans hsumHij
    omega
  -- cardinality counting
  set K : Finset ℕ := H.filter (fun h => ((partOf h).erase h).card = 2)
    with hKdef
  have hcardDecomp : L.card = U.card + ∑ h ∈ H, ((partOf h).erase h).card := by
    calc L.card = (U ∪ H.biUnion (fun h => (partOf h).erase h)).card := by
          rw [hLdecomp]
      _ = U.card + (H.biUnion (fun h => (partOf h).erase h)).card :=
          Finset.card_union_of_disjoint hdisjU
      _ = U.card + ∑ h ∈ H, ((partOf h).erase h).card := by
          rw [Finset.card_biUnion hpairwise]
  have hcardL : L.card = M := by
    rw [hLdef, Nat.card_Icc]
    omega
  have hcardH : H.card = M - 5 := by
    rw [hHdef, Nat.card_Icc]
    omega
  have hsumCardRest : ∑ h ∈ H, ((partOf h).erase h).card =
      H.card + K.card := by
    have hsplit := Finset.sum_filter_add_sum_filter_not H
      (fun h => ((partOf h).erase h).card = 2)
      (fun h => ((partOf h).erase h).card)
    have hsumK : ∑ h ∈ H.filter (fun h => ((partOf h).erase h).card = 2),
        ((partOf h).erase h).card = 2 *
        (H.filter (fun h => ((partOf h).erase h).card = 2)).card := by
      calc ∑ h ∈ H.filter (fun h => ((partOf h).erase h).card = 2),
            ((partOf h).erase h).card
          = ∑ _h ∈ H.filter (fun h => ((partOf h).erase h).card = 2), 2 :=
            Finset.sum_congr rfl (fun h hh => (Finset.mem_filter.mp hh).2)
        _ = 2 * (H.filter (fun h => ((partOf h).erase h).card = 2)).card := by
            simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsumNot : ∑ h ∈ H.filter
        (fun h => ¬ ((partOf h).erase h).card = 2),
        ((partOf h).erase h).card =
        (H.filter (fun h => ¬ ((partOf h).erase h).card = 2)).card := by
      calc ∑ h ∈ H.filter (fun h => ¬ ((partOf h).erase h).card = 2),
            ((partOf h).erase h).card
          = ∑ _h ∈ H.filter (fun h => ¬ ((partOf h).erase h).card = 2), 1 :=
            Finset.sum_congr rfl (fun h hh => by
              obtain ⟨hhH, hhne⟩ := Finset.mem_filter.mp hh
              rcases hcardRest12 h hhH with h1 | h2
              · exact h1
              · exact absurd h2 hhne)
        _ = (H.filter (fun h => ¬ ((partOf h).erase h).card = 2)).card := by
            simp
    have hcardFilt : (H.filter (fun h => ((partOf h).erase h).card = 2)).card +
        (H.filter (fun h => ¬ ((partOf h).erase h).card = 2)).card =
        H.card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter_not H H
          (fun h => ((partOf h).erase h).card = 2)),
        Finset.filter_union_filter_not_eq]
    rw [hKdef]
    omega
  have hcardUK : U.card + K.card = 5 := by omega
  have hposU : ∀ x ∈ U, 0 < x := by
    intro x hx
    have hxL := hUsubL hx
    have hb := (hLmem x).mp hxL
    omega
  -- singleton-rest helpers
  have hrest_one_eq : ∀ h ∈ H, ((partOf h).erase h).card = 1 →
      (partOf h).erase h = {T - h} := by
    intro h hh hc
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hc
    have hdsum : d = T - h := by
      have hs := hsumRest h hh
      rw [hd] at hs
      simpa using hs
    rw [hd, hdsum]
  have hpartOf_eq_of_card_one : ∀ h ∈ H, ((partOf h).erase h).card = 1 →
      partOf h = {h, T - h} := by
    intro h hh hc
    rw [← Finset.insert_erase (hpart h hh).2.1, hrest_one_eq h hh hc]
  obtain (⟨hUeq, hLQeq⟩ | ⟨hUeq, hLQeq⟩) :=
    lemma2_sum_fifteen hposU hQLQ hsumU
  · -- Case 1: `U = [1,5]`, so `K = ∅` and every rest is a singleton: `Q = P₁`
    left
    have hKcard : K.card = 0 := by
      have hUcard : U.card = 5 := by rw [hUeq]; decide
      omega
    have hcard1 : ∀ h ∈ H, ((partOf h).erase h).card = 1 := by
      intro h hh
      rcases hcardRest12 h hh with h1 | h2
      · exact h1
      · exfalso
        have hhK : h ∈ K := by
          rw [hKdef]
          exact Finset.mem_filter.mpr ⟨hh, h2⟩
        rw [Finset.card_eq_zero] at hKcard
        rw [hKcard] at hhK
        simp at hhK
    ext A
    constructor
    · intro hAQ
      rcases hF3 A hAQ with hALQ | ⟨h, hhH, hAeq⟩
      · have hAeqs : A = {1, 2} ∨ A = {3} ∨ A = {4, 5} := by
          have hmem : A ∈ ({{1, 2}, {3}, {4, 5}} : Finset (Finset ℕ)) := by
            rw [← hLQeq]
            exact hALQ
          simpa using hmem
        rcases hAeqs with rfl | rfl | rfl <;> simp [explicitP1]
      · rw [hAeq, hpartOf_eq_of_card_one h hhH (hcard1 h hhH)]
        have hb := (hHmem h).mp hhH
        have hxIcc : T - h ∈ Finset.Icc 6 M := by
          rw [Finset.mem_Icc]
          omega
        unfold explicitP1
        rw [hMeq]
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨T - h, hxIcc, ?_⟩
        rw [show T - (T - h) = h by omega]
        exact Finset.pair_comm _ _
    · intro hA
      rw [explicitP1, hMeq] at hA
      rcases Finset.mem_union.mp hA with hA | hA
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        have hALQ : A ∈ LQ := by
          rw [hLQeq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hA
        exact ((hmemLQ A).mp hALQ).1
      · obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hA
        simp only [Finset.mem_Icc] at hx
        have hhH : T - x ∈ H := by
          rw [hHmem]
          omega
        have hpeq := hpartOf_eq_of_card_one (T - x) hhH (hcard1 (T - x) hhH)
        have hmemQ := (hpart (T - x) hhH).1
        rw [hpeq, show T - (T - x) = x by omega,
          Finset.pair_comm (T - x) x] at hmemQ
        rw [← hxeq]
        exact hmemQ
  · -- Case 2: `U = {1,2,3,9}`, so `K = {h₀}` and `Q = P₂`
    right
    have hKcard : K.card = 1 := by
      have hUcard : U.card = 4 := by rw [hUeq]; decide
      omega
    obtain ⟨h0, hKeq⟩ := Finset.card_eq_one.mp hKcard
    have hh0H : h0 ∈ H := by
      have hh0K : h0 ∈ K := by rw [hKeq]; simp
      rw [hKdef] at hh0K
      exact (Finset.mem_filter.mp hh0K).1
    have hcard2h0 : ((partOf h0).erase h0).card = 2 := by
      have hh0K : h0 ∈ K := by rw [hKeq]; simp
      rw [hKdef] at hh0K
      exact (Finset.mem_filter.mp hh0K).2
    have hcard1_of_ne : ∀ h ∈ H, h ≠ h0 →
        ((partOf h).erase h).card = 1 := by
      intro h hh hne
      rcases hcardRest12 h hh with h1 | h2
      · exact h1
      · exfalso
        have hhK : h ∈ K := by
          rw [hKdef]
          exact Finset.mem_filter.mpr ⟨hh, h2⟩
        rw [hKeq] at hhK
        simp only [Finset.mem_singleton] at hhK
        exact hne hhK
    -- the exceptional rest is `{4,5}`
    have hrest_sub : ∀ y ∈ (partOf h0).erase h0,
        y = 4 ∨ y = 5 ∨ y = T - h0 := by
      intro y hy
      have hyP := Finset.mem_of_mem_erase hy
      have hyne := (Finset.mem_erase.mp hy).1
      have hyL := (hpart h0 hh0H).2.2.2.1 y hyP hyne
      have hyb := (hLmem y).mp hyL
      have hynotU : y ∉ U := fun hyU =>
        Finset.disjoint_left.mp hdisjU hyU
          (Finset.mem_biUnion.mpr ⟨h0, hh0H, hy⟩)
      by_cases hy6 : 6 ≤ y
      · by_cases hyd0 : y = T - h0
        · exact Or.inr (Or.inr hyd0)
        · exfalso
          have hh'H : T - y ∈ H := by
            rw [hHmem]
            omega
          have hne' : h0 ≠ T - y := by
            intro heq
            apply hyd0
            omega
          have hrest' : (partOf (T - y)).erase (T - y) = {y} := by
            rw [hrest_one_eq (T - y) hh'H (hcard1_of_ne (T - y) hh'H
              (fun heq => hne' heq.symm)), show T - (T - y) = y by omega]
          have hyRest' : y ∈ (partOf (T - y)).erase (T - y) := by
            rw [hrest']
            simp
          exact Finset.disjoint_left.mp
            (hpairwise (Finset.mem_coe.mpr hh0H) (Finset.mem_coe.mpr hh'H)
              hne') hy hyRest'
      · have hyUeq' := hUeq
        rw [hyUeq'] at hynotU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hynotU
        have hyn1 : y ≠ 1 := fun e => hynotU (Or.inl e)
        have hyn2 : y ≠ 2 := fun e => hynotU (Or.inr (Or.inl e))
        have hyn3 : y ≠ 3 := fun e => hynotU (Or.inr (Or.inr (Or.inl e)))
        omega
    have hd0not : T - h0 ∉ (partOf h0).erase h0 := by
      intro hd0
      obtain ⟨a, b, hab, hr⟩ := Finset.card_eq_two.mp hcard2h0
      have hsumab : a + b = T - h0 := by
        have hs := hsumRest h0 hh0H
        rw [hr, Finset.sum_pair hab] at hs
        exact hs
      have ha_mem : a ∈ (partOf h0).erase h0 := by rw [hr]; simp
      have hb_mem : b ∈ (partOf h0).erase h0 := by rw [hr]; simp
      have haL := (hpart h0 hh0H).2.2.2.1 a (Finset.mem_of_mem_erase ha_mem)
        (Finset.mem_erase.mp ha_mem).1
      have hbL := (hpart h0 hh0H).2.2.2.1 b (Finset.mem_of_mem_erase hb_mem)
        (Finset.mem_erase.mp hb_mem).1
      have ha1 := ((hLmem a).mp haL).1
      have hb1 := ((hLmem b).mp hbL).1
      rw [hr] at hd0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd0
      rcases hd0 with hd0 | hd0 <;> omega
    have hrest0eq : (partOf h0).erase h0 = {4, 5} := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases hrest_sub y hy with rfl | rfl | hd0eq
        · simp
        · simp
        · exact absurd (hd0eq ▸ hy) hd0not
      · rw [Finset.card_pair (by norm_num : (4 : ℕ) ≠ 5), hcard2h0]
    have hTh0 : T - h0 = 9 := by
      have hs := hsumRest h0 hh0H
      rw [hrest0eq] at hs
      have h45 : ∑ x ∈ ({4, 5} : Finset ℕ), x = 9 := by decide
      omega
    have h0eq : h0 = T - 9 := by
      have hb := (hHmem h0).mp hh0H
      omega
    have hpart0eq : partOf h0 = {4, 5, T - 9} := by
      rw [← Finset.insert_erase (hpart h0 hh0H).2.1, hrest0eq, h0eq]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    ext A
    constructor
    · intro hAQ
      rcases hF3 A hAQ with hALQ | ⟨h, hhH, hAeq⟩
      · have hAeqs : A = {1, 2} ∨ A = {3} ∨ A = {9} := by
          have hmem : A ∈ ({{1, 2}, {3}, {9}} : Finset (Finset ℕ)) := by
            rw [← hLQeq]
            exact hALQ
          simpa using hmem
        rcases hAeqs with rfl | rfl | rfl <;> simp [explicitP2]
      · by_cases hhh0 : h = h0
        · subst hhh0
          rw [hAeq, hpart0eq]
          simp [explicitP2]
        · rw [hAeq, hpartOf_eq_of_card_one h hhH (hcard1_of_ne h hhH hhh0)]
          have hb := (hHmem h).mp hhH
          have hxIcc : T - h ∈ (Finset.Icc 6 M).erase 9 := by
            simp only [Finset.mem_erase, Finset.mem_Icc]
            refine ⟨?_, by omega, by omega⟩
            intro heq
            apply hhh0
            omega
          unfold explicitP2
          rw [hMeq]
          apply Finset.mem_union_right
          apply Finset.mem_image.mpr
          refine ⟨T - h, hxIcc, ?_⟩
          rw [show T - (T - h) = h by omega]
          exact Finset.pair_comm _ _
    · intro hA
      rw [explicitP2, hMeq] at hA
      rcases Finset.mem_union.mp hA with hA | hA
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl
        · have hALQ : ({1, 2} : Finset ℕ) ∈ LQ := by
            rw [hLQeq]
            simp
          exact ((hmemLQ _).mp hALQ).1
        · have hALQ : ({3} : Finset ℕ) ∈ LQ := by
            rw [hLQeq]
            simp
          exact ((hmemLQ _).mp hALQ).1
        · have hALQ : ({9} : Finset ℕ) ∈ LQ := by
            rw [hLQeq]
            simp
          exact ((hmemLQ _).mp hALQ).1
        · rw [← hpart0eq]
          exact (hpart h0 hh0H).1
      · obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hA
        simp only [Finset.mem_erase, Finset.mem_Icc] at hx
        have hhH : T - x ∈ H := by
          rw [hHmem]
          omega
        have hne : T - x ≠ h0 := by
          intro heq
          apply hx.1
          omega
        have hpeq := hpartOf_eq_of_card_one (T - x) hhH
          (hcard1_of_ne (T - x) hhH hne)
        have hmemQ := (hpart (T - x) hhH).1
        rw [hpeq, show T - (T - x) = x by omega,
          Finset.pair_comm (T - x) x] at hmemQ
        rw [← hxeq]
        exact hmemQ

/-- **Theorem 2**: for `t ≥ 3`, `f (3^t - 6) = 2`. -/
theorem f_eq_two_sub_six {t : ℕ} (ht : 3 ≤ t) : f (3 ^ t - 6) = 2 := by
  apply f_eq_two_of (P₁ := explicitP1 (3 ^ t)) (P₂ := explicitP2 (3 ^ t))
  · exact explicitP1_good ht rfl
  · exact explicitP2_good ht rfl
  · exact explicitP1_ne_explicitP2 ht rfl
  · intro P hP
    exact goodPartition_sub_six_cases ht rfl hP

end ProofGen.GurvichNaumova
