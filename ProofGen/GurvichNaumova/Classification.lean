/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import ProofGen.GurvichNaumova.Main
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Gurvich–Naumova multiplicity: corrected classification (Part B)

Complements `ProofGen.GurvichNaumova.Main` (which proves the disproof
`f (3^t - 6) = 2`, Part A of the attached report) with the foundations of
the unconditional corrected classification:

- `InE`: the corrected exceptional set `N_u ∪ {13} ∪ {3^t - 3 : t ≥ 2} ∪ {3^t - 6 : t ≥ 3}`.
- Balanced partitions over `ℤ` and Lemma 1 (affine transformations,
  symmetry, reflection decomposition).
- Explicit base cases `3 ≤ f n` for `n = 15, …, 20`.
-/

@[expose] public section

namespace ProofGen.GurvichNaumova

/-! ### The corrected exceptional set -/

/-- Membership in the corrected exceptional set `E = N_u ∪ N_2`. -/
def InE (n : ℕ) : Prop := InN1 n ∨ InN2 n

/-! ### Decidable certificate for explicit good partitions -/

/-- Decidable bounded version of `IsGoodPartition` used to certify explicit partitions. -/
abbrev IsGoodPartitionQ (S Q : Finset ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ P, A.Nonempty ∧ A.card ≤ 3 ∧
    (Q.filter (fun q => A.sum id = 3 ^ q)).Nonempty) ∧
    (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
    P.biUnion id = S

private lemma isGoodPartition_of_Q {S Q : Finset ℕ} {P : Finset (Finset ℕ)}
    (h : IsGoodPartitionQ S Q P) :
    IsGoodPartition S P := by
  refine ⟨?_, h.2.1, h.2.2⟩
  intro A hA
  obtain ⟨hne, hcard, hnon⟩ := h.1 A hA
  obtain ⟨q, hq⟩ := hnon
  exact ⟨hne, hcard, ⟨q, (Finset.mem_filter.mp hq).2⟩⟩

private def baseP1 : Finset (Finset ℕ) :=
  {({1, 2} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 8, 15} : Finset ℕ), ({5, 10, 12} : Finset ℕ), ({7, 9, 11} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP2 : Finset (Finset ℕ) :=
  {({1, 2} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 10, 13} : Finset ℕ), ({5, 8, 14} : Finset ℕ), ({7, 9, 11} : Finset ℕ), ({12, 15} : Finset ℕ)}
private def baseP3 : Finset (Finset ℕ) :=
  {({1, 2} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 11, 12} : Finset ℕ), ({5, 7, 15} : Finset ℕ), ({8, 9, 10} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP4 : Finset (Finset ℕ) :=
  {({1} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 5} : Finset ℕ), ({8, 9, 10} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP5 : Finset (Finset ℕ) :=
  {({1} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 8, 15} : Finset ℕ), ({5, 10, 12} : Finset ℕ), ({9} : Finset ℕ), ({11, 16} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP6 : Finset (Finset ℕ) :=
  {({1} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 10, 13} : Finset ℕ), ({5, 8, 14} : Finset ℕ), ({9} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ)}
private def baseP7 : Finset (Finset ℕ) :=
  {({1, 8} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 5} : Finset ℕ), ({9} : Finset ℕ), ({10, 17} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP8 : Finset (Finset ℕ) :=
  {({1, 8} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 9, 15} : Finset ℕ), ({4, 6, 17} : Finset ℕ), ({5, 10, 12} : Finset ℕ), ({11, 16} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP9 : Finset (Finset ℕ) :=
  {({1, 8} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 9, 15} : Finset ℕ), ({4, 11, 12} : Finset ℕ), ({5, 6, 16} : Finset ℕ), ({10, 17} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP10 : Finset (Finset ℕ) :=
  {({1, 8} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 5} : Finset ℕ), ({9, 18} : Finset ℕ), ({10, 17} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP11 : Finset (Finset ℕ) :=
  {({1, 8} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 5, 18} : Finset ℕ), ({9} : Finset ℕ), ({10, 17} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP12 : Finset (Finset ℕ) :=
  {({1, 8} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 6, 18} : Finset ℕ), ({4, 5} : Finset ℕ), ({9} : Finset ℕ), ({10, 17} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP13 : Finset (Finset ℕ) :=
  {({1} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 5} : Finset ℕ), ({8, 19} : Finset ℕ), ({9, 18} : Finset ℕ), ({10, 17} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP14 : Finset (Finset ℕ) :=
  {({1} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 5, 18} : Finset ℕ), ({8, 19} : Finset ℕ), ({9} : Finset ℕ), ({10, 17} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP15 : Finset (Finset ℕ) :=
  {({1} : Finset ℕ), ({2, 7} : Finset ℕ), ({3, 6, 18} : Finset ℕ), ({4, 5} : Finset ℕ), ({8, 19} : Finset ℕ), ({9} : Finset ℕ), ({10, 17} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP16 : Finset (Finset ℕ) :=
  {({1, 2} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 5} : Finset ℕ), ({7, 20} : Finset ℕ), ({8, 19} : Finset ℕ), ({9, 18} : Finset ℕ), ({10, 17} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP17 : Finset (Finset ℕ) :=
  {({1, 2} : Finset ℕ), ({3, 6} : Finset ℕ), ({4, 5, 18} : Finset ℕ), ({7, 20} : Finset ℕ), ({8, 19} : Finset ℕ), ({9} : Finset ℕ), ({10, 17} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}
private def baseP18 : Finset (Finset ℕ) :=
  {({1, 2} : Finset ℕ), ({3, 6, 18} : Finset ℕ), ({4, 5} : Finset ℕ), ({7, 20} : Finset ℕ), ({8, 19} : Finset ℕ), ({9} : Finset ℕ), ({10, 17} : Finset ℕ), ({11, 16} : Finset ℕ), ({12, 15} : Finset ℕ), ({13, 14} : Finset ℕ)}

private lemma base_partitions (n : ℕ) (hn : n = 15 ∨ n = 16 ∨ n = 17 ∨
    n = 18 ∨ n = 19 ∨ n = 20) : 3 ≤ f n := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact card_le_of_goodPartitions
        (P₁ := baseP1)
        (P₂ := baseP2)
        (P₃ := baseP3)
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (by decide) (by decide) (by decide)
    | exact card_le_of_goodPartitions
        (P₁ := baseP4)
        (P₂ := baseP5)
        (P₃ := baseP6)
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (by decide) (by decide) (by decide)
    | exact card_le_of_goodPartitions
        (P₁ := baseP7)
        (P₂ := baseP8)
        (P₃ := baseP9)
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (by decide) (by decide) (by decide)
    | exact card_le_of_goodPartitions
        (P₁ := baseP10)
        (P₂ := baseP11)
        (P₃ := baseP12)
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (by decide) (by decide) (by decide)
    | exact card_le_of_goodPartitions
        (P₁ := baseP13)
        (P₂ := baseP14)
        (P₃ := baseP15)
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (by decide) (by decide) (by decide)
    | exact card_le_of_goodPartitions
        (P₁ := baseP16)
        (P₂ := baseP17)
        (P₃ := baseP18)
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (isGoodPartition_of_Q (Q := ({0, 1, 2, 3, 4} : Finset ℕ)) (by decide))
        (by decide) (by decide) (by decide)

theorem f_ge_three_of_ge_fifteen_le_twenty {n : ℕ}
    (h : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20) : 3 ≤ f n :=
  base_partitions n h

/-! ### Balanced and good partitions over `ℤ` -/

/-- A block of a balanced partition: either `{0}` or a 3-element zero-sum set. -/
def IsBalancedBlock (A : Finset ℤ) : Prop :=
  A = {0} ∨ (A.card = 3 ∧ ∑ x ∈ A, x = 0)

/-- `B` is a balanced partition of `S ⊆ ℤ`. -/
def IsBalancedPartition (S : Finset ℤ) (B : Finset (Finset ℤ)) : Prop :=
  (∀ A ∈ B, IsBalancedBlock A) ∧
    (∀ A ∈ B, ∀ C ∈ B, A ≠ C → Disjoint A C) ∧
    B.biUnion id = S

/-- A good block over `ℤ`: nonempty, at most 3 elements, sum a nonnegative power of 3. -/
def IsGoodBlockZ (A : Finset ℤ) : Prop :=
  A.Nonempty ∧ A.card ≤ 3 ∧ ∃ q : ℕ, ∑ x ∈ A, x = (3 : ℤ) ^ q

/-- A good partition over `ℤ`. -/
def IsGoodPartitionZ (S : Finset ℤ) (P : Finset (Finset ℤ)) : Prop :=
  (∀ A ∈ P, IsGoodBlockZ A) ∧
    (∀ A ∈ P, ∀ C ∈ P, A ≠ C → Disjoint A C) ∧
    P.biUnion id = S

lemma balanced_part_subset {S Bs A} (h : IsBalancedPartition S Bs) (hA : A ∈ Bs) :
    A ⊆ S := by
  intro x hx
  have : x ∈ Bs.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
  rwa [h.2.2] at this

private lemma balanced_part_eq_of_mem_mem {S Bs A C x}
    (h : IsBalancedPartition S Bs) (hA : A ∈ Bs) (hC : C ∈ Bs)
    (hxA : x ∈ A) (hxC : x ∈ C) : A = C := by
  by_contra hne
  exact (Finset.disjoint_left.mp (h.2.1 A hA C hC hne)) hxA hxC

/-! ### Lemma 1: affine transformations and reflection decomposition -/

private lemma affine_image_injective {s c : ℤ} (hs : s ≠ 0) :
    Function.Injective (fun z : ℤ => c + s * z) := by
  intro x y hxy
  have : s * x = s * y := by linarith
  exact mul_left_cancel₀ hs this

private lemma affine_balanced_block {A : Finset ℤ} (hA : IsBalancedBlock A)
    {q : ℕ} {s : ℤ} (hs : s ≠ 0) :
    IsGoodBlockZ (A.image (fun z => (3 : ℤ) ^ q + s * z)) := by
  let c : ℤ := (3 : ℤ) ^ q
  have hinj : Set.InjOn (fun z : ℤ => c + s * z) (A : Set ℤ) :=
    (affine_image_injective (c := c) hs).injOn
  rcases hA with rfl | ⟨hcard, hsum⟩
  · refine ⟨?_, ?_, ⟨q, ?_⟩⟩
    · simp [c]
    · simp
    · simp [c]
  · have hcard' : (A.image (fun z => c + s * z)).card = 3 := by
      rw [Finset.card_image_of_injOn hinj, hcard]
    have hsum' : ∑ x ∈ A.image (fun z => c + s * z), x = 3 * c := by
      rw [Finset.sum_image]
      · calc
          ∑ z ∈ A, (c + s * z) = ∑ z ∈ A, c + s * ∑ z ∈ A, z := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
          _ = A.card * c + s * 0 := by rw [hsum]; simp
          _ = 3 * c := by rw [hcard]; ring
      · exact hinj
    refine ⟨?_, by rw [hcard'], ?_⟩
    · rw [Finset.nonempty_iff_ne_empty]
      change A.image (fun z => c + s * z) ≠ ∅
      intro h
      have : (A.image (fun z => c + s * z)).card = 0 := by simp [h]
      omega
    · refine ⟨q + 1, ?_⟩
      rw [pow_succ]
      norm_num
      linarith [hsum']

lemma lemma1_affine {Z : Finset ℤ} {Bs : Finset (Finset ℤ)}
    (hB : IsBalancedPartition Z Bs) {q : ℕ} {s : ℤ} (hs : s ≠ 0) :
    IsGoodPartitionZ (Z.image (fun z => (3 : ℤ) ^ q + s * z))
      (Bs.image (fun A => A.image (fun z => (3 : ℤ) ^ q + s * z))) := by
  have hinj : Function.Injective (fun z : ℤ => (3 : ℤ) ^ q + s * z) :=
    affine_image_injective hs
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, hBmem, rfl⟩
    exact affine_balanced_block (hB.1 B hBmem) hs
  · intro A hA C hC hne
    rcases Finset.mem_image.mp hA with ⟨B, hBmem, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨D, hDmem, rfl⟩
    have hBD : B ≠ D := by
      intro h
      apply hne
      rw [h]
    have hdisj := hB.2.1 B hBmem D hDmem hBD
    rw [Finset.disjoint_left]
    intro x hxA hxC
    rcases Finset.mem_image.mp hxA with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hxC with ⟨d, hd, hdx⟩
    have hdb : d = b := hinj hdx
    exact (Finset.disjoint_left.mp hdisj) hb (hdb ▸ hd)
  · ext z
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
      rcases Finset.mem_image.mp hA with ⟨B, hBmem, rfl⟩
      rcases Finset.mem_image.mp hzA with ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨b, balanced_part_subset hB hBmem hb, rfl⟩
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨b, hbZ, rfl⟩
      obtain ⟨B, hBmem, hbB⟩ := Finset.mem_biUnion.mp
        (by rwa [hB.2.2] : b ∈ Bs.biUnion id)
      exact Finset.mem_biUnion.mpr ⟨B.image (fun z => (3 : ℤ) ^ q + s * z),
        Finset.mem_image.mpr ⟨B, hBmem, rfl⟩,
        Finset.mem_image.mpr ⟨b, hbB, rfl⟩⟩

/-! ### Lemma 1(2): symmetric sets are good -/

lemma pow_three_odd (q : ℕ) : Odd (3 ^ q) := by
  exact Odd.pow (by decide : Odd 3)

private lemma pow_three_ne_two_mul (Q x : ℕ) (hQ : Odd Q) : x ≠ Q - x := by
  intro h
  rcases hQ with ⟨k, hk⟩
  omega

lemma lemma1_symmetric {q Q : ℕ} (hQ : Q = 3 ^ q) (hQodd : Odd Q) {X : Finset ℕ}
    (hXsub : X ⊆ Finset.Icc 1 (Q - 1))
    (hXsym : X.image (fun x => Q - x) = X) : IsGoodPartition X
      ((X.filter (fun x => x < Q - x)).image (fun x => ({x, Q - x} : Finset ℕ))) := by
  let P := (X.filter (fun x => x < Q - x)).image (fun x => ({x, Q - x} : Finset ℕ))
  have hpair_good : ∀ A ∈ P, GoodPart A := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
    obtain ⟨hxX, hxlt⟩ := Finset.mem_filter.mp hx
    have hx1 := (Finset.mem_Icc.mp (hXsub hxX)).1
    have hxQ := (Finset.mem_Icc.mp (hXsub hxX)).2
    refine ⟨?_, ?_, ⟨q, ?_⟩⟩
    · exact ⟨x, by simp⟩
    · simp [pow_three_ne_two_mul Q x hQodd]
    · have hxleQ : x ≤ Q := by omega
      have hsubadd : Q - x + x = Q := Nat.sub_add_cancel hxleQ
      simp [pow_three_ne_two_mul Q x hQodd]
      omega
  have hpair_disj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := by
      intro h
      apply hne
      rw [h]
    rw [Finset.disjoint_left]
    intro z hzA hzB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzA hzB
    have hxlt := (Finset.mem_filter.mp hx).2
    have hylt := (Finset.mem_filter.mp hy).2
    have hxQ := (Finset.mem_Icc.mp (hXsub (Finset.mem_filter.mp hx).1)).2
    have hyQ := (Finset.mem_Icc.mp (hXsub (Finset.mem_filter.mp hy).1)).2
    rcases hzA with rfl | rfl
    · rcases hzB with hzy | hzy
      · exact hxy hzy
      · omega
    · rcases hzB with hzy | hzy
      · omega
      · have hxy' : x = y := by omega
        exact hxy hxy'
  refine ⟨hpair_good, hpair_disj, ?_⟩
  ext z
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
    rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
    have hzA' : z = x ∨ z = Q - x := by simpa using hzA
    rcases hzA' with rfl | rfl
    · exact (Finset.mem_filter.mp hx).1
    · rw [← hXsym]
      exact Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩
  · intro hzX
    have hz1 := (Finset.mem_Icc.mp (hXsub hzX)).1
    have hzQ := (Finset.mem_Icc.mp (hXsub hzX)).2
    have hne : z ≠ Q - z := pow_three_ne_two_mul Q z hQodd
    by_cases hlt : z < Q - z
    · exact Finset.mem_biUnion.mpr ⟨{z, Q - z},
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzX, hlt⟩, rfl⟩,
        by simp⟩
    · have hgt : Q - z < z := by omega
      have hzcompX : Q - z ∈ X := by
        rw [← hXsym]
        exact Finset.mem_image.mpr ⟨z, hzX, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨{Q - z, Q - (Q - z)},
        Finset.mem_image.mpr ⟨Q - z, Finset.mem_filter.mpr ⟨hzcompX, by omega⟩, rfl⟩,
        by simp; omega⟩

/-! ### Lemma 1(3): reflection decomposition -/

def reflE (T : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (T - 1)).filter (fun x => x ∉ D ∧ T - x ∉ D)

def reflF (T : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.filter (fun d => T - d ∉ D)

def reflR (T j : ℕ) (D W : Finset ℕ) : Finset ℕ :=
  (Finset.Icc T (T + j) ∪ D.image (fun d => T - d)) \ W

lemma refl_not_mem_image {T x : ℕ} {D : Finset ℕ}
    (hxpos : 1 ≤ x)
    (hTxD : T - x ∉ D) : x ∉ D.image (fun d => T - d) := by
  intro hx
  rcases Finset.mem_image.mp hx with ⟨d, hdD, hdx⟩
  have hdleT : d ≤ T := by
    by_contra h
    have hz : T - d = 0 := Nat.sub_eq_zero_of_le (by omega)
    omega
  have : T - x = d := by omega
  exact hTxD (this.symm ▸ hdD)

lemma lemma1_reflection (t j : ℕ) {T : ℕ} {D W : Finset ℕ}
    (hT : T = 3 ^ t) (hTpos : 3 ≤ T) (hD : D ⊆ Finset.Icc 1 (T - 1))
    (hW : W ⊆ Finset.Icc (T + 1) (T + j) ∪ D.image (fun d => T - d)) :
    (Finset.Icc 1 (T + j)) \ W = reflE T D ∪ reflF T D ∪ reflR T j D W ∧
    Disjoint (reflE T D) (reflF T D) ∧
    Disjoint (reflE T D) (reflR T j D W) ∧
    Disjoint (reflF T D) (reflR T j D W) ∧
    (reflE T D).image (fun x => T - x) = reflE T D := by
  have hE_sub : reflE T D ⊆ (Finset.Icc 1 (T + j)) \ W := by
    intro x hx
    obtain ⟨hxI, hxD, hTxD⟩ := by simpa [reflE] using hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hxI.1, by omega⟩, ?_⟩
    intro hxW
    rcases Finset.mem_union.mp (hW hxW) with hxUp | hxImg
    · have := (Finset.mem_Icc.mp hxUp).1
      omega
    · exact refl_not_mem_image hxI.1 hTxD hxImg
  have hF_sub : reflF T D ⊆ (Finset.Icc 1 (T + j)) \ W := by
    intro x hx
    obtain ⟨hxD, hTxD⟩ := by simpa [reflF] using hx
    have hxI := hD hxD
    have hxlo : 1 ≤ x := (Finset.mem_Icc.mp hxI).1
    have hxhi : x ≤ T - 1 := (Finset.mem_Icc.mp hxI).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hxlo, by omega⟩, ?_⟩
    intro hxW
    rcases Finset.mem_union.mp (hW hxW) with hxUp | hxImg
    · have := (Finset.mem_Icc.mp hxUp).1
      omega
    · rcases Finset.mem_image.mp hxImg with ⟨d, hdD, hdx⟩
      have hdI := hD hdD
      have : T - x = d := by omega
      exact hTxD (this.symm ▸ hdD)
  have hR_sub : reflR T j D W ⊆ (Finset.Icc 1 (T + j)) \ W := by
    intro x hx
    have hx' : ((T ≤ x ∧ x ≤ T + j) ∨ ∃ a ∈ D, T - a = x) ∧ x ∉ W := by simpa [reflR] using hx
    obtain ⟨hxBase, hxnotW⟩ := hx'
    refine Finset.mem_sdiff.mpr ⟨?_, hxnotW⟩
    rcases hxBase with hxUp | hxImg
    · exact Finset.mem_Icc.mpr ⟨by omega, hxUp.2⟩
    · rcases hxImg with ⟨d, hdD, hdx⟩
      subst hdx
      have hdI := hD hdD
      have hdlo : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hdhi : d ≤ T - 1 := (Finset.mem_Icc.mp hdI).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hunion : (Finset.Icc 1 (T + j)) \ W =
      reflE T D ∪ reflF T D ∪ reflR T j D W := by
    ext z
    constructor
    · intro hz
      have hzI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hz).1
      have hznotW := (Finset.mem_sdiff.mp hz).2
      rw [Finset.mem_union, Finset.mem_union]
      by_cases hzT : z < T
      · by_cases hzD : z ∈ D
        · by_cases hTzD : T - z ∉ D
          · exact Or.inl (Or.inr (by simpa [reflF] using And.intro hzD hTzD))
          · exact Or.inr (by
              simp only [reflR, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
              refine ⟨?_, hznotW⟩
              right
              exact ⟨T - z, not_not.mp hTzD, by omega⟩)
        · by_cases hTzD : T - z ∉ D
          · exact Or.inl (Or.inl (by
              simp only [reflE, Finset.mem_filter]
              exact ⟨Finset.mem_Icc.mpr ⟨hzI.1, by omega⟩, hzD, hTzD⟩))
          · exact Or.inr (by
              simp only [reflR, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
              refine ⟨?_, hznotW⟩
              right
              exact ⟨T - z, not_not.mp hTzD, by omega⟩)
      · exact Or.inr (by
          simp only [reflR, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
          refine ⟨?_, hznotW⟩
          left
          exact Finset.mem_Icc.mpr ⟨by omega, hzI.2⟩)
    · intro hz
      have hz' : (z ∈ reflE T D ∨ z ∈ reflF T D) ∨ z ∈ reflR T j D W := by
        simpa only [Finset.mem_union] using hz
      rcases hz' with (hzE | hzF) | hzR
      · exact hE_sub hzE
      · exact hF_sub hzF
      · exact hR_sub hzR
  have hEF : Disjoint (reflE T D) (reflF T D) := by
    rw [Finset.disjoint_left]
    intro z hzE hzF
    have hzE' : (1 ≤ z ∧ z ≤ T - 1) ∧ z ∉ D ∧ T - z ∉ D := by
      simpa [reflE] using hzE
    have hzF' : z ∈ D ∧ T - z ∉ D := by
      simpa [reflF] using hzF
    exact hzE'.2.1 hzF'.1
  have hER : Disjoint (reflE T D) (reflR T j D W) := by
    rw [Finset.disjoint_left]
    intro z hzE hzR
    obtain ⟨hzI, hzD, hTzD⟩ := by simpa [reflE] using hzE
    have hzR' : ((T ≤ z ∧ z ≤ T + j) ∨ ∃ a ∈ D, T - a = z) ∧ z ∉ W := by
      simpa [reflR] using hzR
    rcases hzR'.1 with hzUp | ⟨d, hdD, hdz⟩
    · omega
    · have : z ∈ D.image (fun d => T - d) := Finset.mem_image.mpr ⟨d, hdD, hdz⟩
      exact refl_not_mem_image hzI.1 hTzD this
  have hFR : Disjoint (reflF T D) (reflR T j D W) := by
    rw [Finset.disjoint_left]
    intro z hzF hzR
    obtain ⟨hzD, hTzD⟩ := by simpa [reflF] using hzF
    have hzI := hD hzD
    have hzR' : ((T ≤ z ∧ z ≤ T + j) ∨ ∃ a ∈ D, T - a = z) ∧ z ∉ W := by
      simpa [reflR] using hzR
    rcases hzR'.1 with hzUp | ⟨d, hdD, hdz⟩
    · have hzI' := hD hzD
      have hzhi := (Finset.mem_Icc.mp hzI').2
      omega
    · have hdhi : d ≤ T - 1 := (Finset.mem_Icc.mp (hD hdD)).2
      have hzhi : z ≤ T - 1 := (Finset.mem_Icc.mp hzI).2
      have : T - z = d := by omega
      exact hTzD (this.symm ▸ hdD)
  have hEsym : (reflE T D).image (fun x => T - x) = reflE T D := by
    ext z
    simp only [reflE, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxI, hxD, hTxD⟩, rfl⟩
      have hx1 := (Finset.mem_Icc.mp hxI).1
      have hx2 := (Finset.mem_Icc.mp hxI).2
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hTxD,
        by simpa [show T - (T - x) = x by omega] using hxD⟩
    · rintro ⟨hzI, hzD, hTzD⟩
      have hz1 := (Finset.mem_Icc.mp hzI).1
      have hz2 := (Finset.mem_Icc.mp hzI).2
      refine ⟨T - z, ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩, by omega⟩
      · simpa [show T - (T - z) = z by omega] using hTzD
      · simpa [show T - (T - z) = z by omega] using hzD
  exact ⟨hunion, hEF, hER, hFR, hEsym⟩

/-! ### Lemma 2: prescribed-sum matchings of [1, 2k] -/

private def Sk (k : ℕ) : Finset ℕ := (Finset.Icc 1 k).image (fun i => k + 2 * i)

private def Mstd (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 k).image (fun i => ({i, k + i} : Finset ℕ))

private abbrev IsKMatching (k : ℕ) (M : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ M, A.card = 2) ∧
  (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
  M.biUnion id = Finset.Icc 1 (2 * k) ∧
  M.image (fun A => A.sum id) = Sk k

private lemma pair_card_two {a b : ℕ} (h : a ≠ b) : ({a, b} : Finset ℕ).card = 2 := by
  simp [h]

private lemma pair_sum {a b : ℕ} (h : a ≠ b) : ({a, b} : Finset ℕ).sum id = a + b := by
  simp [h]

private lemma Mstd_matching (k : ℕ) (hk : 1 ≤ k) : IsKMatching k (Mstd k) := by
  have hinj : Set.InjOn (fun i : ℕ => ({i, k + i} : Finset ℕ)) (Finset.Icc 1 k : Set ℕ) := by
    intro i hi j hj hEq
    have hij : i = j := by
      have hi_mem : i ∈ ({j, k + j} : Finset ℕ) := by
        simpa [hEq] using (by simp : i ∈ ({i, k + i} : Finset ℕ))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
      rcases hi_mem with h | h
      · exact h
      · have hi1 := (Finset.mem_Icc.mp hi).1
        have hik := (Finset.mem_Icc.mp hi).2
        have hj1 := (Finset.mem_Icc.mp hj).1
        omega
    exact hij
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
    exact pair_card_two (by have := (Finset.mem_Icc.mp hi).1; omega)
  · intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, hj, rfl⟩
    have hij : i ≠ j := by
      intro h
      apply hne
      rw [h]
    rw [Finset.disjoint_left]
    intro z hzA hzB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzA hzB
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hik := (Finset.mem_Icc.mp hi).2
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hjk := (Finset.mem_Icc.mp hj).2
    have hij' : i = j := by
      rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB <;> omega
    exact hij hij'
  · ext z
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
      rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      have hzA' : z = i ∨ z = k + i := by simpa using hzA
      rcases hzA' with rfl | rfl
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩
      · exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
          by have := (Finset.mem_Icc.mp hi).2; omega⟩
    · intro hz
      have hzI := Finset.mem_Icc.mp hz
      by_cases hzk : z ≤ k
      · exact Finset.mem_biUnion.mpr ⟨{z, k + z},
          Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨hzI.1, hzk⟩, rfl⟩, by simp⟩
      · have hzpos : 1 ≤ z - k := by omega
        have hzle : z - k ≤ k := by omega
        exact Finset.mem_biUnion.mpr ⟨{z - k, k + (z - k)},
          Finset.mem_image.mpr ⟨z - k, Finset.mem_Icc.mpr ⟨hzpos, hzle⟩, rfl⟩,
          by simp; omega⟩
  · ext s
    constructor
    · intro hs
      rcases Finset.mem_image.mp hs with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      rw [pair_sum (by have := (Finset.mem_Icc.mp hi).1; omega)]
      exact Finset.mem_image.mpr ⟨i, hi, by ring⟩
    · intro hs
      rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
      exact Finset.mem_image.mpr ⟨{i, k + i},
        Finset.mem_image.mpr ⟨i, hi, rfl⟩,
        by rw [pair_sum (by have := (Finset.mem_Icc.mp hi).1; omega)]; ring⟩


/-! ### Lemma 4 (small cases): explicit N-involution configurations -/

def DeltaSet (N : ℕ) (M : Finset (Finset ℕ)) : Finset ℤ :=
  ({((2 * N - 2 : ℕ) : ℤ)} : Finset ℤ) ∪
    (M.image (fun A => A.sum (fun x => (x : ℤ)) - (2 * N + 1 : ℤ)))

/-- An N-involution configuration: a perfect matching M of [1, 2N-2] with
distinct pair sums, whose Δ-set is a balanced set of N integers bounded by
2N-2 with even positive elements. -/
abbrev IsInvConfig (N : ℕ) (M : Finset (Finset ℕ)) (B : Finset (Finset ℤ)) : Prop :=
  (∀ A ∈ M, A.card = 2 ∧ A ⊆ Finset.Icc 1 (2 * N - 2)) ∧
  (∀ A ∈ M, ∀ C ∈ M, A ≠ C → Disjoint A C) ∧
  M.biUnion id = Finset.Icc 1 (2 * N - 2) ∧
  (M.image (fun A => A.sum id)).card = M.card ∧ M.card = N - 1 ∧
  (DeltaSet N M).card = N ∧ IsBalancedPartition (DeltaSet N M) B ∧
  (∀ δ ∈ DeltaSet N M, |δ| ≤ (2 * N - 2 : ℕ) ∧ (0 < δ → Even δ))

#print axioms ProofGen.GurvichNaumova.f_ge_three_of_ge_fifteen_le_twenty


private def M4 : Finset (Finset ℕ) :=
  {({1, 4} : Finset ℕ), ({2, 5} : Finset ℕ), ({3, 6} : Finset ℕ)}

private def B4 : Finset (Finset ℤ) :=
  {({-4, -2, 6} : Finset ℤ), ({0} : Finset ℤ)}

theorem inv_config_four : ∃ M B, IsInvConfig 4 M B := by
  refine ⟨M4, B4, ?_⟩
  unfold IsInvConfig IsBalancedPartition IsBalancedBlock
  decide

/-- Second N=4 matching of Lemma 4 (paper Π₂): same Δ-set and partition as Π₁. -/
private def M4b : Finset (Finset ℕ) :=
  {({1, 6} : Finset ℕ), ({2, 3} : Finset ℕ), ({4, 5} : Finset ℕ)}

/-- Third N=4 matching of Lemma 4 (paper Π₃). -/
private def M4c : Finset (Finset ℕ) :=
  {({1, 3} : Finset ℕ), ({2, 6} : Finset ℕ), ({4, 5} : Finset ℕ)}

private def B4c : Finset (Finset ℤ) :=
  {({-5, -1, 6} : Finset ℤ), ({0} : Finset ℤ)}

/-- Lemma 4, N = 4: the three explicit involution configurations are valid and
    pairwise distinct (their perfect matchings differ). -/
theorem inv_config_four_three :
    IsInvConfig 4 M4 B4 ∧ IsInvConfig 4 M4b B4 ∧ IsInvConfig 4 M4c B4c ∧
    (M4, B4) ≠ (M4b, B4) ∧ (M4, B4) ≠ (M4c, B4c) ∧ (M4b, B4) ≠ (M4c, B4c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsInvConfig IsBalancedPartition IsBalancedBlock; decide
  · unfold IsInvConfig IsBalancedPartition IsBalancedBlock; decide
  · unfold IsInvConfig IsBalancedPartition IsBalancedBlock; decide
  all_goals decide

#print axioms ProofGen.GurvichNaumova.inv_config_four_three


private def M7 : Finset (Finset ℕ) :=
  {({1, 2} : Finset ℕ), ({3, 4} : Finset ℕ), ({5, 6} : Finset ℕ),
    ({7, 8} : Finset ℕ), ({9, 10} : Finset ℕ), ({11, 12} : Finset ℕ)}

private def B7 : Finset (Finset ℤ) :=
  {({-12, 4, 8} : Finset ℤ), ({-8, -4, 12} : Finset ℤ), ({0} : Finset ℤ)}

theorem inv_config_seven : ∃ M B, IsInvConfig 7 M B := by
  refine ⟨M7, B7, ?_⟩
  unfold IsInvConfig IsBalancedPartition IsBalancedBlock
  decide

/-- Second N=7 matching of Lemma 4 (paper Π₂). -/
private def M7b : Finset (Finset ℕ) :=
  {({1, 2} : Finset ℕ), ({3, 5} : Finset ℕ), ({4, 6} : Finset ℕ),
    ({7, 8} : Finset ℕ), ({9, 10} : Finset ℕ), ({11, 12} : Finset ℕ)}

private def B7b : Finset (Finset ℤ) :=
  {({-12, 4, 8} : Finset ℤ), ({-7, -5, 12} : Finset ℤ), ({0} : Finset ℤ)}

/-- Third N=7 matching of Lemma 4 (paper Π₃). -/
private def M7c : Finset (Finset ℕ) :=
  {({1, 3} : Finset ℕ), ({2, 5} : Finset ℕ), ({4, 10} : Finset ℕ),
    ({6, 11} : Finset ℕ), ({7, 8} : Finset ℕ), ({9, 12} : Finset ℕ)}

private def B7c : Finset (Finset ℤ) :=
  {({-11, -1, 12} : Finset ℤ), ({-8, 2, 6} : Finset ℤ), ({0} : Finset ℤ)}

/-- Lemma 4, N = 7: the three explicit involution configurations are valid and
    pairwise distinct (their perfect matchings differ). -/
theorem inv_config_seven_three :
    IsInvConfig 7 M7 B7 ∧ IsInvConfig 7 M7b B7b ∧ IsInvConfig 7 M7c B7c ∧
    (M7, B7) ≠ (M7b, B7b) ∧ (M7, B7) ≠ (M7c, B7c) ∧ (M7b, B7b) ≠ (M7c, B7c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsInvConfig IsBalancedPartition IsBalancedBlock; decide
  · unfold IsInvConfig IsBalancedPartition IsBalancedBlock; decide
  · unfold IsInvConfig IsBalancedPartition IsBalancedBlock; decide
  all_goals decide

#print axioms ProofGen.GurvichNaumova.inv_config_seven_three


private def M13 : Finset (Finset ℕ) :=
  {({1, 13} : Finset ℕ), ({2, 14} : Finset ℕ), ({3, 12} : Finset ℕ),
    ({4, 15} : Finset ℕ), ({23, 24} : Finset ℕ)} ∪
    (Finset.Icc 5 11).image (fun x => ({x, x + 11} : Finset ℕ))

private def B13 : Finset (Finset ℤ) :=
  {({-13, -11, 24} : Finset ℤ), ({-12, -8, 20} : Finset ℤ),
    ({-6, 2, 4} : Finset ℤ), ({-4, -2, 6} : Finset ℤ), ({0} : Finset ℤ)}

theorem inv_config_thirteen : ∃ M B, IsInvConfig 13 M B := by
  refine ⟨M13, B13, ?_⟩
  unfold IsInvConfig IsBalancedPartition IsBalancedBlock
  decide

#print axioms ProofGen.GurvichNaumova.inv_config_four
#print axioms ProofGen.GurvichNaumova.inv_config_seven
#print axioms ProofGen.GurvichNaumova.inv_config_thirteen

/-- Adjacent involution σ_adj on [1,24] for N = 13 (paper Case 3, M = 6). -/
private def M13adj : Finset (Finset ℕ) :=
  {({1, 2} : Finset ℕ), ({3, 4} : Finset ℕ), ({5, 6} : Finset ℕ),
    ({7, 8} : Finset ℕ), ({9, 10} : Finset ℕ), ({11, 12} : Finset ℕ),
    ({13, 14} : Finset ℕ), ({15, 16} : Finset ℕ), ({17, 18} : Finset ℕ),
    ({19, 20} : Finset ℕ), ({21, 22} : Finset ℕ), ({23, 24} : Finset ℕ)}

/-- 4·B₁(6): the first scaled balanced partition of Δ_adj = 4[-6,6]. -/
private def B13a : Finset (Finset ℤ) :=
  {({-24, 4, 20} : Finset ℤ), ({-20, 8, 12} : Finset ℤ),
    ({-16, -8, 24} : Finset ℤ), ({-12, -4, 16} : Finset ℤ), ({0} : Finset ℤ)}

/-- 4·B₂(6): the second scaled balanced partition of Δ_adj = 4[-6,6]. -/
private def B13b : Finset (Finset ℤ) :=
  {({-20, -4, 24} : Finset ℤ), ({-12, -8, 20} : Finset ℤ),
    ({-24, 8, 16} : Finset ℤ), ({-16, 4, 12} : Finset ℤ), ({0} : Finset ℤ)}

/-- Lemma 4, N = 13: two configurations share σ_adj with distinct partitions
    4·B₁(6), 4·B₂(6), and the third uses σ_BB (M13, B13). All three are valid
    and pairwise distinct. -/
theorem inv_config_thirteen_three :
    IsInvConfig 13 M13adj B13a ∧ IsInvConfig 13 M13adj B13b ∧
    IsInvConfig 13 M13 B13 ∧
    (M13adj, B13a) ≠ (M13adj, B13b) ∧
    (M13adj, B13a) ≠ (M13, B13) ∧
    (M13adj, B13b) ≠ (M13, B13) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsInvConfig IsBalancedPartition IsBalancedBlock; decide
  · unfold IsInvConfig IsBalancedPartition IsBalancedBlock; decide
  · unfold IsInvConfig IsBalancedPartition IsBalancedBlock; decide
  all_goals decide

#print axioms ProofGen.GurvichNaumova.inv_config_thirteen_three

/-! ### Lemma 3(2): explicit balanced partitions for L = 4, 6 -/

open scoped Classical in
noncomputable def balancedPartitions (L : ℕ) : Finset (Finset (Finset ℤ)) :=
  ((Finset.Icc (-(L : ℤ)) (L : ℤ)).powerset.powerset).filter
    (fun Bs => IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) Bs)

noncomputable def b (L : ℕ) : ℕ := (balancedPartitions L).card

private lemma mem_balancedPartitions_iff {L : ℕ} {Bs : Finset (Finset ℤ)} :
    Bs ∈ balancedPartitions L ↔
      IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) Bs := by
  classical
  simp only [balancedPartitions, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Finset.mem_powerset]
    intro B hB
    rw [Finset.mem_powerset]
    intro z hz
    have hz' : z ∈ Bs.biUnion id := Finset.mem_biUnion.mpr ⟨B, hB, hz⟩
    rwa [h.2.2] at hz'

private lemma two_le_b_of {L : ℕ} {B₁ B₂ : Finset (Finset ℤ)}
    (h₁ : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B₁)
    (h₂ : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B₂)
    (hne : B₁ ≠ B₂) : 2 ≤ b L := by
  classical
  unfold b
  have hsub : (insert B₁ ({B₂} : Finset (Finset (Finset ℤ)))) ⊆ balancedPartitions L := by
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact mem_balancedPartitions_iff.mpr h₁
    · exact mem_balancedPartitions_iff.mpr h₂
  have hcard : (insert B₁ ({B₂} : Finset (Finset (Finset ℤ)))).card = 2 := by simp [hne]
  rw [← hcard]
  exact Finset.card_le_card hsub

private def Bal4a : Finset (Finset ℤ) :=
  {({-3, 1, 2} : Finset ℤ), ({-2, -1, 3} : Finset ℤ), ({-4, 0, 4} : Finset ℤ)}

private def Bal4b : Finset (Finset ℤ) :=
  {({-4, 1, 3} : Finset ℤ), ({-3, -1, 4} : Finset ℤ), ({-2, 0, 2} : Finset ℤ)}

private def Bal6a : Finset (Finset ℤ) :=
  {({-6, 1, 5} : Finset ℤ), ({-5, 2, 3} : Finset ℤ), ({-4, -2, 6} : Finset ℤ),
    ({-3, -1, 4} : Finset ℤ), ({0} : Finset ℤ)}

private def Bal6b : Finset (Finset ℤ) :=
  {({-5, -1, 6} : Finset ℤ), ({-3, -2, 5} : Finset ℤ), ({-6, 2, 4} : Finset ℤ),
    ({-4, 1, 3} : Finset ℤ), ({0} : Finset ℤ)}

theorem two_le_b_four : 2 ≤ b 4 := by
  apply two_le_b_of (B₁ := Bal4a) (B₂ := Bal4b)
  · unfold IsBalancedPartition IsBalancedBlock Bal4a
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal4b
    decide
  · decide

theorem two_le_b_six : 2 ≤ b 6 := by
  apply two_le_b_of (B₁ := Bal6a) (B₂ := Bal6b)
  · unfold IsBalancedPartition IsBalancedBlock Bal6a
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal6b
    decide
  · decide

/-! ### Lemma 4: trivial N = 1 configuration -/

private def M1 : Finset (Finset ℕ) := ∅
private def B1 : Finset (Finset ℤ) := {({0} : Finset ℤ)}

theorem inv_config_one : ∃ M B, IsInvConfig 1 M B := by
  refine ⟨M1, B1, ?_⟩
  unfold IsInvConfig IsBalancedPartition IsBalancedBlock DeltaSet M1 B1
  decide

#print axioms ProofGen.GurvichNaumova.two_le_b_four
#print axioms ProofGen.GurvichNaumova.two_le_b_six
#print axioms ProofGen.GurvichNaumova.inv_config_one

/-! ### Lemma 2 (finite base certificates): explicit k-matchings -/

private def M3 : Finset (Finset ℕ) :=
  {({1, 6} : Finset ℕ), ({2, 3} : Finset ℕ), ({4, 5} : Finset ℕ)}

private def M5 : Finset (Finset ℕ) :=
  {({1, 6} : Finset ℕ), ({2, 9} : Finset ℕ), ({3, 10} : Finset ℕ),
    ({4, 5} : Finset ℕ), ({7, 8} : Finset ℕ)}

private def KM7 : Finset (Finset ℕ) :=
  {({1, 8} : Finset ℕ), ({2, 9} : Finset ℕ), ({3, 12} : Finset ℕ),
    ({4, 13} : Finset ℕ), ({5, 14} : Finset ℕ), ({6, 7} : Finset ℕ),
    ({10, 11} : Finset ℕ)}

private def M8 : Finset (Finset ℕ) :=
  {({1, 9} : Finset ℕ), ({2, 12} : Finset ℕ), ({3, 13} : Finset ℕ),
    ({4, 8} : Finset ℕ), ({5, 15} : Finset ℕ), ({6, 16} : Finset ℕ),
    ({7, 11} : Finset ℕ), ({10, 14} : Finset ℕ)}

theorem matching_three : IsKMatching 3 M3 := by
  unfold IsKMatching Sk M3
  decide

theorem matching_five : IsKMatching 5 M5 := by
  unfold IsKMatching Sk M5
  decide

theorem matching_seven : IsKMatching 7 KM7 := by
  unfold IsKMatching Sk KM7
  decide

theorem matching_eight : IsKMatching 8 M8 := by
  unfold IsKMatching Sk M8
  decide

#print axioms ProofGen.GurvichNaumova.matching_three
#print axioms ProofGen.GurvichNaumova.matching_five
#print axioms ProofGen.GurvichNaumova.matching_seven
#print axioms ProofGen.GurvichNaumova.matching_eight
/-! ### Lemma 2(3a): reflection of a prescribed-sum matching -/

private def reflNat (k x : ℕ) : ℕ := 2 * k + 1 - x

private def Mref (k : ℕ) (M : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  M.image (fun A => A.image (reflNat k))

private lemma reflNat_mem_Icc {k x : ℕ} (hx : x ∈ Finset.Icc 1 (2 * k)) :
    reflNat k x ∈ Finset.Icc 1 (2 * k) := by
  unfold reflNat
  exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hx).2; omega,
    by have := (Finset.mem_Icc.mp hx).1; omega⟩

private lemma reflNat_involutive {k x : ℕ} (hx : x ≤ 2 * k + 1) :
    reflNat k (reflNat k x) = x := by
  unfold reflNat
  omega

private lemma reflNat_sum_pair {k : ℕ} {A : Finset ℕ}
    (hA : ∀ x ∈ A, x ≤ 2 * k) :
    (A.image (reflNat k)).sum id = A.card * (2 * k + 1) - A.sum id := by
  have hinj : Set.InjOn (reflNat k) (A : Set ℕ) := by
    intro x hx y hy hEq
    have hxle : x ≤ 2 * k := hA x hx
    have hyle : y ≤ 2 * k := hA y hy
    have hx1 : x ≤ 2 * k + 1 := by omega
    have hy1 : y ≤ 2 * k + 1 := by omega
    have h1 := reflNat_involutive (x := x) hx1
    have h2 := reflNat_involutive (x := y) hy1
    rw [← h1, ← h2, hEq]
  rw [Finset.sum_image hinj]
  have hZ : (((∑ x ∈ A, reflNat k x) : ℕ) : ℤ) =
        (A.card : ℤ) * (2 * k + 1) - (A.sum (fun x => (x : ℤ)) : ℤ) := by
      calc
        (((∑ x ∈ A, reflNat k x) : ℕ) : ℤ) = ∑ x ∈ A, (reflNat k x : ℤ) := by simp
        _ = ∑ x ∈ A, ((2 * k + 1 : ℤ) - (x : ℤ)) := by
          apply Finset.sum_congr rfl
          intro x hx
          unfold reflNat
          have := hA x hx
          omega
        _ = (∑ x ∈ A, (2 * k + 1 : ℤ)) - ∑ x ∈ A, (x : ℤ) :=
          Finset.sum_sub_distrib (s := A) (fun _ => (2 * k + 1 : ℤ)) (fun x => (x : ℤ))
        _ = (A.card : ℤ) * (2 * k + 1) - (A.sum (fun x => (x : ℤ)) : ℤ) := by
          simp
  have hle : (∑ x ∈ A, x) ≤ A.card * (2 * k + 1) := by
    calc
      A.sum id ≤ ∑ x ∈ A, (2 * k + 1) := Finset.sum_le_sum (fun x hx => le_trans (hA x hx) (by omega))
      _ = A.card * (2 * k + 1) := by simp [mul_comm]
  have hcast_sum : (A.sum (fun x : ℕ => x) : ℤ) = ∑ x ∈ A, (x : ℤ) := by simp
  have hright : ((A.card * (2 * k + 1) - ∑ x ∈ A, x : ℕ) : ℤ) =
      (A.card : ℤ) * (2 * k + 1) - ∑ x ∈ A, (x : ℤ) := by
    rw [Nat.cast_sub hle]
    simp
  rw [hcast_sum] at hZ
  exact Nat.cast_injective (hZ.trans hright.symm)

private lemma reflNat_maps_Sk {k s : ℕ} (hs : s ∈ Sk k) :
    4 * k + 2 - s ∈ Sk k := by
  rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hj2 := (Finset.mem_Icc.mp hj).2
  refine Finset.mem_image.mpr ⟨k + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  omega

lemma Mref_matching (k : ℕ) {M : Finset (Finset ℕ)}
    (hM : IsKMatching k M) : IsKMatching k (Mref k M) := by
  have hsub : ∀ A ∈ M, A ⊆ Finset.Icc 1 (2 * k) := by
    intro A hA z hz
    have hz' : z ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hz⟩
    rwa [hM.2.2.1] at hz'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    have hBcard := hM.1 B hB
    have hinj : Set.InjOn (reflNat k) (B : Set ℕ) := by
      intro x hx y hy hEq'
      have hxle : x ≤ 2 * k := (Finset.mem_Icc.mp (hsub B hB hx)).2
      have hyle : y ≤ 2 * k := (Finset.mem_Icc.mp (hsub B hB hy)).2
      have hx1 : x ≤ 2 * k + 1 := by omega
      have hy1 : y ≤ 2 * k + 1 := by omega
      have h1 := reflNat_involutive (x := x) hx1
      have h2 := reflNat_involutive (x := y) hy1
      rw [← h1, ← h2, hEq']
    rw [Finset.card_image_of_injOn hinj, hBcard]
  · intro A hA C hC hne
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
    have hBD : B ≠ D := by intro h; apply hne; rw [h]
    have hdisj := hM.2.1 B hB D hD hBD
    rw [Finset.disjoint_left]
    intro z hzA hzC
    rcases Finset.mem_image.mp hzA with ⟨b, hb, hbz⟩
    rcases Finset.mem_image.mp hzC with ⟨d, hd, hdz⟩
    have hble := (Finset.mem_Icc.mp (hsub B hB hb)).2
    have hdle := (Finset.mem_Icc.mp (hsub D hD hd)).2
    have hbd : b = d := by unfold reflNat at hbz hdz; omega
    exact (Finset.disjoint_left.mp hdisj) hb (hbd ▸ hd)
  · ext z
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
      rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      rcases Finset.mem_image.mp hzA with ⟨b, hb, rfl⟩
      exact reflNat_mem_Icc (hsub B hB hb)
    · intro hz
      let w := reflNat k z
      have hw : w ∈ Finset.Icc 1 (2 * k) := reflNat_mem_Icc hz
      have hwB : w ∈ M.biUnion id := by rwa [hM.2.2.1]
      obtain ⟨B, hB, hwBmem⟩ := Finset.mem_biUnion.mp hwB
      have hzle : z ≤ 2 * k := (Finset.mem_Icc.mp hz).2
      have hz1 : z ≤ 2 * k + 1 := by omega
      have hzw : reflNat k w = z := by
        simp [w, reflNat_involutive (x := z) hz1]
      have hwBmem' : w ∈ B := by simpa using hwBmem
      have hwImg : reflNat k w ∈ B.image (reflNat k) :=
        Finset.mem_image.mpr ⟨w, hwBmem', rfl⟩
      rw [← hzw]
      have hmem : B.image (reflNat k) ∈ Mref k M := Finset.mem_image.mpr ⟨B, hB, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨B.image (reflNat k), hmem, by simpa using hwImg⟩
  · ext s
    constructor
    · intro hs
      rcases Finset.mem_image.mp hs with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      have hBcard := hM.1 B hB
      have hsumB : B.sum id ∈ Sk k := by
        rw [← hM.2.2.2]
        exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
      rw [reflNat_sum_pair (fun x hx => (Finset.mem_Icc.mp (hsub B hB hx)).2)]
      rw [hBcard]
      have : 2 * (2 * k + 1) - B.sum id = 4 * k + 2 - B.sum id := by ring_nf
      rw [this]
      exact reflNat_maps_Sk hsumB
    · intro hs
      have hs0 : 4 * k + 2 - s ∈ Sk k := reflNat_maps_Sk hs
      have hsle : s ≤ 4 * k + 2 := by
        rcases Finset.mem_image.mp hs0 with ⟨j, hj, hEq⟩
        have := (Finset.mem_Icc.mp hj).1
        omega
      rw [← hM.2.2.2] at hs0
      rcases Finset.mem_image.mp hs0 with ⟨B, hB, hsumB⟩
      refine Finset.mem_image.mpr ⟨B.image (reflNat k),
        Finset.mem_image.mpr ⟨B, hB, rfl⟩, ?_⟩
      rw [reflNat_sum_pair (fun x hx => (Finset.mem_Icc.mp (hsub B hB hx)).2)]
      rw [hM.1 B hB]
      rw [hsumB, show 2 * (2 * k + 1) = 4 * k + 2 by ring]
      exact Nat.sub_sub_self hsle

#print axioms ProofGen.GurvichNaumova.Mref_matching

/-! ### Lemma 3(0): negation symmetry of balanced partitions -/

private lemma negZ_inj : Function.Injective (fun z : ℤ => -z) := neg_injective

private lemma neg_balanced_block {A : Finset ℤ} (hA : IsBalancedBlock A) :
    IsBalancedBlock (A.image (fun z => -z)) := by
  rcases hA with rfl | ⟨hcard, hsum⟩
  · left
    simp
  · right
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injOn negZ_inj.injOn, hcard]
    · rw [Finset.sum_image negZ_inj.injOn]
      rw [Finset.sum_neg_distrib, hsum, neg_zero]

private lemma neg_interval (L : ℕ) :
    (Finset.Icc (-(L : ℤ)) (L : ℤ)).image (fun z => -z) =
      Finset.Icc (-(L : ℤ)) (L : ℤ) := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hw).2; omega,
      by have := (Finset.mem_Icc.mp hw).1; omega⟩
  · intro hz
    exact Finset.mem_image.mpr ⟨-z, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hz).2; omega,
      by have := (Finset.mem_Icc.mp hz).1; omega⟩, by simp⟩

private lemma neg_balanced_partition {S : Finset ℤ} {Bs : Finset (Finset ℤ)}
    (h : IsBalancedPartition S Bs) :
    IsBalancedPartition (S.image (fun z => -z))
      (Bs.image (fun A => A.image (fun z => -z))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    exact neg_balanced_block (h.1 B hB)
  · intro A hA C hC hne
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
    have hBD : B ≠ D := by intro hEq; apply hne; rw [hEq]
    have hdisj := h.2.1 B hB D hD hBD
    rw [Finset.disjoint_left]
    intro z hzA hzC
    rcases Finset.mem_image.mp hzA with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hzC with ⟨d, hd, hdz⟩
    have : b = d := by linarith
    exact (Finset.disjoint_left.mp hdisj) hb (this ▸ hd)
  · ext z
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
      rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      rcases Finset.mem_image.mp hzA with ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨b, balanced_part_subset h hB hb, rfl⟩
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨b, hbS, rfl⟩
      obtain ⟨B, hB, hbB⟩ := Finset.mem_biUnion.mp
        (by rwa [h.2.2] : b ∈ Bs.biUnion id)
      have hmem : B.image (fun z => -z) ∈ Bs.image (fun A => A.image (fun z => -z)) :=
        Finset.mem_image.mpr ⟨B, hB, rfl⟩
      have hbimg : -b ∈ B.image (fun z => -z) :=
        Finset.mem_image.mpr ⟨b, hbB, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨B.image (fun z => -z), hmem, by simpa using hbimg⟩

lemma neg_balanced_interval {L : ℕ} {Bs : Finset (Finset ℤ)}
    (h : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) Bs) :
    IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ))
      (Bs.image (fun A => A.image (fun z => -z))) := by
  rw [← neg_interval L]
  exact neg_balanced_partition h

/-- Scaling a balanced block by a nonzero integer keeps it balanced. -/
private lemma scale_balanced_block {c : ℤ} (hc : c ≠ 0) {A : Finset ℤ}
    (hA : IsBalancedBlock A) :
    IsBalancedBlock (A.image (fun z => c * z)) := by
  rcases hA with rfl | ⟨hcard, hsum⟩
  · left; simp
  · right
    have hinj : Set.InjOn (fun z : ℤ => c * z) (A : Set ℤ) := by
      intro x _ y _ h; exact mul_left_cancel₀ hc h
    constructor
    · rw [Finset.card_image_of_injOn hinj, hcard]
    · rw [Finset.sum_image hinj, ← Finset.mul_sum, hsum, mul_zero]

/-- Scaling every element and every block by a nonzero integer preserves a
    balanced partition of the correspondingly scaled ambient set. -/
private lemma scale_balanced_partition {c : ℤ} (hc : c ≠ 0)
    {S : Finset ℤ} {Bs : Finset (Finset ℤ)} (h : IsBalancedPartition S Bs) :
    IsBalancedPartition (S.image (fun z => c * z))
      (Bs.image (fun A => A.image (fun z => c * z))) := by
  have hinjZ : Function.Injective (fun z : ℤ => c * z) :=
    fun x y hxy => mul_left_cancel₀ hc hxy
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    exact scale_balanced_block hc (h.1 B hB)
  · intro A hA C hC hne
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
    have hBD : B ≠ D := by intro hEq; apply hne; rw [hEq]
    have hdisj := h.2.1 B hB D hD hBD
    rw [Finset.disjoint_left]
    intro z hzA hzC
    rcases Finset.mem_image.mp hzA with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hzC with ⟨d, hd, hdz⟩
    have hd_eq : d = b := hinjZ hdz
    exact (Finset.disjoint_left.mp hdisj) hb (hd_eq ▸ hd)
  · ext z
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
      rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      rcases Finset.mem_image.mp hzA with ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨b, balanced_part_subset h hB hb, rfl⟩
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨b, hbS, rfl⟩
      obtain ⟨B, hB, hbB⟩ := Finset.mem_biUnion.mp
        (by rwa [h.2.2] : b ∈ Bs.biUnion id)
      have hmem : B.image (fun z => c * z) ∈
          Bs.image (fun A => A.image (fun z => c * z)) :=
        Finset.mem_image.mpr ⟨B, hB, rfl⟩
      have hbimg : c * b ∈ B.image (fun z => c * z) :=
        Finset.mem_image.mpr ⟨b, hbB, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨B.image (fun z => c * z), hmem, hbimg⟩

#print axioms ProofGen.GurvichNaumova.neg_balanced_interval


private lemma neg_image_image {Bs : Finset (Finset ℤ)} :
    (Bs.image (fun A => A.image (fun z => -z))).image (fun A => A.image (fun z => -z)) = Bs := by
  ext A
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨C, hC, hEqC⟩
    rcases Finset.mem_image.mp hC with ⟨B, hB, hEqB⟩
    have hAeqB : A = B := by
      rw [← hEqC, ← hEqB]
      ext z
      simp
    rwa [hAeqB]
  · intro hA
    refine Finset.mem_image.mpr ⟨A.image (fun z => -z), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
    · ext z
      simp

/-- If a balanced partition of [-L, L] differs from its negation, then `2 ≤ b L`. -/
lemma two_le_b_of_neg_ne {L : ℕ} {Bs : Finset (Finset ℤ)}
    (h : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) Bs)
    (hne : Bs.image (fun A => A.image (fun z => -z)) ≠ Bs) : 2 ≤ b L := by
  exact two_le_b_of h (neg_balanced_interval h) hne.symm

lemma two_le_b_six_via_neg : 2 ≤ b 6 := by
  apply two_le_b_of_neg_ne (Bs := Bal6a)
  · unfold IsBalancedPartition IsBalancedBlock Bal6a
    decide
  · decide

#print axioms ProofGen.GurvichNaumova.two_le_b_six_via_neg
/-! ### Lemma 2(2): alternative matching for odd k = 2m + 1 -/

private def Modd (m : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 (m - 1)).image (fun i => ({i, 2 * m + 1 + i} : Finset ℕ)) ∪
    (Finset.Icc m (2 * m - 1)).image (fun i => ({i, 2 * m + 3 + i} : Finset ℕ))) ∪
    ({({2 * m, 2 * m + 1} : Finset ℕ)} : Finset (Finset ℕ)) ∪
    {({3 * m + 1, 3 * m + 2} : Finset ℕ)}

private lemma mem_Modd {m : ℕ} {A : Finset ℕ} :
    A ∈ Modd m ↔
      (∃ i ∈ Finset.Icc 1 (m - 1), A = {i, 2 * m + 1 + i}) ∨
      (∃ i ∈ Finset.Icc m (2 * m - 1), A = {i, 2 * m + 3 + i}) ∨
      A = {2 * m, 2 * m + 1} ∨ A = {3 * m + 1, 3 * m + 2} := by
  simp only [Modd, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  constructor <;> intro h
  · rcases h with ((h1 | h2) | h3) | h4
    · rcases h1 with ⟨i, hi, hEq⟩
      exact Or.inl ⟨i, hi, hEq.symm⟩
    · rcases h2 with ⟨i, hi, hEq⟩
      exact Or.inr (Or.inl ⟨i, hi, hEq.symm⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  · rcases h with ⟨i, hi, hEq⟩ | ⟨i, hi, hEq⟩ | h3 | h4
    · exact Or.inl (Or.inl (Or.inl ⟨i, hi, hEq.symm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, hEq.symm⟩))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr h4

private lemma mem_pair_or {a b z : ℕ} (h : z ∈ ({a, b} : Finset ℕ)) :
    z = a ∨ z = b := by simpa using h

lemma Modd_matching (m : ℕ) (hm : 1 ≤ m) :
    IsKMatching (2 * m + 1) (Modd m) := by
  have hne1 : ∀ i ∈ Finset.Icc 1 (m - 1), i ≠ 2 * m + 1 + i := by
    intro i hi; have := (Finset.mem_Icc.mp hi).1; omega
  have hne2 : ∀ i ∈ Finset.Icc m (2 * m - 1), i ≠ 2 * m + 3 + i := by
    intro i hi; have := (Finset.mem_Icc.mp hi).1; omega
  have hne3 : 2 * m ≠ 2 * m + 1 := by omega
  have hne4 : 3 * m + 1 ≠ 3 * m + 2 := by omega
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [mem_Modd] at hA
    rcases hA with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl
    · exact pair_card_two (hne1 i hi)
    · exact pair_card_two (hne2 i hi)
    · exact pair_card_two hne3
    · exact pair_card_two hne4
  · intro A hA B hB hne
    rw [mem_Modd] at hA hB
    rcases hA with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl
    · have hi1 := (Finset.mem_Icc.mp hi).1
      have hi2 := (Finset.mem_Icc.mp hi).2
      rcases hB with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl
      · have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
        rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
        rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
    · have hi1 := (Finset.mem_Icc.mp hi).1
      have hi2 := (Finset.mem_Icc.mp hi).2
      rcases hB with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl
      · have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
        rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
        rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
    · rcases hB with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl
      · have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
        rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
        rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
    · rcases hB with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl
      · have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
        rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
        rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
      · rw [Finset.disjoint_left]; intro z hzA hzB
        (rcases mem_pair_or hzA with hzA | hzA) <;> (rcases mem_pair_or hzB with hzB | hzB) <;>
          (first | omega | apply hne; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; try omega)
  · ext z
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
      rw [mem_Modd] at hA
      rcases hA with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl
      · have hi1 := (Finset.mem_Icc.mp hi).1; have hi2 := (Finset.mem_Icc.mp hi).2
        have hzA' : z = i ∨ z = 2 * m + 1 + i := by simpa using hzA
        rcases hzA' with hzA' | hzA' <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hi1 := (Finset.mem_Icc.mp hi).1; have hi2 := (Finset.mem_Icc.mp hi).2
        have hzA' : z = i ∨ z = 2 * m + 3 + i := by simpa using hzA
        rcases hzA' with hzA' | hzA' <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hzA' : z = 2 * m ∨ z = 2 * m + 1 := by simpa using hzA
        rcases hzA' with hzA' | hzA' <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · have hzA' : z = 3 * m + 1 ∨ z = 3 * m + 2 := by simpa using hzA
        rcases hzA' with hzA' | hzA' <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hz
      have hzI := Finset.mem_Icc.mp hz
      by_cases h1 : z ≤ m - 1
      · have hmem : {z, 2 * m + 1 + z} ∈ Modd m :=
          mem_Modd.mpr (Or.inl ⟨z, Finset.mem_Icc.mpr ⟨hzI.1, h1⟩, rfl⟩)
        exact Finset.mem_biUnion.mpr ⟨{z, 2 * m + 1 + z}, hmem, by simp⟩
      · by_cases h2 : z ≤ 2 * m - 1
        · have hmem : {z, 2 * m + 3 + z} ∈ Modd m :=
            mem_Modd.mpr (Or.inr (Or.inl ⟨z, Finset.mem_Icc.mpr ⟨by omega, h2⟩, rfl⟩))
          exact Finset.mem_biUnion.mpr ⟨{z, 2 * m + 3 + z}, hmem, by simp⟩
        · by_cases h3 : z ≤ 2 * m + 1
          · have hmem : {2 * m, 2 * m + 1} ∈ Modd m :=
              mem_Modd.mpr (Or.inr (Or.inr (Or.inl rfl)))
            have hz_eq : z = 2 * m ∨ z = 2 * m + 1 := by
              by_cases hz0 : z = 2 * m
              · exact Or.inl hz0
              · right; omega
            rcases hz_eq with rfl | rfl
            · exact Finset.mem_biUnion.mpr ⟨{2 * m, 2 * m + 1}, hmem, by simp⟩
            · exact Finset.mem_biUnion.mpr ⟨{2 * m, 2 * m + 1}, hmem, by simp⟩
          · by_cases h4 : z ≤ 3 * m
            · let i := z - (2 * m + 1)
              have hiI : i ∈ Finset.Icc 1 (m - 1) := by
                dsimp only [i]
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hmem : {i, 2 * m + 1 + i} ∈ Modd m :=
                mem_Modd.mpr (Or.inl ⟨i, hiI, rfl⟩)
              have hz_eq : z = 2 * m + 1 + i := by dsimp only [i]; omega
              exact Finset.mem_biUnion.mpr ⟨{i, 2 * m + 1 + i}, hmem,
                Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hz_eq))⟩
            · by_cases h5 : z ≤ 3 * m + 2
              · have hmem : {3 * m + 1, 3 * m + 2} ∈ Modd m :=
                  mem_Modd.mpr (Or.inr (Or.inr (Or.inr rfl)))
                have hz_eq : z = 3 * m + 1 ∨ z = 3 * m + 2 := by
                  by_cases hz0 : z = 3 * m + 1
                  · exact Or.inl hz0
                  · right; omega
                rcases hz_eq with rfl | rfl
                · exact Finset.mem_biUnion.mpr ⟨{3 * m + 1, 3 * m + 2}, hmem, by simp⟩
                · exact Finset.mem_biUnion.mpr ⟨{3 * m + 1, 3 * m + 2}, hmem, by simp⟩
              · let i := z - (2 * m + 3)
                have hiI : i ∈ Finset.Icc m (2 * m - 1) := by
                  dsimp only [i]
                  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                have hmem : {i, 2 * m + 3 + i} ∈ Modd m :=
                  mem_Modd.mpr (Or.inr (Or.inl ⟨i, hiI, rfl⟩))
                have hz_eq : z = 2 * m + 3 + i := by dsimp only [i]; omega
                exact Finset.mem_biUnion.mpr ⟨{i, 2 * m + 3 + i}, hmem,
                  Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hz_eq))⟩
  · ext s
    constructor
    · intro hs
      rcases Finset.mem_image.mp hs with ⟨A, hA, rfl⟩
      rw [mem_Modd] at hA
      rcases hA with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl
      · rw [pair_sum (hne1 i hi)]
        have hi1 := (Finset.mem_Icc.mp hi).1; have hi2 := (Finset.mem_Icc.mp hi).2
        exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, by omega⟩, by ring⟩
      · rw [pair_sum (hne2 i hi)]
        have hi1 := (Finset.mem_Icc.mp hi).1; have hi2 := (Finset.mem_Icc.mp hi).2
        exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
      · rw [pair_sum hne3]
        exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
      · rw [pair_sum hne4]
        exact Finset.mem_image.mpr ⟨2 * m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    · intro hs
      rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
      have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
      by_cases h1 : j ≤ m - 1
      · have hm1 : {j, 2 * m + 1 + j} ∈ Modd m :=
          mem_Modd.mpr (Or.inl ⟨j, Finset.mem_Icc.mpr ⟨hj1, h1⟩, rfl⟩)
        exact Finset.mem_image.mpr ⟨{j, 2 * m + 1 + j}, hm1,
          by rw [pair_sum (hne1 j (Finset.mem_Icc.mpr ⟨hj1, h1⟩))]; ring⟩
      · by_cases h2 : j = m
        · have hm3 : {2 * m, 2 * m + 1} ∈ Modd m :=
            mem_Modd.mpr (Or.inr (Or.inr (Or.inl rfl)))
          subst j
          exact Finset.mem_image.mpr ⟨{2 * m, 2 * m + 1}, hm3, by rw [pair_sum hne3]; ring⟩
        · by_cases h3 : j ≤ 2 * m
          · let i := j - 1
            have hiI : i ∈ Finset.Icc m (2 * m - 1) :=
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hm2 : {i, 2 * m + 3 + i} ∈ Modd m :=
              mem_Modd.mpr (Or.inr (Or.inl ⟨i, hiI, rfl⟩))
            refine Finset.mem_image.mpr ⟨{i, 2 * m + 3 + i}, hm2, ?_⟩
            rw [pair_sum (hne2 i hiI)]
            dsimp only [i]
            omega
          · have hm4 : {3 * m + 1, 3 * m + 2} ∈ Modd m :=
              mem_Modd.mpr (Or.inr (Or.inr (Or.inr rfl)))
            exact Finset.mem_image.mpr ⟨{3 * m + 1, 3 * m + 2}, hm4,
              by
                  have hjEq : j = 2 * m + 1 := by omega
                  subst j
                  rw [pair_sum hne4] <;> omega⟩

#print axioms ProofGen.GurvichNaumova.Modd_matching

/-! ### Lemma 2(3): three distinct matchings for odd k ≥ 5 -/

private lemma pair_not_mem_Mstd {k a b : ℕ} (hk : 1 ≤ k)
    (hab : a < b) (hdiff : b - a ≠ k) :
    ({a, b} : Finset ℕ) ∉ Mstd k := by
  intro h
  rcases Finset.mem_image.mp h with ⟨i, hi, hEq⟩
  have hi1 := (Finset.mem_Icc.mp hi).1
  have hi2 := (Finset.mem_Icc.mp hi).2
  have hmem : a ∈ ({i, k + i} : Finset ℕ) := by rw [hEq]; simp
  have hmem' : b ∈ ({i, k + i} : Finset ℕ) := by rw [hEq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hmem'
  rcases hmem with rfl | hmem <;> rcases hmem' with rfl | hmem' <;> omega

private lemma Modd_ne_Mstd (m : ℕ) (hm : 1 ≤ m) :
    Modd m ≠ Mstd (2 * m + 1) := by
  intro h
  have hp : ({2 * m, 2 * m + 1} : Finset ℕ) ∈ Modd m :=
    mem_Modd.mpr (Or.inr (Or.inr (Or.inl rfl)))
  rw [h] at hp
  exact pair_not_mem_Mstd (k := 2 * m + 1) (a := 2 * m) (b := 2 * m + 1)
    (by omega) (by omega) (by omega) hp

private lemma Mref_Modd_ne_Modd (m : ℕ) (hm : 2 ≤ m) :
    Mref (2 * m + 1) (Modd m) ≠ Modd m := by
  let k := 2 * m + 1
  have hp_mem : ({1, k + 1} : Finset ℕ) ∈ Modd m := by
    apply mem_Modd.mpr
    refine Or.inl ⟨1, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · dsimp only [k]
  have hp_ref : ({k, 2 * k} : Finset ℕ) ∈ Mref k (Modd m) := by
    refine Finset.mem_image.mpr ⟨{1, k + 1}, hp_mem, ?_⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨x, (rfl | rfl), rfl⟩)
      · right; dsimp only [reflNat, k]; omega
      · left; dsimp only [reflNat, k]; omega
    · intro hz
      rcases hz with rfl | rfl
      · refine ⟨k + 1, by simp, ?_⟩
        dsimp only [reflNat, k]; omega
      · refine ⟨1, by simp, ?_⟩
        dsimp only [reflNat, k]; omega
  intro h
  have hp_in : ({k, 2 * k} : Finset ℕ) ∈ Modd m := by
    rw [h] at hp_ref
    exact hp_ref
  rw [mem_Modd] at hp_in
  rcases hp_in with ⟨i, hi, hEq⟩ | ⟨i, hi, hEq⟩ | hEq | hEq
  · have hi2 := (Finset.mem_Icc.mp hi).2
    have hmem : 2 * k ∈ ({i, 2 * m + 1 + i} : Finset ℕ) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem <;> omega
  · have hi1 := (Finset.mem_Icc.mp hi).1
    have hi2 := (Finset.mem_Icc.mp hi).2
    have hmem : k ∈ ({i, 2 * m + 3 + i} : Finset ℕ) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem <;> omega
  · have hmem : 2 * k ∈ ({2 * m, 2 * m + 1} : Finset ℕ) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem <;> omega
  · have hmem : 2 * k ∈ ({3 * m + 1, 3 * m + 2} : Finset ℕ) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem <;> omega

lemma three_distinct_matchings_odd (m : ℕ) (hm : 2 ≤ m) :
    ∃ M₁ M₂ M₃ : Finset (Finset ℕ),
      IsKMatching (2 * m + 1) M₁ ∧ IsKMatching (2 * m + 1) M₂ ∧
      IsKMatching (2 * m + 1) M₃ ∧ M₁ ≠ M₂ ∧ M₁ ≠ M₃ ∧ M₂ ≠ M₃ := by
  let k := 2 * m + 1
  let M₁ := Mstd k
  let M₂ := Modd m
  let M₃ := Mref k M₂
  refine ⟨M₁, M₂, M₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Mstd_matching k (by omega)
  · exact Modd_matching m (by omega)
  · exact Mref_matching k (Modd_matching m (by omega))
  · intro h
    exact Modd_ne_Mstd m (by omega) (by simpa [M₁, M₂, k] using h.symm)
  · intro h
    have hp0 : ({2 * m, 2 * m + 1} : Finset ℕ) ∈ Modd m :=
      mem_Modd.mpr (Or.inr (Or.inr (Or.inl rfl)))
    have href : ({2 * m + 2, 2 * m + 3} : Finset ℕ) ∈ M₃ := by
      dsimp only [M₃, Mref, k]
      refine Finset.mem_image.mpr ⟨{2 * m, 2 * m + 1}, hp0, ?_⟩
      ext z
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨x, (rfl | rfl), rfl⟩) <;> dsimp only [reflNat] <;> omega
      · intro hz
        rcases hz with rfl | rfl
        · refine ⟨2 * m + 1, by simp, ?_⟩
          dsimp only [reflNat]; omega
        · refine ⟨2 * m, by simp, ?_⟩
          dsimp only [reflNat]; omega
    rw [← h] at href
    exact pair_not_mem_Mstd (k := k) (a := 2 * m + 2) (b := 2 * m + 3)
      (by omega) (by omega) (by omega) (by simpa [M₁, k] using href)
  · intro h
    exact Mref_Modd_ne_Modd m hm (by simpa [M₂, M₃, k] using h.symm)

#print axioms ProofGen.GurvichNaumova.three_distinct_matchings_odd


private lemma one_le_b_of {L : ℕ} {B : Finset (Finset ℤ)}
    (h : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B) : 1 ≤ b L := by
  classical
  unfold b
  have hsub : ({B} : Finset (Finset (Finset ℤ))) ⊆ balancedPartitions L := by
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst C
    exact mem_balancedPartitions_iff.mpr h
  simpa using Finset.card_le_card hsub

private lemma three_le_b_of {L : ℕ} {B₁ B₂ B₃ : Finset (Finset ℤ)}
    (h₁ : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B₁)
    (h₂ : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B₂)
    (h₃ : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B₃)
    (h₁₂ : B₁ ≠ B₂) (h₁₃ : B₁ ≠ B₃) (h₂₃ : B₂ ≠ B₃) : 3 ≤ b L := by
  classical
  unfold b
  let P := insert B₁ (insert B₂ ({B₃} : Finset (Finset (Finset ℤ))))
  have hsub : P ⊆ balancedPartitions L := by
    intro B hB
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · exact mem_balancedPartitions_iff.mpr h₁
    · exact mem_balancedPartitions_iff.mpr h₂
    · exact mem_balancedPartitions_iff.mpr h₃
  have hcard : P.card = 3 := by simp [P, h₁₂, h₁₃, h₂₃]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-! ### Explicit balanced partitions for L = 0 -/
private def Bal0_1 : Finset (Finset ℤ) :=
  {({0} : Finset ℤ)}
theorem one_le_b_0 : 1 ≤ b 0 := by
  apply one_le_b_of (B := Bal0_1)
  unfold IsBalancedPartition IsBalancedBlock Bal0_1
  decide
#print axioms ProofGen.GurvichNaumova.one_le_b_0

/-! ### Explicit balanced partitions for L = 1 -/
private def Bal1_1 : Finset (Finset ℤ) :=
  {({-1, 0, 1} : Finset ℤ)}
theorem one_le_b_1 : 1 ≤ b 1 := by
  apply one_le_b_of (B := Bal1_1)
  unfold IsBalancedPartition IsBalancedBlock Bal1_1
  decide
#print axioms ProofGen.GurvichNaumova.one_le_b_1

/-! ### Explicit balanced partitions for L = 3 -/
private def Bal3_1 : Finset (Finset ℤ) :=
  {({-3, 1, 2} : Finset ℤ), ({-2, -1, 3} : Finset ℤ), ({0} : Finset ℤ)}
theorem one_le_b_3 : 1 ≤ b 3 := by
  apply one_le_b_of (B := Bal3_1)
  unfold IsBalancedPartition IsBalancedBlock Bal3_1
  decide
#print axioms ProofGen.GurvichNaumova.one_le_b_3

/-! ### Explicit balanced partitions for L = 7 -/
private def Bal7_1 : Finset (Finset ℤ) :=
  {({-7, 0, 7} : Finset ℤ), ({-6, 1, 5} : Finset ℤ), ({-5, 2, 3} : Finset ℤ), ({-4, -2, 6} : Finset ℤ), ({-3, -1, 4} : Finset ℤ)}
private def Bal7_2 : Finset (Finset ℤ) :=
  {({-7, 0, 7} : Finset ℤ), ({-6, 2, 4} : Finset ℤ), ({-5, -1, 6} : Finset ℤ), ({-4, 1, 3} : Finset ℤ), ({-3, -2, 5} : Finset ℤ)}
private def Bal7_3 : Finset (Finset ℤ) :=
  {({-7, 1, 6} : Finset ℤ), ({-6, -1, 7} : Finset ℤ), ({-5, 2, 3} : Finset ℤ), ({-4, 0, 4} : Finset ℤ), ({-3, -2, 5} : Finset ℤ)}
theorem three_le_b_7 : 3 ≤ b 7 := by
  apply three_le_b_of (B₁ := Bal7_1) (B₂ := Bal7_2) (B₃ := Bal7_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal7_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal7_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal7_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_7

/-! ### Explicit balanced partitions for L = 9 -/
private def Bal9_1 : Finset (Finset ℤ) :=
  {({-9, 1, 8} : Finset ℤ), ({-8, 2, 6} : Finset ℤ), ({-7, 3, 4} : Finset ℤ), ({-6, -3, 9} : Finset ℤ), ({-5, -2, 7} : Finset ℤ), ({-4, -1, 5} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal9_2 : Finset (Finset ℤ) :=
  {({-9, 1, 8} : Finset ℤ), ({-8, 2, 6} : Finset ℤ), ({-7, 3, 4} : Finset ℤ), ({-6, -1, 7} : Finset ℤ), ({-5, -4, 9} : Finset ℤ), ({-3, -2, 5} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal9_3 : Finset (Finset ℤ) :=
  {({-9, 1, 8} : Finset ℤ), ({-8, 3, 5} : Finset ℤ), ({-7, -2, 9} : Finset ℤ), ({-6, 2, 4} : Finset ℤ), ({-5, -1, 6} : Finset ℤ), ({-4, -3, 7} : Finset ℤ), ({0} : Finset ℤ)}
theorem three_le_b_9 : 3 ≤ b 9 := by
  apply three_le_b_of (B₁ := Bal9_1) (B₂ := Bal9_2) (B₃ := Bal9_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal9_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal9_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal9_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_9

/-! ### Explicit balanced partitions for L = 10 -/
private def Bal10_1 : Finset (Finset ℤ) :=
  {({-10, 0, 10} : Finset ℤ), ({-9, 1, 8} : Finset ℤ), ({-8, 2, 6} : Finset ℤ), ({-7, 3, 4} : Finset ℤ), ({-6, -3, 9} : Finset ℤ), ({-5, -2, 7} : Finset ℤ), ({-4, -1, 5} : Finset ℤ)}
private def Bal10_2 : Finset (Finset ℤ) :=
  {({-10, 0, 10} : Finset ℤ), ({-9, 1, 8} : Finset ℤ), ({-8, 2, 6} : Finset ℤ), ({-7, 3, 4} : Finset ℤ), ({-6, -1, 7} : Finset ℤ), ({-5, -4, 9} : Finset ℤ), ({-3, -2, 5} : Finset ℤ)}
private def Bal10_3 : Finset (Finset ℤ) :=
  {({-10, 0, 10} : Finset ℤ), ({-9, 1, 8} : Finset ℤ), ({-8, 3, 5} : Finset ℤ), ({-7, -2, 9} : Finset ℤ), ({-6, 2, 4} : Finset ℤ), ({-5, -1, 6} : Finset ℤ), ({-4, -3, 7} : Finset ℤ)}
theorem three_le_b_10 : 3 ≤ b 10 := by
  apply three_le_b_of (B₁ := Bal10_1) (B₂ := Bal10_2) (B₃ := Bal10_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal10_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal10_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal10_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_10

/-! ### Explicit balanced partitions for L = 12 -/
private def Bal12_1 : Finset (Finset ℤ) :=
  {({-12, 1, 11} : Finset ℤ), ({-11, -1, 12} : Finset ℤ), ({-10, 3, 7} : Finset ℤ), ({-9, 4, 5} : Finset ℤ), ({-8, 2, 6} : Finset ℤ), ({-7, -3, 10} : Finset ℤ), ({-6, -2, 8} : Finset ℤ), ({-5, -4, 9} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal12_2 : Finset (Finset ℤ) :=
  {({-12, 1, 11} : Finset ℤ), ({-11, -1, 12} : Finset ℤ), ({-10, 3, 7} : Finset ℤ), ({-9, 4, 5} : Finset ℤ), ({-8, 2, 6} : Finset ℤ), ({-7, -2, 9} : Finset ℤ), ({-6, -4, 10} : Finset ℤ), ({-5, -3, 8} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal12_3 : Finset (Finset ℤ) :=
  {({-12, 1, 11} : Finset ℤ), ({-11, -1, 12} : Finset ℤ), ({-10, 4, 6} : Finset ℤ), ({-9, 2, 7} : Finset ℤ), ({-8, 3, 5} : Finset ℤ), ({-7, -3, 10} : Finset ℤ), ({-6, -2, 8} : Finset ℤ), ({-5, -4, 9} : Finset ℤ), ({0} : Finset ℤ)}
theorem three_le_b_12 : 3 ≤ b 12 := by
  apply three_le_b_of (B₁ := Bal12_1) (B₂ := Bal12_2) (B₃ := Bal12_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal12_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal12_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal12_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_12

/-! ### Explicit balanced partitions for L = 13 -/
private def Bal13_1 : Finset (Finset ℤ) :=
  {({-13, 0, 13} : Finset ℤ), ({-12, 1, 11} : Finset ℤ), ({-11, -1, 12} : Finset ℤ), ({-10, 3, 7} : Finset ℤ), ({-9, 4, 5} : Finset ℤ), ({-8, 2, 6} : Finset ℤ), ({-7, -3, 10} : Finset ℤ), ({-6, -2, 8} : Finset ℤ), ({-5, -4, 9} : Finset ℤ)}
private def Bal13_2 : Finset (Finset ℤ) :=
  {({-13, 0, 13} : Finset ℤ), ({-12, 1, 11} : Finset ℤ), ({-11, -1, 12} : Finset ℤ), ({-10, 3, 7} : Finset ℤ), ({-9, 4, 5} : Finset ℤ), ({-8, 2, 6} : Finset ℤ), ({-7, -2, 9} : Finset ℤ), ({-6, -4, 10} : Finset ℤ), ({-5, -3, 8} : Finset ℤ)}
private def Bal13_3 : Finset (Finset ℤ) :=
  {({-13, 0, 13} : Finset ℤ), ({-12, 1, 11} : Finset ℤ), ({-11, -1, 12} : Finset ℤ), ({-10, 4, 6} : Finset ℤ), ({-9, 2, 7} : Finset ℤ), ({-8, 3, 5} : Finset ℤ), ({-7, -3, 10} : Finset ℤ), ({-6, -2, 8} : Finset ℤ), ({-5, -4, 9} : Finset ℤ)}
theorem three_le_b_13 : 3 ≤ b 13 := by
  apply three_le_b_of (B₁ := Bal13_1) (B₂ := Bal13_2) (B₃ := Bal13_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal13_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal13_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal13_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_13

/-! ### Three distinct balanced partitions for L = 15 -/
private def Bal15_1 : Finset (Finset ℤ) :=
  {({-15, 1, 14} : Finset ℤ), ({-14, 2, 12} : Finset ℤ), ({-13, 3, 10} : Finset ℤ), ({-12, 4, 8} : Finset ℤ), ({-11, 5, 6} : Finset ℤ), ({-10, -5, 15} : Finset ℤ), ({-9, -4, 13} : Finset ℤ), ({-8, -3, 11} : Finset ℤ), ({-7, -2, 9} : Finset ℤ), ({-6, -1, 7} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal15_2 : Finset (Finset ℤ) :=
  {({-15, 5, 10} : Finset ℤ), ({-14, -1, 15} : Finset ℤ), ({-13, 4, 9} : Finset ℤ), ({-12, -2, 14} : Finset ℤ), ({-11, 3, 8} : Finset ℤ), ({-10, -3, 13} : Finset ℤ), ({-9, 2, 7} : Finset ℤ), ({-8, -4, 12} : Finset ℤ), ({-7, 1, 6} : Finset ℤ), ({-6, -5, 11} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal15_3 : Finset (Finset ℤ) :=
  {({-15, 1, 14} : Finset ℤ), ({-14, 2, 12} : Finset ℤ), ({-13, 3, 10} : Finset ℤ), ({-12, 4, 8} : Finset ℤ), ({-11, 5, 6} : Finset ℤ), ({-10, -3, 13} : Finset ℤ), ({-9, -2, 11} : Finset ℤ), ({-8, -7, 15} : Finset ℤ), ({-6, -1, 7} : Finset ℤ), ({-5, -4, 9} : Finset ℤ), ({0} : Finset ℤ)}
theorem three_le_b_15 : 3 ≤ b 15 := by
  apply three_le_b_of (B₁ := Bal15_1) (B₂ := Bal15_2) (B₃ := Bal15_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal15_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal15_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal15_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_15

/-! ### Three distinct balanced partitions for L = 16 -/
private def Bal16_1 : Finset (Finset ℤ) :=
  {({-16, 0, 16} : Finset ℤ), ({-15, 1, 14} : Finset ℤ), ({-14, 2, 12} : Finset ℤ), ({-13, 3, 10} : Finset ℤ), ({-12, 4, 8} : Finset ℤ), ({-11, 5, 6} : Finset ℤ), ({-10, -5, 15} : Finset ℤ), ({-9, -4, 13} : Finset ℤ), ({-8, -3, 11} : Finset ℤ), ({-7, -2, 9} : Finset ℤ), ({-6, -1, 7} : Finset ℤ)}
private def Bal16_2 : Finset (Finset ℤ) :=
  {({-16, 0, 16} : Finset ℤ), ({-15, 5, 10} : Finset ℤ), ({-14, -1, 15} : Finset ℤ), ({-13, 4, 9} : Finset ℤ), ({-12, -2, 14} : Finset ℤ), ({-11, 3, 8} : Finset ℤ), ({-10, -3, 13} : Finset ℤ), ({-9, 2, 7} : Finset ℤ), ({-8, -4, 12} : Finset ℤ), ({-7, 1, 6} : Finset ℤ), ({-6, -5, 11} : Finset ℤ)}
private def Bal16_3 : Finset (Finset ℤ) :=
  {({-16, 1, 15} : Finset ℤ), ({-15, 2, 13} : Finset ℤ), ({-14, 3, 11} : Finset ℤ), ({-13, 4, 9} : Finset ℤ), ({-12, 5, 7} : Finset ℤ), ({-11, -5, 16} : Finset ℤ), ({-10, -4, 14} : Finset ℤ), ({-9, -3, 12} : Finset ℤ), ({-8, -2, 10} : Finset ℤ), ({-7, -1, 8} : Finset ℤ), ({-6, 0, 6} : Finset ℤ)}
theorem three_le_b_16 : 3 ≤ b 16 := by
  apply three_le_b_of (B₁ := Bal16_1) (B₂ := Bal16_2) (B₃ := Bal16_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal16_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal16_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal16_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_16

/-! ### Three distinct balanced partitions for L = 18 -/
private def Bal18_1 : Finset (Finset ℤ) :=
  {({-18, 1, 17} : Finset ℤ), ({-17, 2, 15} : Finset ℤ), ({-16, 3, 13} : Finset ℤ), ({-15, 4, 11} : Finset ℤ), ({-14, 5, 9} : Finset ℤ), ({-13, 6, 7} : Finset ℤ), ({-12, -6, 18} : Finset ℤ), ({-11, -5, 16} : Finset ℤ), ({-10, -4, 14} : Finset ℤ), ({-9, -3, 12} : Finset ℤ), ({-8, -2, 10} : Finset ℤ), ({-7, -1, 8} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal18_2 : Finset (Finset ℤ) :=
  {({-18, 6, 12} : Finset ℤ), ({-17, -1, 18} : Finset ℤ), ({-16, 5, 11} : Finset ℤ), ({-15, -2, 17} : Finset ℤ), ({-14, 4, 10} : Finset ℤ), ({-13, -3, 16} : Finset ℤ), ({-12, 3, 9} : Finset ℤ), ({-11, -4, 15} : Finset ℤ), ({-10, 2, 8} : Finset ℤ), ({-9, -5, 14} : Finset ℤ), ({-8, 1, 7} : Finset ℤ), ({-7, -6, 13} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal18_3 : Finset (Finset ℤ) :=
  {({-18, 1, 17} : Finset ℤ), ({-17, 2, 15} : Finset ℤ), ({-16, 3, 13} : Finset ℤ), ({-15, 4, 11} : Finset ℤ), ({-14, 5, 9} : Finset ℤ), ({-13, 6, 7} : Finset ℤ), ({-12, -2, 14} : Finset ℤ), ({-11, -5, 16} : Finset ℤ), ({-10, -8, 18} : Finset ℤ), ({-9, -3, 12} : Finset ℤ), ({-7, -1, 8} : Finset ℤ), ({-6, -4, 10} : Finset ℤ), ({0} : Finset ℤ)}
theorem three_le_b_18 : 3 ≤ b 18 := by
  apply three_le_b_of (B₁ := Bal18_1) (B₂ := Bal18_2) (B₃ := Bal18_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal18_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal18_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal18_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_18

/-! ### Three distinct balanced partitions for L = 19 -/
private def Bal19_1 : Finset (Finset ℤ) :=
  {({-19, 0, 19} : Finset ℤ), ({-18, 1, 17} : Finset ℤ), ({-17, 2, 15} : Finset ℤ), ({-16, 3, 13} : Finset ℤ), ({-15, 4, 11} : Finset ℤ), ({-14, 5, 9} : Finset ℤ), ({-13, 6, 7} : Finset ℤ), ({-12, -6, 18} : Finset ℤ), ({-11, -5, 16} : Finset ℤ), ({-10, -4, 14} : Finset ℤ), ({-9, -3, 12} : Finset ℤ), ({-8, -2, 10} : Finset ℤ), ({-7, -1, 8} : Finset ℤ)}
private def Bal19_2 : Finset (Finset ℤ) :=
  {({-19, 0, 19} : Finset ℤ), ({-18, 6, 12} : Finset ℤ), ({-17, -1, 18} : Finset ℤ), ({-16, 5, 11} : Finset ℤ), ({-15, -2, 17} : Finset ℤ), ({-14, 4, 10} : Finset ℤ), ({-13, -3, 16} : Finset ℤ), ({-12, 3, 9} : Finset ℤ), ({-11, -4, 15} : Finset ℤ), ({-10, 2, 8} : Finset ℤ), ({-9, -5, 14} : Finset ℤ), ({-8, 1, 7} : Finset ℤ), ({-7, -6, 13} : Finset ℤ)}
private def Bal19_3 : Finset (Finset ℤ) :=
  {({-19, 1, 18} : Finset ℤ), ({-18, 2, 16} : Finset ℤ), ({-17, 3, 14} : Finset ℤ), ({-16, 4, 12} : Finset ℤ), ({-15, 5, 10} : Finset ℤ), ({-14, 6, 8} : Finset ℤ), ({-13, -6, 19} : Finset ℤ), ({-12, -5, 17} : Finset ℤ), ({-11, -4, 15} : Finset ℤ), ({-10, -3, 13} : Finset ℤ), ({-9, -2, 11} : Finset ℤ), ({-8, -1, 9} : Finset ℤ), ({-7, 0, 7} : Finset ℤ)}
theorem three_le_b_19 : 3 ≤ b 19 := by
  apply three_le_b_of (B₁ := Bal19_1) (B₂ := Bal19_2) (B₃ := Bal19_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal19_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal19_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal19_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_19

/-! ### Three distinct balanced partitions for L = 21 -/
private def Bal21_1 : Finset (Finset ℤ) :=
  {({-21, 1, 20} : Finset ℤ), ({-20, 2, 18} : Finset ℤ), ({-19, 3, 16} : Finset ℤ), ({-18, 4, 14} : Finset ℤ), ({-17, 5, 12} : Finset ℤ), ({-16, 6, 10} : Finset ℤ), ({-15, 7, 8} : Finset ℤ), ({-14, -7, 21} : Finset ℤ), ({-13, -6, 19} : Finset ℤ), ({-12, -5, 17} : Finset ℤ), ({-11, -4, 15} : Finset ℤ), ({-10, -3, 13} : Finset ℤ), ({-9, -2, 11} : Finset ℤ), ({-8, -1, 9} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal21_2 : Finset (Finset ℤ) :=
  {({-21, 7, 14} : Finset ℤ), ({-20, -1, 21} : Finset ℤ), ({-19, 6, 13} : Finset ℤ), ({-18, -2, 20} : Finset ℤ), ({-17, 5, 12} : Finset ℤ), ({-16, -3, 19} : Finset ℤ), ({-15, 4, 11} : Finset ℤ), ({-14, -4, 18} : Finset ℤ), ({-13, 3, 10} : Finset ℤ), ({-12, -5, 17} : Finset ℤ), ({-11, 2, 9} : Finset ℤ), ({-10, -6, 16} : Finset ℤ), ({-9, 1, 8} : Finset ℤ), ({-8, -7, 15} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal21_3 : Finset (Finset ℤ) :=
  {({-21, 1, 20} : Finset ℤ), ({-20, 2, 18} : Finset ℤ), ({-19, 3, 16} : Finset ℤ), ({-18, 4, 14} : Finset ℤ), ({-17, 5, 12} : Finset ℤ), ({-16, 6, 10} : Finset ℤ), ({-15, 7, 8} : Finset ℤ), ({-14, -5, 19} : Finset ℤ), ({-13, -4, 17} : Finset ℤ), ({-12, -3, 15} : Finset ℤ), ({-11, -10, 21} : Finset ℤ), ({-9, -2, 11} : Finset ℤ), ({-8, -1, 9} : Finset ℤ), ({-7, -6, 13} : Finset ℤ), ({0} : Finset ℤ)}
theorem three_le_b_21 : 3 ≤ b 21 := by
  apply three_le_b_of (B₁ := Bal21_1) (B₂ := Bal21_2) (B₃ := Bal21_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal21_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal21_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal21_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_21

/-! ### Three distinct balanced partitions for L = 22 -/
private def Bal22_1 : Finset (Finset ℤ) :=
  {({-22, 0, 22} : Finset ℤ), ({-21, 1, 20} : Finset ℤ), ({-20, 2, 18} : Finset ℤ), ({-19, 3, 16} : Finset ℤ), ({-18, 4, 14} : Finset ℤ), ({-17, 5, 12} : Finset ℤ), ({-16, 6, 10} : Finset ℤ), ({-15, 7, 8} : Finset ℤ), ({-14, -7, 21} : Finset ℤ), ({-13, -6, 19} : Finset ℤ), ({-12, -5, 17} : Finset ℤ), ({-11, -4, 15} : Finset ℤ), ({-10, -3, 13} : Finset ℤ), ({-9, -2, 11} : Finset ℤ), ({-8, -1, 9} : Finset ℤ)}
private def Bal22_2 : Finset (Finset ℤ) :=
  {({-22, 0, 22} : Finset ℤ), ({-21, 7, 14} : Finset ℤ), ({-20, -1, 21} : Finset ℤ), ({-19, 6, 13} : Finset ℤ), ({-18, -2, 20} : Finset ℤ), ({-17, 5, 12} : Finset ℤ), ({-16, -3, 19} : Finset ℤ), ({-15, 4, 11} : Finset ℤ), ({-14, -4, 18} : Finset ℤ), ({-13, 3, 10} : Finset ℤ), ({-12, -5, 17} : Finset ℤ), ({-11, 2, 9} : Finset ℤ), ({-10, -6, 16} : Finset ℤ), ({-9, 1, 8} : Finset ℤ), ({-8, -7, 15} : Finset ℤ)}
private def Bal22_3 : Finset (Finset ℤ) :=
  {({-22, 1, 21} : Finset ℤ), ({-21, 2, 19} : Finset ℤ), ({-20, 3, 17} : Finset ℤ), ({-19, 4, 15} : Finset ℤ), ({-18, 5, 13} : Finset ℤ), ({-17, 6, 11} : Finset ℤ), ({-16, 7, 9} : Finset ℤ), ({-15, -7, 22} : Finset ℤ), ({-14, -6, 20} : Finset ℤ), ({-13, -5, 18} : Finset ℤ), ({-12, -4, 16} : Finset ℤ), ({-11, -3, 14} : Finset ℤ), ({-10, -2, 12} : Finset ℤ), ({-9, -1, 10} : Finset ℤ), ({-8, 0, 8} : Finset ℤ)}
theorem three_le_b_22 : 3 ≤ b 22 := by
  apply three_le_b_of (B₁ := Bal22_1) (B₂ := Bal22_2) (B₃ := Bal22_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal22_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal22_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal22_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_22

/-! ### Three distinct balanced partitions for L = 24 -/
private def Bal24_1 : Finset (Finset ℤ) :=
  {({-24, 1, 23} : Finset ℤ), ({-23, 2, 21} : Finset ℤ), ({-22, 3, 19} : Finset ℤ), ({-21, 4, 17} : Finset ℤ), ({-20, 5, 15} : Finset ℤ), ({-19, 6, 13} : Finset ℤ), ({-18, 7, 11} : Finset ℤ), ({-17, 8, 9} : Finset ℤ), ({-16, -8, 24} : Finset ℤ), ({-15, -7, 22} : Finset ℤ), ({-14, -6, 20} : Finset ℤ), ({-13, -5, 18} : Finset ℤ), ({-12, -4, 16} : Finset ℤ), ({-11, -3, 14} : Finset ℤ), ({-10, -2, 12} : Finset ℤ), ({-9, -1, 10} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal24_2 : Finset (Finset ℤ) :=
  {({-24, 8, 16} : Finset ℤ), ({-23, -1, 24} : Finset ℤ), ({-22, 7, 15} : Finset ℤ), ({-21, -2, 23} : Finset ℤ), ({-20, 6, 14} : Finset ℤ), ({-19, -3, 22} : Finset ℤ), ({-18, 5, 13} : Finset ℤ), ({-17, -4, 21} : Finset ℤ), ({-16, 4, 12} : Finset ℤ), ({-15, -5, 20} : Finset ℤ), ({-14, 3, 11} : Finset ℤ), ({-13, -6, 19} : Finset ℤ), ({-12, 2, 10} : Finset ℤ), ({-11, -7, 18} : Finset ℤ), ({-10, 1, 9} : Finset ℤ), ({-9, -8, 17} : Finset ℤ), ({0} : Finset ℤ)}
private def Bal24_3 : Finset (Finset ℤ) :=
  {({-24, 1, 23} : Finset ℤ), ({-23, 2, 21} : Finset ℤ), ({-22, 3, 19} : Finset ℤ), ({-21, 4, 17} : Finset ℤ), ({-20, 5, 15} : Finset ℤ), ({-19, 6, 13} : Finset ℤ), ({-18, 7, 11} : Finset ℤ), ({-17, 8, 9} : Finset ℤ), ({-16, -6, 22} : Finset ℤ), ({-15, -5, 20} : Finset ℤ), ({-14, -10, 24} : Finset ℤ), ({-13, -3, 16} : Finset ℤ), ({-12, -2, 14} : Finset ℤ), ({-11, -7, 18} : Finset ℤ), ({-9, -1, 10} : Finset ℤ), ({-8, -4, 12} : Finset ℤ), ({0} : Finset ℤ)}
theorem three_le_b_24 : 3 ≤ b 24 := by
  apply three_le_b_of (B₁ := Bal24_1) (B₂ := Bal24_2) (B₃ := Bal24_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal24_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal24_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal24_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_24

/-! ### Three distinct balanced partitions for L = 25 -/
private def Bal25_1 : Finset (Finset ℤ) :=
  {({-25, 0, 25} : Finset ℤ), ({-24, 1, 23} : Finset ℤ), ({-23, 2, 21} : Finset ℤ), ({-22, 3, 19} : Finset ℤ), ({-21, 4, 17} : Finset ℤ), ({-20, 5, 15} : Finset ℤ), ({-19, 6, 13} : Finset ℤ), ({-18, 7, 11} : Finset ℤ), ({-17, 8, 9} : Finset ℤ), ({-16, -8, 24} : Finset ℤ), ({-15, -7, 22} : Finset ℤ), ({-14, -6, 20} : Finset ℤ), ({-13, -5, 18} : Finset ℤ), ({-12, -4, 16} : Finset ℤ), ({-11, -3, 14} : Finset ℤ), ({-10, -2, 12} : Finset ℤ), ({-9, -1, 10} : Finset ℤ)}
private def Bal25_2 : Finset (Finset ℤ) :=
  {({-25, 0, 25} : Finset ℤ), ({-24, 8, 16} : Finset ℤ), ({-23, -1, 24} : Finset ℤ), ({-22, 7, 15} : Finset ℤ), ({-21, -2, 23} : Finset ℤ), ({-20, 6, 14} : Finset ℤ), ({-19, -3, 22} : Finset ℤ), ({-18, 5, 13} : Finset ℤ), ({-17, -4, 21} : Finset ℤ), ({-16, 4, 12} : Finset ℤ), ({-15, -5, 20} : Finset ℤ), ({-14, 3, 11} : Finset ℤ), ({-13, -6, 19} : Finset ℤ), ({-12, 2, 10} : Finset ℤ), ({-11, -7, 18} : Finset ℤ), ({-10, 1, 9} : Finset ℤ), ({-9, -8, 17} : Finset ℤ)}
private def Bal25_3 : Finset (Finset ℤ) :=
  {({-25, 1, 24} : Finset ℤ), ({-24, 2, 22} : Finset ℤ), ({-23, 3, 20} : Finset ℤ), ({-22, 4, 18} : Finset ℤ), ({-21, 5, 16} : Finset ℤ), ({-20, 6, 14} : Finset ℤ), ({-19, 7, 12} : Finset ℤ), ({-18, 8, 10} : Finset ℤ), ({-17, -8, 25} : Finset ℤ), ({-16, -7, 23} : Finset ℤ), ({-15, -6, 21} : Finset ℤ), ({-14, -5, 19} : Finset ℤ), ({-13, -4, 17} : Finset ℤ), ({-12, -3, 15} : Finset ℤ), ({-11, -2, 13} : Finset ℤ), ({-10, -1, 11} : Finset ℤ), ({-9, 0, 9} : Finset ℤ)}
theorem three_le_b_25 : 3 ≤ b 25 := by
  apply three_le_b_of (B₁ := Bal25_1) (B₂ := Bal25_2) (B₃ := Bal25_3)
  · unfold IsBalancedPartition IsBalancedBlock Bal25_1
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal25_2
    decide
  · unfold IsBalancedPartition IsBalancedBlock Bal25_3
    decide
  · decide
  · decide
  · decide
#print axioms ProofGen.GurvichNaumova.three_le_b_25
/-! ### Small exceptional-set facts for Theorem 2's induction -/

private lemma InE_of_pos_le_fourteen {n : ℕ} (hpos : 1 ≤ n) (hle : n ≤ 14) : InE n := by
  interval_cases n
  · left; unfold InN1; simp
  · left; unfold InN1; simp
  · left; unfold InN1; simp
  · left; unfold InN1; simp
  · left; unfold InN1; right; exact ⟨2, by norm_num, by simp⟩
  · right; unfold InN2; right; left; exact ⟨2, by norm_num, by norm_num⟩
  · left; unfold InN1; right; exact ⟨2, by norm_num, by simp⟩
  · left; unfold InN1; right; exact ⟨2, by norm_num, by simp⟩
  · left; unfold InN1; right; exact ⟨2, by norm_num, by simp⟩
  · left; unfold InN1; right; exact ⟨2, by norm_num, by simp⟩
  · left; unfold InN1; right; exact ⟨2, by norm_num, by simp⟩
  · left; unfold InN1; right; exact ⟨2, by norm_num, by simp⟩
  · right; unfold InN2; left; rfl
  · left; unfold InN1; right; exact ⟨2, by norm_num, by simp⟩

lemma InE_twentyone : InE 21 := by
  right
  unfold InN2
  right; right
  exact ⟨3, by norm_num, by norm_num⟩

private lemma pow_three_cluster_bounds {t n : ℕ} (ht : 3 ≤ t)
    (hlo : 15 ≤ n) (hhi : n ≤ 20) :
    n ≠ 3 ^ t - 4 ∧ n ≠ 3 ^ t - 2 ∧
    n ≠ 3 ^ t - 1 ∧ n ≠ 3 ^ t ∧
    n ≠ 3 ^ t + 1 ∧ n ≠ 3 ^ t + 2 ∧
    n ≠ 3 ^ t + 3 ∧ n ≠ 3 ^ t + 5 ∧
    n ≠ 3 ^ t - 3 ∧ n ≠ 3 ^ t - 6 := by
  have h27 : 27 ≤ 3 ^ t := by
    calc (27 : ℕ) = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  omega

lemma not_InE_of_ge_fifteen_le_twenty {n : ℕ}
    (hlo : 15 ≤ n) (hhi : n ≤ 20) : ¬ InE n := by
  intro h
  unfold InE InN1 InN2 at h
  rcases h with (h | ⟨t, ht, hbad⟩) | (h13 | ⟨t, ht, hbad⟩ | ⟨t, ht, hbad⟩)
  · omega
  · have ht3 : 3 ≤ t := by
      by_contra hNot
      have ht2 : t = 2 := by omega
      subst t
      norm_num at hbad
      omega
    have hb := pow_three_cluster_bounds ht3 hlo hhi
    omega
  · omega
  · have ht3 : 3 ≤ t := by
      by_contra hNot
      have ht2 : t = 2 := by omega
      subst t
      norm_num at hbad
      omega
    have hb := pow_three_cluster_bounds ht3 hlo hhi
    omega
  · have ht3 : 3 ≤ t := by
      by_contra hNot
      have ht2 : t = 2 := by omega
      subst t
      norm_num at hbad
      omega
    have hb := pow_three_cluster_bounds ht3 hlo hhi
    omega

#print axioms ProofGen.GurvichNaumova.InE_twentyone
#print axioms ProofGen.GurvichNaumova.not_InE_of_ge_fifteen_le_twenty

/-! ### Lemma 3(1): general balanced partition of [-L, L] -/

private def BalA (k i : ℕ) : Finset ℤ :=
  {(-((3 * k - i : ℕ) : ℤ)), ((1 + i : ℕ) : ℤ), ((3 * k - 1 - 2 * i : ℕ) : ℤ)}

private def BalB (k i : ℕ) : Finset ℤ :=
  {(-((2 * k - i : ℕ) : ℤ)), (-((k - i : ℕ) : ℤ)), ((3 * k - 2 * i : ℕ) : ℤ)}

private def BalOne (L : ℕ) : Finset (Finset ℤ) :=
  let k := L / 3
  ((Finset.range k).image (BalA k) ∪ (Finset.range k).image (BalB k)) ∪
    (if L % 3 = 0 then ({({0} : Finset ℤ)} : Finset (Finset ℤ))
     else {({(-(L : ℤ)), 0, (L : ℤ)} : Finset ℤ)})

private lemma mem_triple {a b c z : ℤ} (h : z ∈ ({a, b, c} : Finset ℤ)) :
    z = a ∨ z = b ∨ z = c := by
  simpa [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

private lemma BalA_block {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1) : IsBalancedBlock (BalA k i) := by
  right
  have h1 : (0 : ℤ) < ((3 * k - i : ℕ) : ℤ) := by exact_mod_cast (show 0 < 3 * k - i by omega)
  have h2 : (0 : ℤ) ≤ (1 : ℤ) + (i : ℤ) := by positivity
  have h3 : (1 : ℤ) + (i : ℤ) < ((3 * k - 1 - 2 * i : ℕ) : ℤ) := by
    exact_mod_cast (show 1 + i < 3 * k - 1 - 2 * i by omega)
  have hne12 : -((3 * k - i : ℕ) : ℤ) ≠ (1 : ℤ) + (i : ℤ) := by linarith
  have hne13 : -((3 * k - i : ℕ) : ℤ) ≠ ((3 * k - 1 - 2 * i : ℕ) : ℤ) := by linarith
  have hne23 : (1 : ℤ) + (i : ℤ) ≠ ((3 * k - 1 - 2 * i : ℕ) : ℤ) := by linarith
  refine ⟨?_, ?_⟩
  · unfold BalA
    simp [hne12, hne13, hne23]
  · unfold BalA
    simp [hne12, hne13, hne23]
    omega

private lemma BalB_block {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1) : IsBalancedBlock (BalB k i) := by
  right
  have h1 : (0 : ℤ) < ((2 * k - i : ℕ) : ℤ) := by exact_mod_cast (show 0 < 2 * k - i by omega)
  have h2 : (0 : ℤ) < ((k - i : ℕ) : ℤ) := by exact_mod_cast (show 0 < k - i by omega)
  have h3 : (0 : ℤ) < ((3 * k - 2 * i : ℕ) : ℤ) := by exact_mod_cast (show 0 < 3 * k - 2 * i by omega)
  have h12 : ((k - i : ℕ) : ℤ) < ((2 * k - i : ℕ) : ℤ) := by
    exact_mod_cast (show k - i < 2 * k - i by omega)
  have hne12 : -((2 * k - i : ℕ) : ℤ) ≠ -((k - i : ℕ) : ℤ) := by linarith
  have hne13 : -((2 * k - i : ℕ) : ℤ) ≠ ((3 * k - 2 * i : ℕ) : ℤ) := by linarith
  have hne23 : -((k - i : ℕ) : ℤ) ≠ ((3 * k - 2 * i : ℕ) : ℤ) := by linarith
  refine ⟨?_, ?_⟩
  · unfold BalB
    simp [hne12, hne13, hne23]
  · unfold BalB
    simp [hne12, hne13, hne23]
    omega

/-! ### Lemma 3(1): region analysis for the BalOne families -/

private def RegA1 (k w : ℕ) : Prop := 2 * k + 1 ≤ w ∧ w ≤ 3 * k
private def RegB1 (k w : ℕ) : Prop := k + 1 ≤ w ∧ w ≤ 2 * k
private def RegB2 (k w : ℕ) : Prop := 1 ≤ w ∧ w ≤ k
private def RegA2 (k z : ℕ) : Prop := 1 ≤ z ∧ z ≤ k
private def RegA3 (k z : ℕ) : Prop :=
  k + 1 ≤ z ∧ z ≤ 3 * k - 1 ∧ (3 * k - 1 - z) % 2 = 0
private def RegB3 (k z : ℕ) : Prop :=
  k + 2 ≤ z ∧ z ≤ 3 * k ∧ (3 * k - z) % 2 = 0

private lemma RegA3_B3_disjoint {k z : ℕ} (hA : RegA3 k z) (hB : RegB3 k z) : False := by
  unfold RegA3 at hA
  unfold RegB3 at hB
  omega

private lemma BalA_regions {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1)
    {z : ℤ} (hz : z ∈ BalA k i) :
    (0 ≤ z ∧ (RegA2 k z.toNat ∨ RegA3 k z.toNat)) ∨
    (z < 0 ∧ RegA1 k (-z).toNat) := by
  unfold BalA at hz
  rcases mem_triple hz with hz | hz | hz
  · right
    constructor
    · have hcast : ((3 * k - i : ℕ) : ℤ) = -z := by omega
      have hpos : (0 : ℤ) < ((3 * k - i : ℕ) : ℤ) := by
        exact_mod_cast (show 0 < 3 * k - i by omega)
      omega
    · unfold RegA1
      have h1 : (3 * k - i : ℕ) = (-z).toNat := by
        have hcast : ((3 * k - i : ℕ) : ℤ) = -z := by omega
        omega
      constructor <;> omega
  · left
    constructor
    · have hcast : ((1 + i : ℕ) : ℤ) = z := by omega
      have hnn : (0 : ℤ) ≤ ((1 + i : ℕ) : ℤ) := by positivity
      omega
    · left
      unfold RegA2
      have h1 : (1 + i : ℕ) = z.toNat := by omega
      constructor <;> omega
  · left
    constructor
    · have hcast : ((3 * k - 1 - 2 * i : ℕ) : ℤ) = z := by omega
      have hnn : (0 : ℤ) ≤ ((3 * k - 1 - 2 * i : ℕ) : ℤ) := by positivity
      omega
    · right
      unfold RegA3
      have h1 : (3 * k - 1 - 2 * i : ℕ) = z.toNat := by omega
      refine ⟨by omega, by omega, ?_⟩
      omega

private lemma BalB_regions {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1)
    {z : ℤ} (hz : z ∈ BalB k i) :
    (0 ≤ z ∧ RegB3 k z.toNat) ∨
    (z < 0 ∧ (RegB1 k (-z).toNat ∨ RegB2 k (-z).toNat)) := by
  unfold BalB at hz
  rcases mem_triple hz with hz | hz | hz
  · right
    constructor
    · have hcast : ((2 * k - i : ℕ) : ℤ) = -z := by omega
      have hpos : (0 : ℤ) < ((2 * k - i : ℕ) : ℤ) := by
        exact_mod_cast (show 0 < 2 * k - i by omega)
      omega
    · left
      unfold RegB1
      have h1 : (2 * k - i : ℕ) = (-z).toNat := by
        have hcast : ((2 * k - i : ℕ) : ℤ) = -z := by omega
        omega
      constructor <;> omega
  · right
    constructor
    · have hcast : ((k - i : ℕ) : ℤ) = -z := by omega
      have hpos : (0 : ℤ) < ((k - i : ℕ) : ℤ) := by
        exact_mod_cast (show 0 < k - i by omega)
      omega
    · right
      unfold RegB2
      have h1 : (k - i : ℕ) = (-z).toNat := by
        have hcast : ((k - i : ℕ) : ℤ) = -z := by omega
        omega
      constructor <;> omega
  · left
    constructor
    · have hcast : ((3 * k - 2 * i : ℕ) : ℤ) = z := by omega
      have hnn : (0 : ℤ) ≤ ((3 * k - 2 * i : ℕ) : ℤ) := by positivity
      omega
    · unfold RegB3
      have h1 : (3 * k - 2 * i : ℕ) = z.toNat := by omega
      refine ⟨by omega, by omega, ?_⟩
      omega

/-! ### Lemma 3(1): injectivity and absolute-value bounds -/

private lemma BalA_injOn {k : ℕ} (hk : 1 ≤ k) :
    Set.InjOn (BalA k) (Finset.Icc 0 (k - 1) : Set ℕ) := by
  intro i hi j hj hEq
  have hi2 : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2
  have hj2 : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
  have hmem : ((1 + i : ℕ) : ℤ) ∈ BalA k j := by
    rw [← hEq]
    unfold BalA
    simp
  unfold BalA at hmem
  rcases mem_triple hmem with h | h | h
  · have hpos : (0 : ℤ) < ((3 * k - j : ℕ) : ℤ) := by
      exact_mod_cast (show 0 < 3 * k - j by omega)
    omega
  · omega
  · have hle : (1 + i : ℕ) ≤ k := by omega
    have hge : k + 1 ≤ (3 * k - 1 - 2 * j : ℕ) := by omega
    omega

private lemma BalB_injOn {k : ℕ} (hk : 1 ≤ k) :
    Set.InjOn (BalB k) (Finset.Icc 0 (k - 1) : Set ℕ) := by
  intro i hi j hj hEq
  have hi2 : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2
  have hj2 : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
  have hmem : -((k - i : ℕ) : ℤ) ∈ BalB k j := by
    rw [← hEq]
    unfold BalB
    simp
  unfold BalB at hmem
  rcases mem_triple hmem with h | h | h
  · have h1 : (k - i : ℕ) = 2 * k - j := by omega
    have h2 : (k - i : ℕ) ≤ k := by omega
    omega
  · omega
  · have hneg : -((k - i : ℕ) : ℤ) < 0 := by
      have hpos : (0 : ℤ) < ((k - i : ℕ) : ℤ) := by
        exact_mod_cast (show 0 < k - i by omega)
      omega
    have hnn : (0 : ℤ) ≤ ((3 * k - 2 * j : ℕ) : ℤ) := by positivity
    omega

private lemma BalA_abs_le {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1)
    {z : ℤ} (hz : z ∈ BalA k i) : |z| ≤ (3 * k : ℤ) := by
  unfold BalA at hz
  rcases mem_triple hz with h | h | h
  · rw [h, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((3 * k - i : ℕ) : ℤ))]
    exact_mod_cast (show 3 * k - i ≤ 3 * k by omega)
  · rw [h, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((1 + i : ℕ) : ℤ))]
    exact_mod_cast (show 1 + i ≤ 3 * k by omega)
  · rw [h, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((3 * k - 1 - 2 * i : ℕ) : ℤ))]
    exact_mod_cast (show 3 * k - 1 - 2 * i ≤ 3 * k by omega)

private lemma BalB_abs_le {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1)
    {z : ℤ} (hz : z ∈ BalB k i) : |z| ≤ (3 * k : ℤ) := by
  unfold BalB at hz
  rcases mem_triple hz with h | h | h
  · rw [h, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 * k - i : ℕ) : ℤ))]
    exact_mod_cast (show 2 * k - i ≤ 3 * k by omega)
  · rw [h, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((k - i : ℕ) : ℤ))]
    exact_mod_cast (show k - i ≤ 3 * k by omega)
  · rw [h, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((3 * k - 2 * i : ℕ) : ℤ))]
    exact_mod_cast (show 3 * k - 2 * i ≤ 3 * k by omega)

private lemma BalA_nonzero {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1)
    {z : ℤ} (hz : z ∈ BalA k i) : z ≠ 0 := by
  unfold BalA at hz
  rcases mem_triple hz with h | h | h
  · have hpos : (0 : ℤ) < ((3 * k - i : ℕ) : ℤ) := by
      exact_mod_cast (show 0 < 3 * k - i by omega)
    omega
  · have hpos : (0 : ℤ) < ((1 + i : ℕ) : ℤ) := by positivity
    omega
  · have hpos : (0 : ℤ) < ((3 * k - 1 - 2 * i : ℕ) : ℤ) := by
      exact_mod_cast (show 0 < 3 * k - 1 - 2 * i by omega)
    omega

private lemma BalB_nonzero {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1)
    {z : ℤ} (hz : z ∈ BalB k i) : z ≠ 0 := by
  unfold BalB at hz
  rcases mem_triple hz with h | h | h
  · have hpos : (0 : ℤ) < ((2 * k - i : ℕ) : ℤ) := by
      exact_mod_cast (show 0 < 2 * k - i by omega)
    omega
  · have hpos : (0 : ℤ) < ((k - i : ℕ) : ℤ) := by
      exact_mod_cast (show 0 < k - i by omega)
    omega
  · have hpos : (0 : ℤ) < ((3 * k - 2 * i : ℕ) : ℤ) := by
      exact_mod_cast (show 0 < 3 * k - 2 * i by omega)
    omega



private lemma BalA_coord {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1) {z : ℤ}
    (hz : z ∈ BalA k i) :
    (z = ((1 + i : ℕ) : ℤ) ∧ RegA2 k z.toNat) ∨
    (z = ((3 * k - 1 - 2 * i : ℕ) : ℤ) ∧ RegA3 k z.toNat) ∨
    (z = -((3 * k - i : ℕ) : ℤ) ∧ RegA1 k (-z).toNat) := by
  unfold BalA at hz
  rcases mem_triple hz with h | h | h
  · right; right; refine ⟨h, ?_⟩
    unfold RegA1
    have h1 : (3 * k - i : ℕ) = (-z).toNat := by omega
    constructor <;> omega
  · left; refine ⟨h, ?_⟩
    unfold RegA2
    have h1 : (1 + i : ℕ) = z.toNat := by omega
    constructor <;> omega
  · right; left; refine ⟨h, ?_⟩
    unfold RegA3
    have h1 : (3 * k - 1 - 2 * i : ℕ) = z.toNat := by omega
    refine ⟨by omega, by omega, ?_⟩
    omega

private lemma BalB_coord {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1) {z : ℤ}
    (hz : z ∈ BalB k i) :
    (z = ((3 * k - 2 * i : ℕ) : ℤ) ∧ RegB3 k z.toNat) ∨
    (z = -((2 * k - i : ℕ) : ℤ) ∧ RegB1 k (-z).toNat) ∨
    (z = -((k - i : ℕ) : ℤ) ∧ RegB2 k (-z).toNat) := by
  unfold BalB at hz
  rcases mem_triple hz with h | h | h
  · right; left; refine ⟨h, ?_⟩
    unfold RegB1
    have h1 : (2 * k - i : ℕ) = (-z).toNat := by omega
    constructor <;> omega
  · right; right; refine ⟨h, ?_⟩
    unfold RegB2
    have h1 : (k - i : ℕ) = (-z).toNat := by omega
    constructor <;> omega
  · left; refine ⟨h, ?_⟩
    unfold RegB3
    have h1 : (3 * k - 2 * i : ℕ) = z.toNat := by omega
    refine ⟨by omega, by omega, ?_⟩
    omega

private lemma BalA_disjoint {k i j : ℕ} (hk : 1 ≤ k)
    (hi : i ≤ k - 1) (hj : j ≤ k - 1) (hij : i ≠ j) :
    Disjoint (BalA k i) (BalA k j) := by
  rw [Finset.disjoint_left]
  intro z hzi hzj
  unfold BalA at hzi hzj
  rcases mem_triple hzi with hzi | hzi | hzi
  <;> rcases mem_triple hzj with hzj | hzj | hzj
  <;> omega

private lemma BalB_disjoint {k i j : ℕ} (hk : 1 ≤ k)
    (hi : i ≤ k - 1) (hj : j ≤ k - 1) (hij : i ≠ j) :
    Disjoint (BalB k i) (BalB k j) := by
  rw [Finset.disjoint_left]
  intro z hzi hzj
  unfold BalB at hzi hzj
  rcases mem_triple hzi with hzi | hzi | hzi
  <;> rcases mem_triple hzj with hzj | hzj | hzj
  <;> omega

private lemma BalA_BalB_disjoint {k i j : ℕ} (hk : 1 ≤ k)
    (hi : i ≤ k - 1) (hj : j ≤ k - 1) :
    Disjoint (BalA k i) (BalB k j) := by
  rw [Finset.disjoint_left]
  intro z hza hzb
  unfold BalA at hza
  unfold BalB at hzb
  rcases mem_triple hza with hza | hza | hza
  <;> rcases mem_triple hzb with hzb | hzb | hzb
  <;> omega

private lemma mem_BalA_A1 {k w : ℕ} (hk : 1 ≤ k) (hw : 2 * k + 1 ≤ w) (hwk : w ≤ 3 * k) :
    -((w : ℕ) : ℤ) ∈ BalA k (3 * k - w) := by
  unfold BalA
  simp only [Finset.mem_insert, Finset.mem_singleton]
  left; omega

private lemma mem_BalA_A2 {k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) (hwk : w ≤ k) :
    ((w : ℕ) : ℤ) ∈ BalA k (w - 1) := by
  unfold BalA
  simp only [Finset.mem_insert, Finset.mem_singleton]
  right; left; omega

private lemma mem_BalA_A3 {k w : ℕ} (hk : 1 ≤ k) (hwk : k + 1 ≤ w) (hw3 : w ≤ 3 * k - 1)
    (he : (3 * k - 1 - w) % 2 = 0) :
    ((w : ℕ) : ℤ) ∈ BalA k ((3 * k - 1 - w) / 2) := by
  unfold BalA
  simp only [Finset.mem_insert, Finset.mem_singleton]
  right; right; omega

private lemma mem_BalB_B1 {k w : ℕ} (hk : 1 ≤ k) (hw : k + 1 ≤ w) (hwk : w ≤ 2 * k) :
    -((w : ℕ) : ℤ) ∈ BalB k (2 * k - w) := by
  unfold BalB
  simp only [Finset.mem_insert, Finset.mem_singleton]
  left; omega

private lemma mem_BalB_B2 {k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) (hwk : w ≤ k) :
    -((w : ℕ) : ℤ) ∈ BalB k (k - w) := by
  unfold BalB
  simp only [Finset.mem_insert, Finset.mem_singleton]
  right; left; omega

private lemma mem_BalB_B3 {k w : ℕ} (hk : 1 ≤ k) (hwk : k + 2 ≤ w) (hw3 : w ≤ 3 * k)
    (he : (3 * k - w) % 2 = 0) :
    ((w : ℕ) : ℤ) ∈ BalB k ((3 * k - w) / 2) := by
  unfold BalB
  simp only [Finset.mem_insert, Finset.mem_singleton]
  right; right; omega



private lemma extra_block_balanced_zero : IsBalancedBlock ({0} : Finset ℤ) := by
  left; rfl

private lemma extra_block_balanced_ends {L : ℕ} (hL : L = 3 * (L / 3) + 1) :
    IsBalancedBlock ({(-(L : ℤ)), 0, (L : ℤ)} : Finset ℤ) := by
  right
  have hLpos : (0 : ℤ) < (L : ℤ) := by omega
  have hne1 : -(L : ℤ) ≠ 0 := by omega
  have hne2 : -(L : ℤ) ≠ (L : ℤ) := by omega
  have hne3 : (L : ℤ) ≠ 0 := by omega
  constructor
  · simp [hne1, hne2, hne3.symm]
  · simp [hne1, hne2, hne3.symm]

private lemma zero_disjoint_BalP {k : ℕ} (hk : 1 ≤ k) {C : Finset ℤ}
    (hC : C ∈ (Finset.range k).image (BalA k) ∪ (Finset.range k).image (BalB k)) :
    Disjoint ({0} : Finset ℤ) C := by
  rw [Finset.disjoint_left]
  intro z hz hzC
  simp only [Finset.mem_singleton] at hz
  subst z
  rw [Finset.mem_union] at hC
  rcases hC with hC | hC
  · rcases Finset.mem_image.mp hC with ⟨i, hi, rfl⟩
    exact (BalA_nonzero hk (by have := Finset.mem_range.mp hi; omega) hzC) rfl
  · rcases Finset.mem_image.mp hC with ⟨i, hi, rfl⟩
    exact (BalB_nonzero hk (by have := Finset.mem_range.mp hi; omega) hzC) rfl

private lemma ends_disjoint_BalP {L k : ℕ} (hk : 1 ≤ k) (hL : L = 3 * k + 1) {C : Finset ℤ}
    (hC : C ∈ (Finset.range k).image (BalA k) ∪ (Finset.range k).image (BalB k)) :
    Disjoint ({(-(L : ℤ)), 0, (L : ℤ)} : Finset ℤ) C := by
  rw [Finset.disjoint_left]
  intro z hz hzC
  rw [Finset.mem_union] at hC
  rcases mem_triple hz with hz | hz | hz
  · subst z
    have hLnonneg : (0 : ℤ) ≤ (L : ℤ) := by positivity
    have habs : |(-(L : ℤ))| = (L : ℤ) := by rw [abs_neg, abs_of_nonneg hLnonneg]
    rcases hC with hC | hC
    · rcases Finset.mem_image.mp hC with ⟨i, hi, rfl⟩
      have hle := BalA_abs_le hk (by have := Finset.mem_range.mp hi; omega) hzC
      omega
    · rcases Finset.mem_image.mp hC with ⟨i, hi, rfl⟩
      have hle := BalB_abs_le hk (by have := Finset.mem_range.mp hi; omega) hzC
      omega
  · subst z
    exact Finset.disjoint_left.mp (zero_disjoint_BalP hk (Finset.mem_union.mpr hC)) (by simp) hzC
  · subst z
    have hLnonneg : (0 : ℤ) ≤ (L : ℤ) := by positivity
    have habs : |(L : ℤ)| = (L : ℤ) := abs_of_nonneg hLnonneg
    rcases hC with hC | hC
    · rcases Finset.mem_image.mp hC with ⟨i, hi, rfl⟩
      have hle := BalA_abs_le hk (by have := Finset.mem_range.mp hi; omega) hzC
      omega
    · rcases Finset.mem_image.mp hC with ⟨i, hi, rfl⟩
      have hle := BalB_abs_le hk (by have := Finset.mem_range.mp hi; omega) hzC
      omega

private lemma pos_covered {k w : ℕ} (hk : 1 ≤ k) (hw1 : 1 ≤ w) (hw3 : w ≤ 3 * k) :
    ((w : ℕ) : ℤ) ∈
      ((Finset.range k).image (BalA k) ∪ (Finset.range k).image (BalB k)).biUnion id := by
  by_cases hwk : w ≤ k
  · refine Finset.mem_biUnion.mpr ⟨BalA k (w - 1),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w - 1, Finset.mem_range.mpr (by omega), rfl⟩),
      mem_BalA_A2 hk hw1 hwk⟩
  · by_cases hwtop : w = 3 * k
    · subst w
      refine Finset.mem_biUnion.mpr ⟨BalB k 0,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩),
        ?_⟩
      have h := mem_BalB_B3 (k := k) (w := 3 * k) hk (by omega) (by omega) (by simp)
      simpa using h
    · have hw3' : w ≤ 3 * k - 1 := by omega
      have hwk1 : k + 1 ≤ w := by omega
      have hlt : (3 * k - 1 - w) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      by_cases he : (3 * k - 1 - w) % 2 = 0
      · refine Finset.mem_biUnion.mpr ⟨BalA k ((3 * k - 1 - w) / 2),
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(3 * k - 1 - w) / 2,
            Finset.mem_range.mpr (by omega), rfl⟩),
          mem_BalA_A3 hk hwk1 hw3' he⟩
      · have he' : (3 * k - w) % 2 = 0 := by omega
        have hwk2 : k + 2 ≤ w := by omega
        refine Finset.mem_biUnion.mpr ⟨BalB k ((3 * k - w) / 2),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(3 * k - w) / 2,
            Finset.mem_range.mpr (by omega), rfl⟩),
          mem_BalB_B3 hk hwk2 hw3 he'⟩

private lemma neg_covered {k w : ℕ} (hk : 1 ≤ k) (hw1 : 1 ≤ w) (hw3 : w ≤ 3 * k) :
    -((w : ℕ) : ℤ) ∈
      ((Finset.range k).image (BalA k) ∪ (Finset.range k).image (BalB k)).biUnion id := by
  by_cases hwk : w ≤ k
  · refine Finset.mem_biUnion.mpr ⟨BalB k (k - w),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k - w, Finset.mem_range.mpr (by omega), rfl⟩),
      mem_BalB_B2 hk hw1 hwk⟩
  · by_cases hw2k : w ≤ 2 * k
    · refine Finset.mem_biUnion.mpr ⟨BalB k (2 * k - w),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨2 * k - w,
          Finset.mem_range.mpr (by omega), rfl⟩),
        mem_BalB_B1 hk (by omega) hw2k⟩
    · refine Finset.mem_biUnion.mpr ⟨BalA k (3 * k - w),
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨3 * k - w,
          Finset.mem_range.mpr (by omega), rfl⟩),
        mem_BalA_A1 hk (by omega) hw3⟩


lemma balanced_partition_BalOne {L : ℕ} (hmod : L % 3 ≠ 2) :
    IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) (BalOne L) := by
  classical
  set k := L / 3 with hkdef
  have hkL : L = 3 * k + L % 3 := by omega
  have hr : L % 3 = 0 ∨ L % 3 = 1 := by omega
  have hL : L = 3 * k ∨ L = 3 * k + 1 := by omega
  by_cases hk0 : k = 0
  · subst k
    have hL01 : L = 0 ∨ L = 1 := by omega
    rcases hL01 with rfl | rfl
    · unfold BalOne
      simp [IsBalancedPartition, IsBalancedBlock]
    · unfold BalOne
      simp [IsBalancedPartition, IsBalancedBlock]
      decide
  have hk : 1 ≤ k := by omega
  let P : Finset (Finset ℤ) := (Finset.range k).image (BalA k) ∪ (Finset.range k).image (BalB k)
  let E : Finset (Finset ℤ) :=
    if L % 3 = 0 then ({({0} : Finset ℤ)} : Finset (Finset ℤ))
    else {({(-(L : ℤ)), 0, (L : ℤ)} : Finset ℤ)}
  have hBal : BalOne L = P ∪ E := by
    simp [BalOne, P, E, hkdef]
  rw [hBal]
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_union] at hA
    rcases hA with hA | hA
    · rw [Finset.mem_union] at hA
      rcases hA with hA | hA
      · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
        exact BalA_block hk (by have := Finset.mem_range.mp hi; omega)
      · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
        exact BalB_block hk (by have := Finset.mem_range.mp hi; omega)
    · by_cases h0 : L % 3 = 0
      · simp [E, h0] at hA
        subst A
        exact extra_block_balanced_zero
      · simp [E, h0] at hA
        subst A
        exact extra_block_balanced_ends (by omega)
  · intro A hA C hC hne
    rw [Finset.mem_union] at hA hC
    rcases hA with hA | hA
    · rcases hC with hC | hC
      · rw [Finset.mem_union] at hA hC
        rcases hA with hA | hA
        · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
          rcases hC with hC | hC
          · rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
            have hij : i ≠ j := by intro h; apply hne; rw [h]
            exact BalA_disjoint hk (by have := Finset.mem_range.mp hi; omega)
              (by have := Finset.mem_range.mp hj; omega) hij
          · rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
            exact BalA_BalB_disjoint hk (by have := Finset.mem_range.mp hi; omega)
              (by have := Finset.mem_range.mp hj; omega)
        · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
          rcases hC with hC | hC
          · rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
            exact (BalA_BalB_disjoint hk (by have := Finset.mem_range.mp hj; omega)
              (by have := Finset.mem_range.mp hi; omega)).symm
          · rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
            have hij : i ≠ j := by intro h; apply hne; rw [h]
            exact BalB_disjoint hk (by have := Finset.mem_range.mp hi; omega)
              (by have := Finset.mem_range.mp hj; omega) hij
      · by_cases h0 : L % 3 = 0
        · simp [E, h0] at hC
          subst C
          exact (zero_disjoint_BalP hk hA).symm
        · simp [E, h0] at hC
          subst C
          exact (ends_disjoint_BalP hk (by omega) hA).symm
    · rcases hC with hC | hC
      · by_cases h0 : L % 3 = 0
        · simp [E, h0] at hA
          subst A
          exact zero_disjoint_BalP hk hC
        · simp [E, h0] at hA
          subst A
          exact ends_disjoint_BalP hk (by omega) hC
      · have hEcard : E.card ≤ 1 := by
          by_cases h0 : L % 3 = 0 <;> simp [E, h0]
        exact (hne ((Finset.card_le_one.mp hEcard) A hA C hC)).elim
  · ext z
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
      rw [Finset.mem_union] at hA
      rcases hA with hA | hA
      · rw [Finset.mem_union] at hA
        rcases hA with hA | hA
        · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
          have hle := BalA_abs_le hk (by have := Finset.mem_range.mp hi; omega) hzA
          have hL3 : 3 * k ≤ L := by omega
          have habs := abs_le.mp hle
          rw [Finset.mem_Icc]
          omega
        · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
          have hle := BalB_abs_le hk (by have := Finset.mem_range.mp hi; omega) hzA
          have hL3 : 3 * k ≤ L := by omega
          have habs := abs_le.mp hle
          rw [Finset.mem_Icc]
          omega
      · by_cases h0 : L % 3 = 0
        · simp [E, h0] at hA
          subst A
          have hzEq : z = 0 := by simpa using hzA
          subst z
          rw [Finset.mem_Icc]
          constructor <;> omega
        · simp [E, h0] at hA
          subst A
          rcases mem_triple hzA with hzA | hzA | hzA
          <;> subst z
          <;> rw [Finset.mem_Icc]
          <;> omega
    · intro hz
      rw [Finset.mem_Icc] at hz
      have hPE : P.biUnion id ⊆ (P ∪ E).biUnion id := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
        exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_union_left E hA, hxA⟩
      have hmemPA : ∀ {i : ℕ}, i < k → ∀ {x : ℤ}, x ∈ BalA k i →
          x ∈ (P ∪ E).biUnion id := by
        intro i hi x hx
        exact Finset.mem_biUnion.mpr ⟨BalA k i,
          Finset.mem_union_left E (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)), hx⟩
      have hmemPB : ∀ {i : ℕ}, i < k → ∀ {x : ℤ}, x ∈ BalB k i →
          x ∈ (P ∪ E).biUnion id := by
        intro i hi x hx
        exact Finset.mem_biUnion.mpr ⟨BalB k i,
          Finset.mem_union_left E (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)), hx⟩
      have hmemE : ∀ {A : Finset ℤ}, A ∈ E → ∀ {x : ℤ}, x ∈ A →
          x ∈ (P ∪ E).biUnion id := by
        intro A hA x hx
        exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_union_right P hA, hx⟩
      by_cases hz0 : z = 0
      · subst z
        by_cases h0 : L % 3 = 0
        · exact hmemE (A := {0}) (x := 0) (by simp [E, h0]) (by simp)
        · exact hmemE (A := {(-(L : ℤ)), 0, (L : ℤ)}) (x := 0) (by simp [E, h0]) (by simp)
      · rcases lt_or_gt_of_ne hz0 with hzneg | hzpos
        · let w := (-z).toNat
          have hzw : -(z) = (w : ℤ) := by omega
          have hwL : w ≤ L := by omega
          have hw1 : 1 ≤ w := by omega
          by_cases h0 : L % 3 = 0
          · have hL0 : L = 3 * k := by omega
            have hw3 : w ≤ 3 * k := by omega
            have hcov : -((w : ℕ) : ℤ) ∈ P.biUnion id := by
              simpa [P] using (neg_covered hk hw1 hw3)
            have hzEq : z = -((w : ℕ) : ℤ) := by omega
            rw [hzEq]
            exact hPE hcov
          · by_cases hwtop : w = L
            · have hzEq : z = -(L : ℤ) := by omega
              rw [hzEq]
              exact hmemE (A := {(-(L : ℤ)), 0, (L : ℤ)}) (x := -(L : ℤ)) (by simp [E, h0]) (by simp)
            · have hL1 : L = 3 * k + 1 := by omega
              have hw3 : w ≤ 3 * k := by omega
              have hcov : -((w : ℕ) : ℤ) ∈ P.biUnion id := by
                simpa [P] using (neg_covered hk hw1 hw3)
              have hzEq : z = -((w : ℕ) : ℤ) := by omega
              rw [hzEq]
              exact hPE hcov
        · let w := z.toNat
          have hzw : z = (w : ℤ) := by omega
          have hwL : w ≤ L := by omega
          have hw1 : 1 ≤ w := by omega
          by_cases h0 : L % 3 = 0
          · have hL0 : L = 3 * k := by omega
            have hw3 : w ≤ 3 * k := by omega
            have hcov : ((w : ℕ) : ℤ) ∈ P.biUnion id := by
              simpa [P] using (pos_covered hk hw1 hw3)
            rw [hzw]
            exact hPE hcov
          · by_cases hwtop : w = L
            · have hzEq : z = (L : ℤ) := by omega
              rw [hzEq]
              exact hmemE (A := {(-(L : ℤ)), 0, (L : ℤ)}) (x := (L : ℤ)) (by simp [E, h0]) (by simp)
            · have hL1 : L = 3 * k + 1 := by omega
              have hw3 : w ≤ 3 * k := by omega
              have hcov : ((w : ℕ) : ℤ) ∈ P.biUnion id := by
                simpa [P] using (pos_covered hk hw1 hw3)
              rw [hzw]
              exact hPE hcov

#print axioms ProofGen.GurvichNaumova.balanced_partition_BalOne


/-! ### Lemma 2(2): the general even halving lift -/

private def oddMap (x : ℕ) : ℕ := 2 * x - 1

private def OddLift (M : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  M.image (fun A => A.image oddMap)

private def EvenLift (m : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).image (fun i => ({2 * i, 2 * (m + i)} : Finset ℕ))

private def Meven (m : ℕ) (M : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  OddLift M ∪ EvenLift m

private lemma oddMap_inj {m a b : ℕ} (ha : a ∈ Finset.Icc 1 (2 * m))
    (hb : b ∈ Finset.Icc 1 (2 * m)) (h : oddMap a = oddMap b) : a = b := by
  unfold oddMap at h
  have ha1 := (Finset.mem_Icc.mp ha).1
  have hb1 := (Finset.mem_Icc.mp hb).1
  omega

private lemma oddMap_mem_Icc {m a : ℕ} (ha : a ∈ Finset.Icc 1 (2 * m)) :
    oddMap a ∈ Finset.Icc 1 (4 * m) := by
  unfold oddMap
  have ha1 := (Finset.mem_Icc.mp ha).1
  have ha2 := (Finset.mem_Icc.mp ha).2
  rw [Finset.mem_Icc]
  constructor <;> omega

private lemma oddMap_odd {a : ℕ} (ha : 1 ≤ a) : Odd (oddMap a) := by
  refine ⟨a - 1, ?_⟩
  unfold oddMap
  omega

private lemma EvenLift_card {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    ({2 * i, 2 * (m + i)} : Finset ℕ).card = 2 := by
  have hne : 2 * i ≠ 2 * (m + i) := by omega
  simp [hne]

private lemma EvenLift_sum {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    ({2 * i, 2 * (m + i)} : Finset ℕ).sum id = 2 * m + 4 * i := by
  have hne : 2 * i ≠ 2 * (m + i) := by omega
  rw [pair_sum hne]
  ring

private lemma OddLift_card {m : ℕ} {M : Finset (Finset ℕ)} (hM : IsKMatching m M)
    {A : Finset ℕ} (hA : A ∈ M) : (A.image oddMap).card = 2 := by
  rw [← hM.1 A hA]
  refine Finset.card_image_of_injOn ?_
  intro a ha b hb h
  have haI : a ∈ Finset.Icc 1 (2 * m) := by
    rw [← hM.2.2.1]
    exact Finset.mem_biUnion.mpr ⟨A, hA, (show a ∈ A from ha)⟩
  have hbI : b ∈ Finset.Icc 1 (2 * m) := by
    rw [← hM.2.2.1]
    exact Finset.mem_biUnion.mpr ⟨A, hA, (show b ∈ A from hb)⟩
  exact oddMap_inj haI hbI h

private lemma OddLift_sum {m : ℕ} {M : Finset (Finset ℕ)} (hM : IsKMatching m M)
    {A : Finset ℕ} (hA : A ∈ M) :
    (A.image oddMap).sum id = 2 * A.sum id - 2 := by
  rcases Finset.card_eq_two.mp (hM.1 A hA) with ⟨a, b, hne, rfl⟩
  have haI : a ∈ Finset.Icc 1 (2 * m) := by
    rw [← hM.2.2.1]
    exact Finset.mem_biUnion.mpr ⟨{a, b}, hA, by simp⟩
  have hbI : b ∈ Finset.Icc 1 (2 * m) := by
    rw [← hM.2.2.1]
    exact Finset.mem_biUnion.mpr ⟨{a, b}, hA, by simp⟩
  have ha1 := (Finset.mem_Icc.mp haI).1
  have hb1 := (Finset.mem_Icc.mp hbI).1
  have hne' : oddMap a ≠ oddMap b := by unfold oddMap; omega
  rw [show ({a, b} : Finset ℕ).image oddMap = {oddMap a, oddMap b} by
    ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hz
      rcases hz with hz | hz
      · exact ⟨a, by simp, hz.symm⟩
      · exact ⟨b, by simp, hz.symm⟩]
  rw [pair_sum hne', pair_sum hne]
  unfold oddMap
  omega



private lemma mem_OddLift_biUnion {M : Finset (Finset ℕ)} {z : ℕ} :
    z ∈ (OddLift M).biUnion id ↔
      ∃ B ∈ M, ∃ x ∈ B, oddMap x = z := by
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
    rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
    rcases Finset.mem_image.mp hzA with ⟨x, hx, hEq⟩
    exact ⟨B, hB, x, hx, hEq⟩
  · rintro ⟨B, hB, x, hx, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨B.image oddMap, Finset.mem_image.mpr ⟨B, hB, rfl⟩,
      Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

private lemma mem_EvenLift_biUnion {m z : ℕ} :
    z ∈ (EvenLift m).biUnion id ↔
      ∃ i ∈ Finset.Icc 1 m, z = 2 * i ∨ z = 2 * (m + i) := by
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
    rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
    exact ⟨i, hi, mem_pair_or hzA⟩
  · rintro ⟨i, hi, hz | hz⟩
    · exact Finset.mem_biUnion.mpr ⟨{2 * i, 2 * (m + i)},
        Finset.mem_image.mpr ⟨i, hi, rfl⟩, by simp [hz]⟩
    · exact Finset.mem_biUnion.mpr ⟨{2 * i, 2 * (m + i)},
        Finset.mem_image.mpr ⟨i, hi, rfl⟩, by simp [hz]⟩

private lemma OddLift_biUnion {m : ℕ} (hm : 1 ≤ m) {M : Finset (Finset ℕ)}
    (hM : IsKMatching m M) :
    (OddLift M).biUnion id = (Finset.Icc 1 (4 * m)).filter (fun x => Odd x) := by
  ext z
  rw [mem_OddLift_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨B, hB, x, hx, rfl⟩
    have hxI : x ∈ Finset.Icc 1 (2 * m) := by
      rw [← hM.2.2.1]
      exact Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
    exact ⟨oddMap_mem_Icc hxI, oddMap_odd (Finset.mem_Icc.mp hxI).1⟩
  · rintro ⟨hzI, hzodd⟩
    have hz1 := (Finset.mem_Icc.mp hzI).1
    have hz2 := (Finset.mem_Icc.mp hzI).2
    rcases hzodd with ⟨q, hq⟩
    let x := q + 1
    have hxI : x ∈ Finset.Icc 1 (2 * m) := by
      rw [Finset.mem_Icc]
      dsimp only [x]
      constructor <;> omega
    have hxM : x ∈ M.biUnion id := by rw [hM.2.2.1]; exact hxI
    rcases Finset.mem_biUnion.mp hxM with ⟨B, hB, hxB⟩
    exact ⟨B, hB, x, hxB, by unfold oddMap; dsimp only [x]; omega⟩

private lemma EvenLift_biUnion {m : ℕ} (hm : 1 ≤ m) :
    (EvenLift m).biUnion id = (Finset.Icc 1 (4 * m)).filter (fun x => Even x) := by
  ext z
  rw [mem_EvenLift_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi, hz | hz⟩
    · refine ⟨?_, ?_⟩
      · rw [Finset.mem_Icc]
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hi2 := (Finset.mem_Icc.mp hi).2
        constructor <;> omega
      · exact ⟨i, by rw [hz]; ring⟩
    · refine ⟨?_, ?_⟩
      · rw [Finset.mem_Icc]
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hi2 := (Finset.mem_Icc.mp hi).2
        constructor <;> omega
      · exact ⟨m + i, by rw [hz]; ring⟩
  · rintro ⟨hzI, hzeven⟩
    have hz1 := (Finset.mem_Icc.mp hzI).1
    have hz2 := (Finset.mem_Icc.mp hzI).2
    rcases hzeven with ⟨j, hj⟩
    have hzEven2 : z = 2 * j := by omega
    by_cases hjm : j ≤ m
    · refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjm⟩, Or.inl ?_⟩
      omega
    · refine ⟨j - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr ?_⟩
      omega

private lemma OddLift_internal_disjoint {m : ℕ} {M : Finset (Finset ℕ)}
    (hM : IsKMatching m M) {A B : Finset ℕ} (hA : A ∈ M) (hB : B ∈ M)
    (hne : A ≠ B) : Disjoint (A.image oddMap) (B.image oddMap) := by
  rw [Finset.disjoint_left]
  intro z hzA hzB
  rcases Finset.mem_image.mp hzA with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hzB with ⟨b, hb, hEq⟩
  have haI : a ∈ Finset.Icc 1 (2 * m) := by
    rw [← hM.2.2.1]
    exact Finset.mem_biUnion.mpr ⟨A, hA, ha⟩
  have hbI : b ∈ Finset.Icc 1 (2 * m) := by
    rw [← hM.2.2.1]
    exact Finset.mem_biUnion.mpr ⟨B, hB, hb⟩
  have hab : a = b := oddMap_inj haI hbI hEq.symm
  subst b
  exact Finset.disjoint_left.mp (hM.2.1 A hA B hB hne) ha hb

private lemma EvenLift_internal_disjoint {m : ℕ} (hm : 1 ≤ m)
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 m) (hj : j ∈ Finset.Icc 1 m)
    (hne : i ≠ j) :
    Disjoint ({2 * i, 2 * (m + i)} : Finset ℕ) ({2 * j, 2 * (m + j)} : Finset ℕ) := by
  rw [Finset.disjoint_left]
  intro z hzi hzj
  have hi1 := (Finset.mem_Icc.mp hi).1
  have hi2 := (Finset.mem_Icc.mp hi).2
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hj2 := (Finset.mem_Icc.mp hj).2
  rcases mem_pair_or hzi with hzi | hzi <;> rcases mem_pair_or hzj with hzj | hzj <;> omega

private lemma OddLift_EvenLift_disjoint {m : ℕ} (hm : 1 ≤ m)
    {M : Finset (Finset ℕ)} (hM : IsKMatching m M)
    {A C : Finset ℕ} (hA : A ∈ OddLift M) (hC : C ∈ EvenLift m) :
    Disjoint A C := by
  rw [Finset.disjoint_left]
  intro z hzA hzC
  rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
  rcases Finset.mem_image.mp hC with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hzA with ⟨x, hx, rfl⟩
  have hxI : x ∈ Finset.Icc 1 (2 * m) := by
    rw [← hM.2.2.1]
    exact Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
  have ho : Odd (oddMap x) := oddMap_odd (Finset.mem_Icc.mp hxI).1
  rcases mem_pair_or hzC with hzC | hzC
  · rw [hzC] at ho
    rcases ho with ⟨q, hq⟩
    omega
  · rw [hzC] at ho
    rcases ho with ⟨q, hq⟩
    omega

private lemma OddLift_sum_image {m : ℕ} {M : Finset (Finset ℕ)} (hM : IsKMatching m M) :
    (OddLift M).image (fun A => A.sum id) = (Sk m).image (fun s => 2 * s - 2) := by
  ext s
  simp only [OddLift, Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨A, ⟨B, hB, rfl⟩, hs⟩
    refine ⟨B.sum id, ?_, ?_⟩
    · rw [← hM.2.2.2]
      exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
    · rw [OddLift_sum hM hB] at hs
      exact hs
  · rintro ⟨t, ht, rfl⟩
    have htM : t ∈ M.image (fun A => A.sum id) := by rw [hM.2.2.2]; exact ht
    rcases Finset.mem_image.mp htM with ⟨B, hB, rfl⟩
    refine ⟨B.image oddMap, ⟨B, hB, rfl⟩, ?_⟩
    exact OddLift_sum hM hB

private lemma EvenLift_sum_image {m : ℕ} (hm : 1 ≤ m) :
    (EvenLift m).image (fun A => A.sum id) = (Finset.Icc 1 m).image (fun i => 2 * m + 4 * i) := by
  ext s
  simp only [EvenLift, Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨A, ⟨i, hi, rfl⟩, hs⟩
    exact ⟨i, hi, by rw [← hs, EvenLift_sum hm i]⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨{2 * i, 2 * (m + i)}, ⟨i, hi, rfl⟩, ?_⟩
    exact EvenLift_sum hm i

private lemma Sk_even_split {m : ℕ} (hm : 1 ≤ m) :
    Sk (2 * m) = (Sk m).image (fun s => 2 * s - 2) ∪
      (Finset.Icc 1 m).image (fun i => 2 * m + 4 * i) := by
  ext s
  simp only [Sk, Finset.mem_image, Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj1 : 1 ≤ j := hj.1
    have hj2 : j ≤ 2 * m := hj.2
    rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
    · right
      refine ⟨i, ?_, ?_⟩
      · constructor <;> omega
      · omega
    · left
      refine ⟨m + 2 * (i + 1), ?_, ?_⟩
      · refine ⟨i + 1, ?_, ?_⟩
        · constructor <;> omega
        · omega
      · omega
  · intro h
    rcases h with ⟨t, ⟨i, hi, rfl⟩, rfl⟩ | ⟨i, hi, rfl⟩
    · have hi1 : 1 ≤ i := hi.1
      have hi2 : i ≤ m := hi.2
      refine ⟨2 * i - 1, ?_, ?_⟩
      · constructor <;> omega
      · omega
    · have hi1 : 1 ≤ i := hi.1
      have hi2 : i ≤ m := hi.2
      refine ⟨2 * i, ?_, ?_⟩
      · constructor <;> omega
      · omega



private lemma biUnion_union_id {s t : Finset (Finset ℕ)} :
    (s ∪ t).biUnion id = s.biUnion id ∪ t.biUnion id := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨A, hA | hA, hzA⟩
    · exact Or.inl ⟨A, hA, hzA⟩
    · exact Or.inr ⟨A, hA, hzA⟩
  · rintro (⟨A, hA, hzA⟩ | ⟨A, hA, hzA⟩)
    · exact ⟨A, Or.inl hA, hzA⟩
    · exact ⟨A, Or.inr hA, hzA⟩

private lemma diff_k_of_mem_Mstd {k a b : ℕ} (hab : a ≠ b)
    (h : ({a, b} : Finset ℕ) ∈ Mstd k) : b = a + k ∨ a = b + k := by
  rcases Finset.mem_image.mp h with ⟨i, hi, hEq⟩
  have hi1 := (Finset.mem_Icc.mp hi).1
  have hi2 := (Finset.mem_Icc.mp hi).2
  have ha : a = i ∨ a = k + i := by
    have := (by rw [hEq]; simp : a ∈ ({i, k + i} : Finset ℕ))
    exact mem_pair_or this
  have hb : b = i ∨ b = k + i := by
    have := (by rw [hEq]; simp : b ∈ ({i, k + i} : Finset ℕ))
    exact mem_pair_or this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

lemma Meven_matching {m : ℕ} (hm : 1 ≤ m) {M : Finset (Finset ℕ)}
    (hM : IsKMatching m M) : IsKMatching (2 * m) (Meven m M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [Meven, Finset.mem_union] at hA
    rcases hA with hA | hA
    · rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      exact OddLift_card hM hB
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      exact EvenLift_card hm i
  · intro A hA C hC hne
    rw [Meven, Finset.mem_union] at hA hC
    rcases hA with hA | hA
    · rcases hC with hC | hC
      · rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
        rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
        have hBD : B ≠ D := by intro h; apply hne; rw [h]
        exact OddLift_internal_disjoint hM hB hD hBD
      · rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
        rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
        exact OddLift_EvenLift_disjoint hm hM (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
          (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    · rcases hC with hC | hC
      · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
        exact (OddLift_EvenLift_disjoint hm hM (Finset.mem_image.mpr ⟨D, hD, rfl⟩)
          (Finset.mem_image.mpr ⟨i, hi, rfl⟩)).symm
      · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
        have hij : i ≠ j := by intro h; apply hne; rw [h]
        exact EvenLift_internal_disjoint hm hi hj hij
  · rw [Meven, biUnion_union_id, OddLift_biUnion hm hM, EvenLift_biUnion hm]
    have h2 : 2 * (2 * m) = 4 * m := by ring
    rw [h2]
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hzI, _⟩ | ⟨hzI, _⟩) <;> exact hzI
    · intro hzI
      rcases Nat.even_or_odd z with hze | hzo
      · exact Or.inr ⟨hzI, hze⟩
      · exact Or.inl ⟨hzI, hzo⟩
  · rw [Meven, Finset.image_union, OddLift_sum_image hM, EvenLift_sum_image hm, Sk_even_split hm]

private lemma OddLift_pair_image {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ({a, b} : Finset ℕ).image oddMap = {oddMap a, oddMap b} := by
  ext z
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hz
    rcases hz with hz | hz
    · exact ⟨a, by simp, hz.symm⟩
    · exact ⟨b, by simp, hz.symm⟩

private lemma eq_Mstd_of_all_diff {k : ℕ} {M : Finset (Finset ℕ)}
    (hM : IsKMatching k M)
    (hdiff : ∀ A ∈ M, ∃ a, A = {a, a + k}) : M = Mstd k := by
  ext A
  constructor
  · intro hA
    rcases hdiff A hA with ⟨a, rfl⟩
    have hmem : a ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨{a, a + k}, hA, by simp⟩
    have hI : a ∈ Finset.Icc 1 (2 * k) := by rwa [hM.2.2.1] at hmem
    have ha1 := (Finset.mem_Icc.mp hI).1
    have ha2 := (Finset.mem_Icc.mp hI).2
    have hmem2 : a + k ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨{a, a + k}, hA, by simp⟩
    have hI2 : a + k ∈ Finset.Icc 1 (2 * k) := by rwa [hM.2.2.1] at hmem2
    have ha2' := (Finset.mem_Icc.mp hI2).2
    have hale : a ≤ k := by omega
    exact Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha1, hale⟩, by simp [Nat.add_comm]⟩
  · intro hA
    rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hi2 := (Finset.mem_Icc.mp hi).2
    have hiM : i ∈ M.biUnion id := by rw [hM.2.2.1]; exact Finset.mem_Icc.mpr ⟨hi1, by omega⟩
    rcases Finset.mem_biUnion.mp hiM with ⟨B, hB, hiB⟩
    rcases hdiff B hB with ⟨a, rfl⟩
    have haI : a ∈ Finset.Icc 1 (2 * k) := by
      rw [← hM.2.2.1]
      exact Finset.mem_biUnion.mpr ⟨{a, a + k}, hB, by simp⟩
    have ha1 := (Finset.mem_Icc.mp haI).1
    have ha2 := (Finset.mem_Icc.mp haI).2
    rcases mem_pair_or hiB with rfl | rfl
    · simpa [Nat.add_comm] using hB
    · omega

private lemma Meven_ne_Mstd {m : ℕ} (hm : 1 ≤ m) {M : Finset (Finset ℕ)}
    (hM : IsKMatching m M) (hne : M ≠ Mstd m) : Meven m M ≠ Mstd (2 * m) := by
  intro hEq
  apply hne
  apply eq_Mstd_of_all_diff hM
  intro A hA
  rcases Finset.card_eq_two.mp (hM.1 A hA) with ⟨a, b, hab, rfl⟩
  have haI : a ∈ Finset.Icc 1 (2 * m) := by
    rw [← hM.2.2.1]
    exact Finset.mem_biUnion.mpr ⟨{a, b}, hA, by simp⟩
  have hbI : b ∈ Finset.Icc 1 (2 * m) := by
    rw [← hM.2.2.1]
    exact Finset.mem_biUnion.mpr ⟨{a, b}, hA, by simp⟩
  have ha1 := (Finset.mem_Icc.mp haI).1
  have hb1 := (Finset.mem_Icc.mp hbI).1
  have hmem : ({a, b} : Finset ℕ).image oddMap ∈ Meven m M := by
    rw [Meven]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨{a, b}, hA, rfl⟩)
  rw [hEq] at hmem
  rw [OddLift_pair_image ha1 hb1] at hmem
  have hdiff : oddMap b = oddMap a + 2 * m ∨ oddMap a = oddMap b + 2 * m :=
    diff_k_of_mem_Mstd (by unfold oddMap; omega) hmem
  unfold oddMap at hdiff
  rcases hdiff with h | h
  · exact ⟨a, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; omega⟩
  · exact ⟨b, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; omega⟩

theorem exists_alt_matching (k : ℕ) (hk : 3 ≤ k) (hk4 : k ≠ 4) :
    ∃ M : Finset (Finset ℕ), IsKMatching k M ∧ M ≠ Mstd k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkodd : k % 2 = 1
    · let m := k / 2
      have hkform : k = 2 * m + 1 := by omega
      refine ⟨Modd m, ?_, ?_⟩
      · simpa [hkform] using Modd_matching m (by omega : 1 ≤ m)
      · intro hEq
        apply Modd_ne_Mstd m (by omega)
        rwa [hkform] at hEq
    · by_cases hk8 : k = 8
      · subst k
        exact ⟨M8, matching_eight, by decide⟩
      · let m := k / 2
        have hkform : k = 2 * m := by omega
        have hm : 3 ≤ m := by omega
        have hm4 : m ≠ 4 := by omega
        rcases ih m (by omega : m < k) hm hm4 with ⟨M, hM, hMne⟩
        refine ⟨Meven m M, ?_, ?_⟩
        · simpa [hkform] using Meven_matching (by omega : 1 ≤ m) hM
        · intro hEq
          apply Meven_ne_Mstd (by omega : 1 ≤ m) hM hMne
          rwa [hkform] at hEq

#print axioms ProofGen.GurvichNaumova.exists_alt_matching

private def BalC (k i : ℕ) : Finset ℤ :=
  {(-((3 * k + 1 - i : ℕ) : ℤ)), ((1 + i : ℕ) : ℤ), ((3 * k - 2 * i : ℕ) : ℤ)}

private def BalD (k i : ℕ) : Finset ℤ :=
  {(-((2 * k + 1 - i : ℕ) : ℤ)), (-((k - i : ℕ) : ℤ)), ((3 * k + 1 - 2 * i : ℕ) : ℤ)}

/-- The zero-sum triple `{-x, -y, x+y}` associated to a matching pair `{x,y}`. -/
private def negPairTriple (P : Finset ℕ) : Finset ℤ :=
  P.image (fun x : ℕ => -((x : ℤ))) ∪ {((P.sum id : ℕ) : ℤ)}

/-- A three-element set of distinct integers summing to zero is a balanced block. -/
private lemma balancedBlock_of_triple {a b c : ℤ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hsum : a + b + c = 0) :
    IsBalancedBlock ({a, b, c} : Finset ℤ) := by
  right
  constructor
  · simp [hab, hac, hbc]
  · have h1 : a ∉ ({b, c} : Finset ℤ) := by simp [hab, hac]
    have h2 : b ∉ ({c} : Finset ℤ) := by simp [hbc]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    linarith

private lemma BalC_block {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1) :
    IsBalancedBlock (BalC k i) := by
  have hik : i < k := by omega
  have e1 : ((3 * k + 1 - i : ℕ) : ℤ) = 3 * (k : ℤ) + 1 - (i : ℤ) := by
    rw [Nat.cast_sub (by omega : i ≤ 3 * k + 1)]
    push_cast; ring
  have e2 : ((1 + i : ℕ) : ℤ) = 1 + (i : ℤ) := by push_cast; ring
  have e3 : ((3 * k - 2 * i : ℕ) : ℤ) = 3 * (k : ℤ) - 2 * (i : ℤ) := by
    rw [Nat.cast_sub (by omega : 2 * i ≤ 3 * k)]
    push_cast; ring
  have hki : (i : ℤ) < (k : ℤ) := by exact_mod_cast hik
  have p1 : (0 : ℤ) < 3 * (k : ℤ) + 1 - (i : ℤ) := by linarith
  have p2 : (0 : ℤ) < 1 + (i : ℤ) := by positivity
  have p3 : (0 : ℤ) < 3 * (k : ℤ) - 2 * (i : ℤ) := by linarith
  have h23 : 1 + (i : ℤ) < 3 * (k : ℤ) - 2 * (i : ℤ) := by linarith
  unfold BalC
  rw [e1, e2, e3]
  apply balancedBlock_of_triple
  · linarith
  · linarith
  · linarith
  · ring

private lemma BalD_block {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    IsBalancedBlock (BalD k i) := by
  have e1 : ((2 * k + 1 - i : ℕ) : ℤ) = 2 * (k : ℤ) + 1 - (i : ℤ) := by
    rw [Nat.cast_sub (by omega : i ≤ 2 * k + 1)]
    push_cast; ring
  have e2 : ((k - i : ℕ) : ℤ) = (k : ℤ) - (i : ℤ) := Nat.cast_sub hi
  have e3 : ((3 * k + 1 - 2 * i : ℕ) : ℤ) = 3 * (k : ℤ) + 1 - 2 * (i : ℤ) := by
    rw [Nat.cast_sub (by omega : 2 * i ≤ 3 * k + 1)]
    push_cast; ring
  have hki : (i : ℤ) ≤ (k : ℤ) := by exact_mod_cast hi
  have p1 : (0 : ℤ) < 2 * (k : ℤ) + 1 - (i : ℤ) := by linarith
  have p2 : (0 : ℤ) ≤ (k : ℤ) - (i : ℤ) := by linarith
  have p3 : (0 : ℤ) < 3 * (k : ℤ) + 1 - 2 * (i : ℤ) := by linarith
  have h12 : -(2 * (k : ℤ) + 1 - (i : ℤ)) < -((k : ℤ) - (i : ℤ)) := by linarith
  have h23 : -((k : ℤ) - (i : ℤ)) < 3 * (k : ℤ) + 1 - 2 * (i : ℤ) := by linarith
  unfold BalD
  rw [e1, e2, e3]
  apply balancedBlock_of_triple
  · linarith
  · linarith
  · linarith
  · ring

private lemma negPairTriple_block {P : Finset ℕ} (hcard : P.card = 2)
    (hpos : ∀ x ∈ P, 1 ≤ x) : IsBalancedBlock (negPairTriple P) := by
  rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
  have hx1 : 1 ≤ x := hpos x (by simp)
  have hy1 : 1 ≤ y := hpos y (by simp)
  have hT : negPairTriple ({x, y} : Finset ℕ) =
      ({-((x : ℤ)), -((y : ℤ)), ((x + y : ℕ) : ℤ)} : Finset ℤ) := by
    unfold negPairTriple
    rw [pair_sum hxy]
    ext z
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨w, hw, rfl⟩ | rfl)
      · rcases hw with (rfl | rfl) <;> simp
      · simp
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨x, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨y, Or.inr rfl, rfl⟩
      · exact Or.inr rfl
  rw [hT]
  have hxy' : (x : ℤ) ≠ (y : ℤ) := by exact_mod_cast hxy
  have hxpos : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx1
  have hypos : (0 : ℤ) < (y : ℤ) := by exact_mod_cast hy1
  have hsumcast : ((x + y : ℕ) : ℤ) = (x : ℤ) + (y : ℤ) := by push_cast; ring
  apply balancedBlock_of_triple
  · exact neg_injective.ne hxy'
  · rw [hsumcast]; linarith
  · rw [hsumcast]; linarith
  · rw [hsumcast]; ring

/-- Construct a balanced partition from balanced, pairwise-disjoint blocks whose
    total cardinality equals the ambient finite set. -/
private lemma balancedPartition_of_blocks {S : Finset ℤ} {B : Finset (Finset ℤ)}
    (hblock : ∀ A ∈ B, IsBalancedBlock A)
    (hdisj : ∀ A ∈ B, ∀ C ∈ B, A ≠ C → Disjoint A C)
    (hsub : ∀ A ∈ B, A ⊆ S)
    (hsum : ∑ A ∈ B, A.card = S.card) :
    IsBalancedPartition S B := by
  refine ⟨hblock, hdisj, ?_⟩
  have hsubU : B.biUnion id ⊆ S := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨A, hA, hzA⟩
    exact hsub A hA hzA
  have hcardU : (B.biUnion id).card = ∑ A ∈ B, A.card :=
    Finset.card_biUnion (fun A hA C hC hne => hdisj A hA C hC hne)
  exact Finset.eq_of_subset_of_card_le hsubU (by rw [hcardU, hsum])

/-- A symmetric integer interval `[-L, L]` has `2L+1` elements. -/
private lemma card_symm_Icc (L : ℕ) :
    (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
  rw [Int.card_Icc]
  have h : (L : ℤ) + 1 - (-(L : ℤ)) = ((2 * L + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

/-- Sum of cardinalities over an injective image of 3-element blocks. -/
private lemma sum_card_image3 {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → Finset ℤ} (hinj : Set.InjOn f s) (h3 : ∀ i ∈ s, (f i).card = 3) :
    ∑ A ∈ s.image f, A.card = 3 * s.card := by
  rw [Finset.sum_image hinj]
  rw [Finset.sum_congr rfl h3, Finset.sum_const]
  simp [mul_comm]

/-- Pairwise disjoint nonempty block families have disjoint images. -/
private lemma image_families_disjoint {α γ β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset γ} {f : α → Finset β} {g : γ → Finset β}
    (h : ∀ i ∈ s, ∀ j ∈ t, Disjoint (f i) (g j))
    (hne : ∀ i ∈ s, (f i).Nonempty) :
    Disjoint (s.image f) (t.image g) := by
  rw [Finset.disjoint_left]
  intro A hA1 hA2
  rcases Finset.mem_image.mp hA1 with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hA2 with ⟨j, hj, hEq⟩
  have hd := h i hi j hj
  rw [hEq] at hd
  rcases hne i hi with ⟨z, hz⟩
  exact Finset.disjoint_left.mp hd hz hz

/-- Pairwise disjoint nonempty blocks make the indexing map injective. -/
private lemma injOn_of_disjoint {α : Type*} {s : Finset α} {f : α → Finset ℤ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j))
    (hne : ∀ i ∈ s, (f i).Nonempty) : Set.InjOn f s := by
  intro i hi j hj hEq
  by_contra hij
  have hd := h i hi j hj hij
  rw [hEq] at hd
  rcases hne j hj with ⟨z, hz⟩
  exact Finset.disjoint_left.mp hd hz hz

private lemma BalC_card {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1) :
    (BalC k i).card = 3 := by
  have hb := BalC_block hk hi
  rcases hb with h0 | ⟨hc, _⟩
  · exfalso
    have hmem : ((1 + i : ℕ) : ℤ) ∈ BalC k i := by unfold BalC; simp
    rw [h0] at hmem
    simp only [Finset.mem_singleton] at hmem
    omega
  · exact hc

private lemma BalD_card {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    (BalD k i).card = 3 := by
  have hb := BalD_block hk hi
  rcases hb with h0 | ⟨hc, _⟩
  · exfalso
    have hmem : ((3 * k + 1 - 2 * i : ℕ) : ℤ) ∈ BalD k i := by unfold BalD; simp
    rw [h0] at hmem
    simp only [Finset.mem_singleton] at hmem
    have hpos : 0 < 3 * k + 1 - 2 * i := by omega
    omega
  · exact hc

private lemma BalC_nonempty {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1) :
    (BalC k i).Nonempty := by
  have := BalC_card hk hi
  exact Finset.card_pos.mp (by omega)

private lemma BalD_nonempty {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    (BalD k i).Nonempty := by
  have := BalD_card hk hi
  exact Finset.card_pos.mp (by omega)

private lemma BalC_disjoint {k i j : ℕ} (hk : 1 ≤ k)
    (hi : i ≤ k - 1) (hj : j ≤ k - 1) (hij : i ≠ j) :
    Disjoint (BalC k i) (BalC k j) := by
  rw [Finset.disjoint_left]
  intro z hzi hzj
  unfold BalC at hzi hzj
  rcases mem_triple hzi with hzi | hzi | hzi <;>
    rcases mem_triple hzj with hzj | hzj | hzj <;> omega

private lemma BalD_disjoint {k i j : ℕ} (hk : 1 ≤ k)
    (hi : i ≤ k) (hj : j ≤ k) (hij : i ≠ j) :
    Disjoint (BalD k i) (BalD k j) := by
  rw [Finset.disjoint_left]
  intro z hzi hzj
  unfold BalD at hzi hzj
  rcases mem_triple hzi with hzi | hzi | hzi <;>
    rcases mem_triple hzj with hzj | hzj | hzj <;> omega

private lemma BalC_BalD_disjoint {k i j : ℕ} (hk : 1 ≤ k)
    (hi : i ≤ k - 1) (hj : j ≤ k) :
    Disjoint (BalC k i) (BalD k j) := by
  rw [Finset.disjoint_left]
  intro z hzc hzd
  unfold BalC at hzc
  unfold BalD at hzd
  rcases mem_triple hzc with hzc | hzc | hzc <;>
    rcases mem_triple hzd with hzd | hzd | hzd <;> omega

private lemma BalC_abs_le {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1)
    {z : ℤ} (hz : z ∈ BalC k i) : |z| ≤ (3 * k + 1 : ℤ) := by
  unfold BalC at hz
  rcases mem_triple hz with h | h | h
  · rw [h, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((3 * k + 1 - i : ℕ) : ℤ))]
    exact_mod_cast (show 3 * k + 1 - i ≤ 3 * k + 1 by omega)
  · rw [h, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((1 + i : ℕ) : ℤ))]
    exact_mod_cast (show 1 + i ≤ 3 * k + 1 by omega)
  · rw [h, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((3 * k - 2 * i : ℕ) : ℤ))]
    exact_mod_cast (show 3 * k - 2 * i ≤ 3 * k + 1 by omega)

private lemma BalD_abs_le {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k)
    {z : ℤ} (hz : z ∈ BalD k i) : |z| ≤ (3 * k + 1 : ℤ) := by
  unfold BalD at hz
  rcases mem_triple hz with h | h | h
  · rw [h, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 * k + 1 - i : ℕ) : ℤ))]
    exact_mod_cast (show 2 * k + 1 - i ≤ 3 * k + 1 by omega)
  · rw [h, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((k - i : ℕ) : ℤ))]
    exact_mod_cast (show k - i ≤ 3 * k + 1 by omega)
  · rw [h, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((3 * k + 1 - 2 * i : ℕ) : ℤ))]
    exact_mod_cast (show 3 * k + 1 - 2 * i ≤ 3 * k + 1 by omega)

private lemma BalC_subset {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1) :
    BalC k i ⊆ Finset.Icc (-(3 * k + 1 : ℤ)) (3 * k + 1 : ℤ) := by
  intro z hz
  have := abs_le.mp (BalC_abs_le hk hi hz)
  rwa [Finset.mem_Icc]

private lemma BalD_subset {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    BalD k i ⊆ Finset.Icc (-(3 * k + 1 : ℤ)) (3 * k + 1 : ℤ) := by
  intro z hz
  have := abs_le.mp (BalD_abs_le hk hi hz)
  rwa [Finset.mem_Icc]


private def BalThree_mod1 (L : ℕ) : Finset (Finset ℤ) :=
  let k := L / 3
  (Finset.Icc 0 (k - 1)).image (BalC k) ∪ (Finset.Icc 0 k).image (BalD k)

private def BalThree_mod0 (k : ℕ) (M : Finset (Finset ℕ)) : Finset (Finset ℤ) :=
  (Finset.Icc 0 (k - 1)).image (BalA k) ∪ M.image negPairTriple ∪ {({0} : Finset ℤ)}

private lemma BalThree_mod1_balanced {L : ℕ} (hmod : L % 3 = 1) (hL : 1 ≤ L / 3) :
    IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) (BalThree_mod1 L) := by
  set k := L / 3 with hkdef
  have hLk : L = 3 * k + 1 := by omega
  have hk : 1 ≤ k := hL
  let sC := Finset.Icc 0 (k - 1)
  let sD := Finset.Icc 0 k
  let Cimg := sC.image (BalC k)
  let Dimg := sD.image (BalD k)
  have hCb : ∀ i ∈ sC, i ≤ k - 1 := fun i hi => (Finset.mem_Icc.mp hi).2
  have hDb : ∀ i ∈ sD, i ≤ k := fun i hi => (Finset.mem_Icc.mp hi).2
  have hB : BalThree_mod1 L = Cimg ∪ Dimg := by
    simp only [BalThree_mod1, hkdef]
    <;> rfl
  rw [hB]
  have hsCcard : sC.card = k := by
    have heq : sC = Finset.range k := by
      ext x; simp only [sC, Finset.mem_Icc, Finset.mem_range]; omega
    rw [heq, Finset.card_range]
  have hsDcard : sD.card = k + 1 := by
    have heq : sD = Finset.range (k + 1) := by
      ext x; simp only [sD, Finset.mem_Icc, Finset.mem_range]; omega
    rw [heq, Finset.card_range]
  have hCinj : Set.InjOn (BalC k) sC :=
    injOn_of_disjoint
      (fun i hi j hj hij => BalC_disjoint hk (hCb i hi) (hCb j hj) hij)
      (fun i hi => BalC_nonempty hk (hCb i hi))
  have hDinj : Set.InjOn (BalD k) sD :=
    injOn_of_disjoint
      (fun i hi j hj hij => BalD_disjoint hk (hDb i hi) (hDb j hj) hij)
      (fun i hi => BalD_nonempty hk (hDb i hi))
  have hCDfam : Disjoint Cimg Dimg :=
    image_families_disjoint
      (fun i hi j hj => BalC_BalD_disjoint hk (hCb i hi) (hDb j hj))
      (fun i hi => BalC_nonempty hk (hCb i hi))
  apply balancedPartition_of_blocks
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      exact BalC_block hk (hCb i hi)
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      exact BalD_block hk (hDb i hi)
  · intro A hA C hC hne
    rcases Finset.mem_union.mp hA with hA | hA <;>
      rcases Finset.mem_union.mp hC with hC | hC
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
      have hij : i ≠ j := by intro h; apply hne; rw [h]
      exact BalC_disjoint hk (hCb i hi) (hCb j hj) hij
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
      exact BalC_BalD_disjoint hk (hCb i hi) (hDb j hj)
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
      exact (BalC_BalD_disjoint hk (hCb j hj) (hDb i hi)).symm
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨j, hj, rfl⟩
      have hij : i ≠ j := by intro h; apply hne; rw [h]
      exact BalD_disjoint hk (hDb i hi) (hDb j hj) hij
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      have hsub := BalC_subset hk (hCb i hi)
      have hLint : Finset.Icc (-(L : ℤ)) (L : ℤ) =
          Finset.Icc (-(3 * (k : ℤ) + 1)) (3 * (k : ℤ) + 1) := by
        rw [hLk]; push_cast; rfl
      rw [hLint]; exact hsub
    · rcases Finset.mem_image.mp hA with ⟨i, hi, rfl⟩
      have hsub := BalD_subset hk (hDb i hi)
      have hLint : Finset.Icc (-(L : ℤ)) (L : ℤ) =
          Finset.Icc (-(3 * (k : ℤ) + 1)) (3 * (k : ℤ) + 1) := by
        rw [hLk]; push_cast; rfl
      rw [hLint]; exact hsub
  · rw [Finset.sum_union hCDfam]
    have hsumC : ∑ A ∈ Cimg, A.card = 3 * k := by
      rw [sum_card_image3 hCinj (fun i hi => BalC_card hk (hCb i hi)), hsCcard]
      <;> ring
    have hsumD : ∑ A ∈ Dimg, A.card = 3 * (k + 1) := by
      rw [sum_card_image3 hDinj (fun i hi => BalD_card hk (hDb i hi)), hsDcard]
      <;> ring
    rw [hsumC, hsumD, card_symm_Icc L]
    omega


/-- The explicit integer triple `{-x, -y, x+y}` for a matching pair `{x,y}`. -/
private def negTriple (x y : ℕ) : Finset ℤ :=
  {-((x : ℤ)), -((y : ℤ)), (x : ℤ) + (y : ℤ)}

private lemma negPairTriple_eq_negTriple {x y : ℕ} (hxy : x ≠ y) :
    negPairTriple ({x, y} : Finset ℕ) = negTriple x y := by
  unfold negPairTriple negTriple
  rw [pair_sum hxy]
  have hc : ((x + y : ℕ) : ℤ) = (x : ℤ) + (y : ℤ) := by push_cast; ring
  rw [hc]
  ext z
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨w, hw, rfl⟩ | rfl)
    · rcases hw with (rfl | rfl) <;> simp
    · simp
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨x, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨y, Or.inr rfl, rfl⟩
    · exact Or.inr rfl

/-- The `A_i` blocks have three elements. -/
private lemma BalA_card {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1) :
    (BalA k i).card = 3 := by
  rcases BalA_block hk hi with h0 | ⟨hc, _⟩
  · exfalso
    have hmem : ((1 + i : ℕ) : ℤ) ∈ BalA k i := by unfold BalA; simp
    rw [h0] at hmem
    simp only [Finset.mem_singleton] at hmem
    omega
  · exact hc

/-- Facts about a pair `P` in a matching: card 2, elements in `[1,2k]`, sum in `Sk`. -/
private lemma matching_pair_facts {k : ℕ} {M : Finset (Finset ℕ)}
    (hM : IsKMatching k M) {P : Finset ℕ} (hP : P ∈ M) :
    P.card = 2 ∧ (∀ x ∈ P, 1 ≤ x ∧ x ≤ 2 * k) ∧ P.sum id ∈ Sk k := by
  refine ⟨hM.1 P hP, ?_, ?_⟩
  · intro x hx
    have hxm : x ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨P, hP, hx⟩
    have hI := Finset.mem_Icc.mp (by rwa [hM.2.2.1] at hxm)
    exact ⟨hI.1, hI.2⟩
  · have : P.sum id ∈ M.image (fun A => A.sum id) :=
      Finset.mem_image.mpr ⟨P, hP, rfl⟩
    rwa [hM.2.2.2] at this

/-- A matching-pair triple has three elements. -/
private lemma negPairTriple_card {P : Finset ℕ} (hcard : P.card = 2)
    (hpos : ∀ x ∈ P, 1 ≤ x) : (negPairTriple P).card = 3 := by
  rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
  rw [negPairTriple_eq_negTriple hxy]
  have hx := hpos x (by simp); have hy := hpos y (by simp)
  have h1 : -((x : ℤ)) ≠ -((y : ℤ)) := by
    intro h; exact hxy (by exact_mod_cast neg_injective h)
  have h2 : -((x : ℤ)) ≠ (x : ℤ) + (y : ℤ) := by linarith
  have h3 : -((y : ℤ)) ≠ (x : ℤ) + (y : ℤ) := by linarith
  unfold negTriple
  simp [h1, h2, h3]

/-- A `k`-matching of `[1,2k]` has exactly `k` pairs. -/
private lemma matching_card {k : ℕ} {M : Finset (Finset ℕ)}
    (hM : IsKMatching k M) : M.card = k := by
  have hcardU : (M.biUnion id).card = ∑ P ∈ M, P.card :=
    Finset.card_biUnion (fun P hP Q hQ hne => hM.2.1 P hP Q hQ hne)
  have hsum : ∑ P ∈ M, P.card = 2 * M.card := by
    rw [Finset.sum_congr rfl (fun P hP => hM.1 P hP), Finset.sum_const]
    simp [mul_comm]
  rw [hM.2.2.1] at hcardU
  have hIcc : (Finset.Icc 1 (2 * k)).card = 2 * k := by
    have heq : Finset.Icc 1 (2 * k) = (Finset.range (2 * k)).image (fun t => t + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩
        omega
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  rw [hIcc] at hcardU
  omega

/-- The pair-sum map is injective on a matching (its `k` sums are the `k` elements of `Sk`). -/
private lemma matching_sum_injOn {k : ℕ} {M : Finset (Finset ℕ)}
    (hM : IsKMatching k M) : Set.InjOn (fun (P : Finset ℕ) => P.sum id) (M : Set (Finset ℕ)) := by
  have hMc : M.card = k := matching_card hM
  have hIcc1k : (Finset.Icc 1 k).card = k := by
    have heq : Finset.Icc 1 k = (Finset.range k).image (fun t => t + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩
        omega
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hSk : (Sk k).card = k := by
    unfold Sk
    rw [Finset.card_image_of_injOn]
    · exact hIcc1k
    · intro i hi j hj h
      have h1 : 2 * i = 2 * j := Nat.add_left_cancel h
      exact Nat.mul_left_cancel (by norm_num) h1
  have h : (M.image (fun P => P.sum id)).card = M.card := by
    rw [hM.2.2.2, hSk, hMc]
  exact Finset.injOn_of_card_image_eq h

/-- Triples built from two disjoint positive pairs with distinct sums are disjoint. -/
private lemma negTriple_disjoint {x y u v : ℕ}
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hu1 : 1 ≤ u) (hv1 : 1 ≤ v)
    (hPD : Disjoint ({x, y} : Finset ℕ) {u, v})
    (hsum : x + y ≠ u + v) :
    Disjoint (negTriple x y) (negTriple u v) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  have e1 : z = -((x : ℤ)) ∨ z = -((y : ℤ)) ∨ z = (x : ℤ) + (y : ℤ) := by
    simpa [negTriple] using hz1
  have e2 : z = -((u : ℤ)) ∨ z = -((v : ℤ)) ∨ z = (u : ℤ) + (v : ℤ) := by
    simpa [negTriple] using hz2
  by_cases hzn : z < 0
  · have ha : ∃ a ∈ ({x, y} : Finset ℕ), z = -((a : ℤ)) := by
      rcases e1 with h | h | h
      · exact ⟨x, by simp, h⟩
      · exact ⟨y, by simp, h⟩
      · linarith
    have hb : ∃ b ∈ ({u, v} : Finset ℕ), z = -((b : ℤ)) := by
      rcases e2 with h | h | h
      · exact ⟨u, by simp, h⟩
      · exact ⟨v, by simp, h⟩
      · linarith
    rcases ha with ⟨a, haP, hza⟩
    rcases hb with ⟨b, hbQ, hzb⟩
    have hab : a = b := by exact_mod_cast (neg_injective (hza.symm.trans hzb))
    subst hab
    exact Finset.disjoint_left.mp hPD haP hbQ
  · have hzsum1 : z = (x : ℤ) + (y : ℤ) := by
      rcases e1 with h | h | h <;> linarith
    have hzsum2 : z = (u : ℤ) + (v : ℤ) := by
      rcases e2 with h | h | h <;> linarith
    have hc : (x : ℤ) + (y : ℤ) = (u : ℤ) + (v : ℤ) := hzsum1.symm.trans hzsum2
    have heq : x + y = u + v := by exact_mod_cast hc
    exact hsum heq

/-- A matching-pair triple is disjoint from every `A_i` block. -/
private lemma negTriple_BalA_disjoint {k i x y : ℕ} (hk : 1 ≤ k) (hi : i ≤ k - 1)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * k) (hy1 : 1 ≤ y) (hy2 : y ≤ 2 * k)
    (hsum : x + y ∈ Sk k) :
    Disjoint (negTriple x y) (BalA k i) := by
  rcases Finset.mem_image.mp hsum with ⟨j, hj, hjeq⟩
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hj2 := (Finset.mem_Icc.mp hj).2
  have hjeqz : (x : ℤ) + (y : ℤ) = (k : ℤ) + 2 * (j : ℤ) := by
    have hc : ((x + y : ℕ) : ℤ) = ((k + 2 * j : ℕ) : ℤ) := by rw [hjeq]
    exact_mod_cast hc
  rw [Finset.disjoint_left]
  intro z hzT hzA
  unfold BalA at hzA
  have hT : z = -((x : ℤ)) ∨ z = -((y : ℤ)) ∨ z = (x : ℤ) + (y : ℤ) := by
    simpa [negTriple] using hzT
  rcases mem_triple hzA with hA | hA | hA <;> rcases hT with hT | hT | hT <;> omega

/-- Every element of a matching-pair triple lies in `[-3k, 3k]`. -/
private lemma negPairTriple_subset {k : ℕ} {M : Finset (Finset ℕ)}
    (hM : IsKMatching k M) {P : Finset ℕ} (hP : P ∈ M) :
    negPairTriple P ⊆ Finset.Icc (-(3 * k : ℤ)) (3 * k : ℤ) := by
  have hPsub : P ⊆ Finset.Icc 1 (2 * k) := by
    intro x hx
    have hxm : x ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨P, hP, hx⟩
    rwa [hM.2.2.1] at hxm
  have hsumSk : P.sum id ∈ Sk k := by
    have : P.sum id ∈ M.image (fun A => A.sum id) := Finset.mem_image.mpr ⟨P, hP, rfl⟩
    rwa [hM.2.2.2] at this
  rcases Finset.mem_image.mp hsumSk with ⟨j, hj, hjeq⟩
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hj2 := (Finset.mem_Icc.mp hj).2
  intro z hz
  unfold negPairTriple at hz
  rcases Finset.mem_union.mp hz with hz | hz
  · rcases Finset.mem_image.mp hz with ⟨x, hxP, rfl⟩
    have hxI := Finset.mem_Icc.mp (hPsub hxP)
    rw [Finset.mem_Icc]; constructor <;> omega
  · rw [Finset.mem_singleton] at hz
    subst z
    rw [Finset.mem_Icc]
    have hcast : ((P.sum id : ℕ) : ℤ) = ((k + 2 * j : ℕ) : ℤ) := by rw [hjeq]
    rw [hcast]; constructor <;> exact_mod_cast (by omega)

/-- The zero block is disjoint from every (positive-pair) matching triple. -/
private lemma zero_disjoint_negPairTriple {P : Finset ℕ} (hcard : P.card = 2)
    (hpos : ∀ x ∈ P, 1 ≤ x) : Disjoint ({0} : Finset ℤ) (negPairTriple P) := by
  rw [Finset.disjoint_left]
  intro z hz0 hzT
  rw [Finset.mem_singleton] at hz0
  subst z
  unfold negPairTriple at hzT
  rcases Finset.mem_union.mp hzT with hz | hz
  · rcases Finset.mem_image.mp hz with ⟨x, hxP, hx⟩
    have hx1 := hpos x hxP
    omega
  · rw [Finset.mem_singleton] at hz
    rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
    have hsum : ({a, b} : Finset ℕ).sum id = a + b := pair_sum hab
    rw [hsum] at hz
    have ha := hpos a (by simp)
    have hb := hpos b (by simp)
    omega

private lemma BalThree_mod0_balanced {k : ℕ} {M : Finset (Finset ℕ)}
    (hk3 : 3 ≤ k) (hM : IsKMatching k M) :
    IsBalancedPartition (Finset.Icc (-(3 * k : ℤ)) (3 * k : ℤ))
      (BalThree_mod0 k M) := by
  have hk : 1 ≤ k := by omega
  let sA := Finset.Icc 0 (k - 1)
  let Aimg := sA.image (BalA k)
  let Timg := M.image negPairTriple
  let Zimg : Finset (Finset ℤ) := {({0} : Finset ℤ)}
  have hAb : ∀ i ∈ sA, i ≤ k - 1 := fun i hi => (Finset.mem_Icc.mp hi).2
  have hB : BalThree_mod0 k M = Aimg ∪ Timg ∪ Zimg := by
    simp only [BalThree_mod0] <;> rfl
  rw [hB]
  have hsAcard : sA.card = k := by
    have heq : sA = Finset.range k := by
      ext x; simp only [sA, Finset.mem_Icc, Finset.mem_range]; omega
    rw [heq, Finset.card_range]
  have hMcard : M.card = k := matching_card hM
  have hAne : ∀ i ∈ sA, (BalA k i).Nonempty := fun i hi =>
    Finset.card_pos.mp (by rw [BalA_card hk (hAb i hi)]; omega)
  have hTne : ∀ P ∈ M, (negPairTriple P).Nonempty := fun P hP => by
    obtain ⟨hPc, hPb, _⟩ := matching_pair_facts hM hP
    exact Finset.card_pos.mp (by
      rw [negPairTriple_card hPc (fun x hx => (hPb x hx).1)]; omega)
  have hAinj : Set.InjOn (BalA k) sA :=
    injOn_of_disjoint
      (fun i hi j hj hij => BalA_disjoint hk (hAb i hi) (hAb j hj) hij) hAne
  have hTT : ∀ P ∈ M, ∀ Q ∈ M, P ≠ Q →
      Disjoint (negPairTriple P) (negPairTriple Q) := by
    intro P hP Q hQ hPQ
    have hPD0 : Disjoint P Q := hM.2.1 P hP Q hQ hPQ
    have hsumne0 : P.sum id ≠ Q.sum id := fun h =>
      hPQ (matching_sum_injOn hM hP hQ h)
    obtain ⟨hPc, hPb, _⟩ := matching_pair_facts hM hP
    obtain ⟨hQc, hQb, _⟩ := matching_pair_facts hM hQ
    rcases Finset.card_eq_two.mp hPc with ⟨x, y, hxy, rfl⟩
    rcases Finset.card_eq_two.mp hQc with ⟨u, v, huv, rfl⟩
    have hsumne : x + y ≠ u + v := by
      have e1 : ({x, y} : Finset ℕ).sum id = x + y := pair_sum hxy
      have e2 : ({u, v} : Finset ℕ).sum id = u + v := pair_sum huv
      intro h
      apply hsumne0
      rw [e1, e2]
      exact h
    have hxb := hPb x (by simp); have hyb := hPb y (by simp)
    have hub := hQb u (by simp); have hvb := hQb v (by simp)
    rw [negPairTriple_eq_negTriple hxy, negPairTriple_eq_negTriple huv]
    exact negTriple_disjoint hxb.1 hyb.1 hub.1 hvb.1 hPD0 hsumne
  have hTinj : Set.InjOn negPairTriple M := injOn_of_disjoint hTT hTne
  have hAT : ∀ i ∈ sA, ∀ P ∈ M, Disjoint (BalA k i) (negPairTriple P) := by
    intro i hi P hP
    obtain ⟨hPc, hPb, hPs⟩ := matching_pair_facts hM hP
    rcases Finset.card_eq_two.mp hPc with ⟨x, y, hxy, rfl⟩
    have hxb := hPb x (by simp); have hyb := hPb y (by simp)
    rw [negPairTriple_eq_negTriple hxy]
    rw [pair_sum hxy] at hPs
    exact (negTriple_BalA_disjoint hk (hAb i hi) hxb.1 hxb.2 hyb.1 hyb.2 hPs).symm
  have hZA : ∀ i ∈ sA, Disjoint ({0} : Finset ℤ) (BalA k i) := by
    intro i hi
    rw [Finset.disjoint_left]
    intro z hz0 hzA
    rw [Finset.mem_singleton] at hz0; subst z
    exact (BalA_nonzero hk (hAb i hi) hzA) rfl
  have hZT : ∀ P ∈ M, Disjoint ({0} : Finset ℤ) (negPairTriple P) := by
    intro P hP
    obtain ⟨hPc, hPb, _⟩ := matching_pair_facts hM hP
    exact zero_disjoint_negPairTriple hPc (fun x hx => (hPb x hx).1)
  have classify : ∀ {B : Finset ℤ}, B ∈ (Aimg ∪ Timg ∪ Zimg) →
      (∃ i ∈ sA, B = BalA k i) ∨
      (∃ P ∈ M, B = negPairTriple P) ∨ B = {0} := by
    intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · rcases Finset.mem_union.mp hB with hB | hB
      · rcases Finset.mem_image.mp hB with ⟨i, hi, rfl⟩
        exact Or.inl ⟨i, hi, rfl⟩
      · rcases Finset.mem_image.mp hB with ⟨P, hP, rfl⟩
        exact Or.inr (Or.inl ⟨P, hP, rfl⟩)
    · rw [Finset.mem_singleton] at hB
      exact Or.inr (Or.inr hB)
  apply balancedPartition_of_blocks
  · intro B hB
    rcases classify hB with ⟨i, hi, rfl⟩ | ⟨P, hP, rfl⟩ | rfl
    · exact BalA_block hk (hAb i hi)
    · obtain ⟨hPc, hPb, _⟩ := matching_pair_facts hM hP
      exact negPairTriple_block hPc (fun x hx => (hPb x hx).1)
    · exact Or.inl rfl
  · intro A hA C hC hne
    rcases classify hA with ⟨i, hi, rfl⟩ | ⟨P, hP, rfl⟩ | rfl
    · rcases classify hC with ⟨j, hj, rfl⟩ | ⟨Q, hQ, rfl⟩ | rfl
      · have hij : i ≠ j := by intro h; apply hne; rw [h]
        exact BalA_disjoint hk (hAb i hi) (hAb j hj) hij
      · exact hAT i hi Q hQ
      · exact (hZA i hi).symm
    · rcases classify hC with ⟨j, hj, rfl⟩ | ⟨Q, hQ, rfl⟩ | rfl
      · exact (hAT j hj P hP).symm
      · have hPQ : P ≠ Q := by intro h; apply hne; rw [h]
        exact hTT P hP Q hQ hPQ
      · exact (hZT P hP).symm
    · rcases classify hC with ⟨j, hj, rfl⟩ | ⟨Q, hQ, rfl⟩ | rfl
      · exact hZA j hj
      · exact hZT Q hQ
      · exact (hne rfl).elim
  · intro B hB
    rcases classify hB with ⟨i, hi, rfl⟩ | ⟨P, hP, rfl⟩ | rfl
    · intro z hz
      have h := abs_le.mp (BalA_abs_le hk (hAb i hi) hz)
      rw [Finset.mem_Icc]; exact h
    · exact negPairTriple_subset hM hP
    · intro z hz
      rw [Finset.mem_singleton] at hz; subst z
      rw [Finset.mem_Icc]; constructor <;> omega
  · have hATfam : Disjoint Aimg Timg := image_families_disjoint hAT hAne
    have hZfam : Disjoint (Aimg ∪ Timg) Zimg := by
      rw [Finset.disjoint_left]
      intro B hB hBZ
      simp only [Zimg, Finset.mem_singleton] at hBZ
      subst B
      rcases Finset.mem_union.mp hB with h | h
      · rcases Finset.mem_image.mp h with ⟨i, hi, hEq⟩
        have hc := BalA_card hk (hAb i hi)
        rw [hEq] at hc; simp at hc
      · rcases Finset.mem_image.mp h with ⟨P, hP, hEq⟩
        obtain ⟨hPc, hPb, _⟩ := matching_pair_facts hM hP
        have hc := negPairTriple_card hPc (fun x hx => (hPb x hx).1)
        rw [hEq] at hc; simp at hc
    rw [Finset.sum_union hZfam, Finset.sum_union hATfam]
    have hsumA : ∑ B ∈ Aimg, B.card = 3 * k := by
      rw [sum_card_image3 hAinj (fun i hi => BalA_card hk (hAb i hi)), hsAcard]
      <;> ring
    have hsumT : ∑ B ∈ Timg, B.card = 3 * k := by
      rw [sum_card_image3 hTinj (fun P hP => by
        obtain ⟨hPc, hPb, _⟩ := matching_pair_facts hM hP
        exact negPairTriple_card hPc (fun x hx => (hPb x hx).1)), hMcard]
      <;> ring
    have hsumZ : ∑ B ∈ Zimg, B.card = 1 := by simp [Zimg]
    rw [hsumA, hsumT, hsumZ]
    have hcard : (Finset.Icc (-(3 * k : ℤ)) (3 * k : ℤ)).card = 6 * k + 1 := by
      rw [Int.card_Icc]
      have h : (3 * (k : ℤ)) + 1 - (-(3 * (k : ℤ))) = ((6 * k + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [h, Int.toNat_natCast]
    rw [hcard]
    omega

/-- In a balanced partition, two blocks containing the same element are equal. -/
lemma block_unique {L : ℕ} {Bs : Finset (Finset ℤ)}
    (h : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) Bs)
    {z : ℤ} {A C : Finset ℤ} (hA : A ∈ Bs) (hzA : z ∈ A)
    (hC : C ∈ Bs) (hzC : z ∈ C) : A = C := by
  by_contra hne
  exact Finset.disjoint_left.mp (h.2.1 A hA C hC hne) hzA hzC

private lemma BalOne_A0_mem {L k : ℕ} (hk : 1 ≤ k) (hkL : k = L / 3) :
    BalA k 0 ∈ BalOne L := by
  subst hkL
  unfold BalOne
  dsimp only
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩

private lemma BalOne_B0_mem {L k : ℕ} (hk : 1 ≤ k) (hkL : k = L / 3) :
    BalB k 0 ∈ BalOne L := by
  subst hkL
  unfold BalOne
  dsimp only
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩

/-- `B₁(L) ≠ B₂(L)`: the block containing `3k` is `B₀` in `B₁` but `-A₀` in `B₂`. -/
private lemma BalOne_ne_negBalOne {L k : ℕ} (hk2 : 2 ≤ k) (hkL : k = L / 3)
    (hbal : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) (BalOne L)) :
    BalOne L ≠ (BalOne L).image (fun A => A.image (fun z => -z)) := by
  let P1 := BalOne L
  let P2 := P1.image (fun A => A.image (fun z => -z))
  have hA0 : BalA k 0 ∈ P1 := BalOne_A0_mem (by omega) hkL
  have hB0 : BalB k 0 ∈ P1 := BalOne_B0_mem (by omega) hkL
  have h3k_B0 : (3 * k : ℤ) ∈ BalB k 0 := by unfold BalB; simp
  have hnegA0 : (BalA k 0).image (fun z => -z) ∈ P2 :=
    Finset.mem_image.mpr ⟨BalA k 0, hA0, rfl⟩
  have h3k_negA0 : (3 * k : ℤ) ∈ (BalA k 0).image (fun z => -z) := by
    have h : (-(3 * k : ℤ)) ∈ BalA k 0 := by unfold BalA; simp
    exact Finset.mem_image.mpr ⟨-(3 * k : ℤ), h, by ring⟩
  intro hEq
  have hB0inP2 : BalB k 0 ∈ P2 := by
    have hraw : BalB k 0 ∈ (BalOne L).image (fun A => A.image (fun z => -z)) := by
      rw [← hEq]; exact hB0
    exact hraw
  have hB0eq : BalB k 0 = (BalA k 0).image (fun z => -z) :=
    block_unique (neg_balanced_interval hbal) hB0inP2 h3k_B0 hnegA0 h3k_negA0
  have hm1 : (-1 : ℤ) ∈ (BalA k 0).image (fun z => -z) := by
    have h : (1 : ℤ) ∈ BalA k 0 := by unfold BalA; simp
    exact Finset.mem_image.mpr ⟨1, h, by ring⟩
  rw [← hB0eq] at hm1
  unfold BalB at hm1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
  omega

/-- A matching-pair triple cannot equal an `A_i` block (sign pattern / range). -/
private lemma negTriple_not_BalA {k i x y : ℕ} (hi : i ≤ k - 1)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * k) : negTriple x y ≠ BalA k i := by
  intro h
  have hmem : -((x : ℤ)) ∈ BalA k i := by rw [← h]; simp [negTriple]
  unfold BalA at hmem
  rcases mem_triple hmem with e | e | e
  · have hx : x = 3 * k - i := by exact_mod_cast (neg_injective e)
    omega
  · have hp : (0 : ℤ) < ((1 + i : ℕ) : ℤ) := by positivity
    linarith
  · have hp : (0 : ℤ) < ((3 * k - 1 - 2 * i : ℕ) : ℤ) := by
      exact_mod_cast (show 0 < 3 * k - 1 - 2 * i by omega)
    linarith

/-- If a matching-pair triple equals a `B_j` block, the pair is the standard pair `{k-j, 2k-j}`. -/
private lemma negTriple_eq_BalB_imp {k j x y : ℕ} (hj : j ≤ k - 1)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hxy : x ≠ y)
    (h : negTriple x y = BalB k j) : ({x, y} : Finset ℕ) ∈ Mstd k := by
  have hxn : -((x : ℤ)) ∈ BalB k j := by rw [← h]; simp [negTriple]
  have hyn : -((y : ℤ)) ∈ BalB k j := by rw [← h]; simp [negTriple]
  unfold BalB at hxn hyn
  have hxc : x = 2 * k - j ∨ x = k - j := by
    rcases mem_triple hxn with e | e | e
    · left; exact_mod_cast neg_injective e
    · right; exact_mod_cast neg_injective e
    · have hp : (0 : ℤ) < ((3 * k - 2 * j : ℕ) : ℤ) := by
        exact_mod_cast (show 0 < 3 * k - 2 * j by omega)
      linarith
  have hyc : y = 2 * k - j ∨ y = k - j := by
    rcases mem_triple hyn with e | e | e
    · left; exact_mod_cast neg_injective e
    · right; exact_mod_cast neg_injective e
    · have hp : (0 : ℤ) < ((3 * k - 2 * j : ℕ) : ℤ) := by
        exact_mod_cast (show 0 < 3 * k - 2 * j by omega)
      linarith
  have hpair : ({x, y} : Finset ℕ) = {k - j, k + (k - j)} := by
    rcases hxc with hx | hx <;> rcases hyc with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · subst hx hy; ext z; simp <;> omega
    · subst hx hy; ext z; simp [Nat.add_comm] <;> omega
    · exact absurd (hx.trans hy.symm) hxy
  rw [hpair]
  exact Finset.mem_image.mpr ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩

/-- For `L = 3k`, the third partition built from a non-standard matching differs from `B₁(3k)`. -/
private lemma mod0_P3_ne_P1 {k : ℕ} {M : Finset (Finset ℕ)}
    (hk : 1 ≤ k) (hM : IsKMatching k M) (hMne : M ≠ Mstd k) :
    BalThree_mod0 k M ≠ BalOne (3 * k) := by
  have hMc : M.card = k := matching_card hM
  have hSc : (Mstd k).card = k := matching_card (Mstd_matching k hk)
  have hEx : ∃ P ∈ M, P ∉ Mstd k := by
    by_contra hc
    push_neg at hc
    have hsub : M ⊆ Mstd k := fun P hP => hc P hP
    exact hMne (Finset.eq_of_subset_of_card_le hsub (by rw [hMc, hSc]))
  rcases hEx with ⟨P, hP, hPnot⟩
  obtain ⟨hPc, hPb, _⟩ := matching_pair_facts hM hP
  have hTin : negPairTriple P ∈ BalThree_mod0 k M := by
    unfold BalThree_mod0
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨P, hP, rfl⟩))
  intro hEq
  have hTin1 : negPairTriple P ∈ BalOne (3 * k) := by rw [← hEq]; exact hTin
  have hdiv : (3 * k) / 3 = k := by omega
  have hmod0 : (3 * k) % 3 = 0 := by omega
  have hBal : BalOne (3 * k) =
      (((Finset.range k).image (BalA k) ∪ (Finset.range k).image (BalB k)) ∪
        ({({0} : Finset ℤ)} : Finset (Finset ℤ))) := by
    unfold BalOne
    simp [hdiv, hmod0] <;> rfl
  rw [hBal] at hTin1
  rcases Finset.mem_union.mp hTin1 with hAB | hZ
  · rcases Finset.mem_union.mp hAB with hA | hB
    · rcases Finset.mem_image.mp hA with ⟨i, hi, hEqA⟩
      have hik : i ≤ k - 1 := by have := Finset.mem_range.mp hi; omega
      rcases Finset.card_eq_two.mp hPc with ⟨x, y, hxy, rfl⟩
      have hxb := hPb x (by simp); have hyb := hPb y (by simp)
      rw [negPairTriple_eq_negTriple hxy] at hEqA
      exact negTriple_not_BalA hik hxb.1 hxb.2 hEqA.symm
    · rcases Finset.mem_image.mp hB with ⟨j, hj, hEqB⟩
      have hjk : j ≤ k - 1 := by have := Finset.mem_range.mp hj; omega
      rcases Finset.card_eq_two.mp hPc with ⟨x, y, hxy, rfl⟩
      have hxb := hPb x (by simp); have hyb := hPb y (by simp)
      rw [negPairTriple_eq_negTriple hxy] at hEqB
      have hPstd : ({x, y} : Finset ℕ) ∈ Mstd k :=
        negTriple_eq_BalB_imp hjk hxb.1 hyb.1 hxy hEqB.symm
      exact hPnot hPstd
  · rw [Finset.mem_singleton] at hZ
    have hc3 := negPairTriple_card hPc (fun x hx => (hPb x hx).1)
    rw [hZ] at hc3
    have h0 : ({0} : Finset ℤ).card = 1 := by simp
    rw [h0] at hc3
    omega

theorem b_ge_three {L : ℕ} (hL : 7 ≤ L) (hmod : L % 3 ≠ 2) : 3 ≤ b L := by
  by_cases h12 : L = 12
  · subst h12; exact three_le_b_12
  have hr : L % 3 = 0 ∨ L % 3 = 1 := by omega
  set k := L / 3 with hkdef
  have hk2 : 2 ≤ k := by omega
  let P1 := BalOne L
  let P2 := P1.image (fun A => A.image (fun z => -z))
  have hbal1 : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) P1 :=
    balanced_partition_BalOne hmod
  have hbal2 : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) P2 :=
    neg_balanced_interval hbal1
  have h12ne : P1 ≠ P2 := BalOne_ne_negBalOne hk2 hkdef hbal1
  rcases hr with hr0 | hr1
  · -- Case L ≡ 0 (mod 3): third partition from a non-standard matching
    have hL3 : L = 3 * k := by omega
    have hk3 : 3 ≤ k := by omega
    have hk4 : k ≠ 4 := by intro h; apply h12; omega
    rcases exists_alt_matching k hk3 hk4 with ⟨M, hM, hMne⟩
    let P3 := BalThree_mod0 k M
    have hbal30 := BalThree_mod0_balanced hk3 hM
    have hLi : Finset.Icc (-(L : ℤ)) (L : ℤ) = Finset.Icc (-(3 * k : ℤ)) (3 * k : ℤ) := by
      rw [hL3]; push_cast; rfl
    have hbal3 : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) P3 := by
      rw [hLi]; exact hbal30
    have h13 : P1 ≠ P3 := by
      have h := mod0_P3_ne_P1 (by omega) hM hMne
      have hP1 : P1 = BalOne (3 * k) := by
        show BalOne L = BalOne (3 * k); rw [hL3]
      rw [hP1]; exact h.symm
    have h23 : P2 ≠ P3 := by
      intro hEq
      have hA0in3 : BalA k 0 ∈ P3 := by
        show BalA k 0 ∈ BalThree_mod0 k M
        unfold BalThree_mod0
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩))
      have hneg3k_A0 : (-(3 * k : ℤ)) ∈ BalA k 0 := by unfold BalA; simp
      have hB0 : BalB k 0 ∈ P1 := BalOne_B0_mem (by omega) hkdef
      have hnB0 : (BalB k 0).image (fun z => -z) ∈ P2 :=
        Finset.mem_image.mpr ⟨BalB k 0, hB0, rfl⟩
      have hneg3k_nB0 : (-(3 * k : ℤ)) ∈ (BalB k 0).image (fun z => -z) := by
        have h : (3 * k : ℤ) ∈ BalB k 0 := by unfold BalB; simp
        exact Finset.mem_image.mpr ⟨3 * k, h, by ring⟩
      have hA0eq : BalA k 0 = (BalB k 0).image (fun z => -z) :=
        block_unique hbal2 (by rw [hEq]; exact hA0in3) hneg3k_A0 hnB0 hneg3k_nB0
      have h1in : (1 : ℤ) ∈ BalA k 0 := by unfold BalA; simp
      rw [hA0eq] at h1in
      rcases Finset.mem_image.mp h1in with ⟨w, hw, hweq⟩
      unfold BalB at hw
      rcases mem_triple hw with rfl | rfl | rfl <;> omega
    exact three_le_b_of hbal1 hbal2 hbal3 h12ne h13 h23
  · -- Case L ≡ 1 (mod 3): third partition from the C/D families
    have hL31 : L = 3 * k + 1 := by omega
    let E0 : Finset ℤ := {(-(L : ℤ)), 0, (L : ℤ)}
    let P3 := BalThree_mod1 L
    have hbal3 : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) P3 :=
      BalThree_mod1_balanced hr1 (by omega)
    have hDkin : BalD k k ∈ P3 := by
      show BalD k k ∈ BalThree_mod1 L
      unfold BalThree_mod1
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
    have h0Dk : (0 : ℤ) ∈ BalD k k := by unfold BalD; simp
    have hDkne : BalD k k ≠ E0 := by
      intro h
      have hkp1 : ((k : ℤ) + 1) ∈ BalD k k := by
        unfold BalD; simp; omega
      rw [h] at hkp1
      simp only [E0, Finset.mem_insert, Finset.mem_singleton] at hkp1
      omega
    have hE0in1 : E0 ∈ P1 := by
      show E0 ∈ BalOne L
      unfold BalOne; dsimp only
      apply Finset.mem_union_right
      rw [if_neg (by omega)]
      simp [E0]
    have hEsymm : E0.image (fun z => -z) = E0 := by
      ext z; simp only [E0, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨w, (rfl | rfl | rfl), rfl⟩ <;> simp <;> omega
      · intro hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨(L : ℤ), by simp, by ring⟩
        · exact ⟨0, by simp, by ring⟩
        · exact ⟨-(L : ℤ), by simp, by ring⟩
    have hE0in2 : E0 ∈ P2 :=
      Finset.mem_image.mpr ⟨E0, hE0in1, hEsymm⟩
    have h0E0 : (0 : ℤ) ∈ E0 := by simp [E0]
    have h13 : P1 ≠ P3 := by
      intro hEq
      have hDk_in1 : BalD k k ∈ P1 := by rw [hEq]; exact hDkin
      have heq : BalD k k = E0 := block_unique hbal1 hDk_in1 h0Dk hE0in1 h0E0
      exact hDkne heq
    have h23 : P2 ≠ P3 := by
      intro hEq
      have hDk_in2 : BalD k k ∈ P2 := by rw [hEq]; exact hDkin
      have heq : BalD k k = E0 := block_unique hbal2 hDk_in2 h0Dk hE0in2 h0E0
      exact hDkne heq
    exact three_le_b_of hbal1 hbal2 hbal3 h12ne h13 h23

#print axioms ProofGen.GurvichNaumova.b_ge_three

/-- `Sk k = {k+2, k+4, …, 3k}` has exactly `k` elements. -/
private lemma Sk_card_gn (k : ℕ) : (Sk k).card = k := by
  unfold Sk
  have hdom : (Finset.Icc 1 k).card = k := by
    have heq : Finset.Icc 1 k = (Finset.range k).image (fun t => t + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩
        omega
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hinj : Set.InjOn (fun i : ℕ => k + 2 * i) (Finset.Icc 1 k) := by
    intro i _ j _ h
    have h2 : 2 * i = 2 * j := Nat.add_left_cancel h
    exact Nat.mul_left_cancel (by norm_num) h2
  rw [Finset.card_image_of_injOn hinj, hdom]

/-- The even-case special block `{-2M, -(2M-2), 4M-2}` is a zero-sum triple. -/
private lemma even_special_triple_block (M : ℕ) (hM : 1 ≤ M) :
    IsBalancedBlock ({-2 * (M : ℤ), -((2 * M - 2 : ℕ) : ℤ), 4 * (M : ℤ) - 2} : Finset ℤ) := by
  have e2 : ((2 * M - 2 : ℕ) : ℤ) = 2 * (M : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * M)]; push_cast; ring
  rw [e2]
  apply balancedBlock_of_triple
  · intro h; linarith
  · intro h; linarith
  · intro h; linarith
  · ring

/-- Add one balanced block disjoint from the ambient set to a balanced partition. -/
private lemma balancedPartition_insert_block {S : Finset ℤ}
    {B : Finset (Finset ℤ)} {A : Finset ℤ}
    (hB : IsBalancedPartition S B) (hA : IsBalancedBlock A)
    (hAdisj : Disjoint A S) :
    IsBalancedPartition (S ∪ A) (insert A B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hA
    · exact hB.1 C hC
  · intro C hC D hD hne
    rcases Finset.mem_insert.mp hC with rfl | hCB
    · rcases Finset.mem_insert.mp hD with rfl | hDB
      · exact absurd rfl hne
      · rw [Finset.disjoint_left]
        intro z hzA hzD
        exact (Finset.disjoint_left.mp hAdisj) hzA
          (balanced_part_subset hB hDB hzD)
    · rcases Finset.mem_insert.mp hD with rfl | hDB
      · rw [Finset.disjoint_left]
        intro z hzC hzA
        exact (Finset.disjoint_left.mp hAdisj) hzA
          (balanced_part_subset hB hCB hzC)
      · exact hB.2.1 C hCB D hDB hne
  · rw [Finset.biUnion_insert, hB.2.2]
    exact Finset.union_comm A S

/-- Cast identity for the even-case pair-sum reindex. -/
private lemma even_shift_arith (M i : ℕ) (hM : 1 ≤ M) :
    (((2 * M - 1 + 2 * i : ℕ) : ℤ) - (4 * (M : ℤ) + 1)) =
      2 * ((i : ℤ) - (M : ℤ) - 1) := by
  have h1 : ((2 * M - 1 : ℕ) : ℤ) = 2 * (M : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * M)]; push_cast; ring
  have h2 : ((2 * M - 1 + 2 * i : ℕ) : ℤ) =
      ((2 * M - 1 : ℕ) : ℤ) + 2 * (i : ℤ) := by push_cast; ring
  rw [h2, h1]; ring

/-- The even-case Δ-set decomposes as the special triple plus the scaled
    balanced interval `2·[-(M-2), M-2]`. -/
private lemma even_delta_eq (M : ℕ) (hM5 : 5 ≤ M) {Mt : Finset (Finset ℕ)}
    (hMt : IsKMatching (2 * M - 1) Mt) :
    DeltaSet (2 * M) Mt =
      (Finset.Icc (-((M - 2 : ℕ) : ℤ)) ((M - 2 : ℕ) : ℤ)).image (fun t => 2 * t) ∪
      ({-2 * (M : ℤ), -((2 * M - 2 : ℕ) : ℤ), 4 * (M : ℤ) - 2} : Finset ℤ) := by
  have hk : (2 * M - 1 : ℕ) + 1 = 2 * M := by omega
  have hC : (2 * (2 * M) + 1 : ℤ) = 4 * (M : ℤ) + 1 := by push_cast; ring
  have hO : ((2 * (2 * M) - 2 : ℕ) : ℤ) = 4 * (M : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * (2 * M))]; push_cast; ring
  -- integer pair sums equal casts of natural pair sums
  have hshift :
      Mt.image (fun A => A.sum (fun x => (x : ℤ)) - (2 * (2 * M) + 1 : ℤ)) =
      (Sk (2 * M - 1)).image (fun s : ℕ => (s : ℤ) - (4 * (M : ℤ) + 1)) := by
    have himg1 : Mt.image (fun A => A.sum (fun x => (x : ℤ)) - (2 * (2 * M) + 1 : ℤ)) =
        Mt.image (fun A => ((A.sum id : ℕ) : ℤ) - (4 * (M : ℤ) + 1)) := by
      apply Finset.image_congr
      intro A _
      simp [Nat.cast_sum, hC]
    rw [himg1]
    have himg2 : (Mt.image (fun A => A.sum id)).image
          (fun s : ℕ => (s : ℤ) - (4 * (M : ℤ) + 1)) =
        Mt.image (fun A => ((A.sum id : ℕ) : ℤ) - (4 * (M : ℤ) + 1)) := by
      rw [Finset.image_image]
      rfl
    rw [← himg2, hMt.2.2.2]
  unfold DeltaSet
  rw [hO]
  simp only [show (2 * ↑(2 * M) + 1 : ℤ) = (2 * (2 * (M : ℤ)) + 1) from by
    push_cast; ring]
  rw [hshift]
  -- reindex the Sk arithmetic progression
  have hreindex :
      (Sk (2 * M - 1)).image (fun s : ℕ => (s : ℤ) - (4 * (M : ℤ) + 1)) =
      (Finset.Icc (-(M : ℤ)) ((M - 2 : ℕ) : ℤ)).image (fun t => 2 * t) := by
    unfold Sk
    rw [Finset.image_image]
    apply Finset.ext
    intro z
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      refine ⟨(i : ℤ) - (M : ℤ) - 1, ?_, ?_⟩
      · constructor <;> omega
      · simp only [Function.comp_apply]
        exact (even_shift_arith M i (by omega)).symm
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hnonneg : 0 ≤ t + (M : ℤ) + 1 := by omega
      let i : ℕ := (t + (M : ℤ) + 1).toNat
      have hi : (i : ℤ) = t + (M : ℤ) + 1 := by
        simp [i, Int.toNat_of_nonneg hnonneg]
      refine ⟨i, ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · simp only [Function.comp_apply]
        rw [even_shift_arith M i (by omega), hi]; ring
  rw [hreindex]
  -- split off the two low endpoints -M and -(M-1)
  have hsplit :
      (Finset.Icc (-(M : ℤ)) ((M - 2 : ℕ) : ℤ)).image (fun t => 2 * t) =
      ({-2 * (M : ℤ), -((2 * M - 2 : ℕ) : ℤ)} : Finset ℤ) ∪
      (Finset.Icc (-((M - 2 : ℕ) : ℤ)) ((M - 2 : ℕ) : ℤ)).image (fun t => 2 * t) := by
    apply Finset.ext
    intro z
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ⟨t1, t2⟩, rfl⟩
      by_cases h1 : t = -(M : ℤ)
      · left; left; subst h1; ring
      by_cases h2 : t = -((M : ℤ) - 1)
      · left; right; subst h2
        have : -((2 * M - 2 : ℕ) : ℤ) = 2 * (-((M : ℤ) - 1)) := by
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * M)]; push_cast; ring
        rw [this]
      · right
        refine ⟨t, ⟨by omega, by omega⟩, rfl⟩
    · rintro ((rfl | rfl) | ⟨t, ht, rfl⟩)
      · exact ⟨-(M : ℤ), ⟨by omega, by omega⟩, by ring⟩
      · refine ⟨-((M : ℤ) - 1), ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * M)]; push_cast; ring
      · exact ⟨t, ⟨by omega, by omega⟩, rfl⟩
  rw [hsplit]
  ext z
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The common even-case partition: one special triple plus `2·B₁(M-2)`. -/
private def EvenB (M : ℕ) : Finset (Finset ℤ) :=
  insert ({-2 * (M : ℤ), -((2 * M - 2 : ℕ) : ℤ), 4 * (M : ℤ) - 2} : Finset ℤ)
    ((BalOne (M - 2)).image (fun A => A.image (fun z => 2 * z)))

/-- Any `(2M-1)`-matching yields a valid `N = 2M` involution configuration with
    the common partition `EvenB M`. -/
private theorem even_config_of_matching (M : ℕ) (hM5 : 5 ≤ M) (hmod : M % 3 = 2)
    {Mt : Finset (Finset ℕ)} (hMt : IsKMatching (2 * M - 1) Mt) :
    IsInvConfig (2 * M) Mt (EvenB M) := by
  have h2k : 2 * (2 * M - 1) = 2 * (2 * M) - 2 := by omega
  have hr3 : 3 ≤ M - 2 := by omega
  have hrmod : (M - 2) % 3 ≠ 2 := by omega
  have hMcard : Mt.card = 2 * M - 1 := matching_card hMt
  have hSkcard : (Sk (2 * M - 1)).card = 2 * M - 1 := Sk_card_gn _
  let r := M - 2
  let T : Finset ℤ := {-2 * (M : ℤ), -((2 * M - 2 : ℕ) : ℤ), 4 * (M : ℤ) - 2}
  let S2 : Finset ℤ := (Finset.Icc (-(r : ℤ)) (r : ℤ)).image (fun t => 2 * t)
  let F2 : Finset (Finset ℤ) :=
    (BalOne r).image (fun A => A.image (fun z => 2 * z))
  have hDelta : DeltaSet (2 * M) Mt = S2 ∪ T := even_delta_eq M hM5 hMt
  have hTblock : IsBalancedBlock T := even_special_triple_block M (by omega)
  have hBal1 : IsBalancedPartition (Finset.Icc (-(r : ℤ)) (r : ℤ)) (BalOne r) :=
    balanced_partition_BalOne hrmod
  have hScale : IsBalancedPartition S2 F2 :=
    scale_balanced_partition (by norm_num : (2 : ℤ) ≠ 0) hBal1
  have hTdisj : Disjoint T S2 := by
    rw [Finset.disjoint_left]
    intro z hzT hzS
    rcases Finset.mem_image.mp hzS with ⟨t, ht, rfl⟩
    have ht1 := (Finset.mem_Icc.mp ht).1
    have ht2 := (Finset.mem_Icc.mp ht).2
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT
    rcases hzT with h | h | h <;> omega
  have hPart : IsBalancedPartition (S2 ∪ T) (EvenB M) := by
    have h := balancedPartition_insert_block hScale hTblock hTdisj
    simpa [EvenB, T, S2, F2, r] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    refine ⟨hMt.1 A hA, ?_⟩
    intro x hx
    have hxU : x ∈ Mt.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
    rw [hMt.2.2.1] at hxU
    rw [h2k] at hxU
    exact hxU
  · exact hMt.2.1
  · rw [hMt.2.2.1, h2k]
  · rw [hMt.2.2.2, hSkcard, hMcard]
  · omega
  · rw [hDelta]
    have hcardS2 : S2.card = 2 * r + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by linarith)]
      rw [Int.card_Icc]
      have hc : (r : ℤ) + 1 - (-(r : ℤ)) = ((2 * r + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hc, Int.toNat_natCast]
    have hcardT : T.card = 3 := by
      have h1 : -2 * (M : ℤ) ≠ -((2 * M - 2 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * M)]; push_cast; omega
      have h2 : -2 * (M : ℤ) ≠ 4 * (M : ℤ) - 2 := by omega
      have h3 : -((2 * M - 2 : ℕ) : ℤ) ≠ 4 * (M : ℤ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * M)]; push_cast; omega
      rw [show T = ({-2 * (M : ℤ), -((2 * M - 2 : ℕ) : ℤ), 4 * (M : ℤ) - 2} : Finset ℤ) from rfl]
      exact Finset.card_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩
    rw [Finset.card_union_of_disjoint hTdisj.symm, hcardS2, hcardT]
    omega
  · rw [hDelta]
    exact hPart
  · intro δ hδ
    rw [hDelta] at hδ
    rcases Finset.mem_union.mp hδ with hδS | hδT
    · rcases Finset.mem_image.mp hδS with ⟨t, ht, rfl⟩
      have ht1 := (Finset.mem_Icc.mp ht).1
      have ht2 := (Finset.mem_Icc.mp ht).2
      constructor
      · rw [abs_le]; constructor <;> omega
      · intro _; exact ⟨t, by ring⟩
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hδT
      rcases hδT with rfl | rfl | rfl
      · constructor
        · rw [abs_le]; constructor <;> omega
        · intro _; exact ⟨-(M : ℤ), by ring⟩
      · constructor
        · rw [abs_le]; constructor <;>
            (rw [Nat.cast_sub (by omega : 2 ≤ 2 * M)]; push_cast; omega)
        · intro _
          refine ⟨-((M : ℤ) - 1), ?_⟩
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * M)]; push_cast; ring
      · constructor
        · rw [abs_le]; constructor <;> omega
        · intro _; exact ⟨2 * (M : ℤ) - 1, by ring⟩

/-- Lemma 4, even `N = 2M ≥ 10` with `N ≡ 1 (mod 3)` (`M ≡ 2 mod 3`):
    three pairwise-distinct involution configurations from the three distinct
    odd matchings, sharing the partition `EvenB M`. -/
theorem inv_config_even_three (N : ℕ) (hN10 : 10 ≤ N) (hEven : N % 2 = 0)
    (hNmod : N % 3 = 1) :
    ∃ (B : Finset (Finset ℤ)) (Mt1 Mt2 Mt3 : Finset (Finset ℕ)),
      IsInvConfig N Mt1 B ∧ IsInvConfig N Mt2 B ∧ IsInvConfig N Mt3 B ∧
      Mt1 ≠ Mt2 ∧ Mt1 ≠ Mt3 ∧ Mt2 ≠ Mt3 := by
  set M := N / 2 with hMdef
  have hN2 : N = 2 * M := by omega
  have hM5 : 5 ≤ M := by omega
  have hmod : M % 3 = 2 := by omega
  have hm : 2 ≤ M - 1 := by omega
  have hk : N - 1 = 2 * (M - 1) + 1 := by omega
  rcases three_distinct_matchings_odd (M - 1) hm with
    ⟨Mt1, Mt2, Mt3, h1, h2, h3, h12, h13, h23⟩
  have hk' : 2 * (M - 1) + 1 = 2 * M - 1 := by omega
  rw [hk'] at h1 h2 h3
  refine ⟨EvenB M, Mt1, Mt2, Mt3, ?_, ?_, ?_, h12, h13, h23⟩
  · rw [hN2]; exact even_config_of_matching M hM5 hmod h1
  · rw [hN2]; exact even_config_of_matching M hM5 hmod h2
  · rw [hN2]; exact even_config_of_matching M hM5 hmod h3

#print axioms ProofGen.GurvichNaumova.inv_config_even_three

/-- Adjacent involution matching on `[1,4M]`: pairs `{2r-1, 2r}`, `1 ≤ r ≤ 2M`. -/
private def Madj (M : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 (2 * M)).image (fun r => ({2 * r - 1, 2 * r} : Finset ℕ))

/-- Arithmetic identity for an adjacent pair sum. -/
private lemma odd_shift_arith (M r : ℕ) (hr : 1 ≤ r) :
    (((4 * r - 1 : ℕ) : ℤ) - (4 * (M : ℤ) + 3)) =
      4 * ((r : ℤ) - (M : ℤ) - 1) := by
  have h1 : ((4 * r - 1 : ℕ) : ℤ) = 4 * (r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * r)]; push_cast; ring
  rw [h1]; ring

/-- Structural facts for the adjacent matching. -/
private lemma Madj_facts (M : ℕ) (hM : 1 ≤ M) :
    (∀ A ∈ Madj M, A.card = 2 ∧ A ⊆ Finset.Icc 1 (4 * M)) ∧
    (∀ A ∈ Madj M, ∀ C ∈ Madj M, A ≠ C → Disjoint A C) ∧
    (Madj M).biUnion id = Finset.Icc 1 (4 * M) ∧
    ((Madj M).image (fun A => A.sum id)).card = (Madj M).card ∧
    (Madj M).card = 2 * M := by
  have hpinj : Set.InjOn (fun r => ({2 * r - 1, 2 * r} : Finset ℕ))
      (Finset.Icc 1 (2 * M)) := by
    intro r hr s hs h
    have hm0 : 2 * r - 1 ∈ ({2 * r - 1, 2 * r} : Finset ℕ) := by simp
    have hm1 : 2 * r - 1 ∈ ({2 * s - 1, 2 * s} : Finset ℕ) := by
      simpa [h] using hm0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 <;> omega
  have hdom : (Finset.Icc 1 (2 * M)).card = 2 * M := by
    have heq : Finset.Icc 1 (2 * M) = (Finset.range (2 * M)).image (fun t => t + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩; omega
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hcard : (Madj M).card = 2 * M := by
    unfold Madj; rw [Finset.card_image_of_injOn hpinj, hdom]
  refine ⟨?_, ?_, ?_, ?_, hcard⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    have hr1 := (Finset.mem_Icc.mp hr).1
    have hr2 := (Finset.mem_Icc.mp hr).2
    refine ⟨Finset.card_pair (by omega), ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro A hA C hC hne
    rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨s, hs, rfl⟩
    have hrs : r ≠ s := by intro h; apply hne; rw [h]
    rw [Finset.disjoint_left]
    intro x hxr hxs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxr hxs <;>
      rcases hxr with rfl | rfl <;> rcases hxs with h | h <;> omega
  · ext x
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
      rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
      have hx' : x = 2 * r - 1 ∨ x = 2 * r := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hxA
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hr2 := (Finset.mem_Icc.mp hr).2
      rcases hx' with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hx
      have hx1 := (Finset.mem_Icc.mp hx).1
      have hx2 := (Finset.mem_Icc.mp hx).2
      by_cases he : x % 2 = 0
      · have hd : 2 ∣ x := Nat.dvd_of_mod_eq_zero he
        obtain ⟨r, rfl⟩ := hd
        have hr : r ∈ Finset.Icc 1 (2 * M) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        refine Finset.mem_biUnion.mpr ⟨{2 * r - 1, 2 * r}, ?_, by simp⟩
        exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
      · have ho : x % 2 = 1 := by omega
        have hodd : Odd x := Nat.odd_iff.mpr ho
        obtain ⟨r, rfl⟩ := hodd
        have hs : r + 1 ∈ Finset.Icc 1 (2 * M) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        refine Finset.mem_biUnion.mpr ⟨{2 * r + 1, 2 * r + 2}, ?_, by simp⟩
        have heq : ({2 * r + 1, 2 * r + 2} : Finset ℕ) =
            {2 * (r + 1) - 1, 2 * (r + 1)} := by
          ext y; simp; omega
        rw [heq]
        exact Finset.mem_image.mpr ⟨r + 1, hs, rfl⟩
  · have hsumimg : (Madj M).image (fun A => A.sum id) =
        (Finset.Icc 1 (2 * M)).image (fun r => 4 * r - 1) := by
      unfold Madj
      rw [Finset.image_image]
      apply Finset.image_congr
      intro r hr
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hne : 2 * r - 1 ≠ 2 * r := by omega
      have hsum : (2 * r - 1) + 2 * r = 4 * r - 1 := by omega
      simp only [Function.comp_apply]
      rw [pair_sum hne, hsum]
    rw [hsumimg, Finset.card_image_of_injOn, hdom, hcard]
    intro r hr s hs h
    have hr1 := (Finset.mem_Icc.mp hr).1
    have hs1 := (Finset.mem_Icc.mp hs).1
    have h4 : 4 * r = 4 * s := by
      have h' : 4 * r - 1 = 4 * s - 1 := h
      omega
    exact Nat.mul_left_cancel (by norm_num) h4

/-- For the adjacent matching, `Δ = 4·[-M, M]`. -/
private lemma odd_delta_eq (M : ℕ) (hM : 1 ≤ M) :
    DeltaSet (2 * M + 1) (Madj M) =
      (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun t => 4 * t) := by
  have hO : ((2 * (2 * M + 1) - 2 : ℕ) : ℤ) = 4 * (M : ℤ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * (2 * M + 1))]; push_cast; ring
  have hsumimg : (Madj M).image (fun A => A.sum id) =
      (Finset.Icc 1 (2 * M)).image (fun r => 4 * r - 1) := by
    unfold Madj
    rw [Finset.image_image]
    apply Finset.image_congr
    intro r hr
    have hr1 := (Finset.mem_Icc.mp hr).1
    have hne : 2 * r - 1 ≠ 2 * r := by omega
    have hsum : (2 * r - 1) + 2 * r = 4 * r - 1 := by omega
    simp only [Function.comp_apply]
    rw [pair_sum hne, hsum]
  have hshift :
      (Madj M).image (fun A => A.sum (fun x => (x : ℤ)) - (2 * (2 * M + 1) + 1 : ℤ)) =
      (Finset.Icc 1 (2 * M)).image (fun (r : ℕ) => 4 * ((r : ℤ) - (M : ℤ) - 1)) := by
    have hC : (2 * (2 * M + 1) + 1 : ℤ) = 4 * (M : ℤ) + 3 := by push_cast; ring
    have himg1 : (Madj M).image
          (fun A => A.sum (fun x => (x : ℤ)) - (2 * (2 * M + 1) + 1 : ℤ)) =
        (Madj M).image (fun A => ((A.sum id : ℕ) : ℤ) - (4 * (M : ℤ) + 3)) := by
      apply Finset.image_congr
      intro A _
      simp [Nat.cast_sum, hC]
    rw [himg1]
    have himg2 : ((Madj M).image (fun A => A.sum id)).image
          (fun s : ℕ => (s : ℤ) - (4 * (M : ℤ) + 3)) =
        (Madj M).image (fun A => ((A.sum id : ℕ) : ℤ) - (4 * (M : ℤ) + 3)) := by
      rw [Finset.image_image]; rfl
    rw [← himg2, hsumimg, Finset.image_image]
    apply Finset.image_congr
    intro r hr
    have hr1 := (Finset.mem_Icc.mp hr).1
    exact odd_shift_arith M r hr1
  unfold DeltaSet
  rw [hO]
  simp only [show (2 * ↑(2 * M + 1) + 1 : ℤ) = (2 * (2 * (M : ℤ) + 1) + 1) from by
    push_cast; ring]
  rw [hshift]
  apply Finset.ext
  intro z
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (rfl | ⟨r, ⟨hr1, hr2⟩, rfl⟩)
    · exact ⟨(M : ℤ), by constructor <;> omega, by ring⟩
    · refine ⟨(r : ℤ) - (M : ℤ) - 1, ⟨by omega, by omega⟩, by ring⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    by_cases htM : t = (M : ℤ)
    · left; subst htM; ring
    · right
      have htn : 0 ≤ t + (M : ℤ) + 1 := by omega
      let r : ℕ := (t + (M : ℤ) + 1).toNat
      have hr : (r : ℤ) = t + (M : ℤ) + 1 := by
        simp [r, Int.toNat_of_nonneg htn]
      refine ⟨r, ⟨by omega, by omega⟩, ?_⟩
      rw [hr]; ring

/-- Scaling a balanced partition of `[-M,M]` by 4 gives an involution config
    for the adjacent matching. -/
private theorem odd_config_of_partition (M : ℕ) (hM : 1 ≤ M)
    {C : Finset (Finset ℤ)}
    (hC : IsBalancedPartition (Finset.Icc (-(M : ℤ)) (M : ℤ)) C) :
    IsInvConfig (2 * M + 1) (Madj M)
      (C.image (fun A => A.image (fun z => 4 * z))) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := Madj_facts M hM
  have hDelta := odd_delta_eq M hM
  have hScale := scale_balanced_partition (by norm_num : (4 : ℤ) ≠ 0) hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    have h := f1 A hA
    exact ⟨h.1, by
      have he : 2 * (2 * M + 1) - 2 = 4 * M := by omega
      rw [he]; exact h.2⟩
  · exact f2
  · rw [f3, show 2 * (2 * M + 1) - 2 = 4 * M from by omega]
  · exact f4
  · exact f5
  · rw [hDelta]
    rw [Finset.card_image_of_injective _ (fun a b h => by linarith)]
    rw [Int.card_Icc]
    have hc : (M : ℤ) + 1 - (-(M : ℤ)) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hc, Int.toNat_natCast]
  · rw [hDelta]; exact hScale
  · intro δ hδ
    rw [hDelta] at hδ
    rcases Finset.mem_image.mp hδ with ⟨t, ht, rfl⟩
    have ht1 := (Finset.mem_Icc.mp ht).1
    have ht2 := (Finset.mem_Icc.mp ht).2
    constructor
    · rw [abs_le]; constructor <;> omega
    · intro _; exact ⟨2 * t, by ring⟩

/-- Scaling by a nonzero integer is injective on families of blocks. -/
private lemma scale_family_inj {c : ℤ} (hc : c ≠ 0) {B C : Finset (Finset ℤ)}
    (h : B.image (fun A => A.image (fun z => c * z)) =
         C.image (fun A => A.image (fun z => c * z))) : B = C := by
  have hblock : Function.Injective (fun A : Finset ℤ => A.image (fun z => c * z)) :=
    Finset.image_injective (fun x y hxy => mul_left_cancel₀ hc hxy)
  exact Finset.image_injective hblock h

/-- Lemma 4, odd `N = 2M+1 ≥ 19` (`M ≥ 9`, `M ≡ 0 mod 3`): the adjacent
    involution with the three scaled partitions `4·B_i(M)` (from `b(M) ≥ 3`)
    gives three pairwise-distinct configurations. -/
theorem inv_config_odd_three (M : ℕ) (hM9 : 9 ≤ M) (hmod : M % 3 = 0) :
    ∃ (C1 C2 C3 : Finset (Finset ℤ)),
      IsInvConfig (2 * M + 1) (Madj M) C1 ∧
      IsInvConfig (2 * M + 1) (Madj M) C2 ∧
      IsInvConfig (2 * M + 1) (Madj M) C3 ∧
      C1 ≠ C2 ∧ C1 ≠ C3 ∧ C2 ≠ C3 := by
  have hb : 3 ≤ b M := b_ge_three (by omega) (by omega)
  have hcard : 3 ≤ (balancedPartitions M).card := hb
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨B1, B2, B3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp htcard
  have hB1 : B1 ∈ balancedPartitions M := hts (by simp)
  have hB2 : B2 ∈ balancedPartitions M := hts (by simp)
  have hB3 : B3 ∈ balancedPartitions M := hts (by simp)
  have hp1 := mem_balancedPartitions_iff.mp hB1
  have hp2 := mem_balancedPartitions_iff.mp hB2
  have hp3 := mem_balancedPartitions_iff.mp hB3
  let C1 := B1.image (fun A => A.image (fun z => 4 * z))
  let C2 := B2.image (fun A => A.image (fun z => 4 * z))
  let C3 := B3.image (fun A => A.image (fun z => 4 * z))
  refine ⟨C1, C2, C3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact odd_config_of_partition M (by omega) hp1
  · exact odd_config_of_partition M (by omega) hp2
  · exact odd_config_of_partition M (by omega) hp3
  · intro h; exact h12 (scale_family_inj (by norm_num) h)
  · intro h; exact h13 (scale_family_inj (by norm_num) h)
  · intro h; exact h23 (scale_family_inj (by norm_num) h)

#print axioms ProofGen.GurvichNaumova.inv_config_odd_three

/-- The admissible triple `W_n = {T - 2j + 1, n - 1, n}` for `n = T + j`
    (Gurvich–Naumova Lemma 5). -/
def Wn (T j : ℕ) : Finset ℕ :=
  {T - 2 * j + 1, T + j - 1, T + j}

/-- `3^(t+1) ≡ 3 (mod 6)` for every `t`. -/
lemma three_pow_succ_mod_six (t : ℕ) : 3 ^ (t + 1) % 6 = 3 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod, ih] <;> norm_num

/-- Admissibility of `W_n` whenever `H(n)` is defined (Lemma 5, first paragraph):
    `T ≥ 9`, `T - 2j + 1 ≥ 6`, the three elements are distinct, lie in `[1, T+j]`,
    and sum to `3T`. -/
lemma Wn_admissible (T j t : ℕ) (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj2 : j % 3 = 2) (hj : 2 ≤ j) (h2j : 2 * j + 1 ≤ T) :
    9 ≤ T ∧ 6 ≤ T - 2 * j + 1 ∧ Wn T j ⊆ Finset.Icc 1 (T + j) ∧
    (Wn T j).card = 3 ∧ (Wn T j).sum id = 3 * T := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hT6 : T % 6 = 3 := by rw [hT]; exact three_pow_succ_mod_six t'
  have hjq : j = 3 * (j / 3) + 2 := by
    have := Nat.mod_add_div j 3
    omega
  have h2j6 : (2 * j) % 6 = 4 := by
    rw [hjq]
    have : 2 * (3 * (j / 3) + 2) = 6 * (j / 3) + 4 := by ring
    rw [this]
    omega
  have h2j1_6 : (2 * j + 1) % 6 = 5 := by omega
  have hd6 : (T - (2 * j + 1)) % 6 = 4 := by
    have hsplit : T = (T - (2 * j + 1)) + (2 * j + 1) := by omega
    have : T % 6 = ((T - (2 * j + 1)) + (2 * j + 1)) % 6 := by rw [←hsplit]
    rw [Nat.add_mod] at this
    omega
  have hd4 : 4 ≤ T - (2 * j + 1) := by omega
  have hT5 : T ≥ 2 * j + 5 := by omega
  have hT9 : 9 ≤ T := by omega
  have ha6 : 6 ≤ T - 2 * j + 1 := by omega
  have hne_ab : T - 2 * j + 1 ≠ T + j - 1 := by omega
  have hne_ac : T - 2 * j + 1 ≠ T + j := by omega
  have hne_bc : T + j - 1 ≠ T + j := by omega
  refine ⟨hT9, ha6, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Wn, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Finset.card_eq_three.mpr ⟨_, _, _, hne_ab, hne_ac, hne_bc, rfl⟩
  · unfold Wn
    rw [Finset.sum_insert (by simp [hne_ab, hne_ac]),
        Finset.sum_insert (by simp [hne_bc]), Finset.sum_singleton]
    simp only [id]
    have h2jle : 2 * j ≤ T := by omega
    have hTj1 : 1 ≤ T + j := by omega
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub h2jle, Nat.cast_sub hTj1]
    ring

#print axioms ProofGen.GurvichNaumova.Wn_admissible

/-- Good partitions of two disjoint sets combine into a good partition of the union. -/
lemma good_partition_union {S T : Finset ℕ} {P Q : Finset (Finset ℕ)}
    (hS : IsGoodPartition S P) (hT : IsGoodPartition T Q) (hdisj : Disjoint S T) :
    IsGoodPartition (S ∪ T) (P ∪ Q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · exact hS.1 A hA
    · exact hT.1 A hA
  · intro A hA B hB hne
    rcases Finset.mem_union.mp hA with hA | hA <;>
      rcases Finset.mem_union.mp hB with hB | hB
    · exact hS.2.1 A hA B hB hne
    · have hAS : A ⊆ S := part_subset hS hA
      have hBT : B ⊆ T := part_subset hT hB
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact (Finset.disjoint_left.mp hdisj) (hAS hxA) (hBT hxB)
    · have hAT : A ⊆ T := part_subset hT hA
      have hBS : B ⊆ S := part_subset hS hB
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact (Finset.disjoint_left.mp hdisj) (hBS hxB) (hAT hxA)
    · exact hT.2.1 A hA B hB hne
  · have hdist : (P ∪ Q).biUnion id = P.biUnion id ∪ Q.biUnion id := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨A, hA | hA, hxA⟩
        · exact Or.inl ⟨A, hA, hxA⟩
        · exact Or.inr ⟨A, hA, hxA⟩
      · rintro (⟨A, hA, hxA⟩ | ⟨A, hA, hxA⟩)
        · exact ⟨A, Or.inl hA, hxA⟩
        · exact ⟨A, Or.inr hA, hxA⟩
    rw [hdist, hS.2.2, hT.2.2]

/-- Good partitions of three pairwise-disjoint sets combine into one good partition. -/
lemma good_partition_union3 {S T U : Finset ℕ}
    {P Q R : Finset (Finset ℕ)}
    (hS : IsGoodPartition S P) (hT : IsGoodPartition T Q) (hU : IsGoodPartition U R)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U) :
    IsGoodPartition (S ∪ T ∪ U) (P ∪ Q ∪ R) := by
  have hSTU : Disjoint (S ∪ T) U := by
    rw [Finset.disjoint_union_left]
    exact ⟨hSU, hTU⟩
  have h12 : IsGoodPartition (S ∪ T) (P ∪ Q) := good_partition_union hS hT hST
  exact good_partition_union h12 hU hSTU

/-- Lemma 1(3) goodness transfer: if the three reflection pieces `reflE`, `reflF`,
    `reflR` each carry good partitions, then their disjoint union `[1,T+j] \\ W`
    carries the combined good partition. This is the "Lemma 1(3) yields H(n)" step
    used throughout the Lemma 5 induction. -/
lemma reflection_good (t j : ℕ) {T : ℕ} {D W : Finset ℕ}
    (hT : T = 3 ^ t) (hTpos : 3 ≤ T)
    (hD : D ⊆ Finset.Icc 1 (T - 1))
    (hW : W ⊆ Finset.Icc (T + 1) (T + j) ∪ D.image (fun d => T - d))
    {PE PF PR : Finset (Finset ℕ)}
    (hE : IsGoodPartition (reflE T D) PE)
    (hF : IsGoodPartition (reflF T D) PF)
    (hR : IsGoodPartition (reflR T j D W) PR) :
    IsGoodPartition ((Finset.Icc 1 (T + j)) \ W) (PE ∪ PF ∪ PR) := by
  have href := lemma1_reflection t j hT hTpos hD hW
  obtain ⟨heq, hEF, hER, hFR, _hsym⟩ := href
  have hg : IsGoodPartition (reflE T D ∪ reflF T D ∪ reflR T j D W)
      (PE ∪ PF ∪ PR) :=
    good_partition_union3 hE hF hR hEF hER hFR
  rw [heq]
  exact hg

/-- A single good block is a good partition of its underlying set. -/
lemma good_partition_single {A : Finset ℕ} (hA : GoodPart A) :
    IsGoodPartition A {A} := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rw [Finset.mem_singleton] at hB
    subst hB
    exact hA
  · intro B hB C hC hne
    rw [Finset.mem_singleton] at hB hC
    subst hB; subst hC
    exact absurd rfl hne
  · simp

/-- Base cases of the Lemma 5 strong induction: `[0]=∅`, `[1]={1}`, `[2]={1,2}`
    are all good (the last has sum `3 = 3^1`). -/
lemma good_base_zero : IsGoodPartition (Finset.Icc 1 0) ∅ := by
  simp [IsGoodPartition, GoodPart]

lemma good_base_one : IsGoodPartition (Finset.Icc 1 1) {{1}} := by
  have h : GoodPart ({1} : Finset ℕ) := ⟨by simp, by simp, ⟨0, by norm_num⟩⟩
  have heq : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [heq]
  exact good_partition_single h

lemma good_base_two : IsGoodPartition (Finset.Icc 1 2) {{1, 2}} := by
  have h : GoodPart ({1, 2} : Finset ℕ) := ⟨by simp, by simp, ⟨1, by norm_num⟩⟩
  have heq : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [heq]
  exact good_partition_single h

/-- Every positive `n` lies in a unique power-of-three interval
    `3^t ≤ n < 3^(t+1)` (existence form; `Nat.log 3 n` is the exponent).
    This selects the `T = 3^t` used throughout the Lemma 5 induction. -/
lemma exists_pow3_interval (n : ℕ) (hn : 1 ≤ n) :
    ∃ t : ℕ, 3 ^ t ≤ n ∧ n < 3 ^ (t + 1) := by
  refine ⟨Nat.log 3 n, ?_, ?_⟩
  · exact Nat.pow_log_le_self 3 (by omega)
  · exact Nat.lt_pow_succ_log_self (by norm_num) n

/-- The companion interval arithmetic for `j = n - T` when `T ≤ n < 3T`:
    `j < 2T` (hence `2j+1` can be compared with `T`) and `T ≤ n`. -/
lemma pow3_interval_gap {T n j : ℕ} (hT : 1 ≤ T)
    (hlo : T ≤ n) (hhi : n < 3 * T) (hj : j = n - T) :
    j < 2 * T ∧ T + j = n := by
  subst hj
  constructor <;> omega

/-- The admissible triple `W_n` is itself a good block: it has three elements
    summing to `3T = 3^(t+1)` (used in Lemma 5 Step 2 case 4). -/
lemma Wn_good (T j t : ℕ) (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj2 : j % 3 = 2) (hj : 2 ≤ j) (h2j : 2 * j + 1 ≤ T) :
    GoodPart (Wn T j) := by
  obtain ⟨_hT9, _ha6, _hsub, hcard, hsum⟩ :=
    Wn_admissible T j t ht hT hj2 hj h2j
  refine ⟨?_, ?_, t + 1, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hcard
    simp at hcard
  · exact le_of_eq hcard
  · have hs : ∑ x ∈ Wn T j, x = 3 * T := by simpa using hsum
    rw [hs, hT]
    exact (pow_succ' 3 t).symm

/-- A singleton `{3^t}` is a good block (power of three). In particular
    `{3} = {3^1}` and `{T} = {3^t}` for subcase (i) of the Lemma 5 induction. -/
lemma good_singleton_pow3 (t : ℕ) :
    GoodPart ({3 ^ t} : Finset ℕ) := by
  refine ⟨Finset.singleton_nonempty _, ?_, t, ?_⟩
  · rw [Finset.card_singleton]; norm_num
  · rw [Finset.sum_singleton]

/-- Map an integer good partition whose underlying set is strictly positive to a
    natural good partition via `Int.toNat` (injective on nonnegative ints). -/
lemma goodZ_to_nat {SZ : Finset ℤ} {PZ : Finset (Finset ℤ)}
    (h : IsGoodPartitionZ SZ PZ) (hpos : ∀ z ∈ SZ, 0 < z) :
    IsGoodPartition (SZ.image Int.toNat)
      (PZ.image (fun A => A.image Int.toNat)) := by
  have hA_sub : ∀ A ∈ PZ, A ⊆ SZ := by
    intro A hA z hz
    have : z ∈ PZ.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hz⟩
    rwa [h.2.2] at this
  have hinj : ∀ A ∈ PZ, Set.InjOn Int.toNat (A : Set ℤ) := by
    intro A hA x hx y hy hxy
    have hx0 : 0 ≤ x := le_of_lt (hpos x (hA_sub A hA hx))
    have hy0 : 0 ≤ y := le_of_lt (hpos y (hA_sub A hA hy))
    have hcx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
    have hcy : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy0
    have : (x.toNat : ℤ) = (y.toNat : ℤ) := by exact_mod_cast hxy
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    obtain ⟨hne, hcard, q, hsum⟩ := h.1 A hA
    have hApos : ∀ z ∈ A, 0 < z := fun z hz => hpos z (hA_sub A hA hz)
    refine ⟨?_, ?_, q, ?_⟩
    · obtain ⟨a, ha⟩ := hne
      exact ⟨a.toNat, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    · rw [Finset.card_image_of_injOn (hinj A hA)]
      exact hcard
    · rw [Finset.sum_image (hinj A hA)]
      apply Nat.cast_injective (R := ℤ)
      push_cast
      have hcong : ∑ z ∈ A, (z.toNat : ℤ) = ∑ z ∈ A, z := by
        apply Finset.sum_congr rfl
        intro z hz
        exact Int.toNat_of_nonneg (le_of_lt (hApos z hz))
      rw [hcong, hsum]
  · intro B hB C hC hne
    rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
    have hAD : A ≠ D := by intro he; apply hne; rw [he]
    have hdisj := h.2.1 A hA D hD hAD
    rw [Finset.disjoint_left]
    intro n hnA hnD
    rcases Finset.mem_image.mp hnA with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hnD with ⟨d, hd, hda⟩
    have hapos : 0 < a := hpos a (hA_sub A hA ha)
    have hdpos : 0 < d := hpos d (hA_sub D hD hd)
    have had : a = d := by
      have h1 : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (le_of_lt hapos)
      have h2 : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (le_of_lt hdpos)
      omega
    exact (Finset.disjoint_left.mp hdisj) ha (had ▸ hd)
  · have hUnion : (PZ.image (fun A => A.image Int.toNat)).biUnion id
        = (PZ.biUnion id).image Int.toNat := by
      ext n
      constructor
      · intro hn
        rcases Finset.mem_biUnion.mp hn with ⟨A', hA', hnA'⟩
        rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp hnA' with ⟨a, ha, rfl⟩
        exact Finset.mem_image.mpr
          ⟨a, Finset.mem_biUnion.mpr ⟨A, hA, ha⟩, rfl⟩
      · intro hn
        rcases Finset.mem_image.mp hn with ⟨a, hab, rfl⟩
        rcases Finset.mem_biUnion.mp hab with ⟨A, hA, ha⟩
        exact Finset.mem_biUnion.mpr
          ⟨A.image Int.toNat, Finset.mem_image.mpr ⟨A, hA, rfl⟩,
            Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    rw [hUnion, h.2.2]

/-- General affine shift `z ↦ T + z` of an integer-balanced set, converted to a
    natural good partition, provided every shifted value is positive. -/
lemma balanced_affine_nat
    {Z : Finset ℤ} {Bs : Finset (Finset ℤ)}
    (hB : IsBalancedPartition Z Bs)
    (t : ℕ) {T : ℕ} (hT : (T : ℤ) = (3 : ℤ) ^ t)
    (hpos : ∀ z ∈ Z, 1 ≤ (T : ℤ) + z) :
    ∃ PN : Finset (Finset ℕ),
      IsGoodPartition ((Z.image (fun z => (T : ℤ) + z)).image Int.toNat) PN := by
  have hs : (1 : ℤ) ≠ 0 := by norm_num
  have haff := lemma1_affine (q := t) (s := 1) hB hs
  have hpow : (3 : ℤ) ^ t = (T : ℤ) := hT.symm
  simp only [one_mul, hpow] at haff
  have hpos' : ∀ w ∈ Z.image (fun z => (T : ℤ) + z), 0 < w := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    have := hpos z hz
    linarith
  exact ⟨_, goodZ_to_nat haff hpos'⟩

/-- The shifted integer centered interval maps back to the natural centered interval. -/
lemma centered_set (T L : ℕ) (hLT : L ≤ T) :
    ((Finset.Icc (-(L : ℤ)) (L : ℤ)).image (fun z => (T : ℤ) + z)).image Int.toNat
      = Finset.Icc (T - L) (T + L) := by
  have hlo : (0 : ℤ) ≤ (T : ℤ) - L := by
    have : (L : ℤ) ≤ (T : ℤ) := by exact_mod_cast hLT
    linarith
  have htrans : (Finset.Icc (-(L : ℤ)) (L : ℤ)).image (fun z => (T : ℤ) + z)
      = Finset.Icc ((T : ℤ) - L) ((T : ℤ) + L) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      constructor <;> linarith
    · rintro ⟨hw1, hw2⟩
      refine ⟨w - T, ?_, by ring⟩
      constructor <;> linarith
  rw [htrans]
  have h1 : ((T - L : ℕ) : ℤ) = (T : ℤ) - (L : ℤ) := Nat.cast_sub hLT
  have h2 : ((T + L : ℕ) : ℤ) = (T : ℤ) + L := by push_cast; ring
  ext n
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hz0 : 0 ≤ z := by linarith
    constructor
    · have hi : ((T - L : ℕ) : ℤ) ≤ ((z.toNat : ℕ) : ℤ) := by
        rw [h1]; linarith [Int.toNat_of_nonneg hz0]
      exact_mod_cast hi
    · have hi : ((z.toNat : ℕ) : ℤ) ≤ ((T + L : ℕ) : ℤ) := by
        rw [h2]; linarith [Int.toNat_of_nonneg hz0]
      exact_mod_cast hi
  · intro hn
    refine ⟨(n : ℤ), ?_, by simp⟩
    have hn1 : T - L ≤ n := hn.1
    have hn2 : n ≤ T + L := hn.2
    constructor
    · have hi : ((T - L : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn1
      rw [h1] at hi
      exact hi
    · have hi : (n : ℤ) ≤ ((T + L : ℕ) : ℤ) := by exact_mod_cast hn2
      rw [h2] at hi
      exact hi

/-- `T + [-L,L]` (as the natural interval `[T-L,T+L]`) is good whenever the
    centered interval `[-L,L]` is balanced (`L % 3 ≠ 2`) and stays positive. -/
lemma centered_good (t T L : ℕ) (hT : T = 3 ^ t)
    (hmod : L % 3 ≠ 2) (hLT : L < T) :
    ∃ PN : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc (T - L) (T + L)) PN := by
  have hTz : (T : ℤ) = (3 : ℤ) ^ t := by exact_mod_cast hT
  have hbal := balanced_partition_BalOne (L := L) hmod
  have hpos : ∀ z ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), 1 ≤ (T : ℤ) + z := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    have h : (L : ℤ) < (T : ℤ) := by exact_mod_cast hLT
    linarith
  obtain ⟨PN, hPN⟩ := balanced_affine_nat hbal t hTz hpos
  refine ⟨PN, ?_⟩
  rw [← centered_set T L (le_of_lt hLT)]
  exact hPN

/-! ### Subcase (i): `j = 2`, `D = {3}` -/

lemma reflF_j2 (T : ℕ) (hT9 : 9 ≤ T) : reflF T {3} = {3} := by
  ext x
  simp only [reflF, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl, _⟩
    simp
  · intro hx
    have hx3 : x = 3 := by simpa using hx
    subst hx3
    exact ⟨rfl, by omega⟩

lemma reflR_j2 (T : ℕ) (hT9 : 9 ≤ T) :
    reflR T 2 {3} (Wn T 2) = {T} := by
  have hW : Wn T 2 = {T - 3, T + 1, T + 2} := by
    have h4 : T - 2 * 2 + 1 = T - 3 := by omega
    have h5 : T + 2 - 1 = T + 1 := by omega
    unfold Wn
    rw [h4, h5]
  have hImg : ({3} : Finset ℕ).image (fun d => T - d) = {T - 3} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨d, hd, rfl⟩
      have hd3 : d = 3 := by simpa using hd
      subst hd3
      rfl
    · intro hy
      have hy3 : y = T - 3 := by simpa using hy
      subst hy3
      exact ⟨3, by simp, rfl⟩
  unfold reflR
  rw [hW, hImg]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc,
    Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨hbase, hnW⟩
    rcases hbase with ⟨hlo, hhi⟩ | hxeq
    · have hx3 : x = T ∨ x = T + 1 ∨ x = T + 2 := by omega
      rcases hx3 with rfl | rfl | rfl
      · rfl
      · exact (hnW (by simp)).elim
      · exact (hnW (by simp)).elim
    · subst hxeq
      exact (hnW (by simp)).elim
  · intro hx
    subst hx
    refine ⟨Or.inl ⟨by omega, by omega⟩, ?_⟩
    intro hmem
    rcases hmem with h | h | h <;> omega

/-- Lemma 5 Step 1, subcase (i): when `j = 2` the complement `[1,T+2] \ W_n`
    admits a good partition, for every power `T = 3^t ≥ 9`. -/
lemma lemma5_sub_i (t T : ℕ) (hT : T = 3 ^ t) (hT9 : 9 ≤ T) :
    ∃ P : Finset (Finset ℕ),
      IsGoodPartition ((Finset.Icc 1 (T + 2)) \ Wn T 2) P := by
  have hD : ({3} : Finset ℕ) ⊆ Finset.Icc 1 (T - 1) := by
    intro x hx
    have hx3 : x = 3 := by simpa using hx
    subst hx3
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hWnEq : Wn T 2 = {T - 3, T + 1, T + 2} := by
    have h4 : T - 2 * 2 + 1 = T - 3 := by omega
    have h5 : T + 2 - 1 = T + 1 := by omega
    unfold Wn
    rw [h4, h5]
  have hWsub : Wn T 2 ⊆
      Finset.Icc (T + 1) (T + 2) ∪ ({3} : Finset ℕ).image (fun d => T - d) := by
    intro y hy
    rw [hWnEq] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨3, by simp, rfl⟩))
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hEsym : (reflE T {3}).image (fun x => T - x) = reflE T {3} :=
    (lemma1_reflection t 2 hT (by omega) hD hWsub).2.2.2.2
  have hQodd : Odd T := by rw [hT]; exact pow_three_odd t
  have hEsub : reflE T {3} ⊆ Finset.Icc 1 (T - 1) := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have hE : IsGoodPartition (reflE T {3})
      (((reflE T {3}).filter (fun x => x < T - x)).image
        (fun x => ({x, T - x} : Finset ℕ))) :=
    lemma1_symmetric (q := t) (Q := T) hT hQodd hEsub hEsym
  have hg3 : GoodPart ({3} : Finset ℕ) := by
    have h := good_singleton_pow3 1
    have he : (3 ^ 1 : ℕ) = 3 := by norm_num
    rw [he] at h
    exact h
  have hF0 : IsGoodPartition ({3} : Finset ℕ) {{3}} :=
    good_partition_single hg3
  have hF : IsGoodPartition (reflF T {3}) {{3}} := by
    rw [reflF_j2 T hT9]
    exact hF0
  have hgT : GoodPart ({T} : Finset ℕ) := by
    rw [hT]
    exact good_singleton_pow3 t
  have hR : IsGoodPartition (reflR T 2 {3} (Wn T 2)) {{T}} := by
    rw [reflR_j2 T hT9]
    exact good_partition_single hgT
  exact ⟨_, reflection_good (t := t) (j := 2) (T := T) (D := {3})
    (W := Wn T 2) hT (by omega) hD hWsub hE hF hR⟩


/-! ## Shared ii/iii machinery: `D = [1,j-2] ∪ {2j-1}` -/

/-- The common choice of `D` in Lemma 5 subcases (ii) and (iii). -/
def gnD (j : ℕ) : Finset ℕ :=
  Finset.Icc 1 (j - 2) ∪ {2 * j - 1}

/-- `j ≡ 2 (mod 3)` implies `j - 2 ≡ 0 (mod 3)`. -/
lemma mod_sub2 (j : ℕ) (hj2 : j % 3 = 2) : (j - 2) % 3 = 0 := by
  have hq : j = 3 * (j / 3) + 2 := by
    have := Nat.mod_add_div j 3
    omega
  have he : j - 2 = 3 * (j / 3) := by omega
  rw [he]
  simp [Nat.mul_mod]

/-- For the common `D`, after removing `W_n` the R piece is exactly the
    centered natural interval `[T-(j-2), T+(j-2)]`. -/
lemma reflR_gnD_eq (T j : ℕ) (hj5 : 5 ≤ j) (h2j : 2 * j + 1 ≤ T) :
    reflR T j (gnD j) (Wn T j) =
      Finset.Icc (T - (j - 2)) (T + (j - 2)) := by
  have hW : Wn T j = {T - 2 * j + 1, T + j - 1, T + j} := by
    have h4 : T - 2 * j + 1 = T - 2 * j + 1 := rfl
    unfold Wn
    rfl
  have hI1 : (Finset.Icc 1 (j - 2)).image (fun d => T - d)
      = Finset.Icc (T - (j - 2)) (T - 1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨d, ⟨hd1, hd2⟩, rfl⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨hx1, hx2⟩
      refine ⟨T - x, ⟨by omega, by omega⟩, by omega⟩
  have hsub : T - (2 * j - 1) = T - 2 * j + 1 := by omega
  have hI2 : ({2 * j - 1} : Finset ℕ).image (fun d => T - d)
      = {T - 2 * j + 1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨d, hd, rfl⟩
      have hd3 : d = 2 * j - 1 := by simpa using hd
      subst hd3
      exact hsub
    · intro hx
      have hx3 : x = T - 2 * j + 1 := by simpa using hx
      subst hx3
      exact ⟨2 * j - 1, by simp, hsub⟩
  unfold reflR
  rw [gnD, Finset.image_union, hI1, hI2, hW]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hbase, hn⟩
    have n1 : x ≠ T - 2 * j + 1 := fun e => hn (Or.inl e)
    have n2 : x ≠ T + j - 1 := fun e => hn (Or.inr (Or.inl e))
    have n3 : x ≠ T + j := fun e => hn (Or.inr (Or.inr e))
    rcases hbase with hUp | hMid | hLow
    · rcases hUp with ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩
    · rcases hMid with ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · exact (n1 hLow).elim
  · rintro ⟨h1, h2⟩
    constructor
    · by_cases hxT : T ≤ x
      · exact Or.inl ⟨hxT, by omega⟩
      · exact Or.inr (Or.inl ⟨h1, by omega⟩)
    · intro hw
      rcases hw with h | h | h <;> omega

/-- Core reflection combiner for subcases (ii)/(iii): with the common `D`,
    once the F piece is good, the whole complement `[1,T+j] \\ W_n` is good. -/
lemma core_ii_iii (t j T : ℕ) (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj5 : 5 ≤ j) (hj2 : j % 3 = 2) (h2j : 2 * j + 1 ≤ T)
    {PF : Finset (Finset ℕ)}
    (hF : IsGoodPartition (reflF T (gnD j)) PF) :
    ∃ P : Finset (Finset ℕ),
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) P := by
  have hAdm := Wn_admissible T j t ht hT hj2 (by omega) h2j
  have hT9 : 9 ≤ T := hAdm.1
  have hW : Wn T j = {T - 2 * j + 1, T + j - 1, T + j} := by
    unfold Wn; rfl
  have hsub : T - (2 * j - 1) = T - 2 * j + 1 := by omega
  have hD : gnD j ⊆ Finset.Icc 1 (T - 1) := by
    intro x hx
    simp only [gnD, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_singleton] at hx
    rcases hx with ⟨h1, h2⟩ | rfl
    · exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hWsub : Wn T j ⊆
      Finset.Icc (T + 1) (T + j) ∪ (gnD j).image (fun d => T - d) := by
    intro y hy
    rw [hW] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨2 * j - 1, by simp [gnD], hsub⟩))
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hRset := reflR_gnD_eq T j hj5 h2j
  have hmod0 : (j - 2) % 3 = 0 := mod_sub2 j hj2
  obtain ⟨PR, hPR⟩ := centered_good t T (j - 2) hT
    (by rw [hmod0]; norm_num) (by omega)
  have hR : IsGoodPartition (reflR T j (gnD j) (Wn T j)) PR := by
    rw [hRset]; exact hPR
  have hEsym : (reflE T (gnD j)).image (fun x => T - x) = reflE T (gnD j) :=
    (lemma1_reflection t j hT (by omega) hD hWsub).2.2.2.2
  have hEsub : reflE T (gnD j) ⊆ Finset.Icc 1 (T - 1) := by
    intro x hx; exact (Finset.mem_filter.mp hx).1
  have hE : IsGoodPartition (reflE T (gnD j))
      (((reflE T (gnD j)).filter (fun x => x < T - x)).image
        (fun x => ({x, T - x} : Finset ℕ))) :=
    lemma1_symmetric (q := t) (Q := T) hT
      (by rw [hT]; exact pow_three_odd t) hEsub hEsym
  exact ⟨_, reflection_good (t := t) (j := j) (T := T) (D := gnD j)
    (W := Wn T j) hT (by omega) hD hWsub hE hF hR⟩

/-- A two-element block summing to a power of three is good. -/
lemma pair_good (a b q : ℕ) (hne : a ≠ b) (hsum : a + b = 3 ^ q) :
    GoodPart ({a, b} : Finset ℕ) := by
  refine ⟨?_, ?_, q, ?_⟩
  · exact ⟨a, by simp⟩
  · rw [Finset.card_pair hne]
    norm_num
  · rw [Finset.sum_pair hne]
    exact hsum

/-- The H(j) complement, written at the smaller power `U`, equals the same
    interval-minus-one-point shape used in subcases (ii)/(iii). -/
lemma Hj_shape (U j' j r : ℕ) (hj : j = U + j')
    (hr : r = U - 2 * j' + 1) (hj'2 : 2 ≤ j') (h2j' : 2 * j' + 1 ≤ U) :
    Finset.Icc 1 j \ Wn U j' = Finset.Icc 1 (j - 2) \ {r} := by
  have hW : Wn U j' = {r, j - 1, j} := by
    have h1 : U - 2 * j' + 1 = r := hr.symm
    have h2 : U + j' - 1 = j - 1 := by omega
    have h3 : U + j' = j := by omega
    unfold Wn
    rw [h1, h2, h3]
  rw [hW]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, hn⟩
    have : x ≤ j - 2 := by
      by_contra hc
      have hx : x = j - 1 ∨ x = j := by omega
      rcases hx with rfl | rfl <;> exact hn (by simp)
    exact ⟨⟨h1, this⟩, fun e => hn (Or.inl e)⟩
  · rintro ⟨⟨h1, h2⟩, hnr⟩
    refine ⟨⟨h1, by omega⟩, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact hnr rfl
    · omega
    · omega


/-! ### Subcase (ii): `3j > T`, so `F = [1,j-2] \ {T-2j+1} = [j] \\ W_j` -/

lemma Fii_eq (T j : ℕ) (hj5 : 5 ≤ j) (hT5 : 2 * j + 5 ≤ T)
    (hr2 : T - 2 * j + 1 ≤ j - 2) :
    reflF T (gnD j) = Finset.Icc 1 (j - 2) \ {T - 2 * j + 1} := by
  have hsub' : T - (2 * j - 1) = T - 2 * j + 1 := by omega
  ext x
  simp only [reflF, gnD, Finset.mem_filter, Finset.mem_union,
    Finset.mem_Icc, Finset.mem_singleton, Finset.mem_sdiff]
  constructor
  · rintro ⟨hxD, hn⟩
    rcases hxD with hxI | rfl
    · have hxne : x ≠ T - 2 * j + 1 := by
        intro he
        subst he
        have htr : T - (T - 2 * j + 1) = 2 * j - 1 := by omega
        exact hn (Or.inr htr)
      exact ⟨hxI, hxne⟩
    · exfalso
      apply hn
      exact Or.inl ⟨by omega, by rw [hsub']; exact hr2⟩
  · rintro ⟨hxI, hnr⟩
    refine ⟨Or.inl hxI, ?_⟩
    intro hmem
    rcases hmem with hI | h2
    · omega
    · have hxr : x = T - 2 * j + 1 := by omega
      exact hnr hxr

/-- Subcase (ii) wrapper: given the IH goodness of `[1,j-2] \ {T-2j+1}`,
    produce the `H(n)` partition. -/
lemma sub_ii (t j T : ℕ) (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj5 : 5 ≤ j) (hj2 : j % 3 = 2) (h2j : 2 * j + 1 ≤ T)
    (hr2 : T - 2 * j + 1 ≤ j - 2)
    {PF : Finset (Finset ℕ)}
    (hsmall : IsGoodPartition
      (Finset.Icc 1 (j - 2) \ {T - 2 * j + 1}) PF) :
    ∃ P : Finset (Finset ℕ),
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) P := by
  have hT5 : 2 * j + 5 ≤ T := by
    have h6 := (Wn_admissible T j t ht hT hj2 (by omega) h2j).2.1
    omega
  have hFeq := Fii_eq T j hj5 hT5 hr2
  have hF : IsGoodPartition (reflF T (gnD j)) PF := by
    rw [hFeq]
    exact hsmall
  exact core_ii_iii t j T ht hT hj5 hj2 h2j hF

/-! ### Subcase (iii): `3j < T`, `2j+1 ≤ P`; then `F = D` and the extra
    pair `{p,2j-1}` sums to `P`. -/

lemma Fiii_eq (T j P : ℕ) (hj5 : 5 ≤ j)
    (hP : 2 * j + 1 ≤ P) (hT3P : 3 * P ≤ T) :
    reflF T (gnD j) = gnD j := by
  have hmax : ∀ y ∈ gnD j, y ≤ 2 * j - 1 := by
    intro y hy
    simp only [gnD, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_singleton] at hy
    rcases hy with ⟨_, h⟩ | rfl <;> omega
  ext x
  simp only [reflF, Finset.mem_filter]
  constructor
  · intro h
    exact h.1
  · intro hxD
    refine ⟨hxD, ?_⟩
    intro hmem
    have hxle : x ≤ 2 * j - 1 := hmax x hxD
    have hyle : T - x ≤ 2 * j - 1 := hmax (T - x) hmem
    omega

/-- Subcase (iii) wrapper. `U = 3^u`, `P = 3^(u+1) = 3U`, `p = P - 2j + 1`.
    The IH partition is on `[1,j-2] \ {p}`. -/
lemma sub_iii (t j T U P u p : ℕ) (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj5 : 5 ≤ j) (hj2 : j % 3 = 2) (h2j : 2 * j + 1 ≤ T)
    (hPpow : P = 3 ^ (u + 1)) (hP : 2 * j + 1 ≤ P) (hT3P : 3 * P ≤ T)
    (hU3 : P = 3 * U) (hU2 : U + 2 ≤ j)
    (hp : p = P - 2 * j + 1)
    {PF : Finset (Finset ℕ)}
    (hsmall : IsGoodPartition (Finset.Icc 1 (j - 2) \ {p}) PF) :
    ∃ Q : Finset (Finset ℕ),
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q := by
  have hp_le : p ≤ j - 5 := by omega
  have hp1 : 1 ≤ p := by omega
  have hpne : p ≠ 2 * j - 1 := by omega
  have hpsum : p + (2 * j - 1) = P := by omega
  have hsum3 : p + (2 * j - 1) = 3 ^ (u + 1) := by
    rw [hpsum, hPpow]
  have hGP : GoodPart ({p, 2 * j - 1} : Finset ℕ) :=
    pair_good p (2 * j - 1) (u + 1) hpne hsum3
  have hPair : IsGoodPartition ({p, 2 * j - 1} : Finset ℕ)
      {{p, 2 * j - 1}} := good_partition_single hGP
  have hdisj : Disjoint (Finset.Icc 1 (j - 2) \ {p})
      ({p, 2 * j - 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton,
      Finset.mem_insert] at h1 h2
    rcases h1 with ⟨⟨_, hx2⟩, hxnp⟩
    rcases h2 with rfl | rfl
    · exact hxnp rfl
    · omega
  have hUgood := good_partition_union hsmall hPair hdisj
  have hsetEq : (Finset.Icc 1 (j - 2) \ {p}) ∪ {p, 2 * j - 1}
      = gnD j := by
    ext x
    simp only [gnD, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases h with (⟨hI, _⟩ | (rfl | rfl))
      · exact Or.inl hI
      · exact Or.inl ⟨hp1, by omega⟩
      · exact Or.inr rfl
    · intro h
      rcases h with hI | rfl
      · by_cases hxp : x = p
        · exact Or.inr (Or.inl hxp)
        · exact Or.inl ⟨hI, hxp⟩
      · exact Or.inr (Or.inr rfl)
  have hFeq := Fiii_eq T j P hj5 hP hT3P
  have hF : IsGoodPartition (reflF T (gnD j)) (PF ∪ {{p, 2 * j - 1}}) := by
    rw [hFeq, ← hsetEq]
    exact hUgood
  exact core_ii_iii t j T ht hT hj5 hj2 h2j hF

/-- Two power-of-three interval witnesses for the same `m` have the same exponent. -/
lemma b_pow3_interval_unique {a b m : ℕ}
    (ha1 : 3 ^ a ≤ m) (ha2 : m < 3 ^ (a + 1))
    (hb1 : 3 ^ b ≤ m) (hb2 : m < 3 ^ (b + 1)) : a = b := by
  by_cases h : a < b
  · have h1 : a + 1 ≤ b := by omega
    have hle : 3 ^ (a + 1) ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) h1
    omega
  · by_cases h2 : b < a
    · have h1 : b + 1 ≤ a := by omega
      have hle : 3 ^ (b + 1) ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) h1
      omega
    · omega

/-- Distinct powers of three differ by at least a factor of three. -/
lemma b_pow3_lt_next_le {a b : ℕ} (h : 3 ^ a < 3 ^ b) :
    3 * 3 ^ a ≤ 3 ^ b := by
  have hab : a < b := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h
  have h1 : a + 1 ≤ b := by omega
  have hle : 3 ^ (a + 1) ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) h1
  have he : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ]; ring
  omega

/-- A number `j ≡ 2 (mod 3)` with `j ≥ 2` is either `2` or at least `5`. -/
lemma b_j_two_or_ge5 (j : ℕ) (hj2 : j % 3 = 2) (h : 2 ≤ j) :
    j = 2 ∨ 5 ≤ j := by
  have hq : j = 3 * (j / 3) + 2 := by
    have := Nat.mod_add_div j 3
    omega
  omega

/-- For every `N ≥ 1` with `N ≡ 1 (mod 3)` there is at least one
    `N`-involution configuration. Dispatches to the explicit small cases and
    the general even/odd families of Lemma 4. -/
lemma b_config_exists (N : ℕ) (hN1 : 1 ≤ N) (hNmod : N % 3 = 1) :
    ∃ (M : Finset (Finset ℕ)) (B : Finset (Finset ℤ)),
      IsInvConfig N M B := by
  by_cases h1 : N = 1
  · subst h1
    exact inv_config_one
  by_cases h4 : N = 4
  · subst h4
    exact inv_config_four
  by_cases h7 : N = 7
  · subst h7
    exact inv_config_seven
  by_cases h13 : N = 13
  · subst h13
    exact inv_config_thirteen
  by_cases heven : N % 2 = 0
  · have hN10 : 10 ≤ N := by omega
    obtain ⟨B, M1, M2, M3, hc1, _, _, _, _, _⟩ :=
      inv_config_even_three N hN10 heven hNmod
    exact ⟨M1, B, hc1⟩
  · have hodd : N % 2 = 1 := by omega
    have hN19 : 19 ≤ N := by omega
    set M := (N - 1) / 2 with hMdef
    have hNM : N = 2 * M + 1 := by omega
    have hM9 : 9 ≤ M := by omega
    have hMmod : M % 3 = 0 := by omega
    obtain ⟨C1, C2, C3, hc1, _, _, _, _, _⟩ :=
      inv_config_odd_three M hM9 hMmod
    rw [hNM]
    exact ⟨_, C1, hc1⟩


/-! ### Subcase (iv): shifted matching triples and `Zσ` -/

/-- The zero-sum triple `{e+x, e+y, -(2e+x+y)}` for a matching pair `A={x,y}`. -/
def ztriple (e : ℕ) (A : Finset ℕ) : Finset ℤ :=
  (A.image (fun x : ℕ => (e : ℤ) + (x : ℤ))) ∪
    {-(2 * (e : ℤ) + A.sum (fun x : ℕ => (x : ℤ)))}

/-- `Zσ = [-e,e] ⊔ ⋃_{pairs} {e+x,e+y,-(2e+x+y)}` (integer finset). -/
def Zsigma (e : ℕ) (M : Finset (Finset ℕ)) : Finset ℤ :=
  Finset.Icc (-(e : ℤ)) (e : ℤ) ∪ M.biUnion (ztriple e)

lemma b_ztriple_block (e : ℕ) {A : Finset ℕ} (hcard : A.card = 2)
    (hpos : ∀ x ∈ A, 1 ≤ x) : IsBalancedBlock (ztriple e A) := by
  set S : ℤ := A.sum (fun x : ℕ => (x : ℤ)) with hS
  have hSpos : 0 < S := by
    rw [hS]
    exact Finset.sum_pos (fun x hx => by exact_mod_cast hpos x hx)
      (Finset.card_pos.mp (by omega))
  set neg : ℤ := -(2 * (e : ℤ) + S) with hneg
  set PA : Finset ℤ := A.image (fun x : ℕ => (e : ℤ) + (x : ℤ)) with hPA
  have hinj : Set.InjOn (fun x : ℕ => (e : ℤ) + (x : ℤ)) (A : Set ℕ) := by
    intro x _ y _ h
    have h' : (x : ℤ) = (y : ℤ) := by linarith
    exact_mod_cast h'
  have hPAcard : PA.card = 2 := by
    rw [hPA, Finset.card_image_of_injOn hinj, hcard]
  have hPApos : ∀ z ∈ PA, 0 < z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have := hpos x hx
    positivity
  have hneg_lt : neg < 0 := by rw [hneg]; linarith
  have hnNot : neg ∉ PA := fun h => by linarith [hPApos neg h]
  have hdisjPN : Disjoint PA ({neg} : Finset ℤ) := by
    rw [Finset.disjoint_singleton_right]; exact hnNot
  have hEq : ztriple e A = PA ∪ {neg} := by
    rw [ztriple, hPA, hneg, hS]
  have hcard3 : (ztriple e A).card = 3 := by
    rw [hEq, Finset.card_union_of_disjoint hdisjPN, hPAcard,
      Finset.card_singleton]
  have hsumpos : ∑ x ∈ A, ((e : ℤ) + (x : ℤ)) = 2 * (e : ℤ) + S := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x ∈ A, (e : ℤ) = 2 * (e : ℤ) := by
      rw [Finset.sum_const, hcard]
      simp [two_mul]
    rw [h1, hS]
  have hsum0 : ∑ z ∈ ztriple e A, z = 0 := by
    rw [hEq, Finset.sum_union hdisjPN, Finset.sum_singleton,
      Finset.sum_image hinj, hsumpos, hneg]
    ring
  exact Or.inr ⟨hcard3, hsum0⟩

lemma b_ztriple_cases (e : ℕ) {A : Finset ℕ} {z : ℤ}
    (hz : z ∈ ztriple e A) :
    (∃ x ∈ A, z = (e : ℤ) + (x : ℤ)) ∨
      z = -(2 * (e : ℤ) + A.sum (fun x : ℕ => (x : ℤ))) := by
  rw [ztriple] at hz
  rcases Finset.mem_union.mp hz with h | h
  · rcases Finset.mem_image.mp h with ⟨x, hx, rfl⟩
    exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr (Finset.mem_singleton.mp h)

lemma b_ztriple_outside (e : ℕ) {A : Finset ℕ} (hcard : A.card = 2)
    (hpos : ∀ x ∈ A, 1 ≤ x) :
    ∀ z ∈ ztriple e A, z < -(e : ℤ) ∨ (e : ℤ) < z := by
  have hSpos : 0 < A.sum (fun x : ℕ => (x : ℤ)) :=
    Finset.sum_pos (fun x hx => by exact_mod_cast hpos x hx)
      (Finset.card_pos.mp (by omega))
  intro z hz
  rcases b_ztriple_cases e hz with ⟨x, hx, rfl⟩ | rfl
  · have := hpos x hx
    exact Or.inr (by omega)
  · exact Or.inl (by linarith)

lemma b_ztriple_disjoint (e : ℕ) {A C : Finset ℕ}
    (hAp : ∀ x ∈ A, 1 ≤ x) (hCp : ∀ x ∈ C, 1 ≤ x)
    (hAC : Disjoint A C) (hsumne : A.sum id ≠ C.sum id) :
    Disjoint (ztriple e A) (ztriple e C) := by
  rw [Finset.disjoint_left]
  intro z hzA hzC
  rcases b_ztriple_cases e hzA with ⟨x, hx, rfl⟩ | hnegA
  · rcases b_ztriple_cases e hzC with ⟨y, hy, hzy⟩ | hnegC
    · have hxy : x = y := by
        have : (x : ℤ) = (y : ℤ) := by linarith
        exact_mod_cast this
      subst hxy
      exact (Finset.disjoint_left.mp hAC) hx hy
    · have hx1 := hAp x hx
      have hSC : 0 ≤ C.sum (fun y : ℕ => (y : ℤ)) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      omega
  · rcases b_ztriple_cases e hzC with ⟨y, hy, hzy⟩ | hnegC
    · have hy1 := hCp y hy
      have hSA : 0 ≤ A.sum (fun x : ℕ => (x : ℤ)) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      omega
    · have hSc : A.sum (fun x : ℕ => (x : ℤ)) =
          C.sum (fun y : ℕ => (y : ℤ)) := by linarith
      have hN : A.sum id = C.sum id := by
        apply Nat.cast_injective (R := ℤ)
        push_cast
        exact hSc
      exact hsumne hN

lemma b_zsigma_balanced (e : ℕ) (M : Finset (Finset ℕ))
    (hcard2 : ∀ A ∈ M, A.card = 2)
    (hpos : ∀ A ∈ M, ∀ x ∈ A, 1 ≤ x)
    (hdisjP : ∀ A ∈ M, ∀ C ∈ M, A ≠ C → Disjoint A C)
    (hInj : Set.InjOn (fun A : Finset ℕ => A.sum id) (M : Set (Finset ℕ)))
    {Be : Finset (Finset ℤ)}
    (hBe : IsBalancedPartition (Finset.Icc (-(e : ℤ)) (e : ℤ)) Be) :
    IsBalancedPartition (Zsigma e M) (Be ∪ M.image (ztriple e)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Bl hBl
    rcases Finset.mem_union.mp hBl with hB | hT
    · exact hBe.1 Bl hB
    · rcases Finset.mem_image.mp hT with ⟨A, hA, rfl⟩
      exact b_ztriple_block e (hcard2 A hA) (hpos A hA)
  · intro Bl hBl Cl hCl hne
    rcases Finset.mem_union.mp hBl with hBlB | hBlT
    · rcases Finset.mem_union.mp hCl with hClB | hClT
      · exact hBe.2.1 Bl hBlB Cl hClB hne
      · rcases Finset.mem_image.mp hClT with ⟨A, hA, rfl⟩
        have hsub : Bl ⊆ Finset.Icc (-(e : ℤ)) (e : ℤ) :=
          balanced_part_subset hBe hBlB
        rw [Finset.disjoint_left]
        intro z hzB hzT
        have hzI := hsub hzB
        have hout := b_ztriple_outside e (hcard2 A hA) (hpos A hA) z hzT
        rcases hout with h | h <;>
          · simp only [Finset.mem_Icc] at hzI; omega
    · rcases Finset.mem_union.mp hCl with hClB | hClT
      · rcases Finset.mem_image.mp hBlT with ⟨A, hA, rfl⟩
        have hsub : Cl ⊆ Finset.Icc (-(e : ℤ)) (e : ℤ) :=
          balanced_part_subset hBe hClB
        rw [Finset.disjoint_left]
        intro z hzT hzB
        have hzI := hsub hzB
        have hout := b_ztriple_outside e (hcard2 A hA) (hpos A hA) z hzT
        rcases hout with h | h <;>
          · simp only [Finset.mem_Icc] at hzI; omega
      · rcases Finset.mem_image.mp hBlT with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp hClT with ⟨C, hC, rfl⟩
        have hACne : A ≠ C := by
          intro he; apply hne; rw [he]
        have hsumne : A.sum id ≠ C.sum id := by
          intro hs
          exact hACne (hInj hA hC hs)
        exact b_ztriple_disjoint e (hpos A hA) (hpos C hC)
          (hdisjP A hA C hC hACne) hsumne
  · have hu : (Be ∪ M.image (ztriple e)).biUnion id =
        Be.biUnion id ∪ (M.image (ztriple e)).biUnion id := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨B, (hB | hB), hz⟩
        · exact Or.inl ⟨B, hB, hz⟩
        · exact Or.inr ⟨B, hB, hz⟩
      · rintro (⟨B, hB, hz⟩ | ⟨B, hB, hz⟩)
        · exact ⟨B, Or.inl hB, hz⟩
        · exact ⟨B, Or.inr hB, hz⟩
    have hi : (M.image (ztriple e)).biUnion id = M.biUnion (ztriple e) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨T, ⟨A, hA, rfl⟩, hz⟩; exact ⟨A, hA, hz⟩
      · rintro ⟨A, hA, hz⟩; exact ⟨ztriple e A, ⟨A, hA, rfl⟩, hz⟩
    rw [hu, hi, hBe.2.2]
    rfl

/-- Image of a natural interval under the (well-defined) map `d ↦ T - d`. -/
lemma c_image_T_sub_Icc (T a b : ℕ) (hab : a ≤ b) (hb : b ≤ T) :
    (Finset.Icc a b).image (fun d => T - d) = Finset.Icc (T - b) (T - a) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨d, ⟨hd1, hd2⟩, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨T - x, ⟨by omega, by omega⟩, by omega⟩

/-- Adjacent natural intervals combine. -/
lemma c_Icc_adj (T e j : ℕ) (he : e ≤ T) :
    Finset.Icc (T - e) (T - 1) ∪ Finset.Icc T (T + j)
      = Finset.Icc (T - e) (T + j) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    by_cases hx : x ≤ T - 1
    · exact Or.inl ⟨h1, hx⟩
    · exact Or.inr ⟨by omega, h2⟩

/-- The natural `D = [1,e] ∪ (P + Δ)` of subcase (iv), with `P+δ` read as a Nat. -/
def c_ivD (P e N : ℕ) (M : Finset (Finset ℕ)) : Finset ℕ :=
  Finset.Icc 1 e ∪ (DeltaSet N M).image (fun δ => ((P : ℤ) + δ).toNat)

/-- The resulting R set as one centered interval plus the shifted pair negatives. -/
def c_ivR (T e N : ℕ) (M : Finset (Finset ℕ)) : Finset ℕ :=
  Finset.Icc (T - e) (T + e + (2 * N - 2)) ∪
    M.image (fun A => T - (2 * e + A.sum id))

/-- `P + Delta` (as naturals) decomposes into the special point `2j-1` and the
    pair-derived points `2e + sum A`. -/
lemma c_ivD_eq (P e N j : ℕ) (M : Finset (Finset ℕ)) (hN1 : 1 ≤ N)
    (hje : j = e + 2 * N) (hP : P = 2 * e + 2 * N + 1) :
    c_ivD P e N M =
      Finset.Icc 1 e ∪ {2 * j - 1} ∪
        M.image (fun A => 2 * e + A.sum id) := by
  have hPe : (P : ℤ) = 2 * (e : ℤ) + 2 * (N : ℤ) + 1 := by exact_mod_cast hP
  have hje' : (j : ℤ) = (e : ℤ) + 2 * (N : ℤ) := by exact_mod_cast hje
  have hKcast : ((2 * N - 2 : ℕ) : ℤ) = 2 * (N : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]
    push_cast
    ring
  have hJcast : ((2 * j - 1 : ℕ) : ℤ) = 2 * (j : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]
    push_cast
    ring
  have hspecial : (((P : ℤ) + ((2 * N - 2 : ℕ) : ℤ)).toNat) = 2 * j - 1 := by
    have h : (P : ℤ) + ((2 * N - 2 : ℕ) : ℤ) = ((2 * j - 1 : ℕ) : ℤ) := by
      rw [hPe, hKcast, hJcast, hje']
      ring
    rw [h]
    exact Int.toNat_natCast _
  have hpair : ∀ A ∈ M,
      (((P : ℤ) + ((A.sum (fun x : ℕ => (x : ℤ))) - (2 * N + 1 : ℤ))).toNat)
        = 2 * e + A.sum id := by
    intro A _
    have hcs : ((A.sum id : ℕ) : ℤ) = A.sum (fun x : ℕ => (x : ℤ)) :=
      Nat.cast_sum A (fun x => x)
    have h : (P : ℤ) + ((A.sum (fun x : ℕ => (x : ℤ))) - (2 * N + 1 : ℤ))
        = ((2 * e + A.sum id : ℕ) : ℤ) := by
      rw [hPe, ← hcs]
      push_cast
      ring
    rw [h]
    exact Int.toNat_natCast _
  unfold c_ivD DeltaSet
  rw [Finset.image_union, Finset.image_singleton, Finset.image_image]
  have himg : M.image ((fun δ : ℤ => ((P : ℤ) + δ).toNat) ∘
        (fun A : Finset ℕ => (A.sum (fun x : ℕ => (x : ℤ))) - (2 * N + 1 : ℤ)))
      = M.image (fun A => 2 * e + A.sum id) := by
    apply Finset.image_congr
    intro A hA
    exact hpair A hA
  rw [himg, hspecial]
  ac_rfl

/-- Pair-sum upper bound: a 2-element pair inside `[1,K]` sums to at most `2K`. -/
lemma c_pair_sum_le (K : ℕ) {M : Finset (Finset ℕ)}
    (hPairs : ∀ A ∈ M, A.card = 2 ∧ A ⊆ Finset.Icc 1 K)
    {A : Finset ℕ} (hA : A ∈ M) : A.sum id ≤ 2 * K := by
  have h := Finset.sum_le_card_nsmul A id K (fun x hx =>
    (Finset.mem_Icc.mp ((hPairs A hA).2 hx)).2)
  rw [(hPairs A hA).1] at h
  simpa [two_mul] using h

/-- Subcase (iv) R-set identity: removing `W_n` leaves the centered interval
    `[T-e, T+e+K]` together with the shifted pair negatives. -/
lemma c_reflR_iv (T j P e N : ℕ) (M : Finset (Finset ℕ))
    (hN1 : 1 ≤ N) (hje : j = e + 2 * N) (hP : P = 2 * e + 2 * N + 1)
    (h2j : 2 * j + 1 ≤ T) (hj5 : 5 ≤ j)
    (hPairs : ∀ A ∈ M, A.card = 2 ∧ A ⊆ Finset.Icc 1 (2 * N - 2)) :
    reflR T j (c_ivD P e N M) (Wn T j) = c_ivR T e N M := by
  let K := 2 * N - 2
  let low := T - 2 * j + 1
  let negs := M.image (fun A => T - (2 * e + A.sum id))
  have hD := c_ivD_eq P e N j M hN1 hje hP
  have hKj : e + K = j - 2 := by
    simp only [K]; omega
  have h2Nle : 2 ≤ 2 * N := by omega
  have hj2 : j - 2 = e + (2 * N - 2) := by
    have h : j = e + 2 * N := hje
    omega
  have htopU : T + j - 2 = T + e + (2 * N - 2) := by omega
  have hub : T - 1 ≤ T + e + (2 * N - 2) := by omega
  have hImgE : (Finset.Icc 1 e).image (fun d => T - d)
      = Finset.Icc (T - e) (T - 1) := by
    by_cases he0 : e = 0
    · subst he0
      have h0 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by ext y; simp
      have hT : Finset.Icc (T - 0) (T - 1) = (∅ : Finset ℕ) := by
        apply Finset.eq_empty_of_forall_notMem
        intro y hy
        rw [Finset.mem_Icc] at hy
        omega
      rw [h0, Finset.image_empty, hT]
    · exact c_image_T_sub_Icc T 1 e (by omega) (by omega)
  have hImgJ : ({2 * j - 1} : Finset ℕ).image (fun d => T - d) = {low} := by
    have hsub : T - (2 * j - 1) = low := by simp only [low]; omega
    ext y
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨d, rfl, rfl⟩; exact hsub
    · intro hy; subst hy; exact ⟨2 * j - 1, rfl, hsub⟩
  have hImgP : (M.image (fun A => 2 * e + A.sum id)).image (fun d => T - d)
      = negs := by
    simp only [negs, Finset.image_image, Function.comp_apply]
    apply Finset.image_congr
    intro A _
    rfl
  have hImg : (c_ivD P e N M).image (fun d => T - d)
      = Finset.Icc (T - e) (T - 1) ∪ {low} ∪ negs := by
    rw [hD, Finset.image_union, Finset.image_union, hImgE, hImgJ, hImgP]
  have hW : Wn T j = {low, T + j - 1, T + j} := by
    unfold Wn; simp only [low]
  have hlow_lt : low < T - e := by simp only [low]; omega
  have hnegs_lt : ∀ x ∈ negs, x < T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨A, hA, rfl⟩
    have hsum : A.sum id ≤ 2 * K := c_pair_sum_le K hPairs hA
    have hspos : 0 < A.sum id :=
      Finset.sum_pos (fun y hy => (Finset.mem_Icc.mp ((hPairs A hA).2 hy)).1)
        (Finset.card_pos.mp (by rw [(hPairs A hA).1]; norm_num))
    have hqT : 2 * e + A.sum id ≤ T := by omega
    omega
  have hnegs_ne_low : ∀ x ∈ negs, x ≠ low := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨A, hA, rfl⟩
    have hsum : A.sum id ≤ 2 * K := c_pair_sum_le K hPairs hA
    have hK : 2 * K = 4 * N - 4 := by simp only [K]; omega
    intro heq
    simp only [low] at heq
    omega
  unfold reflR c_ivR
  ext x
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hbase, hnW⟩
    rw [hImg] at hbase
    rw [hW] at hnW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnW
    -- base = upper ∪ ((lower ∪ {low}) ∪ negs)
    rcases Finset.mem_union.mp hbase with hUp | hRest
    · rcases Finset.mem_Icc.mp hUp with ⟨h1, _h2⟩
      have hxt : x ≤ T + j - 2 := by
        by_contra hc
        have : x = T + j - 1 ∨ x = T + j := by omega
        rcases this with rfl | rfl <;> exact hnW (by simp)
      have hle : T - e ≤ T := by omega
      have hxu : x ≤ T + e + (2 * N - 2) := by
        rw [← htopU]; exact hxt
      exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_Icc.mpr ⟨le_trans hle h1, hxu⟩))
    · rcases Finset.mem_union.mp hRest with hLeft | hNeg
      · rcases Finset.mem_union.mp hLeft with hLI | hLow
        · rcases Finset.mem_Icc.mp hLI with ⟨h1, h2⟩
          exact Finset.mem_union.mpr (Or.inl
            (Finset.mem_Icc.mpr ⟨h1, le_trans h2 hub⟩))
        · have hx : x = low := Finset.mem_singleton.mp hLow
          subst hx
          exact absurd (by simp) hnW
      · exact Finset.mem_union.mpr (Or.inr hNeg)
  · intro hx
    constructor
    · rw [hImg]
      rcases Finset.mem_union.mp hx with hI | hNeg
      · rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
        by_cases hxt : x ≤ T - 1
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inl
              (Finset.mem_Icc.mpr ⟨h1, hxt⟩))))))
        · exact Finset.mem_union.mpr (Or.inl
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hNeg)))
    · rw [hW]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      intro hw
      rcases hw with rfl | rfl | rfl
      · rcases Finset.mem_union.mp hx with hI | hNeg
        · have := (Finset.mem_Icc.mp hI).1; omega
        · exact hnegs_ne_low low hNeg rfl
      · rcases Finset.mem_union.mp hx with hI | hNeg
        · have := (Finset.mem_Icc.mp hI).2; omega
        · have := hnegs_lt _ hNeg; omega
      · rcases Finset.mem_union.mp hx with hI | hNeg
        · have := (Finset.mem_Icc.mp hI).2; omega
        · have := hnegs_lt _ hNeg; omega

/-- The natural image of the shifted balanced set `T + Zσ` equals `c_ivR`. -/
lemma d_Zset_eq (T j e N : ℕ) (M : Finset (Finset ℕ))
    (hN1 : 1 ≤ N) (hje : j = e + 2 * N) (h2j : 2 * j + 1 ≤ T)
    (hPairs : ∀ A ∈ M, A.card = 2 ∧ A ⊆ Finset.Icc 1 (2 * N - 2))
    (hUnion : M.biUnion id = Finset.Icc 1 (2 * N - 2)) :
    ((Zsigma e M).image (fun z => (T : ℤ) + z)).image Int.toNat
      = c_ivR T e N M := by
  let K := 2 * N - 2
  unfold c_ivR
  ext n
  constructor
  · intro hn
    rcases Finset.mem_image.mp hn with ⟨w, hw, hwn⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    subst hwn
    rcases Finset.mem_union.mp hz with hzI | hzU
    · have hzI2 := Finset.mem_Icc.mp hzI
      have hpos : 0 ≤ (T : ℤ) + z := by omega
      have hc : (((T : ℤ) + z).toNat : ℤ) = (T : ℤ) + z :=
        Int.toNat_of_nonneg hpos
      have hlo : T - e ≤ ((T : ℤ) + z).toNat := by
        have h : ((T - e : ℕ) : ℤ) ≤ (((T : ℤ) + z).toNat : ℤ) := by
          rw [hc]; push_cast [Nat.cast_sub (by omega : e ≤ T)]; omega
        exact_mod_cast h
      have hhi : ((T : ℤ) + z).toNat ≤ T + e := by
        have h : (((T : ℤ) + z).toNat : ℤ) ≤ ((T + e : ℕ) : ℤ) := by
          rw [hc]; push_cast; omega
        exact_mod_cast h
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨hlo, by omega⟩))
    · rcases Finset.mem_biUnion.mp hzU with ⟨A, hA, hzT⟩
      rcases b_ztriple_cases e hzT with ⟨x, hx, rfl⟩ | hneg
      · have hxK := Finset.mem_Icc.mp ((hPairs A hA).2 hx)
        have hpos : 0 ≤ (T : ℤ) + ((e : ℤ) + (x : ℤ)) := by positivity
        have hc : ((((T : ℤ) + ((e : ℤ) + (x : ℤ))).toNat : ℕ) : ℤ)
            = (T : ℤ) + ((e : ℤ) + (x : ℤ)) := Int.toNat_of_nonneg hpos
        have heq : ((T : ℤ) + ((e : ℤ) + (x : ℤ))).toNat = T + e + x := by
          apply Nat.cast_injective (R := ℤ); rw [hc]; push_cast; ring
        rw [heq]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      · have hcs : ((A.sum id : ℕ) : ℤ) = A.sum (fun x : ℕ => (x : ℤ)) :=
          Nat.cast_sum A (fun x => x)
        have hsum : A.sum id ≤ 2 * K := c_pair_sum_le K hPairs hA
        have hqle : 2 * e + A.sum id ≤ T := by omega
        have hInt : (T : ℤ) + (-(2 * (e : ℤ) + A.sum (fun x : ℕ => (x : ℤ))))
            = ((T - (2 * e + A.sum id) : ℕ) : ℤ) := by
          rw [← hcs]; push_cast [Nat.cast_sub hqle]; ring
        have heq : ((T : ℤ) + z).toNat = T - (2 * e + A.sum id) := by
          have hz : z = -(2 * (e : ℤ) + A.sum (fun x : ℕ => (x : ℤ))) := hneg
          rw [hz, hInt]; exact Int.toNat_natCast _
        rw [heq]
        exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_image.mpr ⟨A, hA, rfl⟩))
  · intro hn
    rcases Finset.mem_union.mp hn with hI | hNeg
    · rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
      by_cases hne : n ≤ T + e
      · let z : ℤ := (n : ℤ) - T
        have hzI : z ∈ Finset.Icc (-(e : ℤ)) (e : ℤ) := by
          rw [Finset.mem_Icc]
          have h1' : ((T - e : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast h1
          have h2' : (n : ℤ) ≤ ((T + e : ℕ) : ℤ) := by exact_mod_cast hne
          push_cast [Nat.cast_sub (by omega : e ≤ T)] at h1'
          constructor <;> linarith
        have hw : (T : ℤ) + z = (n : ℤ) := by simp only [z]; ring
        exact Finset.mem_image.mpr ⟨(T : ℤ) + z,
          Finset.mem_image.mpr ⟨z, Finset.mem_union.mpr (Or.inl hzI), rfl⟩,
          by rw [hw]; exact Int.toNat_natCast n⟩
      · have hlo : T + e + 1 ≤ n := by omega
        let x := n - (T + e)
        have hx1 : 1 ≤ x := by simp only [x]; omega
        have hxK : x ≤ K := by simp only [x, K]; omega
        have hxI : x ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hx1, hxK⟩
        rw [← hUnion] at hxI
        rcases Finset.mem_biUnion.mp hxI with ⟨A, hA, hxA⟩
        let z : ℤ := (e : ℤ) + (x : ℤ)
        have hzT : z ∈ ztriple e A := by
          simp only [z, ztriple]
          exact Finset.mem_union.mpr (Or.inl
            (Finset.mem_image.mpr ⟨x, hxA, rfl⟩))
        have hzZ : z ∈ Zsigma e M :=
          Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨A, hA, hzT⟩))
        have hnEq : n = T + e + x := by simp only [x]; omega
        have hw : (T : ℤ) + z = (n : ℤ) := by
          simp only [z, hnEq]; push_cast; ring
        exact Finset.mem_image.mpr ⟨(T : ℤ) + z,
          Finset.mem_image.mpr ⟨z, hzZ, rfl⟩,
          by rw [hw]; exact Int.toNat_natCast n⟩
    · rcases Finset.mem_image.mp hNeg with ⟨A, hA, rfl⟩
      have hcs : ((A.sum id : ℕ) : ℤ) = A.sum (fun x : ℕ => (x : ℤ)) :=
        Nat.cast_sum A (fun x => x)
      let z : ℤ := -(2 * (e : ℤ) + A.sum (fun x : ℕ => (x : ℤ)))
      have hzT : z ∈ ztriple e A := by
        simp only [z, ztriple]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
      have hzZ : z ∈ Zsigma e M :=
        Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨A, hA, hzT⟩))
      have hsum : A.sum id ≤ 2 * K := c_pair_sum_le K hPairs hA
      have hqle : 2 * e + A.sum id ≤ T := by omega
      have hw : (T : ℤ) + z = ((T - (2 * e + A.sum id) : ℕ) : ℤ) := by
        simp only [z]; rw [← hcs]; push_cast [Nat.cast_sub hqle]; ring
      exact Finset.mem_image.mpr ⟨(T : ℤ) + z,
        Finset.mem_image.mpr ⟨z, hzZ, rfl⟩,
        by rw [hw]; exact Int.toNat_natCast _⟩


/-- Subcase (iv): no two elements of `D = [1,e] ∪ (P+Δ)` sum to `T`, hence
    the reflection filter keeps all of `D` and `F = D`. -/
lemma d_Fiv_eq (T P e N : ℕ) (M : Finset (Finset ℕ))
    (hN1 : 1 ≤ N) (hP : P = 2 * e + 2 * N + 1)
    (hKP : 2 * N - 2 ≤ P - 3) (hT3P : 3 * P ≤ T)
    (hcase : T = 3 * P ∨ 9 * P ≤ T)
    (hDeltaB : ∀ δ ∈ DeltaSet N M,
      |δ| ≤ ((2 * N - 2 : ℕ) : ℤ) ∧ (0 < δ → Even δ)) :
    reflF T (c_ivD P e N M) = c_ivD P e N M := by
  have hPe : (P : ℤ) = 2 * (e : ℤ) + 2 * (N : ℤ) + 1 := by exact_mod_cast hP
  have hKPe : ((2 * N - 2 : ℕ) : ℤ) ≤ (P : ℤ) - 3 := by
    have h3 : 3 ≤ P := by omega
    have h : ((2 * N - 2 : ℕ) : ℤ) ≤ ((P - 3 : ℕ) : ℤ) := by
      exact_mod_cast hKP
    rwa [Nat.cast_sub h3] at h
  -- Every delta-shifted point is positive and equals its Nat readback.
  have hDeltapos : ∀ δ ∈ DeltaSet N M, 0 < (P : ℤ) + δ := by
    intro δ hδ
    have hb := (hDeltaB δ hδ).1
    have h1 : -((2 * N - 2 : ℕ) : ℤ) ≤ δ := (abs_le.mp hb).1
    linarith
  -- Universal upper bound on D.
  have hDupper : ∀ x ∈ c_ivD P e N M, x ≤ 2 * P - 3 := by
    intro x hx
    simp only [c_ivD, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hx
    rcases hx with ⟨_, hxe⟩ | ⟨δ, hδ, rfl⟩
    · omega
    · have hpos := hDeltapos δ hδ
      have hb := (hDeltaB δ hδ).1
      have hδP : δ ≤ (P : ℤ) - 3 := by
        have := (abs_le.mp hb).2
        linarith [hKPe]
      have hcast : (((P : ℤ) + δ).toNat : ℤ) = (P : ℤ) + δ :=
        Int.toNat_of_nonneg (le_of_lt hpos)
      have hle : (P : ℤ) + δ ≤ (P : ℤ) + ((P : ℤ) - 3) := by gcongr
      have hz : (((P : ℤ) + δ).toNat : ℤ) ≤ ((2 * P - 3 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 3 ≤ 2 * P)]
        calc (((P : ℤ) + δ).toNat : ℤ)
            = (P : ℤ) + δ := hcast
          _ ≤ (P : ℤ) + ((P : ℤ) - 3) := hle
          _ = 2 * (P : ℤ) - 3 := by ring
      exact_mod_cast hz
  -- The key: no two elements of D sum to T.
  have hnosum : ∀ d ∈ c_ivD P e N M, ∀ d' ∈ c_ivD P e N M, d + d' ≠ T := by
    intro d hd d' hd' heq
    have hdp : d ∈ Finset.Icc 1 e ∨
        d ∈ (DeltaSet N M).image (fun δ => ((P : ℤ) + δ).toNat) := by
      simpa only [c_ivD, Finset.mem_union] using hd
    have hdp' : d' ∈ Finset.Icc 1 e ∨
        d' ∈ (DeltaSet N M).image (fun δ => ((P : ℤ) + δ).toNat) := by
      simpa only [c_ivD, Finset.mem_union] using hd'
    by_cases hsmall : d ∈ Finset.Icc 1 e ∨ d' ∈ Finset.Icc 1 e
    · have h1 : d ≤ 2 * P - 3 := hDupper d hd
      have h2 : d' ≤ 2 * P - 3 := hDupper d' hd'
      have heP : e < P := by omega
      rcases hsmall with hs | hs
      · have hde : d ≤ e := (Finset.mem_Icc.mp hs).2
        omega
      · have hde : d' ≤ e := (Finset.mem_Icc.mp hs).2
        omega
    · push_neg at hsmall
      have hdΔ : d ∈ (DeltaSet N M).image (fun δ => ((P : ℤ) + δ).toNat) :=
        hdp.resolve_left hsmall.1
      have hd'Δ : d' ∈ (DeltaSet N M).image (fun δ => ((P : ℤ) + δ).toNat) :=
        hdp'.resolve_left hsmall.2
      rcases Finset.mem_image.mp hdΔ with ⟨δ, hδ, rfl⟩
      rcases Finset.mem_image.mp hd'Δ with ⟨δ', hδ', rfl⟩
      have hp := hDeltapos δ hδ
      have hp' := hDeltapos δ' hδ'
      have hdcast : ((((P : ℤ) + δ).toNat : ℕ) : ℤ) = (P : ℤ) + δ :=
        Int.toNat_of_nonneg (le_of_lt hp)
      have hd'cast : ((((P : ℤ) + δ').toNat : ℕ) : ℤ) = (P : ℤ) + δ' :=
        Int.toNat_of_nonneg (le_of_lt hp')
      have hsum : (2 * (P : ℤ) + δ + δ' = (T : ℤ)) := by
        have : (((P : ℤ) + δ).toNat : ℤ) + (((P : ℤ) + δ').toNat : ℤ)
            = (T : ℤ) := by exact_mod_cast heq
        linarith [hdcast, hd'cast]
      have hδP : δ ≤ (P : ℤ) - 3 := by
        have := (abs_le.mp (hDeltaB δ hδ).1).2; linarith [hKPe]
      have hδ'P : δ' ≤ (P : ℤ) - 3 := by
        have := (abs_le.mp (hDeltaB δ' hδ').1).2; linarith [hKPe]
      rcases hcase with h3 | h9
      · -- T = 3P : δ + δ' = P; both ≥ 3 hence even, but P odd.
        have hT : (T : ℤ) = 3 * (P : ℤ) := by exact_mod_cast h3
        have heqP : δ + δ' = (P : ℤ) := by linarith
        have hδ3 : 3 ≤ δ := by linarith
        have hδ'3 : 3 ≤ δ' := by linarith
        have hEven : Even δ := (hDeltaB δ hδ).2 (by linarith)
        have hEven' : Even δ' := (hDeltaB δ' hδ').2 (by linarith)
        have hPodd : Odd (P : ℤ) := by
          have : Odd P := ⟨e + N, by omega⟩
          exact_mod_cast this
        have hEsum : Even (δ + δ') := hEven.add hEven'
        rw [heqP] at hEsum
        exact (Int.not_even_iff_odd.mpr hPodd) hEsum
      · -- T ≥ 9P : δ+δ' ≥ 7P but ≤ 2P-6.
        have hT : 9 * (P : ℤ) ≤ (T : ℤ) := by exact_mod_cast h9
        linarith
  ext d
  simp only [reflF, Finset.mem_filter]
  constructor
  · rintro ⟨hd, _⟩; exact hd
  · intro hd
    refine ⟨hd, ?_⟩
    intro hTd
    have hdu : d ≤ 2 * P - 3 := hDupper d hd
    have hdT : d < T := by omega
    have hsum : d + (T - d) = T := by omega
    exact hnosum d hd (T - d) hTd hsum

/-! ### Subcase (iv) assembly -/

lemma sub_iv (t T j P u e N : ℕ) (M : Finset (Finset ℕ))
    (B : Finset (Finset ℤ))
    (ht : 1 ≤ t) (hT : T = 3 ^ t) (hN1 : 1 ≤ N) (hNmod : N % 3 = 1)
    (hje : j = e + 2 * N) (hP : P = 2 * e + 2 * N + 1)
    (h2j : 2 * j + 1 ≤ T) (hj5 : 5 ≤ j) (he3 : e % 3 = 0)
    (hPpow : P = 3 ^ (u + 1)) (hT3P : 3 * P ≤ T)
    (hcase : T = 3 * P ∨ 9 * P ≤ T)
    {PE : Finset (Finset ℕ)} (hEg : IsGoodPartition (Finset.Icc 1 e) PE)
    (hcfg : IsInvConfig N M B) :
    ∃ Q : Finset (Finset ℕ),
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q := by
  rcases hcfg with ⟨hPairs, hDisjP, hUnion, hSumCard, _hMcard, _hDcard, hBal, hBounds⟩
  let K := 2 * N - 2
  have hKP : K ≤ P - 3 := by simp only [K]; omega
  have hP3 : 3 ≤ P := by omega
  have hT9 : 9 ≤ T := by omega
  have hposδ : ∀ δ ∈ DeltaSet N M, 1 ≤ (P : ℤ) + δ := by
    intro δ hδ
    have hb := (hBounds δ hδ).1
    have h1 : -((2 * N - 2 : ℕ) : ℤ) ≤ δ := (abs_le.mp hb).1
    have hKPe : ((2 * N - 2 : ℕ) : ℤ) ≤ (P : ℤ) - 3 := by
      have h : ((2 * N - 2 : ℕ) : ℤ) ≤ ((P - 3 : ℕ) : ℤ) := by exact_mod_cast hKP
      rwa [Nat.cast_sub hP3] at h
    linarith
  let DΔ : Finset ℕ := (DeltaSet N M).image (fun δ => ((P : ℤ) + δ).toNat)
  have hImEq : DΔ = ((DeltaSet N M).image (fun δ => (P : ℤ) + δ)).image Int.toNat := by
    simp only [DΔ, Finset.image_image]; rfl
  obtain ⟨PDP, hPD0⟩ := balanced_affine_nat hBal (u + 1) (T := P)
    (by exact_mod_cast hPpow) hposδ
  have hPD : IsGoodPartition DΔ PDP := by rw [hImEq]; exact hPD0
  have hKc : ((2 * N - 2 : ℕ) : ℤ) = 2 * (N : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]; push_cast; ring
  have hdisj : Disjoint (Finset.Icc 1 e) DΔ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxe : x ≤ e := (Finset.mem_Icc.mp hx1).2
    rcases Finset.mem_image.mp hx2 with ⟨δ, hδ, rfl⟩
    have hb := (hBounds δ hδ).1
    have h1 : -((2 * N - 2 : ℕ) : ℤ) ≤ δ := (abs_le.mp hb).1
    rw [hKc] at h1
    have hPeI : (P : ℤ) = 2 * (e : ℤ) + 2 * (N : ℤ) + 1 := by exact_mod_cast hP
    have hlowI : ((2 * e + 3 : ℕ) : ℤ) ≤ (P : ℤ) + δ := by
      rw [hPeI]; push_cast; linarith
    have hpos := hposδ δ hδ
    have hc : ((((P : ℤ) + δ).toNat : ℕ) : ℤ) = (P : ℤ) + δ :=
      Int.toNat_of_nonneg (by linarith)
    have hge : (2 * e + 3 : ℕ) ≤ ((P : ℤ) + δ).toNat := by
      have h : ((2 * e + 3 : ℕ) : ℤ) ≤ ((((P : ℤ) + δ).toNat : ℕ) : ℤ) := by
        rw [hc]; exact hlowI
      exact_mod_cast h
    omega
  have hDgood : IsGoodPartition (Finset.Icc 1 e ∪ DΔ) (PE ∪ PDP) :=
    good_partition_union hEg hPD hdisj
  have hFeq : reflF T (c_ivD P e N M) = c_ivD P e N M :=
    d_Fiv_eq T P e N M hN1 hP hKP hT3P hcase hBounds
  have hF : IsGoodPartition (reflF T (c_ivD P e N M)) (PE ∪ PDP) := by
    rw [hFeq]; exact hDgood
  have hDsub : c_ivD P e N M ⊆ Finset.Icc 1 (T - 1) := by
    intro x hx
    have hx' : x ∈ Finset.Icc 1 e ∨ x ∈ DΔ := by
      simpa only [c_ivD, DΔ, Finset.mem_union] using hx
    rcases hx' with h | h
    · have h1 := (Finset.mem_Icc.mp h).1
      have h2 := (Finset.mem_Icc.mp h).2
      have heT : e + 1 ≤ T := by omega
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    · rcases Finset.mem_image.mp h with ⟨δ, hδ, rfl⟩
      have hpos := hposδ δ hδ
      have hc : ((((P : ℤ) + δ).toNat : ℕ) : ℤ) = (P : ℤ) + δ :=
        Int.toNat_of_nonneg (by linarith)
      have hKPe : ((2 * N - 2 : ℕ) : ℤ) ≤ (P : ℤ) - 3 := by
        have h : ((2 * N - 2 : ℕ) : ℤ) ≤ ((P - 3 : ℕ) : ℤ) := by exact_mod_cast hKP
        rwa [Nat.cast_sub hP3] at h
      have hb := (hBounds δ hδ).1
      have hlo : 1 ≤ ((P : ℤ) + δ).toNat := by
        have : (1 : ℤ) ≤ (((P : ℤ) + δ).toNat : ℤ) := by rw [hc]; linarith
        exact_mod_cast this
      have hδP : δ ≤ (P : ℤ) - 3 := by
        have := (abs_le.mp hb).2; linarith [hKPe]
      have hz1 : ((P : ℤ) + δ).toNat ≤ 2 * P - 3 := by
        have h : ((((P : ℤ) + δ).toNat : ℕ) : ℤ) ≤ ((2 * P - 3 : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega : 3 ≤ 2 * P), hc]
          calc (P : ℤ) + δ
              ≤ (P : ℤ) + ((P : ℤ) - 3) := by gcongr
            _ = 2 * (P : ℤ) - 3 := by ring
        exact_mod_cast h
      have hz2 : 2 * P - 3 ≤ T - 1 := by omega
      have hhi : ((P : ℤ) + δ).toNat ≤ T - 1 := le_trans hz1 hz2
      exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  have h2jm1 : 2 * j - 1 ∈ c_ivD P e N M := by
    have hKmem : ((2 * N - 2 : ℕ) : ℤ) ∈ DeltaSet N M := by
      unfold DeltaSet
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr rfl))
    have hNat : P + (2 * N - 2) = 2 * j - 1 := by omega
    have hval : ((P : ℤ) + ((2 * N - 2 : ℕ) : ℤ)).toNat = 2 * j - 1 := by
      have hInt : (P : ℤ) + ((2 * N - 2 : ℕ) : ℤ) = ((2 * j - 1 : ℕ) : ℤ) := by
        exact_mod_cast hNat
      rw [hInt]; exact Int.toNat_natCast _
    unfold c_ivD
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨((2 * N - 2 : ℕ) : ℤ), hKmem, hval⟩))
  have hWsub : Wn T j ⊆
      Finset.Icc (T + 1) (T + j) ∪
        (c_ivD P e N M).image (fun d => T - d) := by
    intro y hy
    have hW : Wn T j = {T - 2 * j + 1, T + j - 1, T + j} := by unfold Wn; rfl
    rw [hW] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · have hsub : T - (2 * j - 1) = T - 2 * j + 1 := by omega
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨2 * j - 1, h2jm1, hsub⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hInj : Set.InjOn (fun A : Finset ℕ => A.sum id)
      (M : Set (Finset ℕ)) := Finset.injOn_of_card_image_eq hSumCard
  have hBe := balanced_partition_BalOne (L := e) (by omega)
  have hPosPair : ∀ A ∈ M, 0 < 2 * e + A.sum id ∧ 2 * e + A.sum id + 1 ≤ T := by
    intro A hA
    have hsum := c_pair_sum_le K hPairs hA
    have hspos : 0 < A.sum id :=
      Finset.sum_pos (fun x hx => (Finset.mem_Icc.mp ((hPairs A hA).2 hx)).1)
        (Finset.card_pos.mp (by rw [(hPairs A hA).1]; norm_num))
    exact ⟨by omega, by omega⟩
  have hZbal := b_zsigma_balanced e M
    (fun A hA => (hPairs A hA).1)
    (fun A hA x hx => (Finset.mem_Icc.mp ((hPairs A hA).2 hx)).1)
    hDisjP hInj hBe
  have hposZ : ∀ z ∈ Zsigma e M, 1 ≤ (T : ℤ) + z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzI | hzU
    · have := Finset.mem_Icc.mp hzI; omega
    · rcases Finset.mem_biUnion.mp hzU with ⟨A, hA, hzT⟩
      rcases b_ztriple_cases e hzT with ⟨x, hx, rfl⟩ | rfl
      · have hx1 := (Finset.mem_Icc.mp ((hPairs A hA).2 hx)).1
        omega
      · have hpp := hPosPair A hA
        have hcs : ((A.sum id : ℕ) : ℤ) = A.sum (fun y : ℕ => (y : ℤ)) :=
          Nat.cast_sum A (fun y => y)
        omega
  obtain ⟨PR, hPR0⟩ := balanced_affine_nat hZbal t (T := T)
    (by exact_mod_cast hT) hposZ
  have hZeq := d_Zset_eq T j e N M hN1 hje h2j hPairs hUnion
  have hReq := c_reflR_iv T j P e N M hN1 hje hP h2j hj5 hPairs
  have hR : IsGoodPartition (reflR T j (c_ivD P e N M) (Wn T j)) PR := by
    rw [hReq, ← hZeq]; exact hPR0
  have hEsym : (reflE T (c_ivD P e N M)).image (fun x => T - x)
      = reflE T (c_ivD P e N M) :=
    (lemma1_reflection t j hT (by omega) hDsub hWsub).2.2.2.2
  have hEsub : reflE T (c_ivD P e N M) ⊆ Finset.Icc 1 (T - 1) := by
    intro x hx; exact (Finset.mem_filter.mp hx).1
  have hE : IsGoodPartition (reflE T (c_ivD P e N M))
      (((reflE T (c_ivD P e N M)).filter (fun x => x < T - x)).image
        (fun x => ({x, T - x} : Finset ℕ))) :=
    lemma1_symmetric (q := t) (Q := T) hT
      (by rw [hT]; exact pow_three_odd t) hEsub hEsym
  exact ⟨_, reflection_good (t := t) (j := j) (T := T)
    (D := c_ivD P e N M) (W := Wn T j) hT (by omega) hDsub hWsub hE hF hR⟩

/-- The `H`-statement of Lemma 5: for every admissible triple with `n = T + j`
    there is a good partition of `[1,n] \ Wn T j`. -/
def Hpart (n : ℕ) : Prop :=
  ∀ t T j : ℕ, T = 3 ^ t → n = T + j → j % 3 = 2 → 2 ≤ j → 2 * j + 1 ≤ T →
    ∃ P : Finset (Finset ℕ),
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) P

/-- `3 * j ≠ 3 ^ t` when `j % 3 = 2`. -/
lemma h_three_mul_ne (t j : ℕ) (hj2 : j % 3 = 2) : 3 * j ≠ 3 ^ t := by
  intro h
  rcases Nat.eq_zero_or_pos t with h0 | ht
  · subst h0; rw [pow_zero] at h; omega
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [pow_succ] at h
    have h3 : 3 * j = 3 * 3 ^ t' := by rw [h]; ring
    have hj : j = 3 ^ t' := by omega
    rw [hj] at hj2
    rcases t' with _ | k
    · norm_num at hj2
    · rw [pow_succ] at hj2
      omega

/-- `j % 3 = 2` and `3 ≤ j` force `j ≥ 5`. -/
lemma h_j_ge_five (j : ℕ) (hj2 : j % 3 = 2) (h : 3 ≤ j) : 5 ≤ j := by
  have := Nat.mod_add_div j 3
  omega

/-- `3 ^ t` with `t ≥ 2` is at least `9`. -/
lemma h_pow3_ge_nine (t : ℕ) (ht : 2 ≤ t) : 9 ≤ 3 ^ t := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
  have h : 3 ^ (t' + 2) = 9 * 3 ^ t' := by rw [pow_add]; ring
  have hpos : 0 < 3 ^ t' := pow_pos (by norm_num) t'
  rw [h]
  omega

/-- `2n ≠ 3T` when `T = 3^t`: `2n` is even while `3T = 3^(t+1)` is odd. -/
lemma h_two_mul_ne_three_mul (t T n : ℕ) (hT : T = 3 ^ t) : 2 * n ≠ 3 * T := by
  intro h
  have hodd : Odd (3 * T) := by
    have h3 : 3 * T = 3 ^ (t + 1) := by rw [hT, pow_succ]; ring
    rw [h3]; exact pow_three_odd (t + 1)
  have hev : Even (2 * n) := ⟨n, by ring⟩
  rw [h] at hev
  exact Nat.not_odd_iff_even.mpr hev hodd

/-- Step 1 of Lemma 5: `H(n)` holds, given the induction hypothesis for all
    smaller numbers. -/
lemma lemma5_step1 (n : ℕ)
    (ihn : ∀ m < n, (∃ P : Finset (Finset ℕ), IsGoodPartition (Finset.Icc 1 m) P) ∧ Hpart m) :
    Hpart n := by
  intro t T j hT hn hj2 hj2le h2j
  subst hn
  cases t with
  | zero =>
    rw [pow_zero] at hT
    omega
  | succ t' =>
    -- `T = 3^(t'+1) ≥ 2j+1 ≥ 5`, so `t' ≥ 1`.
    have ht1' : 1 ≤ t' := by
      by_contra h
      have h0 : t' = 0 := by omega
      subst h0
      rw [pow_one] at hT
      omega
    rcases b_j_two_or_ge5 j hj2 hj2le with h2 | hj5
    · -- Subcase (i): j = 2
      subst h2
      have hT9 : 9 ≤ T := by
        rw [hT]
        exact h_pow3_ge_nine (t' + 1) (by omega)
      exact lemma5_sub_i (t' + 1) T hT hT9
    · -- j ≥ 5
      obtain ⟨u, hu, hlt⟩ := exists_pow3_interval j (by omega)
      have hu1 : 1 ≤ u := by
        by_contra h
        have h0 : u = 0 := by omega
        subst h0
        rw [pow_one] at hlt
        omega
      let P := 3 ^ (u + 1)
      have hP3U : P = 3 * 3 ^ u := by simp only [P]; rw [pow_succ]; ring
      have hjn : j < T + j := by omega
      obtain ⟨-, hIHj⟩ := ihn j hjn
      have hTu : T = 3 * 3 ^ t' := by rw [hT, pow_succ]; ring
      rcases lt_trichotomy T (3 * j) with hcase | heq | hcase
      · -- Subcase (ii): 3j > T
        have hu_t' : u = t' := by
          apply b_pow3_interval_unique hu hlt
          · omega
          · omega
        subst u
        have hr2 : T - 2 * j + 1 ≤ j - 2 := by
          have hmodT : T % 3 = 0 := by rw [hTu]; omega
          omega
        have hmodU : 3 ^ t' % 3 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, t' = k + 1 := ⟨t' - 1, by omega⟩
          rw [hk, pow_succ]; omega
        have hj'2 : 2 ≤ j - 3 ^ t' := by omega
        have hj'mod : (j - 3 ^ t') % 3 = 2 := by omega
        have h2j' : 2 * (j - 3 ^ t') + 1 ≤ 3 ^ t' := by omega
        have hjeq : j = 3 ^ t' + (j - 3 ^ t') := by omega
        obtain ⟨PF, hPF⟩ := hIHj t' (3 ^ t') (j - 3 ^ t') rfl hjeq hj'mod hj'2 h2j'
        have hPF' : IsGoodPartition (Finset.Icc 1 j \ Wn (3 ^ t') (j - 3 ^ t')) PF := by
          rw [← hjeq] at hPF
          exact hPF
        have hsmall : IsGoodPartition (Finset.Icc 1 (j - 2) \ {T - 2 * j + 1}) PF := by
          have hshape := Hj_shape (3 ^ t') (j - 3 ^ t') j
            (3 ^ t' - 2 * (j - 3 ^ t') + 1) hjeq rfl hj'2 h2j'
          have hval : 3 ^ t' - 2 * (j - 3 ^ t') + 1 = T - 2 * j + 1 := by omega
          rw [hval] at hshape
          rw [← hshape]
          exact hPF'
        exact sub_ii (t' + 1) j T (by omega) hT hj5 hj2 h2j hr2 hsmall
      · -- 3j = T impossible
        exact absurd (heq.symm.trans hT) (h_three_mul_ne (t' + 1) j hj2)
      · -- Subcase (iii)/(iv): 3j < T
        have hT3P : 3 * P ≤ T := by
          have hltTP : P < T := by omega
          have hlt' : 3 ^ (u + 1) < 3 ^ (t' + 1) := by rw [← hT]; exact hltTP
          have hres := b_pow3_lt_next_le hlt'
          simp only [P, hT] at hres ⊢
          exact hres
        by_cases hmid : 2 * j + 1 ≤ P
        · -- Subcase (iii)
          have hmodU : 3 ^ u % 3 = 0 := by
            obtain ⟨k, hk⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
            rw [hk, pow_succ]; omega
          have hj'2 : 2 ≤ j - 3 ^ u := by omega
          have hj'mod : (j - 3 ^ u) % 3 = 2 := by omega
          have h2j' : 2 * (j - 3 ^ u) + 1 ≤ 3 ^ u := by
            have : P = 3 * 3 ^ u := hP3U
            omega
          have hjeq : j = 3 ^ u + (j - 3 ^ u) := by omega
          obtain ⟨PF, hPF⟩ := hIHj u (3 ^ u) (j - 3 ^ u) rfl hjeq hj'mod hj'2 h2j'
          have hPF' : IsGoodPartition (Finset.Icc 1 j \ Wn (3 ^ u) (j - 3 ^ u)) PF := by
            rw [← hjeq] at hPF
            exact hPF
          have hsmall : IsGoodPartition (Finset.Icc 1 (j - 2) \ {P - 2 * j + 1}) PF := by
            have hshape := Hj_shape (3 ^ u) (j - 3 ^ u) j
              (3 ^ u - 2 * (j - 3 ^ u) + 1) hjeq rfl hj'2 h2j'
            have hval : 3 ^ u - 2 * (j - 3 ^ u) + 1 = P - 2 * j + 1 := by
              simp only [hP3U]; omega
            rw [hval] at hshape
            rw [← hshape]
            exact hPF'
          exact sub_iii (t' + 1) j T (3 ^ u) P u (P - 2 * j + 1) (by omega) hT hj5 hj2 h2j
            rfl hmid hT3P hP3U (by omega) rfl hsmall
        · -- Subcase (iv)
          push_neg at hmid
          have hP6 : P % 6 = 3 := by simp only [P]; exact three_pow_succ_mod_six u
          let c := (P - 1) / 2
          let N := j - c
          let e := P - 1 - j
          have hPc : P = 2 * c + 1 := by simp only [c]; omega
          have hcj : c < j := by simp only [c]; omega
          have hc3 : c % 3 = 1 := by
            obtain ⟨k, hk⟩ : ∃ k, P = 6 * k + 3 := ⟨P / 6, by omega⟩
            have hck : c = 3 * k + 1 := by simp only [c]; rw [hk]; omega
            rw [hck]; omega
          have hN1 : 1 ≤ N := by simp only [N]; omega
          have hNmod : N % 3 = 1 := by simp only [N]; omega
          have he3 : e % 3 = 0 := by
            have hP3 : P % 3 = 0 := by omega
            simp only [e]; omega
          have hje : j = e + 2 * N := by simp only [e, N, c]; omega
          have hPe : P = 2 * e + 2 * N + 1 := by simp only [e, N, c]; omega
          have hen : e < T + j := by simp only [e]; omega
          obtain ⟨PE, hPE⟩ := (ihn e hen).1
          obtain ⟨M, B, hcfg⟩ := b_config_exists N hN1 hNmod
          have hcase' : T = 3 * P ∨ 9 * P ≤ T := by
            have hPP : P = 3 ^ (u + 1) := rfl
            have hle : u + 1 ≤ t' + 1 := by
              by_contra hlt'
              push_neg at hlt'
              have h1 : 3 ^ (t' + 1) ≤ 3 ^ u :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              have h2 : 3 ^ u < P := by
                rw [hPP]
                exact Nat.pow_lt_pow_right (by norm_num) (by omega)
              omega
            have hk : 3 ^ (t' + 1) = P * 3 ^ (t' + 1 - (u + 1)) := by
              rw [hPP, ← pow_add]
              congr 1
              omega
            rw [← hT] at hk
            rcases hk' : (t' + 1 - (u + 1)) with _ | _ | k'
            · rw [hk'] at hk; simp at hk; omega
            · left; rw [hk, hk']; ring
            · right
              rw [hk, hk']
              have h2 : 3 ^ (k' + 1 + 1) = 9 * 3 ^ k' := by rw [pow_add]; ring
              rw [h2]
              have hpos : 0 < 3 ^ k' := pow_pos (by norm_num) k'
              have hPpos : 0 < P := by omega
              nlinarith
          exact sub_iv (t' + 1) T j P u e N M B (by omega) hT hN1 hNmod hje hPe h2j hj5 he3
            rfl hT3P hcase' hPE hcfg


/-! ## Step 2 and the assembly -/

/-- `Hpart n` is vacuous for `n < 3`. -/
lemma Hpart_vacuous {n : ℕ} (hn : n < 3) : Hpart n := by
  intro t T j hT hTeq hj2 hj2le h2j
  subst hTeq
  rcases t with _ | t'
  · rw [pow_zero] at hT
    subst hT
    omega
  · have h3 : 3 ≤ 3 ^ (t' + 1) := by
      have h1 : 3 ^ 1 ≤ 3 ^ (t' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using h1
    omega

/-- `[1, n]` is the union of a base and a centered block when `2n ≥ 3T+1`. -/
lemma step2_symmetric (t T n : ℕ) (hT : T = 3 ^ t) (hn : T ≤ n)
    (hnT : n < 3 * T) (h2n : 3 * T + 1 ≤ 2 * n) :
    ∃ Q : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc (3 * T - n) n) Q := by
  let a := 3 * T - 1 - n
  have haQ : 2 * a ≤ 3 * T - 2 := by simp only [a]; omega
  have hQ : 3 * T = 3 ^ (t + 1) := by rw [hT, pow_succ]; ring
  have ha1 : a + 1 = 3 * T - n := by simp only [a]; omega
  have hXsub : Finset.Icc (a + 1) (3 * T - 1 - a) ⊆ Finset.Icc 1 (3 * T - 1) := by
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  have hXsym : (Finset.Icc (a + 1) (3 * T - 1 - a)).image (fun x => 3 * T - x)
      = Finset.Icc (a + 1) (3 * T - 1 - a) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      omega
    · intro ⟨h1, h2⟩
      exact ⟨3 * T - x, ⟨by omega, by omega⟩, by omega⟩
  have hmid := lemma1_symmetric (q := t + 1) (Q := 3 * T) hQ
    (by rw [hQ]; exact pow_three_odd (t + 1)) hXsub hXsym
  have heq : Finset.Icc (a + 1) (3 * T - 1 - a) = Finset.Icc (3 * T - n) n := by
    rw [ha1]
    congr 2
    simp only [a]
    omega
  exact ⟨_, by rw [← heq]; exact hmid⟩

/-- Lemma 5 (self-contained existence theorem and `H(n)`), by strong induction. -/
theorem lemma5_all (n : ℕ) :
    (∃ P : Finset (Finset ℕ), IsGoodPartition (Finset.Icc 1 n) P) ∧ Hpart n := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    rcases Nat.lt_or_ge n 3 with hsmall | hbig
    · -- bases n = 0, 1, 2
      interval_cases n
      · exact ⟨⟨∅, good_base_zero⟩, Hpart_vacuous (by omega)⟩
      · exact ⟨⟨{{1}}, good_base_one⟩, Hpart_vacuous (by omega)⟩
      · exact ⟨⟨{{1, 2}}, good_base_two⟩, Hpart_vacuous (by omega)⟩
    · -- n ≥ 3
      obtain ⟨t, ht1, ht2⟩ := exists_pow3_interval n (by omega)
      let T := 3 ^ t
      have hT : T = 3 ^ t := rfl
      have hTn : T ≤ n := ht1
      have hnT : n < 3 * T := by
        have h3 : 3 * T = 3 ^ (t + 1) := by rw [hT, pow_succ]; ring
        rw [h3]; exact ht2
      have htpos : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0
          simp only [T, pow_zero] at hTn
          omega
        · exact h0
      have h3Todd : Odd (3 * T) := by
        have : 3 * T = 3 ^ (t + 1) := by rw [hT, pow_succ]; ring
        rw [this]; exact pow_three_odd (t + 1)
      have hH : Hpart n := lemma5_step1 n ihn
      by_cases hTcase : n = T
      · -- case 1: n = T
        subst hTcase
        have hIH := (ihn (T - 1) (by omega)).1
        have hgT : GoodPart ({T} : Finset ℕ) := by
          rw [hT]; exact good_singleton_pow3 t
        have hunion : Finset.Icc 1 T = Finset.Icc 1 (T - 1) ∪ {T} := by
          ext x
          simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
          omega
        have hdisj : Disjoint (Finset.Icc 1 (T - 1)) ({T} : Finset ℕ) := by
          rw [Finset.disjoint_left]
          intro x hx hxT
          simp only [Finset.mem_Icc] at hx
          simp only [Finset.mem_singleton] at hxT
          omega
        obtain ⟨P, hP⟩ := hIH
        refine ⟨⟨P ∪ {{T}}, ?_⟩, hH⟩
        rw [hunion]
        exact good_partition_union hP (good_partition_single hgT) hdisj
      · by_cases h2n : 3 * T + 1 ≤ 2 * n
        · -- case 2: symmetric middle block
          obtain ⟨Q, hQ⟩ := step2_symmetric t T n hT hTn hnT h2n
          obtain ⟨P, hP⟩ := (ihn (3 * T - 1 - n) (by omega)).1
          have hunion : Finset.Icc 1 n
              = Finset.Icc 1 (3 * T - 1 - n) ∪ Finset.Icc (3 * T - n) n := by
            ext x
            simp only [Finset.mem_union, Finset.mem_Icc]
            omega
          have hdisj : Disjoint (Finset.Icc 1 (3 * T - 1 - n))
              (Finset.Icc (3 * T - n) n) := by
            rw [Finset.disjoint_left]
            intro x hx hy
            simp only [Finset.mem_Icc] at hx hy
            omega
          refine ⟨⟨P ∪ Q, ?_⟩, hH⟩
          rw [hunion]
          exact good_partition_union hP hQ hdisj
        · -- cases 3 and 4: T < n and 2n ≤ 3T - 1
          push_neg at h2n
          have hTn' : T < n := by omega
          have h2nlt : 2 * n + 1 ≤ 3 * T := by
            have hle : 2 * n ≤ 3 * T := by omega
            have hne : 2 * n ≠ 3 * T := h_two_mul_ne_three_mul t T n hT
            omega
          by_cases hjmod : (n - T) % 3 = 2
          · -- case 4: H(n) + Wn
            have hj2 : 2 ≤ n - T := by
              have := Nat.mod_add_div (n - T) 3
              omega
            have h2j : 2 * (n - T) + 1 ≤ T := by omega
            have hWg : GoodPart (Wn T (n - T)) :=
              Wn_good T (n - T) t htpos hT hjmod hj2 h2j
            obtain ⟨P, hP⟩ := hH t T (n - T) rfl (by omega) hjmod hj2 h2j
            have hTeq : T + (n - T) = n := by omega
            have hunion : Finset.Icc 1 n
                = ((Finset.Icc 1 (T + (n - T))) \ Wn T (n - T)) ∪ Wn T (n - T) := by
              ext x
              simp only [Finset.mem_union, Finset.mem_sdiff]
              constructor
              · intro hx
                by_cases hW : x ∈ Wn T (n - T)
                · exact Or.inr hW
                · exact Or.inl ⟨by rwa [hTeq], hW⟩
              · rintro (⟨hx, -⟩ | hW)
                · rwa [hTeq] at hx
                · have hsub := Wn_admissible T (n - T) t htpos hT hjmod hj2 h2j
                  have hmem := hsub.2.2.1 hW
                  rwa [hTeq] at hmem
            have hdisj : Disjoint ((Finset.Icc 1 (T + (n - T))) \ Wn T (n - T))
                (Wn T (n - T)) := by
              rw [Finset.disjoint_left]
              intro x hx hy
              simp only [Finset.mem_sdiff] at hx
              exact hx.2 hy
            refine ⟨⟨P ∪ {Wn T (n - T)}, ?_⟩, hH⟩
            rw [hunion]
            exact good_partition_union hP (good_partition_single hWg) hdisj
          · -- case 3: centered block
            have hjLT : n - T < T := by omega
            obtain ⟨Q, hQ⟩ := centered_good t T (n - T) hT hjmod hjLT
            have hm : T - (n - T) - 1 < n := by omega
            obtain ⟨P, hP⟩ := (ihn (T - (n - T) - 1) hm).1
            have hunion : Finset.Icc 1 n
                = Finset.Icc 1 (T - (n - T) - 1)
                  ∪ Finset.Icc (T - (n - T)) (T + (n - T)) := by
              ext x
              simp only [Finset.mem_union, Finset.mem_Icc]
              omega
            have hdisj : Disjoint (Finset.Icc 1 (T - (n - T) - 1))
                (Finset.Icc (T - (n - T)) (T + (n - T))) := by
              rw [Finset.disjoint_left]
              intro x hx hy
              simp only [Finset.mem_Icc] at hx hy
              omega
            refine ⟨⟨P ∪ Q, ?_⟩, hH⟩
            rw [hunion]
            exact good_partition_union hP hQ hdisj




/-! ## Theorem 2: reusable infrastructure -/

/-- Three distinct balanced partitions of `[-L, L]` for `L ≥ 7`, `L % 3 ≠ 2`. -/
lemma three_balanced_partitions {L : ℕ} (hL : 7 ≤ L) (hmod : L % 3 ≠ 2) :
    ∃ B1 B2 B3 : Finset (Finset ℤ),
      IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B1 ∧
      IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B2 ∧
      IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B3 ∧
      B1 ≠ B2 ∧ B1 ≠ B3 ∧ B2 ≠ B3 := by
  have h3 : 3 ≤ b L := b_ge_three hL hmod
  unfold b at h3
  have hmem : ∀ B ∈ balancedPartitions L,
      IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B := by
    intro B hB
    classical
    simp only [balancedPartitions, Finset.mem_filter] at hB
    exact hB.2
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b', c, hab, hac, hbc, hTabc⟩ := Finset.card_eq_three.mp hTcard
  have ha : a ∈ T := by rw [hTabc]; simp
  have hb : b' ∈ T := by rw [hTabc]; simp
  have hc : c ∈ T := by rw [hTabc]; simp
  exact ⟨a, b', c, hmem a (hTsub ha), hmem b' (hTsub hb), hmem c (hTsub hc),
    hab, hac, hbc⟩

/-- The explicit affine lift of a family of integer blocks into natural blocks. -/
def zlift (T : ℕ) (Bs : Finset (Finset ℤ)) : Finset (Finset ℕ) :=
  Bs.image (fun A => (A.image (fun z => (T : ℤ) + z)).image Int.toNat)

/-- A block of a balanced partition of `[-L,L]`, shifted by `T` and mapped to `ℕ`,
    can be undoing that map exactly (for `L < T`).  This is the block-level
    inverse of `zlift`. -/
lemma zlift_block_back {L T : ℕ} (hLT : L < T) {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ)) :
    (((A.image (fun z => (T : ℤ) + z)).image Int.toNat).image
      (fun n : ℕ => (n : ℤ) - (T : ℤ))) = A := by
  have hcomp : ∀ z ∈ A,
      ((((T : ℤ) + z).toNat : ℤ) - (T : ℤ)) = z := by
    intro z hz
    have hzI := hA hz
    rw [Finset.mem_Icc] at hzI
    have hL : (L : ℤ) < (T : ℤ) := by exact_mod_cast hLT
    have hzpos : 0 ≤ (T : ℤ) + z := by linarith [hzI.2]
    have hto : (((T : ℤ) + z).toNat : ℤ) = (T : ℤ) + z := Int.toNat_of_nonneg hzpos
    linarith
  rw [Finset.image_image, Finset.image_image]
  calc A.image (fun z => ((((T : ℤ) + z).toNat : ℤ)) - (T : ℤ))
      = A.image (fun z => z) := by
        apply Finset.image_congr
        intro z hz
        exact hcomp z hz
    _ = A := by simp

/-- `zlift` is injective on balanced partitions of `[-L, L]`. -/
lemma zlift_inj {L T : ℕ} (hLT : L < T)
    {B1 B2 : Finset (Finset ℤ)}
    (h1 : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B1)
    (h2 : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) B2)
    (heq : zlift T B1 = zlift T B2) : B1 = B2 := by
  have hback : ∀ Bs, IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) Bs →
      (zlift T Bs).image (fun A => A.image (fun n : ℕ => (n : ℤ) - (T : ℤ))) = Bs := by
    intro Bs hBs
    have hcongr : ∀ A ∈ Bs,
        ((A.image (fun z => (T : ℤ) + z)).image Int.toNat).image
          (fun n : ℕ => (n : ℤ) - (T : ℤ)) = A := by
      intro A hA
      exact zlift_block_back hLT (balanced_part_subset hBs hA)
    calc (zlift T Bs).image (fun A => A.image (fun n : ℕ => (n : ℤ) - (T : ℤ)))
        = Bs.image ((fun A => A.image (fun n : ℕ => (n : ℤ) - (T : ℤ))) ∘
            fun A => (A.image (fun z => (T : ℤ) + z)).image Int.toNat) := by
          rw [zlift, Finset.image_image]
      _ = Bs.image id := by
          apply Finset.image_congr
          intro A hA
          exact hcongr A hA
      _ = Bs := by simp
  calc B1 = (zlift T B1).image (fun A => A.image (fun n : ℕ => (n : ℤ) - (T : ℤ))) :=
        (hback B1 h1).symm
    _ = (zlift T B2).image (fun A => A.image (fun n : ℕ => (n : ℤ) - (T : ℤ))) := by rw [heq]
    _ = B2 := hback B2 h2

/-- Explicit affine lift: a balanced partition of `[-L, L]` gives a good partition
    of the centered block `[T-L, T+L]` when `L < T` and `T = 3^t`. -/
lemma zlift_good (t T L : ℕ) (hT : T = 3 ^ t) (hLT : L < T)
    {Bs : Finset (Finset ℤ)}
    (hB : IsBalancedPartition (Finset.Icc (-(L : ℤ)) (L : ℤ)) Bs) :
    IsGoodPartition (Finset.Icc (T - L) (T + L)) (zlift T Bs) := by
  have hTz : (T : ℤ) = (3 : ℤ) ^ t := by exact_mod_cast hT
  have hs : (1 : ℤ) ≠ 0 := by norm_num
  have haff := lemma1_affine (q := t) (s := 1) hB hs
  simp only [one_mul] at haff
  have hset : (Finset.Icc (-(L : ℤ)) (L : ℤ)).image (fun z => (3 : ℤ) ^ t + z)
      = (Finset.Icc (-(L : ℤ)) (L : ℤ)).image (fun z => (T : ℤ) + z) := by
    rw [hTz]
  rw [hset] at haff
  have hpos : ∀ w ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ)).image (fun z => (T : ℤ) + z),
      0 < w := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rw [Finset.mem_Icc] at hz
    have h : (L : ℤ) < (T : ℤ) := by exact_mod_cast hLT
    linarith [hz.2]
  have hnat := goodZ_to_nat haff hpos
  have hset2 : ((Finset.Icc (-(L : ℤ)) (L : ℤ)).image (fun z => (T : ℤ) + z)).image Int.toNat
      = Finset.Icc (T - L) (T + L) := centered_set T L (le_of_lt hLT)
  rw [hset2] at hnat
  have hfam : zlift T Bs
      = (Bs.image (fun A => A.image (fun z => (3 : ℤ) ^ t + z))).image
          (fun A => A.image Int.toNat) := by
    simp only [zlift, hTz, Finset.image_image, Function.comp_def]
  rw [hfam]
  exact hnat

/-- Three distinct good partitions of the centered block `[T-L, T+L]`, for
    `L ≥ 7`, `L % 3 ≠ 2`, `L < T`, `T = 3^t`. -/
lemma centered_three (t T L : ℕ) (hT : T = 3 ^ t) (hL7 : 7 ≤ L)
    (hmod : L % 3 ≠ 2) (hLT : L < T) :
    ∃ Q1 Q2 Q3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc (T - L) (T + L)) Q1 ∧
      IsGoodPartition (Finset.Icc (T - L) (T + L)) Q2 ∧
      IsGoodPartition (Finset.Icc (T - L) (T + L)) Q3 ∧
      Q1 ≠ Q2 ∧ Q1 ≠ Q3 ∧ Q2 ≠ Q3 := by
  obtain ⟨B1, B2, B3, hB1, hB2, hB3, h12, h13, h23⟩ :=
    three_balanced_partitions hL7 hmod
  refine ⟨zlift T B1, zlift T B2, zlift T B3, zlift_good t T L hT hLT hB1,
    zlift_good t T L hT hLT hB2, zlift_good t T L hT hLT hB3, ?_, ?_, ?_⟩
  · intro h; exact h12 (zlift_inj hLT hB1 hB2 h)
  · intro h; exact h13 (zlift_inj hLT hB1 hB3 h)
  · intro h; exact h23 (zlift_inj hLT hB2 hB3 h)




/-! ## Theorem 2, Regime 1: tail pairs -/

/-- The tail-pair family of sum `Q` covering `[a+1, Q-1-a]`. -/
def Tail (a Q : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc (a + 1) (Q - 1 - a)).filter (fun k => k < Q - k)).image
    (fun k => ({k, Q - k} : Finset ℕ))

/-- `Tail a Q` is a good partition of `[a+1, Q-1-a]` when `Q = 3^q` is odd and
    `2a ≤ Q - 3` (so the block is nonempty and symmetric). -/
lemma Tail_good (a Q q : ℕ) (hQ : Q = 3 ^ q) (hQodd : Odd Q) (ha : 2 * a ≤ Q - 3) :
    IsGoodPartition (Finset.Icc (a + 1) (Q - 1 - a)) (Tail a Q) := by
  have hQpos : 1 ≤ Q := by
    have : 0 < 3 ^ q := pow_pos (by norm_num) q
    omega
  have hXsub : Finset.Icc (a + 1) (Q - 1 - a) ⊆ Finset.Icc 1 (Q - 1) := by
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    constructor
    · omega
    · omega
  have hXsym : (Finset.Icc (a + 1) (Q - 1 - a)).image (fun x => Q - x)
      = Finset.Icc (a + 1) (Q - 1 - a) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      omega
    · intro ⟨h1, h2⟩
      exact ⟨Q - x, ⟨by omega, by omega⟩, by omega⟩
  exact lemma1_symmetric (q := q) (Q := Q) hQ hQodd hXsub hXsym

/-- Membership description of `Tail`. -/
lemma mem_Tail {a Q : ℕ} {A : Finset ℕ} :
    A ∈ Tail a Q ↔ ∃ k ∈ Finset.Icc (a + 1) (Q - 1 - a), k < Q - k ∧ A = {k, Q - k} := by
  simp only [Tail, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨k, ⟨hk, hlt⟩, rfl⟩
    exact ⟨k, hk, hlt, rfl⟩
  · rintro ⟨k, hk, hlt, rfl⟩
    exact ⟨k, ⟨hk, hlt⟩, rfl⟩

/-- Every part of `Tail a Q` consists of elements strictly greater than `a`. -/
lemma Tail_gt {a Q k : ℕ} (hk : k ∈ Finset.Icc (a + 1) (Q - 1 - a)) :
    a < k := (Finset.mem_Icc.mp hk).1

/-- `Tail` never repeats a part. -/
lemma Tail_pair_ne {a Q k : ℕ} (hk : k ∈ Finset.Icc (a + 1) (Q - 1 - a))
    (hlt : k < Q - k) : ({k, Q - k} : Finset ℕ) ∈ Tail a Q :=
  mem_Tail.mpr ⟨k, hk, hlt, rfl⟩

/-- The union of the tail pairs is exactly the tail interval. -/
lemma Tail_biUnion (a Q : ℕ) (hQodd : Odd Q) (ha : 2 * a ≤ Q - 3) :
    (Tail a Q).biUnion id = Finset.Icc (a + 1) (Q - 1 - a) := by
  ext x
  simp only [Finset.mem_biUnion, mem_Tail, Finset.mem_Icc, id]
  constructor
  · rintro ⟨A, ⟨k, hk, hlt, rfl⟩, hx⟩
    obtain ⟨hk1, hk2⟩ := hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx' | hx'
    · omega
    · omega
  · intro hx
    obtain ⟨hx1, hx2⟩ := hx
    have hqx : Q - x = Q - x := rfl
    rcases le_total x (Q - x) with hle | hle
    · have hlt : x < Q - x := by
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          obtain ⟨m, hm⟩ := hQodd
          omega
      refine ⟨{x, Q - x}, ⟨x, ⟨hx1, by omega⟩, hlt, rfl⟩, ?_⟩
      simp
    · have hlt : Q - x < x := lt_of_le_of_ne hle (by
        intro h
        obtain ⟨m, hm⟩ := hQodd
        omega)
      have hQxx : Q - (Q - x) = x := by omega
      refine ⟨{Q - x, Q - (Q - x)}, ⟨Q - x, ⟨by omega, by omega⟩, by omega, by rw [hQxx]⟩, ?_⟩
      rw [hQxx]
      simp

/-- `Tail` blocks are pairwise disjoint. -/
lemma Tail_disjoint {a Q : ℕ} {A B : Finset ℕ} (hA : A ∈ Tail a Q) (hB : B ∈ Tail a Q)
    (hne : A ≠ B) : Disjoint A B := by
  obtain ⟨k, hk, hlt, rfl⟩ := mem_Tail.mp hA
  obtain ⟨l, hl, hlt', rfl⟩ := mem_Tail.mp hB
  rw [Finset.mem_Icc] at hk hl
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  apply hne
  rcases hx with h1 | h1 <;> rcases hx' with h2 | h2
  · rw [show k = l by omega]
  · exfalso; omega
  · exfalso; omega
  · rw [show k = l by omega]

/-- `Tail a Q` is a good partition, packaged. -/
lemma Tail_isGoodPartition (a Q q : ℕ) (hQ : Q = 3 ^ q) (hQodd : Odd Q)
    (ha : 2 * a ≤ Q - 3) :
    IsGoodPartition (Finset.Icc (a + 1) (Q - 1 - a)) (Tail a Q) :=
  Tail_good a Q q hQ hQodd ha

/-- Every element of `[a+1, Q-1-a]` exceeds `a`; hence no part of `Tail a Q` is
    contained in `[1,a]`. -/
lemma Tail_not_subset_Icc {a Q : ℕ} {A : Finset ℕ} (hA : A ∈ Tail a Q) :
    ¬ A ⊆ Finset.Icc 1 a := by
  intro hsub
  obtain ⟨k, hk, hlt, rfl⟩ := mem_Tail.mp hA
  have hkI : k ∈ Finset.Icc (a + 1) (Q - 1 - a) := hk
  rw [Finset.mem_Icc] at hkI
  have hmem : k ∈ ({k, Q - k} : Finset ℕ) := by simp
  have hle := (Finset.mem_Icc.mp (hsub hmem)).2
  omega

/-- Appending `Tail a Q` to each of three pairwise distinct good partitions of
    `[a]` gives three pairwise distinct good partitions of `[a] ∪ [a+1, n]`. -/
lemma Tail_append_three {a n Q q : ℕ} {P1 P2 P3 : Finset (Finset ℕ)}
    (hQ : Q = 3 ^ q) (hQodd : Odd Q) (ha : 2 * a ≤ Q - 3)
    (hQn : Q - 1 - a = n)
    (h1 : IsGoodPartition (Finset.Icc 1 a) P1)
    (h2 : IsGoodPartition (Finset.Icc 1 a) P2)
    (h3 : IsGoodPartition (Finset.Icc 1 a) P3)
    (h12 : P1 ≠ P2) (h13 : P1 ≠ P3) (h23 : P2 ≠ P3) :
    IsGoodPartition (Finset.Icc 1 n) (P1 ∪ Tail a Q) ∧
      IsGoodPartition (Finset.Icc 1 n) (P2 ∪ Tail a Q) ∧
      IsGoodPartition (Finset.Icc 1 n) (P3 ∪ Tail a Q) ∧
      (P1 ∪ Tail a Q) ≠ (P2 ∪ Tail a Q) ∧
      (P1 ∪ Tail a Q) ≠ (P3 ∪ Tail a Q) ∧
      (P2 ∪ Tail a Q) ≠ (P3 ∪ Tail a Q) := by
  have hTailGood := Tail_good a Q q hQ hQodd ha
  have hUnion := Tail_biUnion a Q hQodd ha
  have hTailSub : (Tail a Q).biUnion id = Finset.Icc (a + 1) n := by
    rw [hUnion, hQn]
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (Q - 1 - a)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_Icc] at hx hy
    omega
  have hIcc : Finset.Icc 1 n = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (Q - 1 - a) := by
    rw [hQn]
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hTailGood' : IsGoodPartition (Finset.Icc (a + 1) (Q - 1 - a)) (Tail a Q) :=
    hTailGood
  have heq1 : IsGoodPartition (Finset.Icc 1 n) (P1 ∪ Tail a Q) := by
    rw [hIcc]; exact good_partition_union h1 hTailGood' hdisj
  have heq2 : IsGoodPartition (Finset.Icc 1 n) (P2 ∪ Tail a Q) := by
    rw [hIcc]; exact good_partition_union h2 hTailGood' hdisj
  have heq3 : IsGoodPartition (Finset.Icc 1 n) (P3 ∪ Tail a Q) := by
    rw [hIcc]; exact good_partition_union h3 hTailGood' hdisj
  refine ⟨heq1, heq2, heq3, ?_, ?_, ?_⟩
  · intro heq
    apply h12
    ext A
    constructor
    · intro hA
      have hA1 : A ∈ P1 ∪ Tail a Q := Finset.mem_union.mpr (Or.inl hA)
      have hA2 : A ∈ P2 ∪ Tail a Q := by rw [← heq]; exact hA1
      rcases Finset.mem_union.mp hA2 with h | h
      · exact h
      · exfalso
        have hsub : A ⊆ Finset.Icc 1 a := part_subset h1 hA
        exact Tail_not_subset_Icc h hsub
    · intro hA
      have hA2 : A ∈ P2 ∪ Tail a Q := Finset.mem_union.mpr (Or.inl hA)
      have hA1 : A ∈ P1 ∪ Tail a Q := by rw [heq]; exact hA2
      rcases Finset.mem_union.mp hA1 with h | h
      · exact h
      · exfalso
        have hsub : A ⊆ Finset.Icc 1 a := part_subset h2 hA
        exact Tail_not_subset_Icc h hsub
  · intro heq
    apply h13
    ext A
    constructor
    · intro hA
      have hA1 : A ∈ P1 ∪ Tail a Q := Finset.mem_union.mpr (Or.inl hA)
      have hA2 : A ∈ P3 ∪ Tail a Q := by rw [← heq]; exact hA1
      rcases Finset.mem_union.mp hA2 with h | h
      · exact h
      · exfalso
        have hsub : A ⊆ Finset.Icc 1 a := part_subset h1 hA
        exact Tail_not_subset_Icc h hsub
    · intro hA
      have hA2 : A ∈ P3 ∪ Tail a Q := Finset.mem_union.mpr (Or.inl hA)
      have hA1 : A ∈ P1 ∪ Tail a Q := by rw [heq]; exact hA2
      rcases Finset.mem_union.mp hA1 with h | h
      · exact h
      · exfalso
        have hsub : A ⊆ Finset.Icc 1 a := part_subset h3 hA
        exact Tail_not_subset_Icc h hsub
  · intro heq
    apply h23
    ext A
    constructor
    · intro hA
      have hA1 : A ∈ P2 ∪ Tail a Q := Finset.mem_union.mpr (Or.inl hA)
      have hA2 : A ∈ P3 ∪ Tail a Q := by rw [← heq]; exact hA1
      rcases Finset.mem_union.mp hA2 with h | h
      · exact h
      · exfalso
        have hsub : A ⊆ Finset.Icc 1 a := part_subset h2 hA
        exact Tail_not_subset_Icc h hsub
    · intro hA
      have hA2 : A ∈ P3 ∪ Tail a Q := Finset.mem_union.mpr (Or.inl hA)
      have hA1 : A ∈ P2 ∪ Tail a Q := by rw [heq]; exact hA2
      rcases Finset.mem_union.mp hA1 with h | h
      · exact h
      · exfalso
        have hsub : A ⊆ Finset.Icc 1 a := part_subset h3 hA
        exact Tail_not_subset_Icc h hsub

/-! ## Theorem 2: the Regime-1 upper-half case -/

/-- Regime 1, Subcase 1.1: `a` is a non-exceptional number in `[15, n)`, so the
    induction hypothesis gives three partitions of `[a]`, and `Tail a Q` covers
    the rest. -/
lemma regime1_sub11 {n Q a q : ℕ} (hQ : Q = 3 ^ q) (hQodd : Odd Q)
    (hnQ : n = Q - 1 - a) (hQ27 : 27 ≤ Q) (ha15 : 15 ≤ a) (han : a < n)
    (ih : 3 ≤ f a) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      IsGoodPartition (Finset.Icc 1 n) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  -- extract three distinct good partitions of `[a]` from `3 ≤ f a`
  have h3 : 3 ≤ (goodPartitions a).card := ih
  have hmem : ∀ P ∈ goodPartitions a, IsGoodPartition (Finset.Icc 1 a) P := by
    intro P hP
    classical
    rw [mem_goodPartitions_iff] at hP
    exact hP
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨P1, P2, P3, h12, h13, h23, hTP⟩ := Finset.card_eq_three.mp hTcard
  have hP1 : P1 ∈ T := by rw [hTP]; simp
  have hP2 : P2 ∈ T := by rw [hTP]; simp
  have hP3 : P3 ∈ T := by rw [hTP]; simp
  have h1 : IsGoodPartition (Finset.Icc 1 a) P1 := hmem P1 (hTsub hP1)
  have h2 : IsGoodPartition (Finset.Icc 1 a) P2 := hmem P2 (hTsub hP2)
  have h3' : IsGoodPartition (Finset.Icc 1 a) P3 := hmem P3 (hTsub hP3)
  have haQ : 2 * a ≤ Q - 3 := by
    obtain ⟨m, hm⟩ := hQodd
    omega
  exact ⟨P1 ∪ Tail a Q, P2 ∪ Tail a Q, P3 ∪ Tail a Q,
    Tail_append_three hQ hQodd haQ hnQ.symm h1 h2 h3' h12 h13 h23⟩

/-! ## Union distinctness helpers -/

/-- A good part cannot be a subset of a set disjoint from its containing set. -/
lemma goodPart_not_subset_of_disjoint {A S T : Finset ℕ} (hA : GoodPart A)
    (hAS : A ⊆ S) (hST : Disjoint S T) : ¬ A ⊆ T := by
  intro hAT
  obtain ⟨x, hx⟩ := hA.1
  exact (Finset.disjoint_left.mp hST) (hAS hx) (hAT hx)

/-- Union with a fixed good partition on a disjoint set is injective on partitions. -/
lemma union_goodPartition_inj {S T : Finset ℕ} {P1 P2 Q : Finset (Finset ℕ)}
    (h1 : IsGoodPartition S P1) (h2 : IsGoodPartition S P2)
    (hQ : IsGoodPartition T Q) (hdisj : Disjoint S T) :
    P1 ∪ Q = P2 ∪ Q → P1 = P2 := by
  intro heq
  ext A
  constructor
  · intro hA
    have hAS : A ⊆ S := part_subset h1 hA
    have hAg : GoodPart A := h1.1 A hA
    have hmem : A ∈ P2 ∪ Q := by rw [← heq]; exact Finset.mem_union.mpr (Or.inl hA)
    rcases Finset.mem_union.mp hmem with hA2 | hAQ
    · exact hA2
    · exfalso
      exact goodPart_not_subset_of_disjoint hAg hAS hdisj (part_subset hQ hAQ)
  · intro hA
    have hAS : A ⊆ S := part_subset h2 hA
    have hAg : GoodPart A := h2.1 A hA
    have hmem : A ∈ P1 ∪ Q := by rw [heq]; exact Finset.mem_union.mpr (Or.inl hA)
    rcases Finset.mem_union.mp hmem with hA1 | hAQ
    · exact hA1
    · exfalso
      exact goodPart_not_subset_of_disjoint hAg hAS hdisj (part_subset hQ hAQ)

/-- Three distinct good partitions of `S` plus one of a disjoint `T` give three
    distinct good partitions of `S ∪ T`. -/
lemma goodPartition_union_three {S T : Finset ℕ} {P1 P2 P3 Q : Finset (Finset ℕ)}
    (h1 : IsGoodPartition S P1) (h2 : IsGoodPartition S P2) (h3 : IsGoodPartition S P3)
    (hQ : IsGoodPartition T Q) (hdisj : Disjoint S T)
    (h12 : P1 ≠ P2) (h13 : P1 ≠ P3) (h23 : P2 ≠ P3) :
    IsGoodPartition (S ∪ T) (P1 ∪ Q) ∧ IsGoodPartition (S ∪ T) (P2 ∪ Q) ∧
      IsGoodPartition (S ∪ T) (P3 ∪ Q) ∧
      (P1 ∪ Q) ≠ (P2 ∪ Q) ∧ (P1 ∪ Q) ≠ (P3 ∪ Q) ∧ (P2 ∪ Q) ≠ (P3 ∪ Q) := by
  refine ⟨good_partition_union h1 hQ hdisj, good_partition_union h2 hQ hdisj,
    good_partition_union h3 hQ hdisj, ?_, ?_, ?_⟩
  · intro heq; exact h12 (union_goodPartition_inj h1 h2 hQ hdisj heq)
  · intro heq; exact h13 (union_goodPartition_inj h1 h3 hQ hdisj heq)
  · intro heq; exact h23 (union_goodPartition_inj h2 h3 hQ hdisj heq)

/-- Regime 2/3 core: `[1, n] = [1, T-j-1] ⊔ [T-j, T+j]` when `n = T+j`, and the
    centered block carries three distinct good partitions. -/
lemma centered_split_three (t T j n : ℕ) (hT : T = 3 ^ t) (hn : n = T + j)
    (hj7 : 7 ≤ j) (hjT : j < T) (hjmod : j % 3 ≠ 2)
    {P : Finset (Finset ℕ)} (hP : IsGoodPartition (Finset.Icc 1 (T - j - 1)) P) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      IsGoodPartition (Finset.Icc 1 n) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  obtain ⟨Q1, Q2, Q3, hQ1, hQ2, hQ3, h12, h13, h23⟩ :=
    centered_three t T j hT hj7 hjmod hjT
  have hIcc : Finset.Icc 1 n = Finset.Icc 1 (T - j - 1) ∪ Finset.Icc (T - j) (T + j) := by
    subst hn
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (T - j - 1)) (Finset.Icc (T - j) (T + j)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_Icc] at hx hy
    omega
  have htri := goodPartition_union_three hP hP hP hQ1 hdisj
  -- instead use the three different Q's with the same P
  refine ⟨P ∪ Q1, P ∪ Q2, P ∪ Q3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hIcc]; exact good_partition_union hP hQ1 hdisj
  · rw [hIcc]; exact good_partition_union hP hQ2 hdisj
  · rw [hIcc]; exact good_partition_union hP hQ3 hdisj
  · intro heq
    apply h12
    have hdisj' : Disjoint (Finset.Icc (T - j) (T + j)) (Finset.Icc 1 (T - j - 1)) :=
      Disjoint.symm hdisj
    have := union_goodPartition_inj hQ1 hQ2 hP hdisj'
    rw [← Finset.union_comm Q1 P, ← Finset.union_comm Q2 P] at heq
    exact this heq
  · intro heq
    apply h13
    have hdisj' : Disjoint (Finset.Icc (T - j) (T + j)) (Finset.Icc 1 (T - j - 1)) :=
      Disjoint.symm hdisj
    have := union_goodPartition_inj hQ1 hQ3 hP hdisj'
    rw [← Finset.union_comm Q1 P, ← Finset.union_comm Q3 P] at heq
    exact this heq
  · intro heq
    apply h23
    have hdisj' : Disjoint (Finset.Icc (T - j) (T + j)) (Finset.Icc 1 (T - j - 1)) :=
      Disjoint.symm hdisj
    have := union_goodPartition_inj hQ2 hQ3 hP hdisj'
    rw [← Finset.union_comm Q2 P, ← Finset.union_comm Q3 P] at heq
    exact this heq



/-! ## Theorem 2: Regime 2 (lower half, `j ≢ 2 mod 3`) -/

/-- Extract three pairwise distinct good partitions of `[1,a]` from `3 ≤ f a`. -/
lemma three_of_f_ge_three {a : ℕ} (h : 3 ≤ f a) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 a) P1 ∧
      IsGoodPartition (Finset.Icc 1 a) P2 ∧
      IsGoodPartition (Finset.Icc 1 a) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  have hmem : ∀ P ∈ goodPartitions a, IsGoodPartition (Finset.Icc 1 a) P := by
    intro P hP
    classical
    rwa [mem_goodPartitions_iff] at hP
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h
  obtain ⟨P1, P2, P3, h12, h13, h23, hTP⟩ := Finset.card_eq_three.mp hTcard
  have hP1 : P1 ∈ T := by rw [hTP]; simp
  have hP2 : P2 ∈ T := by rw [hTP]; simp
  have hP3 : P3 ∈ T := by rw [hTP]; simp
  exact ⟨P1, P2, P3, hmem P1 (hTsub hP1), hmem P2 (hTsub hP2), hmem P3 (hTsub hP3),
    h12, h13, h23⟩

/-- Three distinct good partitions of `[1,a]` plus one good partition of the
    adjacent block `[a+1,n]` give three distinct good partitions of `[1,n]`. -/
lemma append_one_three {a n : ℕ} {P1 P2 P3 Q : Finset (Finset ℕ)}
    (hIcc : Finset.Icc 1 n = Finset.Icc 1 a ∪ Finset.Icc (a + 1) n)
    (hQ : IsGoodPartition (Finset.Icc (a + 1) n) Q)
    (h1 : IsGoodPartition (Finset.Icc 1 a) P1)
    (h2 : IsGoodPartition (Finset.Icc 1 a) P2)
    (h3 : IsGoodPartition (Finset.Icc 1 a) P3)
    (h12 : P1 ≠ P2) (h13 : P1 ≠ P3) (h23 : P2 ≠ P3) :
    ∃ R1 R2 R3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) R1 ∧
      IsGoodPartition (Finset.Icc 1 n) R2 ∧
      IsGoodPartition (Finset.Icc 1 n) R3 ∧
      R1 ≠ R2 ∧ R1 ≠ R3 ∧ R2 ≠ R3 := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) n) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_Icc] at hx hy
    omega
  refine ⟨P1 ∪ Q, P2 ∪ Q, P3 ∪ Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hIcc]; exact good_partition_union h1 hQ hdisj
  · rw [hIcc]; exact good_partition_union h2 hQ hdisj
  · rw [hIcc]; exact good_partition_union h3 hQ hdisj
  · intro h
    exact h12 (union_goodPartition_inj h1 h2 hQ hdisj h)
  · intro h
    exact h13 (union_goodPartition_inj h1 h3 hQ hdisj h)
  · intro h
    exact h23 (union_goodPartition_inj h2 h3 hQ hdisj h)

/-- The interval identity `[1, T+j] = [1, T-j-1] ⊔ [T-j, T+j]`. -/
lemma centered_Icc_split {T j : ℕ} (hjT : j < T) :
    Finset.Icc 1 (T + j) = Finset.Icc 1 (T - j - 1) ∪ Finset.Icc (T - j) (T + j) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

/-- Regime 2, Subcase 2.1: `j ∈ {4, 6}`; use the induction hypothesis on
    `m = T - j - 1` and a single centered partition. -/
lemma regime2_sub21 (t T j n : ℕ) (hT : T = 3 ^ t) (hn : n = T + j)
    (hj : j = 4 ∨ j = 6) (hjT : j < T) (hmod : j % 3 ≠ 2)
    (h : 3 ≤ f (T - j - 1)) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      IsGoodPartition (Finset.Icc 1 n) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  obtain ⟨P1, P2, P3, h1, h2, h3, h12, h13, h23⟩ := three_of_f_ge_three h
  obtain ⟨Q, hQ⟩ := centered_good t T j hT hmod hjT
  subst hn
  have hIcc := centered_Icc_split (T := T) (j := j) hjT
  have hidx : T - j - 1 + 1 = T - j := by omega
  have hIcc' : Finset.Icc 1 (T + j)
      = Finset.Icc 1 (T - j - 1) ∪ Finset.Icc (T - j - 1 + 1) (T + j) := by
    rw [hidx]; exact hIcc
  have hQ' : IsGoodPartition (Finset.Icc (T - j - 1 + 1) (T + j)) Q := by
    rw [hidx]; exact hQ
  exact append_one_three (a := T - j - 1) hIcc' hQ' h1 h2 h3 h12 h13 h23

/-- Regime 2, Subcase 2.2: `j ≥ 7`, `j ≢ 2 mod 3`; Lemma 5 gives one partition of
    `[T-j-1]` and `centered_three` gives three of the centered block. -/
lemma regime2_sub22 (t T j n : ℕ) (hT : T = 3 ^ t) (hn : n = T + j)
    (hj7 : 7 ≤ j) (hjT : j < T) (hmod : j % 3 ≠ 2) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      IsGoodPartition (Finset.Icc 1 n) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  obtain ⟨P, hP⟩ := (lemma5_all (T - j - 1)).1
  exact centered_split_three t T j n hT hn hj7 hjT hmod hP




/-! ## Theorem 2: reflection assembly with three distinct last pieces -/

/-- Three distinct good partitions of the last piece `R` give three distinct good
    partitions of the whole reflection union `E ⊔ F ⊔ R`. -/
lemma reflection_good_three (t j : ℕ) {T : ℕ} {D W : Finset ℕ}
    (hT : T = 3 ^ t) (hTpos : 3 ≤ T)
    (hD : D ⊆ Finset.Icc 1 (T - 1))
    (hW : W ⊆ Finset.Icc (T + 1) (T + j) ∪ D.image (fun d => T - d))
    {PE PF : Finset (Finset ℕ)} {PR1 PR2 PR3 : Finset (Finset ℕ)}
    (hE : IsGoodPartition (reflE T D) PE)
    (hF : IsGoodPartition (reflF T D) PF)
    (hR1 : IsGoodPartition (reflR T j D W) PR1)
    (hR2 : IsGoodPartition (reflR T j D W) PR2)
    (hR3 : IsGoodPartition (reflR T j D W) PR3)
    (hd12 : PR1 ≠ PR2) (hd13 : PR1 ≠ PR3) (hd23 : PR2 ≠ PR3) :
    IsGoodPartition ((Finset.Icc 1 (T + j)) \ W) (PE ∪ PF ∪ PR1) ∧
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ W) (PE ∪ PF ∪ PR2) ∧
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ W) (PE ∪ PF ∪ PR3) ∧
      (PE ∪ PF ∪ PR1) ≠ (PE ∪ PF ∪ PR2) ∧
      (PE ∪ PF ∪ PR1) ≠ (PE ∪ PF ∪ PR3) ∧
      (PE ∪ PF ∪ PR2) ≠ (PE ∪ PF ∪ PR3) := by
  obtain ⟨heq, hEF, hER, hFR, _hsym⟩ := lemma1_reflection t j hT hTpos hD hW
  have hEFg : IsGoodPartition (reflE T D ∪ reflF T D) (PE ∪ PF) :=
    good_partition_union hE hF hEF
  have hdisjR : Disjoint (reflE T D ∪ reflF T D) (reflR T j D W) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hER, hFR⟩
  have h1u : IsGoodPartition (reflE T D ∪ reflF T D ∪ reflR T j D W)
      (PE ∪ PF ∪ PR1) := good_partition_union hEFg hR1 hdisjR
  have h2u : IsGoodPartition (reflE T D ∪ reflF T D ∪ reflR T j D W)
      (PE ∪ PF ∪ PR2) := good_partition_union hEFg hR2 hdisjR
  have h3u : IsGoodPartition (reflE T D ∪ reflF T D ∪ reflR T j D W)
      (PE ∪ PF ∪ PR3) := good_partition_union hEFg hR3 hdisjR
  have d12 : (PE ∪ PF ∪ PR1) ≠ (PE ∪ PF ∪ PR2) := by
    intro h
    apply hd12
    have h' : PR1 ∪ (PE ∪ PF) = PR2 ∪ (PE ∪ PF) := by
      have h'' : (PE ∪ PF) ∪ PR1 = (PE ∪ PF) ∪ PR2 := h
      rw [Finset.union_comm (PE ∪ PF) PR1, Finset.union_comm (PE ∪ PF) PR2] at h''
      exact h''
    exact union_goodPartition_inj hR1 hR2 hEFg (Disjoint.symm hdisjR) h'
  have d13 : (PE ∪ PF ∪ PR1) ≠ (PE ∪ PF ∪ PR3) := by
    intro h
    apply hd13
    have h' : PR1 ∪ (PE ∪ PF) = PR3 ∪ (PE ∪ PF) := by
      have h'' : (PE ∪ PF) ∪ PR1 = (PE ∪ PF) ∪ PR3 := h
      rw [Finset.union_comm (PE ∪ PF) PR1, Finset.union_comm (PE ∪ PF) PR3] at h''
      exact h''
    exact union_goodPartition_inj hR1 hR3 hEFg (Disjoint.symm hdisjR) h'
  have d23 : (PE ∪ PF ∪ PR2) ≠ (PE ∪ PF ∪ PR3) := by
    intro h
    apply hd23
    have h' : PR2 ∪ (PE ∪ PF) = PR3 ∪ (PE ∪ PF) := by
      have h'' : (PE ∪ PF) ∪ PR2 = (PE ∪ PF) ∪ PR3 := h
      rw [Finset.union_comm (PE ∪ PF) PR2, Finset.union_comm (PE ∪ PF) PR3] at h''
      exact h''
    exact union_goodPartition_inj hR2 hR3 hEFg (Disjoint.symm hdisjR) h'
  refine ⟨?_, ?_, ?_, d12, d13, d23⟩
  · rw [heq]; exact h1u
  · rw [heq]; exact h2u
  · rw [heq]; exact h3u




/-! ## Theorem 2, Regime 3, subcases 3.1/3.2: three distinct partitions of `[n] \ Wn` -/

/-- Data common to subcases (ii) and (iii) of Lemma 5: `D = gnD j`, the `E` part is
    a symmetric pairing, and `R = T + [-(j-2), j-2]`. -/
lemma refl_common_parts (t j T : ℕ) (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj5 : 5 ≤ j) (hj2 : j % 3 = 2) (h2j : 2 * j + 1 ≤ T) :
    ∃ PE : Finset (Finset ℕ), IsGoodPartition (reflE T (gnD j)) PE := by
  have hAdm := Wn_admissible T j t ht hT hj2 (by omega) h2j
  have hT9 : 9 ≤ T := hAdm.1
  have hD : gnD j ⊆ Finset.Icc 1 (T - 1) := by
    intro x hx
    simp only [gnD, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx
    rcases hx with ⟨h1, h2⟩ | rfl
    · exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hWsub : Wn T j ⊆
      Finset.Icc (T + 1) (T + j) ∪ (gnD j).image (fun d => T - d) := by
    have hW : Wn T j = {T - 2 * j + 1, T + j - 1, T + j} := by unfold Wn; rfl
    have hsub : T - (2 * j - 1) = T - 2 * j + 1 := by omega
    intro y hy
    rw [hW] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨2 * j - 1, by simp [gnD], hsub⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hEsym : (reflE T (gnD j)).image (fun x => T - x) = reflE T (gnD j) :=
    (lemma1_reflection t j hT (by omega) hD hWsub).2.2.2.2
  have hEsub : reflE T (gnD j) ⊆ Finset.Icc 1 (T - 1) := by
    intro x hx; exact (Finset.mem_filter.mp hx).1
  exact ⟨_, lemma1_symmetric (q := t) (Q := T) hT
    (by rw [hT]; exact pow_three_odd t) hEsub hEsym⟩

/-- Subcases 3.1/3.2: if the `F` piece is good and the centered block
    `T + [-(j-2), j-2]` carries three distinct good partitions, then `[n] \ Wn`
    carries three distinct good partitions. -/
lemma sub_ii_three (t j T : ℕ) (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj9 : 9 ≤ j) (hj2 : j % 3 = 2) (h2j : 2 * j + 1 ≤ T)
    {PF : Finset (Finset ℕ)} (hF : IsGoodPartition (reflF T (gnD j)) PF) :
    ∃ Q1 Q2 Q3 : Finset (Finset ℕ),
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q1 ∧
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q2 ∧
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q3 ∧
      Q1 ≠ Q2 ∧ Q1 ≠ Q3 ∧ Q2 ≠ Q3 := by
  have hAdm := Wn_admissible T j t ht hT hj2 (by omega) h2j
  have hT9 : 9 ≤ T := hAdm.1
  have hD : gnD j ⊆ Finset.Icc 1 (T - 1) := by
    intro x hx
    simp only [gnD, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx
    rcases hx with ⟨h1, h2⟩ | rfl
    · exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hWsub : Wn T j ⊆
      Finset.Icc (T + 1) (T + j) ∪ (gnD j).image (fun d => T - d) := by
    have hW : Wn T j = {T - 2 * j + 1, T + j - 1, T + j} := by unfold Wn; rfl
    have hsub : T - (2 * j - 1) = T - 2 * j + 1 := by omega
    intro y hy
    rw [hW] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨2 * j - 1, by simp [gnD], hsub⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hEsym : (reflE T (gnD j)).image (fun x => T - x) = reflE T (gnD j) :=
    (lemma1_reflection t j hT (by omega) hD hWsub).2.2.2.2
  have hEsub : reflE T (gnD j) ⊆ Finset.Icc 1 (T - 1) := by
    intro x hx; exact (Finset.mem_filter.mp hx).1
  set PE : Finset (Finset ℕ) :=
    ((reflE T (gnD j)).filter (fun x => x < T - x)).image
      (fun x => ({x, T - x} : Finset ℕ)) with hPEdef
  have hE : IsGoodPartition (reflE T (gnD j)) PE :=
    lemma1_symmetric (q := t) (Q := T) hT
      (by rw [hT]; exact pow_three_odd t) hEsub hEsym
  -- the centered block
  have hmod0 : (j - 2) % 3 = 0 := mod_sub2 j hj2
  have hLT : j - 2 < T := by omega
  obtain ⟨PR1, PR2, PR3, hPR1, hPR2, hPR3, h12, h13, h23⟩ :=
    centered_three t T (j - 2) hT (by omega) (by rw [hmod0]; norm_num) hLT
  have hRset := reflR_gnD_eq T j (by omega) h2j
  have hR1 : IsGoodPartition (reflR T j (gnD j) (Wn T j)) PR1 := by
    rw [hRset]; exact hPR1
  have hR2 : IsGoodPartition (reflR T j (gnD j) (Wn T j)) PR2 := by
    rw [hRset]; exact hPR2
  have hR3 : IsGoodPartition (reflR T j (gnD j) (Wn T j)) PR3 := by
    rw [hRset]; exact hPR3
  exact ⟨PE ∪ PF ∪ PR1, PE ∪ PF ∪ PR2, PE ∪ PF ∪ PR3,
    reflection_good_three (t := t) (j := j) (T := T) (D := gnD j)
      (W := Wn T j) hT (by omega) hD hWsub hE hF hR1 hR2 hR3 h12 h13 h23⟩

/-- Subcase (ii) shape: a good partition of `[1,j-2] \ {T-2j+1}` is a good
    partition of `reflF T (gnD j)`. -/
lemma Fii_good (T j : ℕ) (hj5 : 5 ≤ j) (hT5 : 2 * j + 5 ≤ T)
    (hr2 : T - 2 * j + 1 ≤ j - 2)
    {PF : Finset (Finset ℕ)}
    (h : IsGoodPartition (Finset.Icc 1 (j - 2) \ {T - 2 * j + 1}) PF) :
    IsGoodPartition (reflF T (gnD j)) PF := by
  rw [Fii_eq T j hj5 hT5 hr2]
  exact h

/-- Subcase (iii) shape: a good partition of `[1,j-2] \ {p}` plus the admissible
    pair `{p, 2j-1}` (sum `P = 3^(u+1)`) gives a good partition of `gnD j = reflF T (gnD j)`. -/
lemma Fiii_good (T j P u p : ℕ) (hj5 : 5 ≤ j) (hj2 : j % 3 = 2)
    (hPpow : P = 3 ^ (u + 1)) (hju : 3 ^ u ≤ j)
    (hP : 2 * j + 1 < P) (hT3P : 3 * P ≤ T) (hp : p = P - 2 * j + 1)
    {PF : Finset (Finset ℕ)}
    (hsmall : IsGoodPartition (Finset.Icc 1 (j - 2) \ {p}) PF) :
    ∃ PF' : Finset (Finset ℕ), IsGoodPartition (reflF T (gnD j)) PF' := by
  have hu1 : 1 ≤ u := by
    rcases u with _ | k
    · rw [pow_zero] at hju; omega
    · omega
  have hu3 : 3 ^ u % 3 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have hP3U : P = 3 * 3 ^ u := by rw [hPpow, pow_succ]; ring
  have hmod3 : P % 3 = 0 := by rw [hP3U]; omega
  have h3j : P + 6 ≤ 3 * j := by
    have h2 : (3 * j) % 3 = 0 := by omega
    have hne : 3 * j ≠ P := by
      intro he
      have : j = 3 ^ u := by omega
      omega
    omega
  have hpj : p ≤ j - 2 := by omega
  have hpodd : P % 2 = 1 := by
    rw [hPpow]
    have h2 : ∀ k, (3 : ℕ) ^ k % 2 = 1 := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    exact h2 (u + 1)
  have hpne : p ≠ 2 * j - 1 := by
    intro h
    have h1 : P = 4 * j - 2 := by omega
    have h2 : P % 2 = 0 := by omega
    omega
  have hpair : GoodPart ({p, 2 * j - 1} : Finset ℕ) := by
    apply pair_good p (2 * j - 1) (u + 1) hpne
    rw [← hPpow]
    omega
  have hppos : 1 ≤ p := by omega
  have hunion : gnD j = (Finset.Icc 1 (j - 2) \ {p}) ∪ ({p, 2 * j - 1} : Finset ℕ) := by
    ext x
    simp only [gnD, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton,
      Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · by_cases hxp : x = p
        · exact Or.inr (Or.inl hxp)
        · exact Or.inl ⟨⟨h1, h2⟩, hxp⟩
      · exact Or.inr (Or.inr rfl)
    · rintro (⟨⟨h1, h2⟩, hxp⟩ | rfl | rfl)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inl ⟨hppos, hpj⟩
      · exact Or.inr rfl
  have hdisj : Disjoint (Finset.Icc 1 (j - 2) \ {p}) ({p, 2 * j - 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert] at hx hy
    rcases hy with rfl | rfl
    · exact hx.2 rfl
    · have := (Finset.mem_Icc.mp hx.1).2
      omega
  have hFiii := Fiii_eq T j P hj5 (by omega) hT3P
  refine ⟨PF ∪ {{p, 2 * j - 1}}, ?_⟩
  rw [hFiii, hunion]
  exact good_partition_union hsmall (good_partition_single hpair) hdisj

/-- The `[1,j-2] \ {r}` shape that `H(j)` provides, from the interval identity. -/
lemma Hj_good (U j' j r : ℕ) (hj : j = U + j')
    (hr : r = U - 2 * j' + 1) (hj'2 : 2 ≤ j') (h2j' : 2 * j' + 1 ≤ U)
    {PF : Finset (Finset ℕ)}
    (hPF : IsGoodPartition ((Finset.Icc 1 j) \ Wn U j') PF) :
    IsGoodPartition (Finset.Icc 1 (j - 2) \ {r}) PF := by
  rw [← Hj_shape U j' j r hj hr hj'2 h2j']
  exact hPF

/-- Under `2j+1 ≤ T`, `T = 3^t`, `j ≥ 5`: `T ≥ 27`. -/
lemma T_ge_27_of_admissible {t T j : ℕ} (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj5 : 5 ≤ j) (h2j : 2 * j + 1 ≤ T) : 27 ≤ T := by
  have hT11 : 11 ≤ T := by omega
  rcases Nat.lt_or_ge t 3 with ht3 | ht3
  · interval_cases t
    · rw [hT] at hT11; norm_num at hT11
    · rw [hT] at hT11; norm_num at hT11
  · calc (27 : ℕ) = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht3
      _ = T := hT.symm

/-- `T = 3^t` with `t ≥ 1` gives `T % 3 = 0` and `T % 6 = 3`. -/
lemma T_mod_six {t T : ℕ} (ht : 1 ≤ t) (hT : T = 3 ^ t) : T % 6 = 3 := by
  obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [hT, hk]
  exact three_pow_succ_mod_six k

/-- If `j % 3 = 2`, then `(2*j+1) % 6 = 5`. -/
lemma two_j_add_one_mod_six {j : ℕ} (hj2 : j % 3 = 2) : (2 * j + 1) % 6 = 5 := by
  have hq : j = 3 * (j / 3) + 2 := by
    have := Nat.mod_add_div j 3
    omega
  omega

/-- `T % 6 = 3` and `(2j+1) % 6 = 5` and `2j+1 ≤ T` force `2j + 5 ≤ T`. -/
lemma two_j_add_five_le {T j : ℕ} (hT6 : T % 6 = 3) (hj2 : j % 3 = 2)
    (h2j : 2 * j + 1 ≤ T) : 2 * j + 5 ≤ T := by
  have h2j6 := two_j_add_one_mod_six hj2
  omega

/-- Under `T = 3^t`, `t ≥ 1`, `j % 3 = 2`, `2j+1 ≤ T`, and `T < 3j`: `9 ≤ j`. -/
lemma j_ge_nine_of_three_j_gt {t T j : ℕ} (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj5 : 5 ≤ j) (hj2 : j % 3 = 2) (h2j : 2 * j + 1 ≤ T) (h3j : T < 3 * j) :
    9 ≤ j := by
  have h27 := T_ge_27_of_admissible ht hT hj5 h2j
  omega

/-- Regime 3, Subcase 3.1 (`3j > T`): three distinct partitions of `[n] \ Wn`. -/
lemma regime3_sub31 (t j T : ℕ) (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj5 : 5 ≤ j) (hj2 : j % 3 = 2) (h2j : 2 * j + 1 ≤ T)
    (h3j : T < 3 * j)
    {PF : Finset (Finset ℕ)}
    (hsmall : IsGoodPartition (Finset.Icc 1 (j - 2) \ {T - 2 * j + 1}) PF) :
    ∃ Q1 Q2 Q3 : Finset (Finset ℕ),
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q1 ∧
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q2 ∧
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q3 ∧
      Q1 ≠ Q2 ∧ Q1 ≠ Q3 ∧ Q2 ≠ Q3 := by
  have h6 : T % 6 = 3 := T_mod_six ht hT
  have h2j6 := two_j_add_one_mod_six hj2
  -- both `T` and `2j+1` are `3 mod 6`/`5 mod 6`, so their difference is `4 mod 6`
  have hTle : T + 3 ≤ 3 * j := by
    have hT3 : T % 3 = 0 := by omega
    have h3jm : (3 * j) % 3 = 0 := by omega
    have hne : 3 * j ≠ T := by
      intro he
      rw [← he] at hT3
      omega
    omega
  have hr2 : T - 2 * j + 1 ≤ j - 2 := by omega
  have hT5 : 2 * j + 5 ≤ T := by
    -- `2j+1 ≡ 5 (mod 6)` and `T ≡ 3 (mod 6)`; and `2j+1 < T`
    have hne : 2 * j + 1 ≠ T := by
      intro he
      rw [he] at h2j6
      omega
    omega
  have h27 : 27 ≤ T := T_ge_27_of_admissible ht hT hj5 h2j
  have hj9 : 9 ≤ j := by omega
  exact sub_ii_three t j T ht hT hj9 hj2 h2j (Fii_good T j hj5 hT5 hr2 hsmall)

/-- Regime 3, Subcase 3.2 (`3j < T`, `2j+1 ≤ P`): three distinct partitions of
    `[n] \ Wn`. -/
lemma regime3_sub32 (t j T P u p : ℕ) (ht : 1 ≤ t) (hT : T = 3 ^ t)
    (hj5 : 5 ≤ j) (hj2 : j % 3 = 2) (h2j : 2 * j + 1 ≤ T)
    (hPpow : P = 3 ^ (u + 1)) (hju : 3 ^ u ≤ j) (hP : 2 * j + 1 ≤ P)
    (hT3P : 3 * P ≤ T) (hp : p = P - 2 * j + 1)
    {PF : Finset (Finset ℕ)}
    (hsmall : IsGoodPartition (Finset.Icc 1 (j - 2) \ {p}) PF) :
    ∃ Q1 Q2 Q3 : Finset (Finset ℕ),
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q1 ∧
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q2 ∧
      IsGoodPartition ((Finset.Icc 1 (T + j)) \ Wn T j) Q3 ∧
      Q1 ≠ Q2 ∧ Q1 ≠ Q3 ∧ Q2 ≠ Q3 := by
  have hP3 : P % 3 = 0 := by
    rw [hPpow, pow_succ]; omega
  have hPodd : P % 2 = 1 := by
    rw [hPpow]
    have h2 : ∀ k, (3 : ℕ) ^ k % 2 = 1 := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    exact h2 (u + 1)
  have hPstrict : 2 * j + 1 < P := by
    have hne : 2 * j + 1 ≠ P := by
      intro he
      omega
    omega
  obtain ⟨PF', hPF'⟩ := Fiii_good T j P u p hj5 hj2 hPpow hju hPstrict hT3P hp hsmall
  have hj9 : 9 ≤ j := by
    by_contra hlt
    push_neg at hlt
    have hu2 : u ≤ 1 := by
      by_contra hu
      push_neg at hu
      have h9 : 9 ≤ 3 ^ u := by
        calc (9 : ℕ) = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ u := Nat.pow_le_pow_right (by norm_num) hu
      omega
    have hP9 : P ≤ 9 := by
      rw [hPpow]
      have : u + 1 ≤ 2 := by omega
      calc 3 ^ (u + 1) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) this
        _ = 9 := by norm_num
    omega
  exact sub_ii_three t j T ht hT hj9 hj2 h2j hPF'



/-! ## Generic surgery tools for Theorem 2, Regime 1 -/

/-- `biUnion` over a three-element family. -/
lemma biUnion_three {A B C : Finset ℕ} :
    ({A, B, C} : Finset (Finset ℕ)).biUnion id = A ∪ B ∪ C := by
  simp [Finset.biUnion_insert]

/-- `biUnion` over a two-element family. -/
lemma biUnion_two {A B : Finset ℕ} :
    ({A, B} : Finset (Finset ℕ)).biUnion id = A ∪ B := by
  simp [Finset.biUnion_insert]

/-- A three-element set with distinct elements and power-of-three sum is a good part. -/
lemma triple_good (a b c q : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsum : a + b + c = 3 ^ q) : GoodPart ({a, b, c} : Finset ℕ) := by
  have h1 : ({a, b, c} : Finset ℕ) = insert a (insert b {c}) := rfl
  have hna : a ∉ insert b ({c} : Finset ℕ) := by simp [hab, hac]
  have hnb : b ∉ ({c} : Finset ℕ) := by simp [hbc]
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [h1, Finset.card_insert_of_notMem hna, Finset.card_insert_of_notMem hnb,
      Finset.card_singleton]
  have hsum' : ({a, b, c} : Finset ℕ).sum id = 3 ^ q := by
    rw [h1, Finset.sum_insert hna, Finset.sum_insert hnb, Finset.sum_singleton]
    simp only [id]
    omega
  exact ⟨⟨a, by simp⟩, by rw [hcard], ⟨q, hsum'⟩⟩

/-- Replace a subfamily `Old` of a good partition by a family `New` covering the
    same set: the result is again a good partition of the same set. -/
lemma replace_parts {S : Finset ℕ} {P Old New : Finset (Finset ℕ)}
    (hP : IsGoodPartition S P) (hOld : Old ⊆ P)
    (hNewGood : ∀ A ∈ New, GoodPart A)
    (hNewDisj : ∀ A ∈ New, ∀ B ∈ New, A ≠ B → Disjoint A B)
    (hcov : New.biUnion id = Old.biUnion id) :
    IsGoodPartition S ((P \ Old) ∪ New) := by
  have hNewSub : ∀ A ∈ New, A ⊆ Old.biUnion id := by
    intro A hA x hx
    rw [← hcov]
    exact Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
  have hOldSub : Old.biUnion id ⊆ S := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
    rw [← hP.2.2]
    exact Finset.mem_biUnion.mpr ⟨A, hOld hA, hxA⟩
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_union.mp hA with hA | hA
    · exact hP.1 A (Finset.mem_sdiff.mp hA).1
    · exact hNewGood A hA
  · intro A hA B hB hne
    rcases Finset.mem_union.mp hA with hA | hA <;>
      rcases Finset.mem_union.mp hB with hB | hB
    · exact hP.2.1 A (Finset.mem_sdiff.mp hA).1 B (Finset.mem_sdiff.mp hB).1 hne
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (hNewSub B hB hxB)
      have hAC : A = C := part_eq_of_mem_mem hP (Finset.mem_sdiff.mp hA).1 (hOld hC) hxA hxC
      exact (Finset.mem_sdiff.mp hA).2 (hAC.symm ▸ hC)
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp (hNewSub A hA hxA)
      have hBC : B = C := part_eq_of_mem_mem hP (Finset.mem_sdiff.mp hB).1 (hOld hC) hxB hxC
      exact (Finset.mem_sdiff.mp hB).2 (hBC.symm ▸ hC)
    · exact hNewDisj A hA B hB hne
  · ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp hA with hA | hA
      · rw [← hP.2.2]
        exact Finset.mem_biUnion.mpr ⟨A, (Finset.mem_sdiff.mp hA).1, hxA⟩
      · exact hOldSub (hNewSub A hA hxA)
    · intro hx
      rw [← hP.2.2] at hx
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
      by_cases hAO : A ∈ Old
      · have hxN : x ∈ New.biUnion id := by rw [hcov]; exact Finset.mem_biUnion.mpr ⟨A, hAO, hxA⟩
        obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hxN
        exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_union.mpr (Or.inr hB), hxB⟩
      · exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_union.mpr
          (Or.inl (Finset.mem_sdiff.mpr ⟨hA, hAO⟩)), hxA⟩

/-- If two good partitions of the same set place a common element in different parts,
    they differ. -/
lemma ne_of_part_ne {S : Finset ℕ} {P Q : Finset (Finset ℕ)} {A B : Finset ℕ} {x : ℕ}
    (hQ : IsGoodPartition S Q) (hA : A ∈ P) (hxA : x ∈ A) (hB : B ∈ Q) (hxB : x ∈ B)
    (hne : A ≠ B) : P ≠ Q := by
  intro heq
  exact hne (part_eq_of_mem_mem hQ (heq ▸ hA) hB hxA hxB)

/-- The explicit tail pair. -/
lemma tail_mem {a Q k : ℕ} (hk1 : a + 1 ≤ k) (hk2 : 2 * k < Q) :
    ({k, Q - k} : Finset ℕ) ∈ Tail a Q := by
  refine mem_Tail.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, by omega, rfl⟩

/-- A singleton `{a}` is a good part when `a` is a power of three. -/
lemma single_pow_good {a k : ℕ} (h : a = 3 ^ k) : GoodPart ({a} : Finset ℕ) := by
  rw [h]; exact good_singleton_pow3 k

/-! ## Theorem 2, Regime 1, Subcase 1.2: `a = 4` -/

lemma regime1_sub12 {n Q q : ℕ} (hQ : Q = 3 ^ q) (hQodd : Odd Q) (hQ27 : 27 ≤ Q)
    (hn : n = Q - 5) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      IsGoodPartition (Finset.Icc 1 n) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  have hQ5 : 5 ≤ Q := by omega
  have hQ6 : 6 ≤ Q := by omega
  have hQ9 : 9 ≤ Q := by omega
  have hTail : IsGoodPartition (Finset.Icc 5 (Q - 5)) (Tail 4 Q) :=
    Tail_good 4 Q q hQ hQodd (by omega)
  have hA1 : GoodPart ({1} : Finset ℕ) := ⟨⟨1, by simp⟩, by simp, ⟨0, by norm_num⟩⟩
  have hA2 : GoodPart ({2, 3, 4} : Finset ℕ) :=
    triple_good 2 3 4 2 (by decide) (by decide) (by decide) (by norm_num)
  have hbase : IsGoodPartition (Finset.Icc 1 4) ({{1}, {2, 3, 4}} : Finset (Finset ℕ)) := by
    have hdisj : Disjoint ({1} : Finset ℕ) ({2, 3, 4} : Finset ℕ) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_singleton] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      omega
    have hunion := good_partition_union (good_partition_single hA1) (good_partition_single hA2) hdisj
    have hset : ({1} : Finset ℕ) ∪ {2, 3, 4} = Finset.Icc 1 4 := by decide
    rw [hset] at hunion
    simpa using hunion
  have hdisjIcc : Disjoint (Finset.Icc 1 4) (Finset.Icc 5 (Q - 5)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_Icc] at hx hy
    omega
  have hIcc : Finset.Icc 1 n = Finset.Icc 1 4 ∪ Finset.Icc 5 (Q - 5) := by
    rw [hn]
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hP1good : IsGoodPartition (Finset.Icc 1 n) ({{1}, {2, 3, 4}} ∪ Tail 4 Q) := by
    rw [hIcc]; exact good_partition_union hbase hTail hdisjIcc
  have hmem85 : ({5, Q - 5} : Finset ℕ) ∈ Tail 4 Q := tail_mem (by omega) (by omega)
  have hmem86 : ({6, Q - 6} : Finset ℕ) ∈ Tail 4 Q := tail_mem (by omega) (by omega)
  have hmem89 : ({9, Q - 9} : Finset ℕ) ∈ Tail 4 Q := tail_mem (by omega) (by omega)
  -- nonzero differences used by `simp`
  have hQ5' : Q - 5 ≠ 2 := by omega
  have hQ5'' : Q - 5 ≠ 3 := by omega
  have hQ5''' : Q - 5 ≠ 4 := by omega
  have hQ6' : Q - 6 ≠ 2 := by omega
  have hQ6'' : Q - 6 ≠ 3 := by omega
  have hQ6''' : Q - 6 ≠ 4 := by omega
  have hQ9' : Q - 9 ≠ 2 := by omega
  have hQ9'' : Q - 9 ≠ 3 := by omega
  have hQ9''' : Q - 9 ≠ 4 := by omega
  set P2 : Finset (Finset ℕ) :=
    ({{1}, {2, 3, 4}} ∪ Tail 4 Q) \ {{2, 3, 4}, {5, Q - 5}, {9, Q - 9}} ∪
      {{9}, {2, 3, Q - 5}, {4, 5, Q - 9}} with hP2def
  set P3 : Finset (Finset ℕ) :=
    ({{1}, {2, 3, 4}} ∪ Tail 4 Q) \ {{2, 3, 4}, {6, Q - 6}, {9, Q - 9}} ∪
      {{9}, {2, 4, Q - 6}, {3, 6, Q - 9}} with hP3def
  have hOld2 : ({{2, 3, 4}, {5, Q - 5}, {9, Q - 9}} : Finset (Finset ℕ)) ⊆
      {{1}, {2, 3, 4}} ∪ Tail 4 Q := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl (by simp))
    · exact Finset.mem_union.mpr (Or.inr hmem85)
    · exact Finset.mem_union.mpr (Or.inr hmem89)
  have hOld3 : ({{2, 3, 4}, {6, Q - 6}, {9, Q - 9}} : Finset (Finset ℕ)) ⊆
      {{1}, {2, 3, 4}} ∪ Tail 4 Q := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl (by simp))
    · exact Finset.mem_union.mpr (Or.inr hmem86)
    · exact Finset.mem_union.mpr (Or.inr hmem89)
  have g9 : GoodPart ({9} : Finset ℕ) := single_pow_good (k := 2) (by norm_num)
  have g23 : GoodPart ({2, 3, Q - 5} : Finset ℕ) :=
    triple_good 2 3 (Q - 5) q (by decide) (by omega) (by omega) (by omega)
  have g45 : GoodPart ({4, 5, Q - 9} : Finset ℕ) :=
    triple_good 4 5 (Q - 9) q (by decide) (by omega) (by omega) (by omega)
  have hNew2Good : ∀ A ∈ ({{9}, {2, 3, Q - 5}, {4, 5, Q - 9}} : Finset (Finset ℕ)),
      GoodPart A := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact g9
    · exact g23
    · exact g45
  have hNew2Disj : ∀ A ∈ ({{9}, {2, 3, Q - 5}, {4, 5, Q - 9}} : Finset (Finset ℕ)),
      ∀ B ∈ ({{9}, {2, 3, Q - 5}, {4, 5, Q - 9}} : Finset (Finset ℕ)),
      A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    all_goals try (exact absurd rfl hne)
    all_goals (simp only [Finset.mem_singleton, Finset.mem_insert] at hxA hxB; omega)
  have hcov2 : ({{9}, {2, 3, Q - 5}, {4, 5, Q - 9}} : Finset (Finset ℕ)).biUnion id =
      ({{2, 3, 4}, {5, Q - 5}, {9, Q - 9}} : Finset (Finset ℕ)).biUnion id := by
    ext x
    rw [biUnion_three, biUnion_three]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hP2good : IsGoodPartition (Finset.Icc 1 n) P2 := by
    rw [hP2def]
    exact replace_parts hP1good hOld2 hNew2Good hNew2Disj hcov2
  have g24 : GoodPart ({2, 4, Q - 6} : Finset ℕ) :=
    triple_good 2 4 (Q - 6) q (by decide) (by omega) (by omega) (by omega)
  have g36 : GoodPart ({3, 6, Q - 9} : Finset ℕ) :=
    triple_good 3 6 (Q - 9) q (by decide) (by omega) (by omega) (by omega)
  have hNew3Good : ∀ A ∈ ({{9}, {2, 4, Q - 6}, {3, 6, Q - 9}} : Finset (Finset ℕ)),
      GoodPart A := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact g9
    · exact g24
    · exact g36
  have hNew3Disj : ∀ A ∈ ({{9}, {2, 4, Q - 6}, {3, 6, Q - 9}} : Finset (Finset ℕ)),
      ∀ B ∈ ({{9}, {2, 4, Q - 6}, {3, 6, Q - 9}} : Finset (Finset ℕ)),
      A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    all_goals try (exact absurd rfl hne)
    all_goals (simp only [Finset.mem_singleton, Finset.mem_insert] at hxA hxB; omega)
  have hcov3 : ({{9}, {2, 4, Q - 6}, {3, 6, Q - 9}} : Finset (Finset ℕ)).biUnion id =
      ({{2, 3, 4}, {6, Q - 6}, {9, Q - 9}} : Finset (Finset ℕ)).biUnion id := by
    ext x
    rw [biUnion_three, biUnion_three]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hP3good : IsGoodPartition (Finset.Icc 1 n) P3 := by
    rw [hP3def]
    exact replace_parts hP1good hOld3 hNew3Good hNew3Disj hcov3
  -- membership of the distinguishing parts
  have hP1mem : ({2, 3, 4} : Finset ℕ) ∈ ({{1}, {2, 3, 4}} ∪ Tail 4 Q) :=
    Finset.mem_union.mpr (Or.inl (by simp))
  have hP2mem : ({2, 3, Q - 5} : Finset ℕ) ∈ P2 := by
    rw [hP2def]
    exact Finset.mem_union.mpr (Or.inr (by simp))
  have hP3mem : ({2, 4, Q - 6} : Finset ℕ) ∈ P3 := by
    rw [hP3def]
    exact Finset.mem_union.mpr (Or.inr (by simp))
  have hP2mem45 : ({4, 5, Q - 9} : Finset ℕ) ∈ P2 := by
    rw [hP2def]
    exact Finset.mem_union.mpr (Or.inr (by simp))
  -- `{2,3,4}` vs `{2,3,Q-5}`: share 3, differ at 4
  have h12 : ({{1}, {2, 3, 4}} ∪ Tail 4 Q) ≠ P2 := by
    refine ne_of_part_ne (x := 3) hP2good hP1mem (by simp) hP2mem (by simp) ?_
    intro h
    have h4 : (4 : ℕ) ∈ ({2, 3, 4} : Finset ℕ) := by simp
    rw [h] at h4
    simp only [Finset.mem_insert, Finset.mem_singleton] at h4
    omega
  -- `{2,3,4}` vs `{2,4,Q-6}`: share 4, differ at 3
  have h13 : ({{1}, {2, 3, 4}} ∪ Tail 4 Q) ≠ P3 := by
    refine ne_of_part_ne (x := 4) hP3good hP1mem (by simp) hP3mem (by simp) ?_
    intro h
    have h3 : (3 : ℕ) ∈ ({2, 3, 4} : Finset ℕ) := by simp
    rw [h] at h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3
    omega
  -- `{4,5,Q-9}` vs `{2,4,Q-6}`: share 4, differ at 5
  have h23 : P2 ≠ P3 := by
    refine ne_of_part_ne (x := 4) hP3good hP2mem45 (by simp) hP3mem (by simp) ?_
    intro h
    have h5 : (5 : ℕ) ∈ ({4, 5, Q - 9} : Finset ℕ) := by simp
    rw [h] at h5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5
    omega
  exact ⟨_, P2, P3, hP1good, hP2good, hP3good, h12, h13, h23⟩



/-! ## Regime 1, Subcase 1.3a: `a = P - d` -/

/-- Ordered triple is a good part. -/
lemma triple_good_lt {a b c q : ℕ} (hab : a < b) (hbc : b < c)
    (hsum : a + b + c = 3 ^ q) : GoodPart ({a, b, c} : Finset ℕ) :=
  triple_good a b c q (by omega) (by omega) (by omega) hsum

/-- Ordered pair is a good part. -/
lemma pair_good_lt {a b q : ℕ} (h : a < b) (hsum : a + b = 3 ^ q) :
    GoodPart ({a, b} : Finset ℕ) := pair_good a b q (by omega) hsum

/-- The empty family partitions the empty set. -/
lemma good_empty : IsGoodPartition (∅ : Finset ℕ) (∅ : Finset (Finset ℕ)) := by
  refine ⟨by intro A hA; simp at hA, by intro A hA; simp at hA, ?_⟩
  simp

/-- `[1,3] = {1,2} ∪ {3}` is 3-good. -/
lemma good_base_three : IsGoodPartition (Finset.Icc 1 3) ({{1, 2}, {3}} : Finset (Finset ℕ)) := by
  have h12 : Disjoint (Finset.Icc 1 2) ({3} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_Icc] at hx
    simp only [Finset.mem_singleton] at hy
    omega
  have hg3 : GoodPart ({3} : Finset ℕ) := ⟨⟨3, by simp⟩, by simp, ⟨1, by norm_num⟩⟩
  have hun := good_partition_union good_base_two (good_partition_single hg3) h12
  have hset : Finset.Icc 1 2 ∪ ({3} : Finset ℕ) = Finset.Icc 1 3 := by decide
  rw [hset] at hun
  simpa using hun

/-- `[1,5] = {1,2} ∪ {3} ∪ {4,5}` is 3-good. -/
lemma good_base_five : IsGoodPartition (Finset.Icc 1 5)
    ({{1, 2}, {3}, {4, 5}} : Finset (Finset ℕ)) := by
  have hdisj : Disjoint (Finset.Icc 1 3) ({4, 5} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_Icc] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    omega
  have hg45 : GoodPart ({4, 5} : Finset ℕ) := pair_good_lt (by norm_num) (by norm_num : (4 : ℕ) + 5 = 3 ^ 2)
  have hun := good_partition_union good_base_three (good_partition_single hg45) hdisj
  have hset : Finset.Icc 1 3 ∪ ({4, 5} : Finset ℕ) = Finset.Icc 1 5 := by decide
  rw [hset] at hun
  simpa using hun

/-- **Core of Subcase 1.3a.**  Given a 3-good partition `base` of `[1, d-1]`,
    three pairwise distinct 3-good partitions of `[n]`, where `a = P - d` and
    `n = Q - 1 - a`. -/
lemma regime1_sub13a_core {P Q q s d n : ℕ} (hP : P = 3 ^ s) (hQ : Q = 3 ^ q)
    (hQodd : Odd Q) (hd1 : 1 ≤ d) (hd2 : 2 * (d + 1) < P) (hPQ : 3 * P ≤ Q)
    (ha6 : 6 ≤ P - d) (hn : n = Q - 1 - (P - d))
    (base : Finset (Finset ℕ)) (hbase : IsGoodPartition (Finset.Icc 1 (d - 1)) base) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      IsGoodPartition (Finset.Icc 1 n) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  have hPa : d ≤ P := by omega
  have hPpos : 0 < P := by omega
  -- the two swap pairs, with their elementwise ordering
  have hdlt : d < P - d := by omega
  have hd1lt : d + 1 < P - (d + 1) := by omega
  have hPd : P - d < P := by omega
  have hPd1 : P - (d + 1) < P := by omega
  have hPQR : P < Q - P := by omega
  have hPQne : P ≠ Q - P := by omega
  have hPQsum : P + (Q - P) = Q := by omega
  have hPsum1 : d + (P - d) = P := by omega
  have hPsum2 : d + 1 + (P - (d + 1)) = P := by omega
  -- `Tail (d-1) P` partitions `[d, P-d]`
  have hTailP : IsGoodPartition (Finset.Icc d (P - d)) (Tail (d - 1) P) := by
    have hodd : Odd P := by rw [hP]; exact Odd.pow (by decide : Odd 3)
    have h := Tail_good (d - 1) P s hP hodd (by omega)
    have hd1' : d - 1 + 1 = d := by omega
    have hd2' : P - 1 - (d - 1) = P - d := by omega
    rw [hd1', hd2'] at h
    exact h
  -- `Tail (P-d) Q` partitions `[P-d+1, n]`
  have hTailQ : IsGoodPartition (Finset.Icc (P - d + 1) (Q - 1 - (P - d))) (Tail (P - d) Q) :=
    Tail_good (P - d) Q q hQ hQodd (by omega)
  have hnR : Q - 1 - (P - d) = n := by omega
  -- assemble
  have hA0 : IsGoodPartition (Finset.Icc 1 (P - d)) (base ∪ Tail (d - 1) P) := by
    have hI : Finset.Icc 1 (P - d) = Finset.Icc 1 (d - 1) ∪ Finset.Icc d (P - d) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (d - 1)) (Finset.Icc d (P - d)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rw [Finset.mem_Icc] at hx hy
      omega
    rw [hI]
    exact good_partition_union hbase hTailP hdisj
  have hP0 : IsGoodPartition (Finset.Icc 1 n) (base ∪ Tail (d - 1) P ∪ Tail (P - d) Q) := by
    have hI : Finset.Icc 1 n = Finset.Icc 1 (P - d) ∪ Finset.Icc (P - d + 1) (Q - 1 - (P - d)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (P - d)) (Finset.Icc (P - d + 1) (Q - 1 - (P - d))) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rw [Finset.mem_Icc] at hx hy
      omega
    have hTailQ' : IsGoodPartition (Finset.Icc (P - d + 1) n) (Tail (P - d) Q) := hnR ▸ hTailQ
    have hdisj' : Disjoint (Finset.Icc 1 (P - d)) (Finset.Icc (P - d + 1) n) := hnR ▸ hdisj
    rw [hI, hnR]
    exact good_partition_union hA0 hTailQ' hdisj'
  -- the two swapped tail pairs
  have hp1 : ({d, P - d} : Finset ℕ) ∈ Tail (d - 1) P :=
    mem_Tail.mpr ⟨d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, rfl⟩
  have hp2 : ({d + 1, P - (d + 1)} : Finset ℕ) ∈ Tail (d - 1) P :=
    mem_Tail.mpr ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, rfl⟩
  have hpp : ({P, Q - P} : Finset ℕ) ∈ Tail (P - d) Q :=
    mem_Tail.mpr ⟨P, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, rfl⟩
  -- the replacement families
  set P2 : Finset (Finset ℕ) :=
    (base ∪ Tail (d - 1) P ∪ Tail (P - d) Q) \ {{d, P - d}, {P, Q - P}} ∪
      {{P}, {d, P - d, Q - P}} with hP2def
  set P3 : Finset (Finset ℕ) :=
    (base ∪ Tail (d - 1) P ∪ Tail (P - d) Q) \ {{d + 1, P - (d + 1)}, {P, Q - P}} ∪
      {{P}, {d + 1, P - (d + 1), Q - P}} with hP3def
  have hsub1 : ({{d, P - d}, {P, Q - P}} : Finset (Finset ℕ)) ⊆
      base ∪ Tail (d - 1) P ∪ Tail (P - d) Q := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hp1)))
    · exact Finset.mem_union.mpr (Or.inr hpp)
  have hsub2 : ({{d + 1, P - (d + 1)}, {P, Q - P}} : Finset (Finset ℕ)) ⊆
      base ∪ Tail (d - 1) P ∪ Tail (P - d) Q := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hp2)))
    · exact Finset.mem_union.mpr (Or.inr hpp)
  -- goodness of the new parts
  have gP : GoodPart ({P} : Finset ℕ) := by
    refine ⟨⟨P, by simp⟩, by simp, ⟨s, ?_⟩⟩
    rw [Finset.sum_singleton]; exact hP
  have hsum1 : d + (P - d) + (Q - P) = 3 ^ q := by omega
  have hsum2 : d + 1 + (P - (d + 1)) + (Q - P) = 3 ^ q := by omega
  have gT1 : GoodPart ({d, P - d, Q - P} : Finset ℕ) := triple_good_lt hdlt (by omega) hsum1
  have gT2 : GoodPart ({d + 1, P - (d + 1), Q - P} : Finset ℕ) := triple_good_lt hd1lt (by omega) hsum2
  have hdj1 : Disjoint ({P} : Finset ℕ) ({d, P - d, Q - P} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_singleton] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    omega
  have hdj2 : Disjoint ({P} : Finset ℕ) ({d + 1, P - (d + 1), Q - P} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_singleton] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    omega
  have hNG1 : ∀ A ∈ ({{P}, {d, P - d, Q - P}} : Finset (Finset ℕ)), GoodPart A := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    exact gP
    exact gT1
  have hNG2 : ∀ A ∈ ({{P}, {d + 1, P - (d + 1), Q - P}} : Finset (Finset ℕ)), GoodPart A := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    exact gP
    exact gT2
  have hND1 : ∀ A ∈ ({{P}, {d, P - d, Q - P}} : Finset (Finset ℕ)),
      ∀ B ∈ ({{P}, {d, P - d, Q - P}} : Finset (Finset ℕ)), A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hne
    · exact hdj1
    · exact hdj1.symm
    · exact absurd rfl hne
  have hND2 : ∀ A ∈ ({{P}, {d + 1, P - (d + 1), Q - P}} : Finset (Finset ℕ)),
      ∀ B ∈ ({{P}, {d + 1, P - (d + 1), Q - P}} : Finset (Finset ℕ)), A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hne
    · exact hdj2
    · exact hdj2.symm
    · exact absurd rfl hne
  -- the two covers (same underlying set of elements)
  have hcovEq1 : ({P} : Finset ℕ) ∪ {d, P - d, Q - P} = ({d, P - d} : Finset ℕ) ∪ {P, Q - P} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcovEq2 : ({P} : Finset ℕ) ∪ {d + 1, P - (d + 1), Q - P} =
      ({d + 1, P - (d + 1)} : Finset ℕ) ∪ {P, Q - P} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcov1 : ({{P}, {d, P - d, Q - P}} : Finset (Finset ℕ)).biUnion id =
      ({{d, P - d}, {P, Q - P}} : Finset (Finset ℕ)).biUnion id := by
    rw [biUnion_two, biUnion_two, hcovEq1]
  have hcov2 : ({{P}, {d + 1, P - (d + 1), Q - P}} : Finset (Finset ℕ)).biUnion id =
      ({{d + 1, P - (d + 1)}, {P, Q - P}} : Finset (Finset ℕ)).biUnion id := by
    rw [biUnion_two, biUnion_two, hcovEq2]
  have hP2good : IsGoodPartition (Finset.Icc 1 n) P2 := by
    rw [hP2def]
    exact replace_parts hP0 hsub1 hNG1 hND1 hcov1
  have hP3good : IsGoodPartition (Finset.Icc 1 n) P3 := by
    rw [hP3def]
    exact replace_parts hP0 hsub2 hNG2 hND2 hcov2
  -- distinctness via the part containing `Q - P`
  have hm1 : ({P, Q - P} : Finset ℕ) ∈ base ∪ Tail (d - 1) P ∪ Tail (P - d) Q :=
    Finset.mem_union.mpr (Or.inr hpp)
  have hm2 : ({d, P - d, Q - P} : Finset ℕ) ∈ P2 := by
    rw [hP2def]
    exact Finset.mem_union.mpr (Or.inr (by simp))
  have hm3 : ({d + 1, P - (d + 1), Q - P} : Finset ℕ) ∈ P3 := by
    rw [hP3def]
    exact Finset.mem_union.mpr (Or.inr (by simp))
  have h12 : base ∪ Tail (d - 1) P ∪ Tail (P - d) Q ≠ P2 := by
    refine ne_of_part_ne (x := Q - P) hP2good hm1 (by simp) hm2 (by simp) ?_
    intro h
    have hmem : (P : ℕ) ∈ ({P, Q - P} : Finset ℕ) := by simp
    rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have h13 : base ∪ Tail (d - 1) P ∪ Tail (P - d) Q ≠ P3 := by
    refine ne_of_part_ne (x := Q - P) hP3good hm1 (by simp) hm3 (by simp) ?_
    intro h
    have hmem : (P : ℕ) ∈ ({P, Q - P} : Finset ℕ) := by simp
    rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have h23 : P2 ≠ P3 := by
    refine ne_of_part_ne (x := Q - P) hP3good hm2 (by simp) hm3 (by simp) ?_
    intro h
    have hmem : (d : ℕ) ∈ ({d, P - d, Q - P} : Finset ℕ) := by simp
    rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  exact ⟨_, P2, P3, hP0, hP2good, hP3good, h12, h13, h23⟩

/-- **Subcase 1.3a**: `a = P - d` with `d ∈ {1,2,3,4,6}`, `9 ≤ P`, `3P ≤ Q`. -/
lemma regime1_sub13a {P Q q s d n : ℕ} (hP : P = 3 ^ s) (hQ : Q = 3 ^ q)
    (hQodd : Odd Q) (hP9 : 9 ≤ P)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6)
    (hbig : d ≤ 3 ∨ 27 ≤ P) (ha6 : 6 ≤ P - d) (hPQ : 3 * P ≤ Q)
    (hn : n = Q - 1 - (P - d)) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      IsGoodPartition (Finset.Icc 1 n) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 * (d + 1) < P := by
    rcases hbig with h | h <;> omega
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact regime1_sub13a_core hP hQ hQodd (by omega) hd2 hPQ ha6 hn ∅ good_empty
  · refine regime1_sub13a_core hP hQ hQodd (by omega) hd2 hPQ ha6 hn {{1}} ?_
    have h : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    rw [h]; exact good_base_one
  · refine regime1_sub13a_core hP hQ hQodd (by omega) hd2 hPQ ha6 hn {{1, 2}} ?_
    have h : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [h]; exact good_base_two
  · exact regime1_sub13a_core hP hQ hQodd (by omega) hd2 hPQ ha6 hn {{1, 2}, {3}} good_base_three
  · exact regime1_sub13a_core hP hQ hQodd (by omega) hd2 hPQ ha6 hn
      {{1, 2}, {3}, {4, 5}} good_base_five



/-! ## Regime 1, Subcase 1.3b: `a = P` -/

/-- `biUnion` over a five-element family. -/
lemma biUnion_five {A B C D E : Finset ℕ} :
    ({A, B, C, D, E} : Finset (Finset ℕ)).biUnion id = A ∪ B ∪ C ∪ D ∪ E := by
  simp [Finset.biUnion_insert]

/-- **Subcase 1.3b**: `a = P = 3^s` with `9 ≤ P` and `3P ≤ Q`. -/
lemma regime1_sub13b {P Q q s n : ℕ} (hP : P = 3 ^ s) (hQ : Q = 3 ^ q)
    (hQodd : Odd Q) (hP9 : 9 ≤ P) (hPQ : 3 * P ≤ Q) (hn : n = Q - 1 - P) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      IsGoodPartition (Finset.Icc 1 n) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  have hPodd : Odd P := by rw [hP]; exact Odd.pow (by decide : Odd 3)
  -- basic order facts
  have hP1 : 1 < P - 1 := by omega
  have hP2 : 2 < P - 2 := by omega
  have hP3 : 3 < P - 3 := by omega
  have hP4 : 4 < P - 4 := by omega
  have hP3lt : P - 3 < P := by omega
  have hP2lt : P - 2 < P := by omega
  have hP4lt : P - 4 < P := by omega
  have hQbig : 2 * P + 2 < Q := by omega
  have hQmid : P + 1 < Q - P - 1 := by omega
  have hsum3P : (P - 1) + P + (P + 1) = 3 ^ (s + 1) := by
    rw [hP, pow_succ]; omega
  have hsumP1 : 1 + 2 + (P - 3) = 3 ^ s := by omega
  have hsumP2 : 1 + 3 + (P - 4) = 3 ^ s := by omega
  have hsumQ1 : 3 + (P - 2) + (Q - P - 1) = 3 ^ q := by omega
  have hsumQ2 : 4 + (P - 3) + (Q - P - 1) = 3 ^ q := by omega
  -- the `P1` block: `[1,P-1]` by symmetric pairs plus the singleton `{P}`
  have hTailP : IsGoodPartition (Finset.Icc 1 (P - 1)) (Tail 0 P) := by
    have h := Tail_good 0 P s hP hPodd (by omega)
    have h1 : 0 + 1 = (1 : ℕ) := by norm_num
    have h2 : P - 1 - 0 = P - 1 := by omega
    rw [h1, h2] at h
    exact h
  have hgP : GoodPart ({P} : Finset ℕ) := ⟨⟨P, by simp⟩, by simp, ⟨s, by simp [hP]⟩⟩
  have hdjP : Disjoint (Finset.Icc 1 (P - 1)) ({P} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_Icc] at hx
    simp only [Finset.mem_singleton] at hy
    omega
  have hblk : IsGoodPartition (Finset.Icc 1 P) ({{P}} ∪ Tail 0 P) := by
    have hI : Finset.Icc 1 P = Finset.Icc 1 (P - 1) ∪ ({P} : Finset ℕ) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [hI, Finset.union_comm]
    exact good_partition_union (good_partition_single hgP) hTailP hdjP.symm
  have hTailQ : IsGoodPartition (Finset.Icc (P + 1) (Q - 1 - P)) (Tail P Q) :=
    Tail_good P Q q hQ hQodd (by omega)
  have hP0 : IsGoodPartition (Finset.Icc 1 n) ({{P}} ∪ Tail 0 P ∪ Tail P Q) := by
    have hI : Finset.Icc 1 n = Finset.Icc 1 P ∪ Finset.Icc (P + 1) (Q - 1 - P) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 P) (Finset.Icc (P + 1) (Q - 1 - P)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rw [Finset.mem_Icc] at hx hy
      omega
    have hnR : Q - 1 - P = n := by omega
    have hTailQ' : IsGoodPartition (Finset.Icc (P + 1) n) (Tail P Q) := hnR ▸ hTailQ
    have hdisj' : Disjoint (Finset.Icc 1 P) (Finset.Icc (P + 1) n) := hnR ▸ hdisj
    rw [hI, hnR]
    exact good_partition_union hblk hTailQ' hdisj'
  -- membership of the swapped parts
  have hq1 : ({1, P - 1} : Finset ℕ) ∈ Tail 0 P :=
    mem_Tail.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, rfl⟩
  have hq2 : ({2, P - 2} : Finset ℕ) ∈ Tail 0 P :=
    mem_Tail.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, rfl⟩
  have hq3 : ({3, P - 3} : Finset ℕ) ∈ Tail 0 P :=
    mem_Tail.mpr ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, rfl⟩
  have hq4 : ({4, P - 4} : Finset ℕ) ∈ Tail 0 P :=
    mem_Tail.mpr ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, rfl⟩
  have hqP : ({P} : Finset ℕ) ∈ {{P}} ∪ Tail 0 P := Finset.mem_union.mpr (Or.inl (by simp))
  have hqT : ({P + 1, Q - P - 1} : Finset ℕ) ∈ Tail P Q :=
    mem_Tail.mpr ⟨P + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, rfl⟩
  -- the new parts are good
  have g3P : GoodPart ({P - 1, P, P + 1} : Finset ℕ) :=
    triple_good_lt (by omega) (by omega) hsum3P
  have gA1 : GoodPart ({1, 2, P - 3} : Finset ℕ) :=
    triple_good_lt (by norm_num) (by omega) hsumP1
  have gA2 : GoodPart ({1, 3, P - 4} : Finset ℕ) :=
    triple_good_lt (by norm_num) (by omega) hsumP2
  have gB1 : GoodPart ({3, P - 2, Q - P - 1} : Finset ℕ) :=
    triple_good_lt (by omega) (by omega) hsumQ1
  have gB2 : GoodPart ({4, P - 3, Q - P - 1} : Finset ℕ) :=
    triple_good_lt (by omega) (by omega) hsumQ2
  -- distinctness of the new parts from each other
  have d3pA1 : Disjoint ({P - 1, P, P + 1} : Finset ℕ) ({1, 2, P - 3} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  have d3pB1 : Disjoint ({P - 1, P, P + 1} : Finset ℕ) ({3, P - 2, Q - P - 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  have dA1B1 : Disjoint ({1, 2, P - 3} : Finset ℕ) ({3, P - 2, Q - P - 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  have d3pA2 : Disjoint ({P - 1, P, P + 1} : Finset ℕ) ({1, 3, P - 4} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  have d3pB2 : Disjoint ({P - 1, P, P + 1} : Finset ℕ) ({4, P - 3, Q - P - 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  have dA2B2 : Disjoint ({1, 3, P - 4} : Finset ℕ) ({4, P - 3, Q - P - 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  -- set equalities for the two covers
  have hcovEq2 : ({P - 1, P, P + 1} : Finset ℕ) ∪ {1, 2, P - 3} ∪ {3, P - 2, Q - P - 1} =
      ({1, P - 1} : Finset ℕ) ∪ {2, P - 2} ∪ {3, P - 3} ∪ {P} ∪ {P + 1, Q - P - 1} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcovEq3 : ({P - 1, P, P + 1} : Finset ℕ) ∪ {1, 3, P - 4} ∪ {4, P - 3, Q - P - 1} =
      ({1, P - 1} : Finset ℕ) ∪ {3, P - 3} ∪ {4, P - 4} ∪ {P} ∪ {P + 1, Q - P - 1} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  -- the two subfamilies
  have hsub2 : ({{1, P - 1}, {2, P - 2}, {3, P - 3}, {P}, {P + 1, Q - P - 1}} :
      Finset (Finset ℕ)) ⊆ {{P}} ∪ Tail 0 P ∪ Tail P Q := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq1)))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq2)))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq3)))
    · exact Finset.mem_union.mpr (Or.inl hqP)
    · exact Finset.mem_union.mpr (Or.inr hqT)
  have hsub3 : ({{1, P - 1}, {3, P - 3}, {4, P - 4}, {P}, {P + 1, Q - P - 1}} :
      Finset (Finset ℕ)) ⊆ {{P}} ∪ Tail 0 P ∪ Tail P Q := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq1)))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq3)))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq4)))
    · exact Finset.mem_union.mpr (Or.inl hqP)
    · exact Finset.mem_union.mpr (Or.inr hqT)
  -- new families: goodness and pairwise disjointness
  have hNG2 : ∀ A ∈ ({{P - 1, P, P + 1}, {1, 2, P - 3}, {3, P - 2, Q - P - 1}} :
      Finset (Finset ℕ)), GoodPart A := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    exact g3P
    exact gA1
    exact gB1
  have hNG3 : ∀ A ∈ ({{P - 1, P, P + 1}, {1, 3, P - 4}, {4, P - 3, Q - P - 1}} :
      Finset (Finset ℕ)), GoodPart A := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    exact g3P
    exact gA2
    exact gB2
  have hND2 : ∀ A ∈ ({{P - 1, P, P + 1}, {1, 2, P - 3}, {3, P - 2, Q - P - 1}} :
      Finset (Finset ℕ)),
      ∀ B ∈ ({{P - 1, P, P + 1}, {1, 2, P - 3}, {3, P - 2, Q - P - 1}} : Finset (Finset ℕ)),
      A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact d3pA1
    · exact d3pB1
    · exact d3pA1.symm
    · exact absurd rfl hne
    · exact dA1B1
    · exact d3pB1.symm
    · exact dA1B1.symm
    · exact absurd rfl hne
  have hND3 : ∀ A ∈ ({{P - 1, P, P + 1}, {1, 3, P - 4}, {4, P - 3, Q - P - 1}} :
      Finset (Finset ℕ)),
      ∀ B ∈ ({{P - 1, P, P + 1}, {1, 3, P - 4}, {4, P - 3, Q - P - 1}} : Finset (Finset ℕ)),
      A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact d3pA2
    · exact d3pB2
    · exact d3pA2.symm
    · exact absurd rfl hne
    · exact dA2B2
    · exact d3pB2.symm
    · exact dA2B2.symm
    · exact absurd rfl hne
  have hcov2 : ({{P - 1, P, P + 1}, {1, 2, P - 3}, {3, P - 2, Q - P - 1}} :
      Finset (Finset ℕ)).biUnion id =
      ({{1, P - 1}, {2, P - 2}, {3, P - 3}, {P}, {P + 1, Q - P - 1}} :
        Finset (Finset ℕ)).biUnion id := by
    rw [biUnion_three, biUnion_five, hcovEq2]
  have hcov3 : ({{P - 1, P, P + 1}, {1, 3, P - 4}, {4, P - 3, Q - P - 1}} :
      Finset (Finset ℕ)).biUnion id =
      ({{1, P - 1}, {3, P - 3}, {4, P - 4}, {P}, {P + 1, Q - P - 1}} :
        Finset (Finset ℕ)).biUnion id := by
    rw [biUnion_three, biUnion_five, hcovEq3]
  -- assemble
  set P2 : Finset (Finset ℕ) :=
    ({{P}} ∪ Tail 0 P ∪ Tail P Q) \ {{1, P - 1}, {2, P - 2}, {3, P - 3}, {P}, {P + 1, Q - P - 1}} ∪
      {{P - 1, P, P + 1}, {1, 2, P - 3}, {3, P - 2, Q - P - 1}} with hP2def
  set P3 : Finset (Finset ℕ) :=
    ({{P}} ∪ Tail 0 P ∪ Tail P Q) \ {{1, P - 1}, {3, P - 3}, {4, P - 4}, {P}, {P + 1, Q - P - 1}} ∪
      {{P - 1, P, P + 1}, {1, 3, P - 4}, {4, P - 3, Q - P - 1}} with hP3def
  have hP2good : IsGoodPartition (Finset.Icc 1 n) P2 := by
    rw [hP2def]
    exact replace_parts hP0 hsub2 hNG2 hND2 hcov2
  have hP3good : IsGoodPartition (Finset.Icc 1 n) P3 := by
    rw [hP3def]
    exact replace_parts hP0 hsub3 hNG3 hND3 hcov3
  -- distinctness
  have hm0 : ({P + 1, Q - P - 1} : Finset ℕ) ∈ {{P}} ∪ Tail 0 P ∪ Tail P Q :=
    Finset.mem_union.mpr (Or.inr hqT)
  have hm2 : ({3, P - 2, Q - P - 1} : Finset ℕ) ∈ P2 := by
    rw [hP2def]
    exact Finset.mem_union.mpr (Or.inr (by simp))
  have hm3 : ({4, P - 3, Q - P - 1} : Finset ℕ) ∈ P3 := by
    rw [hP3def]
    exact Finset.mem_union.mpr (Or.inr (by simp))
  have h12 : ({{P}} ∪ Tail 0 P ∪ Tail P Q) ≠ P2 := by
    refine ne_of_part_ne (x := Q - P - 1) hP2good hm0 (by simp) hm2 (by simp) ?_
    intro h
    have hmem : (P + 1 : ℕ) ∈ ({P + 1, Q - P - 1} : Finset ℕ) := by simp
    rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have h13 : ({{P}} ∪ Tail 0 P ∪ Tail P Q) ≠ P3 := by
    refine ne_of_part_ne (x := Q - P - 1) hP3good hm0 (by simp) hm3 (by simp) ?_
    intro h
    have hmem : (P + 1 : ℕ) ∈ ({P + 1, Q - P - 1} : Finset ℕ) := by simp
    rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have h23 : P2 ≠ P3 := by
    refine ne_of_part_ne (x := Q - P - 1) hP3good hm2 (by simp) hm3 (by simp) ?_
    intro h
    have hmem : (3 : ℕ) ∈ ({3, P - 2, Q - P - 1} : Finset ℕ) := by simp
    rw [h] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  exact ⟨_, P2, P3, hP0, hP2good, hP3good, h12, h13, h23⟩

/-! ## Regime 1, Subcase 1.3c: the Triple-Pair Swap -/

/-- `A ≠ B` from an element of `A` missing from `B`. -/
lemma finset_ne_of_mem_not_mem {A B : Finset ℕ} {x : ℕ} (hx : x ∈ A) (hx' : x ∉ B) :
    A ≠ B := fun h => hx' (h ▸ hx)

/-- **Single Triple-Pair Swap.**  Replace the triple `{x,y,z}` of a 3-good
    partition `A0` of `[a]`, together with the tail pair `{s, Q-s}`, by the pair
    `{w,s}` (sum `3^r`) and the triple `{u,v,Q-s}` (sum `Q`), where
    `{u,v,w} = {x,y,z}`.  The result is again a 3-good partition of `[n]`, and it
    differs from `A0 ∪ Tail a Q` because `s` is paired with `w` rather than with
    `Q - s`. -/
lemma swap_one {a Q q n : ℕ} (hQ : Q = 3 ^ q) (hQodd : Odd Q)
    (ha : 2 * a ≤ Q - 3) (hQn : Q - 1 - a = n)
    {A0 : Finset (Finset ℕ)} (hA0 : IsGoodPartition (Finset.Icc 1 a) A0)
    {x y z u v w s r : ℕ}
    (htripIn : ({x, y, z} : Finset ℕ) ∈ A0)
    (htripEq : ({u, v, w} : Finset ℕ) = {x, y, z})
    (hsIn : ({s, Q - s} : Finset ℕ) ∈ Tail a Q)
    (gw : GoodPart ({w, s} : Finset ℕ))
    (guv : GoodPart ({u, v, Q - s} : Finset ℕ))
    (hws : w ≠ s) (huQ : u ≠ Q - s) (hvQ : v ≠ Q - s)
    (hdj : Disjoint ({w, s} : Finset ℕ) ({u, v, Q - s} : Finset ℕ))
    (hwa : w ≤ a) (hQs : a < Q - s) (hsQ : s ≠ Q - s) (hwsQ : w ≠ Q - s) :
    ∃ P1 P2 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      P1 ≠ P2 := by
  have hSP : IsGoodPartition (Finset.Icc (a + 1) (Q - 1 - a)) (Tail a Q) :=
    Tail_good a Q q hQ hQodd ha
  have hSdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (Q - 1 - a)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    rw [Finset.mem_Icc] at ht ht'
    omega
  have hP0 : IsGoodPartition (Finset.Icc 1 n) (A0 ∪ Tail a Q) := by
    have hI : Finset.Icc 1 n = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (Q - 1 - a) := by
      ext t
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hSP' : IsGoodPartition (Finset.Icc (a + 1) n) (Tail a Q) := hQn ▸ hSP
    have hSdisj' : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) n) := hQn ▸ hSdisj
    rw [hI, hQn]
    exact good_partition_union hA0 hSP' hSdisj'
  have hsub : ({{x, y, z}, {s, Q - s}} : Finset (Finset ℕ)) ⊆ A0 ∪ Tail a Q := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl htripIn)
    · exact Finset.mem_union.mpr (Or.inr hsIn)
  have hNG : ∀ A ∈ ({{w, s}, {u, v, Q - s}} : Finset (Finset ℕ)), GoodPart A := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    exact gw
    exact guv
  have hND : ∀ A ∈ ({{w, s}, {u, v, Q - s}} : Finset (Finset ℕ)),
      ∀ B ∈ ({{w, s}, {u, v, Q - s}} : Finset (Finset ℕ)), A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hne
    · exact hdj
    · exact hdj.symm
    · exact absurd rfl hne
  have hcovEq : ({w, s} : Finset ℕ) ∪ {u, v, Q - s} = ({u, v, w} : Finset ℕ) ∪ {s, Q - s} := by
    ext t
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hcov : ({{w, s}, {u, v, Q - s}} : Finset (Finset ℕ)).biUnion id =
      ({{x, y, z}, {s, Q - s}} : Finset (Finset ℕ)).biUnion id := by
    rw [biUnion_two, biUnion_two, hcovEq, htripEq]
  have hP1good : IsGoodPartition (Finset.Icc 1 n)
      ((A0 ∪ Tail a Q) \ {{x, y, z}, {s, Q - s}} ∪ {{w, s}, {u, v, Q - s}}) :=
    replace_parts hP0 hsub hNG hND hcov
  refine ⟨A0 ∪ Tail a Q, _, hP0, hP1good, ?_⟩
  -- distinctness: the part containing `s`
  refine ne_of_part_ne (x := s) hP1good
    (A := {s, Q - s}) (Finset.mem_union.mpr (Or.inr hsIn)) (by simp)
    (B := {w, s}) (Finset.mem_union.mpr (Or.inr (by simp))) (by simp) ?_
  refine Ne.symm (finset_ne_of_mem_not_mem (A := {w, s}) (B := {s, Q - s})
    (x := w) (by simp) ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega



/-- **Triple-Pair Swap (three outputs).**  As `swap_one`, applied simultaneously
    to the two tail pairs `{s1,Q-s1}` and `{s2,Q-s2}`, giving three pairwise
    distinct 3-good partitions of `[n]`. -/
lemma triple_pair_swap {a Q q n : ℕ} (hQ : Q = 3 ^ q) (hQodd : Odd Q)
    (ha : 2 * a ≤ Q - 3) (hQn : Q - 1 - a = n)
    {A0 : Finset (Finset ℕ)} (hA0 : IsGoodPartition (Finset.Icc 1 a) A0)
    {x y z u1 v1 w1 u2 v2 w2 s1 s2 : ℕ}
    (htripIn : ({x, y, z} : Finset ℕ) ∈ A0)
    (htripEq1 : ({u1, v1, w1} : Finset ℕ) = {x, y, z})
    (htripEq2 : ({u2, v2, w2} : Finset ℕ) = {x, y, z})
    (hs1In : ({s1, Q - s1} : Finset ℕ) ∈ Tail a Q)
    (hs2In : ({s2, Q - s2} : Finset ℕ) ∈ Tail a Q)
    (g1w : GoodPart ({w1, s1} : Finset ℕ))
    (g1uv : GoodPart ({u1, v1, Q - s1} : Finset ℕ))
    (g2w : GoodPart ({w2, s2} : Finset ℕ))
    (g2uv : GoodPart ({u2, v2, Q - s2} : Finset ℕ))
    (d1w : Disjoint ({w1, s1} : Finset ℕ) ({u1, v1, Q - s1} : Finset ℕ))
    (d2w : Disjoint ({w2, s2} : Finset ℕ) ({u2, v2, Q - s2} : Finset ℕ))
    (hw1a : w1 ≤ a) (hw2a : w2 ≤ a)
    (hQs1 : a < Q - s1) (hQs2 : a < Q - s2)
    (hs1ne : s1 ≠ Q - s1) (hs2ne : s2 ≠ Q - s2)
    (hw1Q : w1 ≠ Q - s1) (hw2Q : w2 ≠ Q - s2)
    (hw1s1 : w1 ≠ s1) (hw2s2 : w2 ≠ s2)
    (hs12 : s1 < s2) (hs1h : 2 * s1 < Q) (hs2h : 2 * s2 < Q) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      IsGoodPartition (Finset.Icc 1 n) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  have hSP : IsGoodPartition (Finset.Icc (a + 1) (Q - 1 - a)) (Tail a Q) :=
    Tail_good a Q q hQ hQodd ha
  have hSdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (Q - 1 - a)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    rw [Finset.mem_Icc] at ht ht'
    omega
  -- tail-membership consequences for `s1`, `s2`
  have hs1ge : a + 1 ≤ s1 := by
    obtain ⟨k, hk, hlt, hAk⟩ := mem_Tail.mp hs1In
    rw [Finset.mem_Icc] at hk
    have : (s1 : ℕ) ∈ ({s1, Q - s1} : Finset ℕ) := by simp
    rw [hAk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  have hs2ge : a + 1 ≤ s2 := by
    obtain ⟨k, hk, hlt, hAk⟩ := mem_Tail.mp hs2In
    rw [Finset.mem_Icc] at hk
    have : (s2 : ℕ) ∈ ({s2, Q - s2} : Finset ℕ) := by simp
    rw [hAk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  have hP0 : IsGoodPartition (Finset.Icc 1 n) (A0 ∪ Tail a Q) := by
    have hI : Finset.Icc 1 n = Finset.Icc 1 a ∪ Finset.Icc (a + 1) (Q - 1 - a) := by
      ext t
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hSP' : IsGoodPartition (Finset.Icc (a + 1) n) (Tail a Q) := hQn ▸ hSP
    have hSdisj' : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) n) := hQn ▸ hSdisj
    rw [hI, hQn]
    exact good_partition_union hA0 hSP' hSdisj'
  -- helper: build one replacement
  have hbuild : ∀ (u v w s : ℕ), ({u, v, w} : Finset ℕ) = {x, y, z} →
      ({s, Q - s} : Finset ℕ) ∈ Tail a Q →
      GoodPart ({w, s} : Finset ℕ) → GoodPart ({u, v, Q - s} : Finset ℕ) →
      Disjoint ({w, s} : Finset ℕ) ({u, v, Q - s} : Finset ℕ) →
      IsGoodPartition (Finset.Icc 1 n)
        ((A0 ∪ Tail a Q) \ {{x, y, z}, {s, Q - s}} ∪ {{w, s}, {u, v, Q - s}}) := by
    intro u v w s htripEq hsIn gw guv hdj
    have hsub : ({{x, y, z}, {s, Q - s}} : Finset (Finset ℕ)) ⊆ A0 ∪ Tail a Q := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact Finset.mem_union.mpr (Or.inl htripIn)
      · exact Finset.mem_union.mpr (Or.inr hsIn)
    have hNG : ∀ A ∈ ({{w, s}, {u, v, Q - s}} : Finset (Finset ℕ)), GoodPart A := by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      exact gw
      exact guv
    have hND : ∀ A ∈ ({{w, s}, {u, v, Q - s}} : Finset (Finset ℕ)),
        ∀ B ∈ ({{w, s}, {u, v, Q - s}} : Finset (Finset ℕ)), A ≠ B → Disjoint A B := by
      intro A hA B hB hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl hne
      · exact hdj
      · exact hdj.symm
      · exact absurd rfl hne
    have hcovEq : ({w, s} : Finset ℕ) ∪ {u, v, Q - s} =
        ({u, v, w} : Finset ℕ) ∪ {s, Q - s} := by
      ext t
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hcov : ({{w, s}, {u, v, Q - s}} : Finset (Finset ℕ)).biUnion id =
        ({{x, y, z}, {s, Q - s}} : Finset (Finset ℕ)).biUnion id := by
      rw [biUnion_two, biUnion_two, hcovEq, htripEq]
    exact replace_parts hP0 hsub hNG hND hcov
  set P2 : Finset (Finset ℕ) :=
    (A0 ∪ Tail a Q) \ {{x, y, z}, {s1, Q - s1}} ∪ {{w1, s1}, {u1, v1, Q - s1}} with hP2def
  set P3 : Finset (Finset ℕ) :=
    (A0 ∪ Tail a Q) \ {{x, y, z}, {s2, Q - s2}} ∪ {{w2, s2}, {u2, v2, Q - s2}} with hP3def
  have hP2good : IsGoodPartition (Finset.Icc 1 n) P2 :=
    hbuild u1 v1 w1 s1 htripEq1 hs1In g1w g1uv d1w
  have hP3good : IsGoodPartition (Finset.Icc 1 n) P3 :=
    hbuild u2 v2 w2 s2 htripEq2 hs2In g2w g2uv d2w
  have hm2 : ({w1, s1} : Finset ℕ) ∈ P2 := by
    rw [hP2def]; exact Finset.mem_union.mpr (Or.inr (by simp))
  have hm3 : ({w2, s2} : Finset ℕ) ∈ P3 := by
    rw [hP3def]; exact Finset.mem_union.mpr (Or.inr (by simp))
  have hm3' : ({s1, Q - s1} : Finset ℕ) ∈ P3 := by
    rw [hP3def]
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_union.mpr (Or.inr hs1In), ?_⟩
    intro hcon
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcon
    rcases hcon with hcon | hcon
    · -- `{s1, Q-s1} = {x,y,z}`: then `s1 ∈ A0`, hence `s1 ≤ a`, contradicting `a < s1`
      have h1 : (s1 : ℕ) ∈ ({x, y, z} : Finset ℕ) := by
        have : (s1 : ℕ) ∈ ({s1, Q - s1} : Finset ℕ) := by simp
        rwa [hcon] at this
      have h2 : (s1 : ℕ) ∈ Finset.Icc 1 a := part_subset hA0 htripIn h1
      rw [Finset.mem_Icc] at h2
      omega
    · -- `{s1, Q-s1} = {s2, Q-s2}`: then `s1 = Q - s2` (impossible: `s1 < s2 ≤ Q - s2`)
      have h1 : (s1 : ℕ) ∈ ({s2, Q - s2} : Finset ℕ) := by
        have : (s1 : ℕ) ∈ ({s1, Q - s1} : Finset ℕ) := by simp
        rwa [hcon] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      omega
  refine ⟨A0 ∪ Tail a Q, P2, P3, hP0, hP2good, hP3good, ?_, ?_, ?_⟩
  · -- `P1 ≠ P2`: `s1` leaves the tail
    refine ne_of_part_ne (x := s1) hP2good
      (A := {s1, Q - s1}) (Finset.mem_union.mpr (Or.inr hs1In)) (by simp) hm2 (by simp) ?_
    refine Ne.symm (finset_ne_of_mem_not_mem (A := {w1, s1}) (B := {s1, Q - s1})
      (x := w1) (by simp) ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · -- `P1 ≠ P3`
    refine ne_of_part_ne (x := s2) hP3good
      (A := {s2, Q - s2}) (Finset.mem_union.mpr (Or.inr hs2In)) (by simp) hm3 (by simp) ?_
    refine Ne.symm (finset_ne_of_mem_not_mem (A := {w2, s2}) (B := {s2, Q - s2})
      (x := w2) (by simp) ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · -- `P2 ≠ P3`: in `P3`, `s1` still sits with `Q - s1`
    refine ne_of_part_ne (x := s1) hP3good
      (A := {w1, s1}) hm2 (by simp) (B := {s1, Q - s1}) hm3' (by simp) ?_
    refine finset_ne_of_mem_not_mem (A := {w1, s1}) (B := {s1, Q - s1}) (x := w1)
      (by simp) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega



/-! ## Regime 1, Subcase 1.3d: `a ∈ {T+1, T+2, T+3, T+5}` -/

/-- `Tail` over a two-element window is a good partition of that window. -/
lemma tail_of_window {a Q q : ℕ} (hQ : Q = 3 ^ q) (hQodd : Odd Q) (ha : 2 * a ≤ Q - 3) :
    IsGoodPartition (Finset.Icc (a + 1) (Q - 1 - a)) (Tail a Q) :=
  Tail_good a Q q hQ hQodd ha

/-- **Subcase 1.3d, first part**: `a = T + 1`, `a = T + 2` or `a = T + 5`, so
    `n = T + j` with `j ∈ {T-2, T-3, T-6}` (`j ≥ 7`, `j % 3 ≠ 2`). -/
lemma regime1_sub13d_centered {n T j t : ℕ} (hT : T = 3 ^ t) (hT27 : 27 ≤ T)
    (hn : n = T + j) (hj : j = T - 2 ∨ j = T - 3 ∨ j = T - 6) :
    ∃ P1 P2 P3 : Finset (Finset ℕ),
      IsGoodPartition (Finset.Icc 1 n) P1 ∧
      IsGoodPartition (Finset.Icc 1 n) P2 ∧
      IsGoodPartition (Finset.Icc 1 n) P3 ∧
      P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  have hj7 : 7 ≤ j := by rcases hj with h | h | h <;> omega
  have hjT : j < T := by rcases hj with h | h | h <;> omega
  -- `j % 3 ≠ 2`: `j ≡ T - 2, T - 3, T - 6 (mod 3)` and `3 ∣ T`
  have hT3 : T % 3 = 0 := by
    rcases t with _ | t'
    · rw [hT, pow_zero] at hT27; omega
    · rw [hT, pow_succ, Nat.mul_comm]
      exact Nat.mul_mod_right 3 (3 ^ t')
  have hjmod : j % 3 ≠ 2 := by
    rcases hj with h | h | h <;> subst h <;> omega
  obtain ⟨P, hP⟩ := (lemma5_all (T - j - 1)).1
  exact centered_split_three t T j n hT hn hj7 hjT hjmod hP

end ProofGen.GurvichNaumova
