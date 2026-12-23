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
module

public import ProofGen.Conjecture395a.Graph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
ProofGen/Conjecture395a/Gamma2 - `γ₂(C) ≥ 24`

Every 2-dominating set contains all fourteen leaves and meets each nine-vertex gadget in
at least five vertices.  The gadget bound is reduced to an eight-inequality arithmetic
lemma (`gadget_arith`) over nine binary membership indicators.
-/

@[expose] public section

namespace ProofGen.WOWII395a

open SimpleGraph
open scoped BigOperators

set_option linter.style.longLine false
set_option maxRecDepth 10000

/-! ## Two-domination -/

/-- `D` is a 2-dominating set: every vertex outside `D` has at least two neighbours in `D`. -/
def IsTwoDom (D : Finset (Fin 33)) : Prop :=
  ∀ v : Fin 33, v ∉ D → 2 ≤ (D.filter (C.Adj v)).card

/-- The 2-domination number. -/
noncomputable def gamma2 : ℕ :=
  sInf {n : ℕ | ∃ D : Finset (Fin 33), IsTwoDom D ∧ D.card = n}

/-! ## Local gadget model -/

/-- First block vertices `1,...,9`, indexed locally by `0,...,8`. -/
def block1 : Fin 9 → Fin 33 := ![1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- Second block vertices `10,...,18`, indexed locally by `0,...,8`. -/
def block2 : Fin 9 → Fin 33 := ![10, 11, 12, 13, 14, 15, 16, 17, 18]

/-- Local neighbour sets of the nine-vertex gadget. -/
def localNbrs : Fin 9 → Finset (Fin 9) :=
  ![{3, 4, 5}, {3, 4, 5}, {3, 4, 6},
    {0, 1, 2}, {0, 1, 2}, {0, 1, 7},
    {2, 8}, {5, 8}, {6, 7}]

theorem localNbrs_val_0 : localNbrs 0 = {3, 4, 5} := by decide
theorem localNbrs_val_1 : localNbrs 1 = {3, 4, 5} := by decide
theorem localNbrs_val_2 : localNbrs 2 = {3, 4, 6} := by decide
theorem localNbrs_val_3 : localNbrs 3 = {0, 1, 2} := by decide
theorem localNbrs_val_4 : localNbrs 4 = {0, 1, 2} := by decide
theorem localNbrs_val_5 : localNbrs 5 = {0, 1, 7} := by decide
theorem localNbrs_val_6 : localNbrs 6 = {2, 8} := by decide
theorem localNbrs_val_7 : localNbrs 7 = {5, 8} := by decide

theorem block1_inj : Function.Injective block1 := by decide
theorem block2_inj : Function.Injective block2 := by decide

theorem block1_image : (Finset.univ.image block1) = B1 := by decide
theorem block2_image : (Finset.univ.image block2) = B2 := by decide

theorem block1_adj : ∀ i j : Fin 9, C.Adj (block1 i) (block1 j) ↔ j ∈ localNbrs i := by
  decide

theorem block2_adj : ∀ i j : Fin 9, C.Adj (block2 i) (block2 j) ↔ j ∈ localNbrs i := by
  decide

theorem block1_internal : ∀ (i : Fin 9), i ≠ 8 → ∀ (u : Fin 33),
    C.Adj (block1 i) u → u ∈ B1 := by decide

theorem block2_internal : ∀ (i : Fin 9), i ≠ 8 → ∀ (u : Fin 33),
    C.Adj (block2 i) u → u ∈ B2 := by decide

theorem block1_mem_B1 : ∀ i : Fin 9, block1 i ∈ B1 := by decide
theorem block2_mem_B2 : ∀ i : Fin 9, block2 i ∈ B2 := by decide

/-- If all neighbours of `b i` lie in the image of `b`, the number of neighbours in `S`
is the sum of the membership indicators over the local neighbour set. -/
theorem count_neighbors_eq (S : Finset (Fin 33)) (b : Fin 9 → Fin 33)
    (hb : Function.Injective b) (i : Fin 9)
    (hadj : ∀ j : Fin 9, C.Adj (b i) (b j) ↔ j ∈ localNbrs i)
    (hint : ∀ u : Fin 33, C.Adj (b i) u → u ∈ Finset.univ.image b) :
    (S.filter (C.Adj (b i))).card =
      ∑ j ∈ localNbrs i, (if b j ∈ S then 1 else 0) := by
  have heq : S.filter (C.Adj (b i)) =
      ((localNbrs i).image b).filter (fun u => u ∈ S) := by
    ext u
    constructor
    · intro hu
      obtain ⟨huS, hadju⟩ := Finset.mem_filter.mp hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hint u hadju)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, (hadj j).mp hadju, rfl⟩, huS⟩
    · intro hu
      obtain ⟨himage, huS⟩ := Finset.mem_filter.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp himage
      exact Finset.mem_filter.mpr ⟨huS, (hadj j).mpr hj⟩
  rw [heq]
  have hfilter : ((localNbrs i).image b).filter (fun u => u ∈ S) =
      ((localNbrs i).filter (fun j => b j ∈ S)).image b := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hS⟩
      exact ⟨j, ⟨hj, hS⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hS⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hS⟩
  rw [hfilter, Finset.card_image_of_injective _ hb, Finset.card_eq_sum_ones,
    Finset.sum_filter]

/-- The arithmetic core of the gadget bound: nine binary indicators satisfying the
eight local two-domination inequalities cannot have sum at most four. -/
theorem gadget_arith (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℕ)
    (b0 : x0 ≤ 1) (_b1 : x1 ≤ 1) (_b2 : x2 ≤ 1) (_b3 : x3 ≤ 1) (_b4 : x4 ≤ 1)
    (b5 : x5 ≤ 1) (b6 : x6 ≤ 1) (_b7 : x7 ≤ 1) (b8 : x8 ≤ 1)
    (h0 : 2 ≤ 2 * x0 + x3 + x4 + x5)
    (h1 : 2 ≤ 2 * x1 + x3 + x4 + x5)
    (h2 : 2 ≤ 2 * x2 + x3 + x4 + x6)
    (h3 : 2 ≤ 2 * x3 + x0 + x1 + x2)
    (h4 : 2 ≤ 2 * x4 + x0 + x1 + x2)
    (h5 : 2 ≤ 2 * x5 + x0 + x1 + x7)
    (h6 : 2 ≤ 2 * x6 + x2 + x8)
    (h7 : 2 ≤ 2 * x7 + x5 + x8)
    (s : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 ≤ 4) : False := by
  omega

/-- Any set `S` satisfying the eight non-articulation two-domination inequalities in a
block contains at least five block vertices. -/
theorem gadget_bound (S : Finset (Fin 33)) (b : Fin 9 → Fin 33)
    (hb : Function.Injective b)
    (hS : S ⊆ Finset.univ.image b)
    (hadj : ∀ i j : Fin 9, C.Adj (b i) (b j) ↔ j ∈ localNbrs i)
    (hint : ∀ i : Fin 9, i ≠ 8 → ∀ u : Fin 33,
      C.Adj (b i) u → u ∈ Finset.univ.image b)
    (hdom : ∀ i : Fin 9, i ≠ 8 → b i ∉ S →
      2 ≤ (S.filter (C.Adj (b i))).card) :
    5 ≤ S.card := by
  let x : Fin 9 → ℕ := fun i => if b i ∈ S then 1 else 0
  have hxle : ∀ i, x i ≤ 1 := by
    intro i
    dsimp [x]
    split_ifs <;> omega
  have hcnt : ∀ i : Fin 9, i ≠ 8 →
      (S.filter (C.Adj (b i))).card = ∑ j ∈ localNbrs i, x j := by
    intro i hi
    exact count_neighbors_eq S b hb i (hadj i) (hint i hi)
  have hineq : ∀ i : Fin 9, i ≠ 8 →
      2 ≤ 2 * x i + ∑ j ∈ localNbrs i, x j := by
    intro i hi
    by_cases hbi : b i ∈ S
    · have hxi : x i = 1 := by simp [x, hbi]
      have hnonneg : 0 ≤ ∑ j ∈ localNbrs i, x j := Nat.zero_le _
      omega
    · have hxi : x i = 0 := by simp [x, hbi]
      have h2 := hdom i hi hbi
      have hc := hcnt i hi
      omega
  have hcard : S.card = ∑ i : Fin 9, x i := by
    have hSeq : S = (Finset.univ.filter fun i : Fin 9 => b i ∈ S).image b := by
      ext u
      constructor
      · intro hu
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hS hu)
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
      · intro hu
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        exact (Finset.mem_filter.mp hi).2
    rw [hSeq, Finset.card_image_of_injective _ hb, Finset.card_eq_sum_ones,
      Finset.sum_filter]
  have hsum : (∑ i : Fin 9, x i) =
      x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 := by
    simp [Fin.sum_univ_succ, add_assoc]
  have h0 : 2 ≤ 2 * x 0 + x 3 + x 4 + x 5 := by
    simpa [localNbrs_val_0, add_assoc] using hineq 0 (by decide)
  have h1 : 2 ≤ 2 * x 1 + x 3 + x 4 + x 5 := by
    simpa [localNbrs_val_1, add_assoc] using hineq 1 (by decide)
  have h2 : 2 ≤ 2 * x 2 + x 3 + x 4 + x 6 := by
    simpa [localNbrs_val_2, add_assoc] using hineq 2 (by decide)
  have h3 : 2 ≤ 2 * x 3 + x 0 + x 1 + x 2 := by
    simpa [localNbrs_val_3, add_assoc] using hineq 3 (by decide)
  have h4 : 2 ≤ 2 * x 4 + x 0 + x 1 + x 2 := by
    simpa [localNbrs_val_4, add_assoc] using hineq 4 (by decide)
  have h5 : 2 ≤ 2 * x 5 + x 0 + x 1 + x 7 := by
    simpa [localNbrs_val_5, add_assoc] using hineq 5 (by decide)
  have h6 : 2 ≤ 2 * x 6 + x 2 + x 8 := by
    simpa [localNbrs_val_6, add_assoc] using hineq 6 (by decide)
  have h7 : 2 ≤ 2 * x 7 + x 5 + x 8 := by
    simpa [localNbrs_val_7, add_assoc] using hineq 7 (by decide)
  by_contra hlt
  push Not at hlt
  have hs : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 ≤ 4 := by
    rw [← hsum, ← hcard]
    omega
  exact gadget_arith (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
    (hxle 0) (hxle 1) (hxle 2) (hxle 3) (hxle 4) (hxle 5) (hxle 6) (hxle 7) (hxle 8)
    h0 h1 h2 h3 h4 h5 h6 h7 hs

/-! ## Bounds for the two blocks -/

theorem block1_bound (D : Finset (Fin 33)) (hD : IsTwoDom D) :
    5 ≤ (D ∩ B1).card := by
  refine gadget_bound (D ∩ B1) block1 block1_inj ?_ block1_adj ?_ ?_
  · rw [block1_image]
    exact Finset.inter_subset_right
  · intro i hi u hadj
    rw [block1_image]
    exact block1_internal i hi u hadj
  · intro i hi hbi
    have hnotD : block1 i ∉ D := by
      intro hmem
      exact hbi (Finset.mem_inter.mpr ⟨hmem, block1_mem_B1 i⟩)
    have h2 := hD (block1 i) hnotD
    have hfilter : D.filter (C.Adj (block1 i)) =
        (D ∩ B1).filter (C.Adj (block1 i)) := by
      ext u
      constructor
      · intro hu
        obtain ⟨huD, hadju⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨huD, block1_internal i hi u hadju⟩, hadju⟩
      · intro hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_filter]
        exact ⟨(Finset.mem_inter.mp hu.1).1, hu.2⟩
    rw [hfilter] at h2
    exact h2

theorem block2_bound (D : Finset (Fin 33)) (hD : IsTwoDom D) :
    5 ≤ (D ∩ B2).card := by
  refine gadget_bound (D ∩ B2) block2 block2_inj ?_ block2_adj ?_ ?_
  · rw [block2_image]
    exact Finset.inter_subset_right
  · intro i hi u hadj
    rw [block2_image]
    exact block2_internal i hi u hadj
  · intro i hi hbi
    have hnotD : block2 i ∉ D := by
      intro hmem
      exact hbi (Finset.mem_inter.mpr ⟨hmem, block2_mem_B2 i⟩)
    have h2 := hD (block2 i) hnotD
    have hfilter : D.filter (C.Adj (block2 i)) =
        (D ∩ B2).filter (C.Adj (block2 i)) := by
      ext u
      constructor
      · intro hu
        obtain ⟨huD, hadju⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨huD, block2_internal i hi u hadju⟩, hadju⟩
      · intro hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_filter]
        exact ⟨(Finset.mem_inter.mp hu.1).1, hu.2⟩
    rw [hfilter] at h2
    exact h2

/-! ## Leaves and the lower bound `γ₂(C) ≥ 24` -/

theorem leaf_adj : ∀ (v : Fin 33), v ∈ Leaf → ∀ u : Fin 33,
    C.Adj v u ↔ u = 0 := by decide

theorem Leaf_subset_of_twoDom (D : Finset (Fin 33)) (hD : IsTwoDom D) : Leaf ⊆ D := by
  intro v hv
  by_contra hvD
  have h2 := hD v hvD
  have hsub : D.filter (C.Adj v) ⊆ ({0} : Finset (Fin 33)) := by
    intro u hu
    rw [Finset.mem_singleton]
    exact (leaf_adj v hv u).mp (Finset.mem_filter.mp hu).2
  have hle : (D.filter (C.Adj v)).card ≤ 1 := by
    have := Finset.card_le_card hsub
    simpa using this
  omega

theorem card_of_twoDom (D : Finset (Fin 33)) (hD : IsTwoDom D) : 24 ≤ D.card := by
  have hleaf : Leaf ⊆ D := Leaf_subset_of_twoDom D hD
  have hb1 : 5 ≤ (D ∩ B1).card := block1_bound D hD
  have hb2 : 5 ≤ (D ∩ B2).card := block2_bound D hD
  have hsub : Leaf ∪ (D ∩ B1) ∪ (D ∩ B2) ⊆ D := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact hleaf hx
    · exact (Finset.mem_inter.mp hx).1
    · exact (Finset.mem_inter.mp hx).1
  have hd_leaf_b1 : Disjoint Leaf (D ∩ B1) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxD
    have hxB1 := (Finset.mem_inter.mp hxD).2
    have hx' : x ∈ Leaf ∩ B1 := Finset.mem_inter.mpr ⟨hx, hxB1⟩
    have h0 : (Leaf ∩ B1 : Finset (Fin 33)) = ∅ := by decide
    rw [h0] at hx'
    simp at hx'
  have hd_leaf_b2 : Disjoint Leaf (D ∩ B2) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxD
    have hxB2 := (Finset.mem_inter.mp hxD).2
    have hx' : x ∈ Leaf ∩ B2 := Finset.mem_inter.mpr ⟨hx, hxB2⟩
    have h0 : (Leaf ∩ B2 : Finset (Fin 33)) = ∅ := by decide
    rw [h0] at hx'
    simp at hx'
  have hd_b1_b2 : Disjoint (D ∩ B1) (D ∩ B2) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have hx1 := (Finset.mem_inter.mp hx).2
    have hy2 := (Finset.mem_inter.mp hy).2
    have hx' : x ∈ B1 ∩ B2 := Finset.mem_inter.mpr ⟨hx1, hy2⟩
    have h0 : (B1 ∩ B2 : Finset (Fin 33)) = ∅ := by decide
    rw [h0] at hx'
    simp at hx'
  have hcardle := Finset.card_le_card hsub
  have hdisj_union : Disjoint (Leaf ∪ (D ∩ B1)) (D ∩ B2) := by
    rw [Finset.disjoint_union_left]
    exact ⟨hd_leaf_b2, hd_b1_b2⟩
  rw [Finset.card_union_of_disjoint hdisj_union,
    Finset.card_union_of_disjoint hd_leaf_b1, Leaf_card] at hcardle
  omega

theorem gamma2_ge : 24 ≤ gamma2 := by
  refine le_csInf ?ne ?_
  · refine ⟨33, Finset.univ, ?_, rfl⟩
    intro v hv
    simp at hv
  · rintro n ⟨D, hD, rfl⟩
    exact card_of_twoDom D hD

end ProofGen.WOWII395a
