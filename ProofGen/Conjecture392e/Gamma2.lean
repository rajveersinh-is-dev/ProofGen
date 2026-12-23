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

public import ProofGen.Conjecture392e.Graph
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-!
ProofGen/Conjecture392e/Gamma2 — `γ₂(C) = 11`

Every 2-dominating set meets each nine-vertex block in at least five vertices (`block1_lemma`,
`block2_lemma`) and contains the leaf, so
`γ₂(C) ≥ 11`; an explicit eleven-vertex set gives the reverse inequality.
-/

@[expose] public section

namespace ProofGen.WOWII392e

open SimpleGraph

/-! ## Neighbourhood lists and counting

The block lemmas below are finite checks over the `2⁹` subsets of a block.  To keep the kernel's
evaluation cheap the neighbours are listed as plain `List`s and counted with `List.countP`. -/

/-- The block-local neighbour lists of the block vertices; the hub `0` appears only through the
articulation vertices `8` and `17`, where the block argument removes it again. -/
def nbl (v : Fin 20) : List (Fin 20) :=
  if v = 19 then [13, 14, 18] else
  if v = 18 then [17, 19] else
  if v = 17 then [16, 18] else
  if v = 16 then [15, 17] else
  if v = 15 then [11, 12, 16] else
  if v = 14 then [11, 12, 19] else
  if v = 13 then [11, 12, 19] else
  if v = 12 then [13, 14, 15] else
  if v = 11 then [13, 14, 15] else
  if v = 10 then [4, 5, 9] else
  if v = 9 then [8, 10] else
  if v = 8 then [7, 9] else
  if v = 7 then [6, 8] else
  if v = 6 then [2, 3, 7] else
  if v = 5 then [2, 3, 10] else
  if v = 4 then [2, 3, 10] else
  if v = 3 then [4, 5, 6] else
  if v = 2 then [4, 5, 6] else
  if v = 1 then [0] else
  [1, 8, 17]

/-- Counting the neighbours of `v` inside a vertex set `S` via a neighbour list. -/
theorem card_filter_list (l : List (Fin 20)) (D : Finset (Fin 20)) (hl : l.Nodup) :
    (D.filter (fun u => u ∈ l)).card = l.countP (fun u => u ∈ D) := by
  have h1 : D.filter (fun u => u ∈ l) = l.toFinset.filter (fun u => u ∈ D) := by
    ext u
    simp only [Finset.mem_filter, List.mem_toFinset]
    tauto
  rw [h1]
  have h2 : l.toFinset.filter (fun u => u ∈ D) = (l.filter (fun u => u ∈ D)).toFinset := by
    ext u
    simp [Finset.mem_filter, List.mem_toFinset, List.mem_filter]
  rw [h2, List.toFinset_card_of_nodup (hl.filter _), List.countP_eq_length_filter]

theorem nbl_nodup : ∀ v : Fin 20, (nbl v).Nodup := by decide

theorem nbl_adj_B1 : ∀ v ∈ B1, v ≠ (8 : Fin 20) → ∀ u, u ∈ nbl v ↔ C.Adj v u := by decide

theorem nbl_adj_B2 : ∀ v ∈ B2, v ≠ (17 : Fin 20) → ∀ u, u ∈ nbl v ↔ C.Adj v u := by decide

theorem nbl_adj_eight : ∀ u, u ∈ nbl 8 ↔ (C.Adj 8 u ∧ u ≠ (0 : Fin 20)) := by decide

theorem nbl_adj_seventeen : ∀ u, u ∈ nbl 17 ↔ (C.Adj 17 u ∧ u ≠ (0 : Fin 20)) := by decide

theorem nbl_val_2 : nbl 2 = [4, 5, 6] := by decide
theorem nbl_val_3 : nbl 3 = [4, 5, 6] := by decide
theorem nbl_val_4 : nbl 4 = [2, 3, 10] := by decide
theorem nbl_val_5 : nbl 5 = [2, 3, 10] := by decide
theorem nbl_val_6 : nbl 6 = [2, 3, 7] := by decide
theorem nbl_val_7 : nbl 7 = [6, 8] := by decide
theorem nbl_val_8 : nbl 8 = [7, 9] := by decide
theorem nbl_val_9 : nbl 9 = [8, 10] := by decide
theorem nbl_val_10 : nbl 10 = [4, 5, 9] := by decide
theorem nbl_val_11 : nbl 11 = [13, 14, 15] := by decide
theorem nbl_val_12 : nbl 12 = [13, 14, 15] := by decide
theorem nbl_val_13 : nbl 13 = [11, 12, 19] := by decide
theorem nbl_val_14 : nbl 14 = [11, 12, 19] := by decide
theorem nbl_val_15 : nbl 15 = [11, 12, 16] := by decide
theorem nbl_val_16 : nbl 16 = [15, 17] := by decide
theorem nbl_val_17 : nbl 17 = [16, 18] := by decide
theorem nbl_val_18 : nbl 18 = [17, 19] := by decide
theorem nbl_val_19 : nbl 19 = [13, 14, 18] := by decide

theorem nbl_sub_B1 : ∀ v ∈ B1, ∀ u, u ∈ nbl v → u ∈ B1 := by decide

theorem nbl_sub_B2 : ∀ v ∈ B2, ∀ u, u ∈ nbl v → u ∈ B2 := by decide

/-- Counting over `D` or over `D ∩ B₁` agrees for lists supported in a block. -/
theorem countP_inter (l : List (Fin 20)) (D : Finset (Fin 20)) (Blk : Finset (Fin 20))
    (hl : ∀ u ∈ l, u ∈ Blk) :
    l.countP (fun u => u ∈ D) = l.countP (fun u => u ∈ D ∩ Blk) := by
  revert hl
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro hl
    have ha : a ∈ Blk := hl a (by simp)
    have ht : ∀ u ∈ t, u ∈ Blk := fun u hu => hl u (by simp [hu])
    have h1 : (a ∈ D) = (a ∈ D ∩ Blk) := by
      simp [ha]
    simp only [List.countP_cons, h1, ih ht]

/-- For a non-articulation vertex of the first block, the neighbours inside `D` are counted by its
neighbour list. -/
theorem count_neighbours_B1 (D : Finset (Fin 20)) (v : Fin 20) (hvB : v ∈ B1)
    (hv8 : v ≠ (8 : Fin 20)) :
    (D.filter (C.Adj v)).card = (nbl v).countP (fun u => u ∈ D ∩ B1) := by
  have heq1 : D.filter (C.Adj v) = D.filter (fun u => u ∈ nbl v) := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (nbl_adj_B1 v hvB hv8 u).mpr h.2⟩,
      fun h => ⟨h.1, (nbl_adj_B1 v hvB hv8 u).mp h.2⟩⟩
  rw [heq1, card_filter_list (nbl v) D (nbl_nodup v), countP_inter (nbl v) D B1 (nbl_sub_B1 v hvB)]

/-- The same for a non-articulation vertex of the second block. -/
theorem count_neighbours_B2 (D : Finset (Fin 20)) (v : Fin 20) (hvB : v ∈ B2)
    (hv17 : v ≠ (17 : Fin 20)) :
    (D.filter (C.Adj v)).card = (nbl v).countP (fun u => u ∈ D ∩ B2) := by
  have heq1 : D.filter (C.Adj v) = D.filter (fun u => u ∈ nbl v) := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (nbl_adj_B2 v hvB hv17 u).mpr h.2⟩,
      fun h => ⟨h.1, (nbl_adj_B2 v hvB hv17 u).mp h.2⟩⟩
  rw [heq1, card_filter_list (nbl v) D (nbl_nodup v), countP_inter (nbl v) D B2 (nbl_sub_B2 v hvB)]

/-! ## The 2-domination number of `C` -/

/-- The leaf `p = 1` lies in every 2-dominating set. -/
theorem one_mem_of_twoDom (D : Finset (Fin 20)) (hD : IsTwoDom D) : (1 : Fin 20) ∈ D := by
  by_contra h
  have h2 := hD 1 h
  have hsub : D.filter (C.Adj 1) ⊆ ({0} : Finset (Fin 20)) := by
    intro u hu
    rw [Finset.mem_singleton]
    have : u ∈ nbrs 1 := by simpa [nbrs] using (Finset.mem_filter.mp hu).2
    rw [nbrs_one] at this
    simpa using this
  have hle : (D.filter (C.Adj 1)).card ≤ 1 := by
    have := Finset.card_le_card hsub
    simpa using this
  omega

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

/-! The two block lemmas are proved by case analysis on which block vertices lie in `S`: in each
branch all membership indicators are known, so the local inequalities become concrete numbers and
`omega` closes the goal.  The articulation vertex is allowed one extra neighbour, the hub. -/

theorem block1_lemma (S : Finset (Fin 20)) (hS : S ⊆ B1)
    (h : ∀ v ∈ B1, v ∉ S →
      2 ≤ (nbl v).countP (fun u => u ∈ S) + (if v = (8 : Fin 20) then 1 else 0)) :
    5 ≤ S.card := by
  have e2 : (if (2 : Fin 20) = (8 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g2 : (2 : Fin 20) ∉ S → 2 ≤ (if (4 : Fin 20) ∈ S then 1 else 0) + (if (5 : Fin 20) ∈ S then 1 else 0) + (if (6 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 2 (by decide) hv
    rw [nbl_val_2] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e2, Nat.add_zero] at hh
    omega
  have e3 : (if (3 : Fin 20) = (8 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g3 : (3 : Fin 20) ∉ S → 2 ≤ (if (4 : Fin 20) ∈ S then 1 else 0) + (if (5 : Fin 20) ∈ S then 1 else 0) + (if (6 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 3 (by decide) hv
    rw [nbl_val_3] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e3, Nat.add_zero] at hh
    omega
  have e4 : (if (4 : Fin 20) = (8 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g4 : (4 : Fin 20) ∉ S → 2 ≤ (if (2 : Fin 20) ∈ S then 1 else 0) + (if (3 : Fin 20) ∈ S then 1 else 0) + (if (10 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 4 (by decide) hv
    rw [nbl_val_4] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e4, Nat.add_zero] at hh
    omega
  have e5 : (if (5 : Fin 20) = (8 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g5 : (5 : Fin 20) ∉ S → 2 ≤ (if (2 : Fin 20) ∈ S then 1 else 0) + (if (3 : Fin 20) ∈ S then 1 else 0) + (if (10 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 5 (by decide) hv
    rw [nbl_val_5] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e5, Nat.add_zero] at hh
    omega
  have e6 : (if (6 : Fin 20) = (8 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g6 : (6 : Fin 20) ∉ S → 2 ≤ (if (2 : Fin 20) ∈ S then 1 else 0) + (if (3 : Fin 20) ∈ S then 1 else 0) + (if (7 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 6 (by decide) hv
    rw [nbl_val_6] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e6, Nat.add_zero] at hh
    omega
  have e7 : (if (7 : Fin 20) = (8 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g7 : (7 : Fin 20) ∉ S → 2 ≤ (if (6 : Fin 20) ∈ S then 1 else 0) + (if (8 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 7 (by decide) hv
    rw [nbl_val_7] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e7, Nat.add_zero] at hh
    omega
  have g8 : (8 : Fin 20) ∉ S → 1 ≤ (if (7 : Fin 20) ∈ S then 1 else 0) + (if (9 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 8 (by decide) hv
    rw [nbl_val_8] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, if_true] at hh
    omega
  have e9 : (if (9 : Fin 20) = (8 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g9 : (9 : Fin 20) ∉ S → 2 ≤ (if (8 : Fin 20) ∈ S then 1 else 0) + (if (10 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 9 (by decide) hv
    rw [nbl_val_9] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e9, Nat.add_zero] at hh
    omega
  have e10 : (if (10 : Fin 20) = (8 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g10 : (10 : Fin 20) ∉ S → 2 ≤ (if (4 : Fin 20) ∈ S then 1 else 0) + (if (5 : Fin 20) ∈ S then 1 else 0) + (if (9 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 10 (by decide) hv
    rw [nbl_val_10] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e10, Nat.add_zero] at hh
    omega
  have hcard : S.card = (if (2 : Fin 20) ∈ S then 1 else 0)
      + (if (3 : Fin 20) ∈ S then 1 else 0)
      + (if (4 : Fin 20) ∈ S then 1 else 0)
      + (if (5 : Fin 20) ∈ S then 1 else 0)
      + (if (6 : Fin 20) ∈ S then 1 else 0)
      + (if (7 : Fin 20) ∈ S then 1 else 0)
      + (if (8 : Fin 20) ∈ S then 1 else 0)
      + (if (9 : Fin 20) ∈ S then 1 else 0)
      + (if (10 : Fin 20) ∈ S then 1 else 0) := by
    have hEq : S = B1.filter (fun v => v ∈ S) := by
      ext v
      constructor
      · intro hv; exact Finset.mem_filter.mpr ⟨hS hv, hv⟩
      · intro hv; exact (Finset.mem_filter.mp hv).2
    conv_lhs => rw [hEq, Finset.card_filter]
    unfold B1
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  by_cases hv2 : (2 : Fin 20) ∈ S <;> by_cases hv3 : (3 : Fin 20) ∈ S <;> by_cases hv4 : (4 : Fin 20) ∈ S <;> by_cases hv5 : (5 : Fin 20) ∈ S <;> by_cases hv6 : (6 : Fin 20) ∈ S <;> by_cases hv7 : (7 : Fin 20) ∈ S <;> by_cases hv8 : (8 : Fin 20) ∈ S <;> by_cases hv9 : (9 : Fin 20) ∈ S <;> by_cases hv10 : (10 : Fin 20) ∈ S <;> simp_all <;> omega

theorem block2_lemma (S : Finset (Fin 20)) (hS : S ⊆ B2)
    (h : ∀ v ∈ B2, v ∉ S →
      2 ≤ (nbl v).countP (fun u => u ∈ S) + (if v = (17 : Fin 20) then 1 else 0)) :
    5 ≤ S.card := by
  have e11 : (if (11 : Fin 20) = (17 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g11 : (11 : Fin 20) ∉ S → 2 ≤ (if (13 : Fin 20) ∈ S then 1 else 0) + (if (14 : Fin 20) ∈ S then 1 else 0) + (if (15 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 11 (by decide) hv
    rw [nbl_val_11] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e11, Nat.add_zero] at hh
    omega
  have e12 : (if (12 : Fin 20) = (17 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g12 : (12 : Fin 20) ∉ S → 2 ≤ (if (13 : Fin 20) ∈ S then 1 else 0) + (if (14 : Fin 20) ∈ S then 1 else 0) + (if (15 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 12 (by decide) hv
    rw [nbl_val_12] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e12, Nat.add_zero] at hh
    omega
  have e13 : (if (13 : Fin 20) = (17 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g13 : (13 : Fin 20) ∉ S → 2 ≤ (if (11 : Fin 20) ∈ S then 1 else 0) + (if (12 : Fin 20) ∈ S then 1 else 0) + (if (19 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 13 (by decide) hv
    rw [nbl_val_13] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e13, Nat.add_zero] at hh
    omega
  have e14 : (if (14 : Fin 20) = (17 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g14 : (14 : Fin 20) ∉ S → 2 ≤ (if (11 : Fin 20) ∈ S then 1 else 0) + (if (12 : Fin 20) ∈ S then 1 else 0) + (if (19 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 14 (by decide) hv
    rw [nbl_val_14] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e14, Nat.add_zero] at hh
    omega
  have e15 : (if (15 : Fin 20) = (17 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g15 : (15 : Fin 20) ∉ S → 2 ≤ (if (11 : Fin 20) ∈ S then 1 else 0) + (if (12 : Fin 20) ∈ S then 1 else 0) + (if (16 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 15 (by decide) hv
    rw [nbl_val_15] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e15, Nat.add_zero] at hh
    omega
  have e16 : (if (16 : Fin 20) = (17 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g16 : (16 : Fin 20) ∉ S → 2 ≤ (if (15 : Fin 20) ∈ S then 1 else 0) + (if (17 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 16 (by decide) hv
    rw [nbl_val_16] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e16, Nat.add_zero] at hh
    omega
  have g17 : (17 : Fin 20) ∉ S → 1 ≤ (if (16 : Fin 20) ∈ S then 1 else 0) + (if (18 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 17 (by decide) hv
    rw [nbl_val_17] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, if_true] at hh
    omega
  have e18 : (if (18 : Fin 20) = (17 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g18 : (18 : Fin 20) ∉ S → 2 ≤ (if (17 : Fin 20) ∈ S then 1 else 0) + (if (19 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 18 (by decide) hv
    rw [nbl_val_18] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e18, Nat.add_zero] at hh
    omega
  have e19 : (if (19 : Fin 20) = (17 : Fin 20) then (1 : ℕ) else 0) = 0 := by decide
  have g19 : (19 : Fin 20) ∉ S → 2 ≤ (if (13 : Fin 20) ∈ S then 1 else 0) + (if (14 : Fin 20) ∈ S then 1 else 0) + (if (18 : Fin 20) ∈ S then 1 else 0) := by
    intro hv
    have hh := h 19 (by decide) hv
    rw [nbl_val_19] at hh
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hh
    rw [e19, Nat.add_zero] at hh
    omega
  have hcard : S.card = (if (11 : Fin 20) ∈ S then 1 else 0)
      + (if (12 : Fin 20) ∈ S then 1 else 0)
      + (if (13 : Fin 20) ∈ S then 1 else 0)
      + (if (14 : Fin 20) ∈ S then 1 else 0)
      + (if (15 : Fin 20) ∈ S then 1 else 0)
      + (if (16 : Fin 20) ∈ S then 1 else 0)
      + (if (17 : Fin 20) ∈ S then 1 else 0)
      + (if (18 : Fin 20) ∈ S then 1 else 0)
      + (if (19 : Fin 20) ∈ S then 1 else 0) := by
    have hEq : S = B2.filter (fun v => v ∈ S) := by
      ext v
      constructor
      · intro hv; exact Finset.mem_filter.mpr ⟨hS hv, hv⟩
      · intro hv; exact (Finset.mem_filter.mp hv).2
    conv_lhs => rw [hEq, Finset.card_filter]
    unfold B2
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  by_cases hv11 : (11 : Fin 20) ∈ S <;> by_cases hv12 : (12 : Fin 20) ∈ S <;> by_cases hv13 : (13 : Fin 20) ∈ S <;> by_cases hv14 : (14 : Fin 20) ∈ S <;> by_cases hv15 : (15 : Fin 20) ∈ S <;> by_cases hv16 : (16 : Fin 20) ∈ S <;> by_cases hv17 : (17 : Fin 20) ∈ S <;> by_cases hv18 : (18 : Fin 20) ∈ S <;> by_cases hv19 : (19 : Fin 20) ∈ S <;> simp_all <;> omega

end

/-- Every 2-dominating set meets the first block in at least five vertices. -/
theorem block1_bound (D : Finset (Fin 20)) (hD : IsTwoDom D) : 5 ≤ (D ∩ B1).card := by
  have hmem : D ∩ B1 ⊆ B1 := Finset.inter_subset_right
  refine block1_lemma (D ∩ B1) hmem ?_
  intro v hvB hvS
  have hvD : v ∉ D := fun h => hvS (Finset.mem_inter.mpr ⟨h, hvB⟩)
  have h2 : 2 ≤ (D.filter (C.Adj v)).card := hD v hvD
  by_cases hv8 : v = (8 : Fin 20)
  · subst hv8
    have hsub : D.filter (C.Adj 8) ⊆ insert (0 : Fin 20) (D.filter (fun u => u ∈ nbl 8)) := by
      intro u hu
      obtain ⟨huD, hadj⟩ := Finset.mem_filter.mp hu
      by_cases h0 : u = (0 : Fin 20)
      · subst h0; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨huD, (nbl_adj_eight u).mpr ⟨hadj, h0⟩⟩)
    have hstep : (D.filter (C.Adj 8)).card ≤ (D.filter (fun u => u ∈ nbl 8)).card + 1 := by
      calc (D.filter (C.Adj 8)).card
          ≤ (insert (0 : Fin 20) (D.filter (fun u => u ∈ nbl 8))).card := Finset.card_le_card hsub
        _ ≤ (D.filter (fun u => u ∈ nbl 8)).card + 1 := Finset.card_insert_le _ _
    have hS8 : (D.filter (fun u => u ∈ nbl 8)).card =
        (nbl 8).countP (fun u => u ∈ D ∩ B1) := by
      rw [card_filter_list (nbl 8) D (nbl_nodup 8),
        countP_inter (nbl 8) D B1 (nbl_sub_B1 8 (by decide))]
    have hone : (if (8 : Fin 20) = (8 : Fin 20) then (1 : ℕ) else 0) = 1 := by simp
    rw [hone]
    omega
  · rw [count_neighbours_B1 D v hvB hv8] at h2
    have hzero : (if v = (8 : Fin 20) then (1 : ℕ) else 0) = 0 := by simp [hv8]
    rw [hzero]
    omega

/-- Every 2-dominating set meets the second block in at least five vertices. -/
theorem block2_bound (D : Finset (Fin 20)) (hD : IsTwoDom D) : 5 ≤ (D ∩ B2).card := by
  have hmem : D ∩ B2 ⊆ B2 := Finset.inter_subset_right
  refine block2_lemma (D ∩ B2) hmem ?_
  intro v hvB hvS
  have hvD : v ∉ D := fun h => hvS (Finset.mem_inter.mpr ⟨h, hvB⟩)
  have h2 : 2 ≤ (D.filter (C.Adj v)).card := hD v hvD
  by_cases hv17 : v = (17 : Fin 20)
  · subst hv17
    have hsub : D.filter (C.Adj 17) ⊆ insert (0 : Fin 20) (D.filter (fun u => u ∈ nbl 17)) := by
      intro u hu
      obtain ⟨huD, hadj⟩ := Finset.mem_filter.mp hu
      by_cases h0 : u = (0 : Fin 20)
      · subst h0; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨huD, (nbl_adj_seventeen u).mpr ⟨hadj, h0⟩⟩)
    have hstep : (D.filter (C.Adj 17)).card ≤ (D.filter (fun u => u ∈ nbl 17)).card + 1 := by
      calc (D.filter (C.Adj 17)).card
          ≤ (insert (0 : Fin 20) (D.filter (fun u => u ∈ nbl 17))).card := Finset.card_le_card hsub
        _ ≤ (D.filter (fun u => u ∈ nbl 17)).card + 1 := Finset.card_insert_le _ _
    have hS17 : (D.filter (fun u => u ∈ nbl 17)).card =
        (nbl 17).countP (fun u => u ∈ D ∩ B2) := by
      rw [card_filter_list (nbl 17) D (nbl_nodup 17),
        countP_inter (nbl 17) D B2 (nbl_sub_B2 17 (by decide))]
    have hone : (if (17 : Fin 20) = (17 : Fin 20) then (1 : ℕ) else 0) = 1 := by simp
    rw [hone]
    omega
  · rw [count_neighbours_B2 D v hvB hv17] at h2
    have hzero : (if v = (17 : Fin 20) then (1 : ℕ) else 0) = 0 := by simp [hv17]
    rw [hzero]
    omega

/-- Splitting a vertex set along the partition `B₁ ⊎ B₂ ⊎ {h, p}`. -/
theorem card_split (D : Finset (Fin 20)) :
    D.card = (D ∩ B1).card + (D ∩ B2).card + (D ∩ ({0, 1} : Finset (Fin 20))).card := by
  have hcover : D ∩ B1 ∪ D ∩ B2 ∪ D ∩ ({0, 1} : Finset (Fin 20)) = D := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
    · intro hv
      have hmem : v ∈ B1 ∪ B2 ∪ ({0, 1} : Finset (Fin 20)) := by
        rw [parts_cover]; exact Finset.mem_univ v
      rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_union.mp h with h1 | h2
        · exact Or.inl (Or.inl ⟨hv, h1⟩)
        · exact Or.inl (Or.inr ⟨hv, h2⟩)
      · exact Or.inr ⟨hv, h⟩
  have hd₁ : Disjoint (D ∩ B1) (D ∩ B2) :=
    parts_disjoint₁.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd₂ : Disjoint (D ∩ B1 ∪ D ∩ B2) (D ∩ ({0, 1} : Finset (Fin 20))) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨-, hx'⟩ := Finset.mem_inter.mp hx'
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.disjoint_left.mp parts_disjoint₂)
        (Finset.mem_union_left _ (Finset.mem_inter.mp h).2) hx'
    · exact (Finset.disjoint_left.mp parts_disjoint₂)
        (Finset.mem_union_right _ (Finset.mem_inter.mp h).2) hx'
  conv_lhs => rw [← hcover]
  rw [Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁]

/-- Every 2-dominating set has at least eleven vertices. -/
theorem card_of_twoDom (D : Finset (Fin 20)) (hD : IsTwoDom D) : 11 ≤ D.card := by
  have h1 := block1_bound D hD
  have h2 := block2_bound D hD
  have hone : (1 : Fin 20) ∈ D := one_mem_of_twoDom D hD
  have h3 : 1 ≤ (D ∩ ({0, 1} : Finset (Fin 20))).card := by
    refine Finset.card_pos.mpr ⟨1, ?_⟩
    exact Finset.mem_inter.mpr ⟨hone, by decide⟩
  have := card_split D
  omega

/-- An explicit 2-dominating set of size eleven. -/
theorem twoDom_eleven : IsTwoDom ({1, 2, 3, 4, 7, 9, 11, 12, 15, 17, 19} : Finset (Fin 20)) := by
  unfold IsTwoDom
  decide

theorem gamma2_ge : 11 ≤ gamma2 := by
  refine le_csInf ⟨20, Finset.univ, ?_, rfl⟩ ?_
  · intro v hv
    simp at hv
  · rintro n ⟨D, hD, rfl⟩
    exact card_of_twoDom D hD

theorem gamma2_le : gamma2 ≤ 11 := by
  have hmem : 11 ∈ {n : ℕ | ∃ D : Finset (Fin 20), IsTwoDom D ∧ D.card = n} :=
    ⟨{1, 2, 3, 4, 7, 9, 11, 12, 15, 17, 19}, twoDom_eleven, by decide⟩
  have := Nat.sInf_le hmem
  simpa [gamma2] using this

/-- `γ₂(C) = 11`. -/
theorem gamma2_eq : gamma2 = 11 := le_antisymm gamma2_le gamma2_ge


end ProofGen.WOWII392e
