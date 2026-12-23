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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases

/-!
ProofGen/Conjecture392e/Graph — the counterexample graph for WOWII 392e

The graph `C` on twenty vertices: a hub `0`, a leaf `1`, and two copies of the nine-vertex
Dobzinski block (`{2,…,10}` and `{11,…,19}`), each attached to the hub through its articulation
vertex.  This file records the graph, its connectivity, and the elementary computed data
(degree sequence, `A₂`, `A_δ`, `N(A₂)`).
-/

@[expose] public section

namespace ProofGen.WOWII392e

open SimpleGraph

/-! ## The graph -/

/-- The `27` edges of the counterexample, one orientation per edge. -/
def CedgeSet : Finset (Fin 20 × Fin 20) :=
  {((2 : Fin 20), 4), (2, 5), (3, 4), (3, 5),
   (6, 7), (7, 8), (8, 9), (9, 10),
   (6, 2), (6, 3), (10, 4), (10, 5),
   (8, 0),
   (11, 13), (11, 14), (12, 13), (12, 14),
   (15, 16), (16, 17), (17, 18), (18, 19),
   (15, 11), (15, 12), (19, 13), (19, 14),
   (17, 0),
   (0, 1)}

/-- The counterexample graph. -/
def C : SimpleGraph (Fin 20) where
  Adj u v := (u, v) ∈ CedgeSet ∨ (v, u) ∈ CedgeSet
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun u h => by
    have := h
    rcases this with h | h <;> exact absurd h (by decide +revert)⟩

instance instDecidableAdjC : DecidableRel C.Adj := fun u v =>
  decidable_of_iff ((u, v) ∈ CedgeSet ∨ (v, u) ∈ CedgeSet) Iff.rfl

/-- The open neighbourhood of a vertex. -/
def nbrs (v : Fin 20) : Finset (Fin 20) := Finset.univ.filter (fun u => C.Adj v u)

/-- The degree of a vertex. -/
def deg (v : Fin 20) : ℕ := (nbrs v).card

/-- `A₂`, the vertices of degree two. -/
def A2 : Finset (Fin 20) := Finset.univ.filter (fun v => deg v = 2)

/-- `A_δ`, the vertices of minimum degree. -/
def Ad : Finset (Fin 20) := Finset.univ.filter (fun v => ∀ w : Fin 20, deg v ≤ deg w)

/-- `N(A₂)`, the set of vertices adjacent to a vertex of degree two. -/
def NA2 : Finset (Fin 20) := Finset.univ.filter (fun v => ∃ u ∈ A2, C.Adj u v)

/-- The first block `{2,…,10}`. -/
def B1 : Finset (Fin 20) := {2, 3, 4, 5, 6, 7, 8, 9, 10}

/-- The second block `{11,…,19}`. -/
def B2 : Finset (Fin 20) := {11, 12, 13, 14, 15, 16, 17, 18, 19}

/-! ## Two-domination and matchings, exactly as in the statement of 392e -/

/-- `D` is a 2-dominating set: every vertex outside `D` has at least two neighbours in `D`.
This is verbatim `SimpleGraph.IsKDominating C 2 D` of `FormalConjecturesUtil`. -/
def IsTwoDom (D : Finset (Fin 20)) : Prop :=
  ∀ v : Fin 20, v ∉ D → 2 ≤ (D.filter (C.Adj v)).card

/-- The 2-domination number, verbatim `SimpleGraph.kDominationNumber C 2`. -/
noncomputable def gamma2 : ℕ := sInf {n : ℕ | ∃ D : Finset (Fin 20), IsTwoDom D ∧ D.card = n}

/-- A finset of ordered pairs is a set of pairwise disjoint edges of `H`: the number of its
elements is the number of edges of the matching. -/
def IsMatchingPairSet {W : Type*} (H : SimpleGraph W) (E : Finset (W × W)) : Prop :=
  (∀ p ∈ E, H.Adj p.1 p.2) ∧
    ∀ p ∈ E, ∀ q ∈ E, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- The matching number: the largest number of pairwise disjoint edges. -/
noncomputable def MatchingNumber {W : Type*} [Fintype W] (H : SimpleGraph W) : ℕ :=
  sSup {k : ℕ | ∃ E : Finset (W × W), IsMatchingPairSet H E ∧ E.card = k}

/-! ## Elementary computed data -/

theorem deg_values : (List.ofFn deg) =
    [3, 1, 3, 3, 3, 3, 3, 2, 3, 2, 3, 3, 3, 3, 3, 3, 2, 3, 2, 3] := by
  decide

theorem A2_eq : A2 = {7, 9, 16, 18} := by decide

theorem Ad_eq : Ad = {1} := by decide

theorem NA2_eq : NA2 = {6, 8, 10, 15, 17, 19} := by decide

theorem Ad_card : Ad.card = 1 := by rw [Ad_eq]; rfl

theorem nbrs_one : nbrs 1 = {0} := by decide

theorem nbrs_eight : nbrs 8 = {0, 7, 9} := by decide

theorem nbrs_seventeen : nbrs 17 = {0, 16, 18} := by decide

theorem nbrs_in_B1 : ∀ v ∈ B1, v ≠ 8 → nbrs v ⊆ B1 := by decide

set_option maxRecDepth 4000 in
theorem nbrs_in_B2 : ∀ v ∈ B2, v ≠ 17 → nbrs v ⊆ B2 := by decide

theorem B1_card : B1.card = 9 := by decide

theorem B2_card : B2.card = 9 := by decide

theorem one_notin_B1 : (1 : Fin 20) ∉ B1 := by decide

theorem one_notin_B2 : (1 : Fin 20) ∉ B2 := by decide

theorem zero_notin_B1 : (0 : Fin 20) ∉ B1 := by decide

theorem zero_notin_B2 : (0 : Fin 20) ∉ B2 := by decide

theorem parts_cover : B1 ∪ B2 ∪ {0, 1} = (Finset.univ : Finset (Fin 20)) := by decide

theorem parts_disjoint₁ : Disjoint B1 B2 := by decide

theorem parts_disjoint₂ : Disjoint (B1 ∪ B2) {0, 1} := by decide

theorem NA2_independent : ∀ u ∈ NA2, ∀ v ∈ NA2, ¬ C.Adj u v := by
  intro u hu v hv
  simp only [NA2_eq, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Connectivity -/

/-- Reachability of every vertex from the hub `0`. -/
theorem reachable_zero : ∀ v : Fin 20, C.Reachable 0 v := by
  intro v
  fin_cases v
  · exact Reachable.rfl
  · exact Adj.reachable (by decide : C.Adj 0 1)
  · exact ((((Adj.reachable (by decide : C.Adj 0 8))).trans (Adj.reachable (by decide : C.Adj 8 7))).trans (Adj.reachable (by decide : C.Adj 7 6))).trans (Adj.reachable (by decide : C.Adj 6 2))
  · exact ((((Adj.reachable (by decide : C.Adj 0 8))).trans (Adj.reachable (by decide : C.Adj 8 7))).trans (Adj.reachable (by decide : C.Adj 7 6))).trans (Adj.reachable (by decide : C.Adj 6 3))
  · exact ((((Adj.reachable (by decide : C.Adj 0 8))).trans (Adj.reachable (by decide : C.Adj 8 9))).trans (Adj.reachable (by decide : C.Adj 9 10))).trans (Adj.reachable (by decide : C.Adj 10 4))
  · exact ((((Adj.reachable (by decide : C.Adj 0 8))).trans (Adj.reachable (by decide : C.Adj 8 9))).trans (Adj.reachable (by decide : C.Adj 9 10))).trans (Adj.reachable (by decide : C.Adj 10 5))
  · exact (((Adj.reachable (by decide : C.Adj 0 8))).trans (Adj.reachable (by decide : C.Adj 8 7))).trans (Adj.reachable (by decide : C.Adj 7 6))
  · exact ((Adj.reachable (by decide : C.Adj 0 8))).trans (Adj.reachable (by decide : C.Adj 8 7))
  · exact Adj.reachable (by decide : C.Adj 0 8)
  · exact ((Adj.reachable (by decide : C.Adj 0 8))).trans (Adj.reachable (by decide : C.Adj 8 9))
  · exact (((Adj.reachable (by decide : C.Adj 0 8))).trans (Adj.reachable (by decide : C.Adj 8 9))).trans (Adj.reachable (by decide : C.Adj 9 10))
  · exact ((((Adj.reachable (by decide : C.Adj 0 17))).trans (Adj.reachable (by decide : C.Adj 17 16))).trans (Adj.reachable (by decide : C.Adj 16 15))).trans (Adj.reachable (by decide : C.Adj 15 11))
  · exact ((((Adj.reachable (by decide : C.Adj 0 17))).trans (Adj.reachable (by decide : C.Adj 17 16))).trans (Adj.reachable (by decide : C.Adj 16 15))).trans (Adj.reachable (by decide : C.Adj 15 12))
  · exact ((((Adj.reachable (by decide : C.Adj 0 17))).trans (Adj.reachable (by decide : C.Adj 17 18))).trans (Adj.reachable (by decide : C.Adj 18 19))).trans (Adj.reachable (by decide : C.Adj 19 13))
  · exact ((((Adj.reachable (by decide : C.Adj 0 17))).trans (Adj.reachable (by decide : C.Adj 17 18))).trans (Adj.reachable (by decide : C.Adj 18 19))).trans (Adj.reachable (by decide : C.Adj 19 14))
  · exact (((Adj.reachable (by decide : C.Adj 0 17))).trans (Adj.reachable (by decide : C.Adj 17 16))).trans (Adj.reachable (by decide : C.Adj 16 15))
  · exact ((Adj.reachable (by decide : C.Adj 0 17))).trans (Adj.reachable (by decide : C.Adj 17 16))
  · exact Adj.reachable (by decide : C.Adj 0 17)
  · exact ((Adj.reachable (by decide : C.Adj 0 17))).trans (Adj.reachable (by decide : C.Adj 17 18))
  · exact (((Adj.reachable (by decide : C.Adj 0 17))).trans (Adj.reachable (by decide : C.Adj 17 18))).trans (Adj.reachable (by decide : C.Adj 18 19))

theorem preconnected : C.Preconnected := fun u v =>
  (reachable_zero u).symm.trans (reachable_zero v)

theorem connected : C.Connected := ⟨preconnected⟩


end ProofGen.WOWII392e
