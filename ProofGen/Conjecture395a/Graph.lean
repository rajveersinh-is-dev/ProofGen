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

public import ProofGen.Conjecture395a.Core

/-!
ProofGen/Conjecture395a/Graph - definitions and computed data for WOWII 395a

This file defines the degree-mode set `M`, the minimum-degree set `A_δ`, the
degree-two set `A₂`, its open neighbourhood `N(A₂)`, and the two nine-vertex
blocks.  The finite data are reduced to the degree table in `Core`.
-/

@[expose] public section

namespace ProofGen.WOWII395a

open SimpleGraph

set_option linter.style.longLine false

/-- The open neighbourhood of a vertex. -/
def nbrs (v : Fin 33) : Finset (Fin 33) := C.neighborFinset v

/-- The degree of a vertex, using Mathlib's `SimpleGraph.degree`. -/
def deg (v : Fin 33) : ℕ := C.degree v

/-- The degree frequency function. -/
def freq (d : ℕ) : ℕ := (Finset.univ.filter fun v => C.degree v = d).card

/-- `M` is the set of vertices whose degree is the smallest mode of the degree sequence,
verbatim as in the statement of WOWII Conjecture 395a. -/
def M : Finset (Fin 33) :=
  Finset.univ.filter fun v => ∀ u, freq (C.degree u) ≤ freq (C.degree v) ∧
    (freq (C.degree u) = freq (C.degree v) → C.degree v ≤ C.degree u)

/-- `A_δ`, the vertices of minimum degree. -/
def Ad : Finset (Fin 33) := Finset.univ.filter fun v => C.degree v = C.minDegree

/-- `A₂`, the vertices of degree two. -/
def A2 : Finset (Fin 33) := Finset.univ.filter fun v => C.degree v = 2

/-- `N(A₂)`, the open neighbourhood of `A₂`. -/
def NA2 : Finset (Fin 33) :=
  Finset.univ.filter fun v => ∃ u ∈ A2, C.Adj u v

/-- The first nine-vertex gadget. -/
def B1 : Finset (Fin 33) := {1, 2, 3, 4, 5, 6, 7, 8, 9}

/-- The second nine-vertex gadget. -/
def B2 : Finset (Fin 33) := {10, 11, 12, 13, 14, 15, 16, 17, 18}

/-- The fourteen leaves. -/
def Leaf : Finset (Fin 33) :=
  {19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32}

/-! ## Degree table consequences -/

theorem degTable_ge_one : ∀ v : Fin 33, 1 ≤ degTable v := by decide

theorem minDegree_eq : C.minDegree = 1 := by
  apply le_antisymm
  · have h := C.minDegree_le_degree (19 : Fin 33)
    have h19 : C.degree 19 = 1 := by
      rw [degree_eq_degTable]
      decide
    omega
  · refine C.le_minDegree_of_forall_le_degree 1 ?_
    intro v
    rw [degree_eq_degTable]
    exact degTable_ge_one v

theorem A2_eq : A2 = {7, 8, 16, 17} := by
  simp only [A2, degree_eq_degTable]
  decide

theorem Ad_eq : Ad = Leaf := by
  rw [Ad, Leaf, minDegree_eq]
  simp only [degree_eq_degTable]
  decide

theorem Ad_card : Ad.card = 14 := by
  rw [Ad_eq]
  decide

theorem Leaf_card : Leaf.card = 14 := by decide

theorem M_eq : M = Leaf := by
  simp only [M, freq, degree_eq_degTable]
  decide

theorem M_card : M.card = 14 := by
  rw [M_eq]
  decide

theorem NA2_eq : NA2 = {3, 6, 9, 12, 15, 18} := by
  rw [NA2, A2_eq]
  decide

theorem NA2_independent : ∀ u ∈ NA2, ∀ v ∈ NA2, ¬ C.Adj u v := by
  intro u hu v hv
  rw [NA2_eq] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem B1_card : B1.card = 9 := by decide

theorem B2_card : B2.card = 9 := by decide

theorem zero_notin_B1 : (0 : Fin 33) ∉ B1 := by decide
theorem zero_notin_B2 : (0 : Fin 33) ∉ B2 := by decide
theorem zero_notin_Leaf : (0 : Fin 33) ∉ Leaf := by decide

/-- The graph is connected. -/
theorem connected_C : C.Connected := connected

end ProofGen.WOWII395a
