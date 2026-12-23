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
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases

/-!
ProofGen/Conjecture395a/Core - the counterexample graph and its degree table

The graph `C` on 33 vertices consists of a hub `0`, two isomorphic 9-vertex gadgets
(`{1,...,9}` and `{10,...,18}`) attached to the hub, and fourteen leaves `19,...,32`
attached to the hub.
-/

@[expose] public section

namespace ProofGen.WOWII395a

open SimpleGraph

set_option maxRecDepth 10000
set_option linter.style.longLine false

/-! ## The graph -/

/-- The `40` edges of the counterexample, one orientation per edge. -/
def CedgeSet : Finset (Fin 33 × Fin 33) :=
  {(0, 9), (0, 18),
   (0, 19), (0, 20), (0, 21), (0, 22), (0, 23), (0, 24), (0, 25), (0, 26),
   (0, 27), (0, 28), (0, 29), (0, 30), (0, 31), (0, 32),
   (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 7),
   (6, 8), (7, 9), (8, 9),
   (10, 13), (10, 14), (10, 15), (11, 13), (11, 14), (11, 15),
   (12, 13), (12, 14), (12, 16), (15, 17), (16, 18), (17, 18)}

/-- No element of `CedgeSet` is a diagonal pair. -/
theorem CedgeSet_ne : ∀ p ∈ CedgeSet, p.1 ≠ p.2 := by decide

/-- The counterexample graph. -/
def C : SimpleGraph (Fin 33) where
  Adj u v := (u, v) ∈ CedgeSet ∨ (v, u) ∈ CedgeSet
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun u h => by
    rcases h with h | h
    · exact (CedgeSet_ne (u, u) h) rfl
    · exact (CedgeSet_ne (u, u) h) rfl⟩

instance instDecidableAdjC : DecidableRel C.Adj := fun u v =>
  decidable_of_iff ((u, v) ∈ CedgeSet ∨ (v, u) ∈ CedgeSet) Iff.rfl

/-- The degree table of `C`. -/
def degTable : Fin 33 → ℕ :=
  ![16, 3, 3, 3, 3, 3, 3, 2, 2, 3,
    3, 3, 3, 3, 3, 3, 2, 2, 3,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The degree of every vertex, in table form. -/
theorem degree_eq_degTable : ∀ v : Fin 33, C.degree v = degTable v := by decide

/-! ## Connectivity -/

/-- Reachability of every vertex from the hub `0`. -/
theorem reachable_zero : ∀ v : Fin 33, C.Reachable 0 v := by
  intro v
  fin_cases v
  · exact Reachable.rfl
  · exact ((((Adj.reachable (by decide : C.Adj 0 9)).trans (Adj.reachable (by decide : C.Adj 9 7))).trans (Adj.reachable (by decide : C.Adj 7 3))).trans (Adj.reachable (by decide : C.Adj 3 4))).trans (Adj.reachable (by decide : C.Adj 4 1))
  · exact ((((Adj.reachable (by decide : C.Adj 0 9)).trans (Adj.reachable (by decide : C.Adj 9 7))).trans (Adj.reachable (by decide : C.Adj 7 3))).trans (Adj.reachable (by decide : C.Adj 3 4))).trans (Adj.reachable (by decide : C.Adj 4 2))
  · exact ((Adj.reachable (by decide : C.Adj 0 9)).trans (Adj.reachable (by decide : C.Adj 9 7))).trans (Adj.reachable (by decide : C.Adj 7 3))
  · exact (((Adj.reachable (by decide : C.Adj 0 9)).trans (Adj.reachable (by decide : C.Adj 9 7))).trans (Adj.reachable (by decide : C.Adj 7 3))).trans (Adj.reachable (by decide : C.Adj 3 4))
  · exact (((Adj.reachable (by decide : C.Adj 0 9)).trans (Adj.reachable (by decide : C.Adj 9 7))).trans (Adj.reachable (by decide : C.Adj 7 3))).trans (Adj.reachable (by decide : C.Adj 3 5))
  · exact ((Adj.reachable (by decide : C.Adj 0 9)).trans (Adj.reachable (by decide : C.Adj 9 8))).trans (Adj.reachable (by decide : C.Adj 8 6))
  · exact (Adj.reachable (by decide : C.Adj 0 9)).trans (Adj.reachable (by decide : C.Adj 9 7))
  · exact (Adj.reachable (by decide : C.Adj 0 9)).trans (Adj.reachable (by decide : C.Adj 9 8))
  · exact Adj.reachable (by decide : C.Adj 0 9)
  · exact ((((Adj.reachable (by decide : C.Adj 0 18)).trans (Adj.reachable (by decide : C.Adj 18 16))).trans (Adj.reachable (by decide : C.Adj 16 12))).trans (Adj.reachable (by decide : C.Adj 12 13))).trans (Adj.reachable (by decide : C.Adj 13 10))
  · exact ((((Adj.reachable (by decide : C.Adj 0 18)).trans (Adj.reachable (by decide : C.Adj 18 16))).trans (Adj.reachable (by decide : C.Adj 16 12))).trans (Adj.reachable (by decide : C.Adj 12 13))).trans (Adj.reachable (by decide : C.Adj 13 11))
  · exact ((Adj.reachable (by decide : C.Adj 0 18)).trans (Adj.reachable (by decide : C.Adj 18 16))).trans (Adj.reachable (by decide : C.Adj 16 12))
  · exact (((Adj.reachable (by decide : C.Adj 0 18)).trans (Adj.reachable (by decide : C.Adj 18 16))).trans (Adj.reachable (by decide : C.Adj 16 12))).trans (Adj.reachable (by decide : C.Adj 12 13))
  · exact (((Adj.reachable (by decide : C.Adj 0 18)).trans (Adj.reachable (by decide : C.Adj 18 16))).trans (Adj.reachable (by decide : C.Adj 16 12))).trans (Adj.reachable (by decide : C.Adj 12 14))
  · exact ((Adj.reachable (by decide : C.Adj 0 18)).trans (Adj.reachable (by decide : C.Adj 18 17))).trans (Adj.reachable (by decide : C.Adj 17 15))
  · exact (Adj.reachable (by decide : C.Adj 0 18)).trans (Adj.reachable (by decide : C.Adj 18 16))
  · exact (Adj.reachable (by decide : C.Adj 0 18)).trans (Adj.reachable (by decide : C.Adj 18 17))
  · exact Adj.reachable (by decide : C.Adj 0 18)
  · exact Adj.reachable (by decide : C.Adj 0 19)
  · exact Adj.reachable (by decide : C.Adj 0 20)
  · exact Adj.reachable (by decide : C.Adj 0 21)
  · exact Adj.reachable (by decide : C.Adj 0 22)
  · exact Adj.reachable (by decide : C.Adj 0 23)
  · exact Adj.reachable (by decide : C.Adj 0 24)
  · exact Adj.reachable (by decide : C.Adj 0 25)
  · exact Adj.reachable (by decide : C.Adj 0 26)
  · exact Adj.reachable (by decide : C.Adj 0 27)
  · exact Adj.reachable (by decide : C.Adj 0 28)
  · exact Adj.reachable (by decide : C.Adj 0 29)
  · exact Adj.reachable (by decide : C.Adj 0 30)
  · exact Adj.reachable (by decide : C.Adj 0 31)
  · exact Adj.reachable (by decide : C.Adj 0 32)

theorem preconnected : C.Preconnected := fun u v =>
  (reachable_zero u).symm.trans (reachable_zero v)

theorem connected : C.Connected := ⟨preconnected⟩

end ProofGen.WOWII395a
