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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Order.Lattice.Nat

set_option linter.style.header false

/-!
# Written on the Wall II - Conjecture 179: Definitions

Invariants appearing in WOWII Conjecture 179 (DeLaVina, Written on the Wall II,
August 8 2005; West, REGS 2009), for a finite simple graph `G` on vertex type `V`:

- `SimpleGraph.leafCount T`: the number of leaves (degree-one vertices) of a finite graph `T`.
- `SimpleGraph.spanningTreeLeafNumber G` (`L_s(G)`): the maximum number of leaves in a
  spanning tree of `G`.
- `SimpleGraph.bipartiteNumber G` (`b(G)`): the maximum order of an induced bipartite
  subgraph of `G`.
- `SimpleGraph.IsDominatingSet G D` / `SimpleGraph.dominationNumber G` (`γ(G)`): dominating
  sets and the domination number.
- `SimpleGraph.independentDominationNumber G` (`i(G)`): the independent domination number.
- `SimpleGraph.localIndepNumber G v` (`l(v)`): the independence number of the subgraph
  induced by the open neighborhood of `v`.
- `SimpleGraph.maxLocalIndepNumber G` (`λ(G)`): `max_v l(v)`.

Conjecture 179 states that for every finite simple connected graph `G` on at least two
vertices, `L_s(G) + b(G) ≥ Δ(G) + γ(G) + max_v l(v)`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of leaves (vertices of degree one) of a finite graph. -/
noncomputable def leafCount (T : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => T.degree v = 1)).card

lemma leafCount_le_card (T : SimpleGraph V) : leafCount T ≤ Fintype.card V := by
  classical
  unfold leafCount
  calc (Finset.univ.filter (fun v => T.degree v = 1)).card
      ≤ (Finset.univ : Finset V).card := Finset.card_filter_le _ _
    _ = Fintype.card V := Finset.card_univ

/-- `D` is a dominating set of `G` if every vertex outside `D` has a neighbor in `D`. -/
def IsDominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∉ D → ∃ d ∈ D, G.Adj v d

/-- `D` is an independent dominating set of `G` if it is both independent and dominating. -/
def IsIndependentDominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  G.IsDominatingSet D ∧ G.IsIndepSet (D : Set V)

/-- `L_s(G)`: the maximum number of leaves in a spanning tree of `G`. -/
noncomputable def spanningTreeLeafNumber (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = k}

lemma le_spanningTreeLeafNumber {G T : SimpleGraph V} (hT : T ≤ G) (hTtree : T.IsTree) :
    leafCount T ≤ spanningTreeLeafNumber G := by
  classical
  unfold spanningTreeLeafNumber
  exact le_csSup ⟨Fintype.card V, by rintro k ⟨T', -, -, rfl⟩; exact leafCount_le_card T'⟩
    ⟨T, hT, hTtree, rfl⟩

/-- `b(G)`: the maximum order of an induced bipartite subgraph of `G`. -/
noncomputable def bipartiteNumber (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsBipartite}

lemma le_bipartiteNumber {G : SimpleGraph V} {S : Finset V}
    (hS : (G.induce (S : Set V)).IsBipartite) :
    S.card ≤ bipartiteNumber G := by
  classical
  unfold bipartiteNumber
  exact le_csSup ⟨Fintype.card V, by rintro k ⟨S', rfl, -⟩; exact Finset.card_le_univ S'⟩
    ⟨S, rfl, hS⟩

/-- The domination number `γ(G)`: the minimum size of a dominating set. -/
noncomputable def dominationNumber (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ G.IsDominatingSet D}

/-- The independent domination number `i(G)`: the minimum size of an independent
dominating set. -/
noncomputable def independentDominationNumber (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ G.IsIndependentDominatingSet D}

/-- `l(v)`: the independence number of the subgraph induced by the open neighborhood of `v`. -/
noncomputable def localIndepNumber (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact sSup {k : ℕ | ∃ Y : Finset V, Y.card = k ∧ (∀ y ∈ Y, G.Adj v y) ∧
    G.IsIndepSet (Y : Set V)}

/-- `λ(G) = max_v l(v)` where `l(v)` is the local independence number. -/
noncomputable def maxLocalIndepNumber (G : SimpleGraph V) : ℕ := by
  classical
  exact Finset.univ.sup (fun v => localIndepNumber G v)

/-! ### Basic API for the invariants -/

lemma dominationNumber_le {G : SimpleGraph V} {D : Finset V} (hD : G.IsDominatingSet D) :
    dominationNumber G ≤ D.card := by
  classical
  unfold dominationNumber
  exact Nat.sInf_le ⟨D, rfl, hD⟩

lemma independentDominationNumber_le {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsIndependentDominatingSet D) :
    independentDominationNumber G ≤ D.card := by
  classical
  unfold independentDominationNumber
  exact Nat.sInf_le ⟨D, rfl, hD⟩

lemma localIndepNumber_le_card (G : SimpleGraph V) (v : V) :
    localIndepNumber G v ≤ Fintype.card V := by
  classical
  unfold localIndepNumber
  apply csSup_le
  · exact ⟨0, ∅, rfl, by simp, by simp [SimpleGraph.IsIndepSet]⟩
  · rintro k ⟨Y, rfl, -, -⟩
    exact Finset.card_le_univ Y

lemma le_localIndepNumber {G : SimpleGraph V} {v : V} {Y : Finset V}
    (hY : ∀ y ∈ Y, G.Adj v y) (hYind : G.IsIndepSet (Y : Set V)) :
    Y.card ≤ localIndepNumber G v := by
  classical
  unfold localIndepNumber
  exact le_csSup ⟨Fintype.card V, by rintro k ⟨Y', rfl, -, -⟩; exact Finset.card_le_univ Y'⟩
    ⟨Y, rfl, hY, hYind⟩

lemma exists_localIndep_witness (G : SimpleGraph V) (v : V) :
    ∃ Y : Finset V, Y.card = localIndepNumber G v ∧ (∀ y ∈ Y, G.Adj v y) ∧
      G.IsIndepSet (Y : Set V) := by
  classical
  have hne : ({k : ℕ | ∃ Y : Finset V, Y.card = k ∧ (∀ y ∈ Y, G.Adj v y) ∧
      G.IsIndepSet (Y : Set V)}).Nonempty :=
    ⟨0, ∅, rfl, by simp, by simp [SimpleGraph.IsIndepSet]⟩
  have hbdd : BddAbove {k : ℕ | ∃ Y : Finset V, Y.card = k ∧ (∀ y ∈ Y, G.Adj v y) ∧
      G.IsIndepSet (Y : Set V)} :=
    ⟨Fintype.card V, by rintro k ⟨Y, rfl, -, -⟩; exact Finset.card_le_univ Y⟩
  obtain ⟨Y, hk, hadj, hind⟩ := Nat.sSup_mem hne hbdd
  exact ⟨Y, hk, hadj, hind⟩

lemma localIndepNumber_le_maxLocalIndepNumber (G : SimpleGraph V) (v : V) :
    localIndepNumber G v ≤ maxLocalIndepNumber G := by
  classical
  unfold maxLocalIndepNumber
  exact Finset.le_sup (Finset.mem_univ v)

lemma exists_maxLocalIndepNumber (G : SimpleGraph V) [Nonempty V] :
    ∃ v : V, localIndepNumber G v = maxLocalIndepNumber G := by
  classical
  unfold maxLocalIndepNumber
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V) Finset.univ_nonempty
    (fun v => localIndepNumber G v)
  exact ⟨v, hv.symm⟩

end SimpleGraph
