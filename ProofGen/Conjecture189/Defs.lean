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

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Lattice.Nat

set_option linter.style.header false

/-!
# Written on the Wall II - Conjecture 189: Definitions

Definitions matching `google-deepmind/formal-conjectures`:
- `SimpleGraph.distEven`: the number of vertices at even distance from `v`.
- `SimpleGraph.degreeSequence`: the nondecreasing degree sequence.
- `SimpleGraph.secondSmallestDegree`: the second-smallest degree `σ(G)`.
- `SimpleGraph.IsKConnected` and `SimpleGraph.vertexConnectivity`: vertex connectivity.
- `SimpleGraph.cycleLengths` and `SimpleGraph.circumference`: cycle lengths and circumference.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `distEven G v` counts the vertices at even distance from `v` in `G`.
Distance zero is even, so `v` itself is always counted. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- The second-smallest degree of `G`'s degree sequence (`σ(G)` in WOWII).
For graphs with `n ≤ 1` this conventionally returns `0`. -/
noncomputable def secondSmallestDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

/-- `G` is `k`-connected: it has more than `k` vertices and stays connected after removing
any set of fewer than `k` vertices. -/
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

/-- The vertex connectivity of a finite graph: the minimum number of vertices whose removal
leaves a disconnected graph, with the complete-graph convention of `|V| - 1`.
Graphs with at most one vertex have vertex connectivity zero. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

/-- `G.cycleLengths` is the set of lengths of cycles in `G`. -/
def cycleLengths {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {m | ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- The circumference of a finite graph: the length of its longest cycle, or `0` if acyclic. -/
noncomputable def circumference {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup G.cycleLengths

/-- A walk's support decomposes as its starting vertex followed by the tail of the support. -/
theorem Walk.support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

end SimpleGraph
