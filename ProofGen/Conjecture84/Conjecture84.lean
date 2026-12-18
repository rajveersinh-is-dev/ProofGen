module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

/-!
# Written on the Wall II — Conjecture 84

**Statement**: For every finite simple connected graph `G` with positive minimum degree
`δ(G) > 0`,
`tree(G) ≥ 2 * rad(G) / δ(G)`,
where `tree(G)` is the maximum number of vertices in an induced subtree of `G`,
`rad(G)` is the radius of `G`, and `δ(G)` is the minimum degree of `G`.

Reference: E. DeLaVina, *Written on the Wall II, Conjectures of Graffiti.pc* (#84).
-/

@[expose] public section

namespace ProofGen.Conjecture84

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The eccentricity of vertex `v` in `G` (in `ℕ∞`). -/
noncomputable def eccentricity (G : SimpleGraph α) (v : α) : ℕ∞ :=
  Finset.univ.sup (fun w => G.edist v w)

/-- The radius of `G` (minimum eccentricity over all vertices, in `ℕ∞`). -/
noncomputable def radius (G : SimpleGraph α) : ℕ∞ :=
  Finset.univ.inf (fun v => eccentricity G v)

/-- The size `tree(G)` of a largest induced subtree of `G`, defined as the maximum
cardinality of a subset `S : Finset α` whose induced subgraph `G.induce S`
is a tree (`IsTree`). -/
noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  sSup { k : ℕ | ∃ S : Finset α, (G.induce (S : Set α)).IsTree ∧ S.card = k }

/-- Formal statement of WOWII Conjecture 84:
For any finite simple connected graph `G` on a nontrivial vertex type `α` with
`0 < G.minDegree`, `2 * rad(G) / δ(G) ≤ tree(G)`. -/
def Conjecture84Statement : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Connected → 0 < G.minDegree →
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ)

end ProofGen.Conjecture84
