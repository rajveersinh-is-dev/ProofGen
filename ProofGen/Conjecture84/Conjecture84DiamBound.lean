module

public import ProofGen.Conjecture84.Conjecture84
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Tactic

/-!
# Written on the Wall II — Conjecture 84, radius/diameter bounds

Machine-verified bounds relating `radius` and `diam` when the minimum degree is one.

1. `rad_le_diam_sub_one_of_minDegree_one`: if `G` is finite, connected and nontrivial,
   `G.minDegree = 1` and `2 ≤ G.diam`, then `(radius G).toNat ≤ G.diam - 1`.
   A vertex `u` of degree one has a unique neighbour `v`.  For `x ≠ u` a shortest
   `u`–`x` path must start with the edge `u–v`, so `G.dist u x = G.dist v x + 1`;
   since `G.dist u x ≤ G.diam`, this gives `G.dist v x ≤ G.diam - 1`.  Also
   `G.dist v u = 1 ≤ G.diam - 1`.  Hence `eccentricity G v ≤ G.diam - 1`, and
   `radius G ≤ eccentricity G v`.
2. `rad_le_diam_sub_one_of_rad_ge_two`: if `G.minDegree = 1` and
   `2 ≤ (radius G).toNat`, then `(radius G).toNat + 1 ≤ G.diam`.
   Indeed `(radius G).toNat ≤ G.diam`, so `2 ≤ G.diam`; applying (1) and adding one
   gives the claim.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.style.header false

@[expose] public section

namespace ProofGen.Conjecture84

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Auxiliary lemmas -/

omit [Fintype α] [DecidableEq α] in
/-- If `u` is a leaf whose only neighbour is `v`, then for every `x ≠ u` a shortest
`u`–`x` walk starts with the edge `u–v`, hence `G.dist u x = G.dist v x + 1`. -/
lemma dist_eq_one_add_dist_of_unique_adj {G : SimpleGraph α} {u v x : α}
    (huv : G.Adj u v) (huniq : ∀ y, G.Adj u y → y = v)
    (hconn : G.Connected) (hxu : x ≠ u) :
    G.dist u x = G.dist v x + 1 := by
  -- Upper bound: prepend the edge `u–v` to a shortest `v`–`x` walk.
  have hle : G.dist u x ≤ G.dist v x + 1 := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v x
    have h := SimpleGraph.dist_le (SimpleGraph.Walk.cons huv p)
    simpa [hp] using h
  -- Lower bound: a shortest `u`–`x` walk starts with `u–v`, so deleting that edge
  -- leaves a `v`–`x` walk of length `G.dist u x - 1`.
  have hge : G.dist v x + 1 ≤ G.dist u x := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u x
    -- Since `x ≠ u`, the shortest walk is a `cons`, and its first edge is `u–v`.
    obtain ⟨w, h, t, rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hxu.symm p
    have hw : w = v := huniq w h
    have ht : G.dist w x ≤ t.length := SimpleGraph.dist_le t
    have hwle : G.dist v x ≤ G.dist w x := by rw [hw]
    have hdist : G.dist v x ≤ t.length := le_trans hwle ht
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega
  omega

omit [DecidableEq α] in
/-- Our `radius` coincides with Mathlib's `SimpleGraph.radius`. -/
lemma radius_eq_simpleGraph_radius (G : SimpleGraph α) :
    radius G = SimpleGraph.radius G := by
  classical
  unfold radius SimpleGraph.radius SimpleGraph.eccent eccentricity
  rw [Finset.inf_univ_eq_iInf]
  simp_rw [Finset.sup_univ_eq_iSup]

omit [DecidableEq α] in
/-- The `toNat` of the radius is at most the diameter. -/
lemma radius_toNat_le_diam (G : SimpleGraph α) [Nonempty α] :
    (radius G).toNat ≤ G.diam := by
  rw [radius_eq_simpleGraph_radius]
  by_cases h : G.ediam = ⊤
  · -- A disconnected graph has radius `⊤` and diameter `0`.
    have hr : SimpleGraph.radius G = ⊤ :=
      (SimpleGraph.ediam_eq_top_iff_radius_eq_top).mp h
    rw [hr]
    simp [SimpleGraph.diam, h]
  · have hle : SimpleGraph.radius G ≤ G.ediam := SimpleGraph.radius_le_ediam
    have hcast : ((G.diam : ℕ) : ℕ∞) = G.ediam := ENat.natCast_toNat h
    have hle' : SimpleGraph.radius G ≤ ((G.diam : ℕ) : ℕ∞) := by
      rw [hcast]
      exact hle
    exact ENat.toNat_le_of_le_natCast hle'

/-! ## Part (1): `minDegree = 1` and `2 ≤ diam` imply `rad ≤ diam - 1` -/

/-- **`rad(G) ≤ diam(G) - 1` for a connected nontrivial graph with `δ(G) = 1` and
`diam(G) ≥ 2`.** -/
theorem rad_le_diam_sub_one_of_minDegree_one [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1) (hdiam : 2 ≤ G.diam) :
    (radius G).toNat ≤ G.diam - 1 := by
  classical
  -- A leaf `u` with unique neighbour `v`.
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  have hu1 : G.degree u = 1 := by rw [← hu]; exact hmin
  obtain ⟨v, huv, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hu1
  -- The extended diameter is finite.
  have hEdiam : G.ediam ≠ ⊤ := (SimpleGraph.connected_iff_ediam_ne_top).mp hconn
  -- Every vertex `x` satisfies `G.dist v x ≤ G.diam - 1`.
  have hdist_le : ∀ x : α, G.dist v x ≤ G.diam - 1 := by
    intro x
    by_cases hx : x = u
    · -- `x = u`: `v` and `u` are adjacent.
      rw [hx]
      have hvu : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm
      rw [hvu]
      omega
    · -- `x ≠ u`: use `G.dist u x = G.dist v x + 1 ≤ G.diam`.
      have hux : G.dist u x ≤ G.diam := SimpleGraph.dist_le_diam hEdiam
      have heq : G.dist u x = G.dist v x + 1 :=
        dist_eq_one_add_dist_of_unique_adj huv huniq hconn hx
      omega
  -- Convert distances to extended distances.
  have hed : ∀ x : α, G.edist v x ≤ ((G.diam - 1 : ℕ) : ℕ∞) := by
    intro x
    rw [← (hconn v x).coe_dist_eq_edist]
    exact ENat.natCast_le_natCast.mpr (hdist_le x)
  -- The eccentricity of `v` is at most `G.diam - 1`.
  have hecc : eccentricity G v ≤ ((G.diam - 1 : ℕ) : ℕ∞) := by
    unfold eccentricity
    exact Finset.sup_le_iff.mpr (fun x _ => hed x)
  -- The radius is the infimum of the eccentricities.
  have hrad : radius G ≤ ((G.diam - 1 : ℕ) : ℕ∞) :=
    le_trans (Finset.inf_le (Finset.mem_univ v)) hecc
  exact ENat.toNat_le_of_le_natCast hrad

/-! ## Part (2): `2 ≤ rad` implies `rad + 1 ≤ diam` -/

/-- **`rad(G) + 1 ≤ diam(G)` when `δ(G) = 1` and `rad(G) ≥ 2`.** -/
theorem rad_le_diam_sub_one_of_rad_ge_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hmin : G.minDegree = 1) (hrad : 2 ≤ (radius G).toNat) :
    (radius G).toNat + 1 ≤ G.diam := by
  classical
  -- `rad ≤ diam`, hence `2 ≤ diam`.
  have hle : (radius G).toNat ≤ G.diam := radius_toNat_le_diam G
  have hdiam : 2 ≤ G.diam := le_trans hrad hle
  -- A nonzero diameter forces connectedness.
  have hconn : G.Connected := by
    have hdiam_ne : G.diam ≠ 0 := by omega
    have hEdiam : G.ediam ≠ ⊤ := SimpleGraph.ediam_ne_top_of_diam_ne_zero hdiam_ne
    exact SimpleGraph.connected_of_ediam_ne_top hEdiam
  -- Apply part (1) and add one.
  have h1 : (radius G).toNat ≤ G.diam - 1 :=
    rad_le_diam_sub_one_of_minDegree_one G hconn hmin hdiam
  omega

end ProofGen.Conjecture84
