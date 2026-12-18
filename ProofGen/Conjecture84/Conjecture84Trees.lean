module

public import ProofGen.Conjecture84.Conjecture84Lemmas
public import ProofGen.Conjecture84.Conjecture84Cases
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Tactic

/-!
# Written on the Wall II — Conjecture 84, diameter/tree bounds

1. `diam_add_one_le_largestInducedTreeSize`: `G.diam + 1 ≤ tree(G)` for connected nontrivial `G`,
   via `induced_shortest_path_isTree` on a diametral pair.
2. `conjecture84_of_two_rad_sub_one_le_diam`: if `G.Connected`, `0 < G.minDegree`, and
   `2 * (radius G).toNat - 1 ≤ G.diam`, then `2 * rad / δ ≤ tree(G)`.
3. `conjecture84_isTree` (in `Conjecture84General`): trees satisfy Conjecture 84.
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

/-! ## Part (1): `diam + 1 ≤ tree(G)` -/

/-- **`tree(G) ≥ diam(G) + 1`.** On a connected nontrivial finite graph, a shortest path between a
diametral pair induces a tree on `diam + 1` vertices. -/
theorem diam_add_one_le_largestInducedTreeSize [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hconn : G.Connected) :
    G.diam + 1 ≤ largestInducedTreeSize G := by
  classical
  haveI : Nonempty α := hconn.nonempty
  -- a diametral pair
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  -- shortest path `u → v`
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  set S := p.support.toFinset with hSdef
  have hp_len_dist : p.length = G.dist u v := hp_len
  have hIsTree : (G.induce (↑S : Set α)).IsTree :=
    induced_shortest_path_isTree G hp_path hp_len_dist
  have hcard : S.card = G.diam + 1 := by
    have hnodup : p.support.Nodup := (p.isPath_def).mp hp_path
    rw [hSdef, List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support, hp_len, huv]
  rw [← hcard]
  exact le_largestInducedTreeSize G hIsTree

/-! ## Part (2): `2 * rad - 1 ≤ diam ⇒ 2 * rad / δ ≤ tree(G)` -/

/-- **Conjecture 84 under `2 * rad - 1 ≤ diam`.** -/
theorem conjecture84_of_two_rad_sub_one_le_diam
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : 0 < G.minDegree)
    (hdiam : 2 * (radius G).toNat - 1 ≤ G.diam) :
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  classical
  haveI : Nonempty α := hconn.nonempty
  set rad := (radius G).toNat with hraddef
  set tree := largestInducedTreeSize G with htreedef
  set δ := G.minDegree with hδdef
  -- `diam + 1 ≤ tree`, `2 * rad - 1 ≤ diam` ⇒ `2 * rad ≤ tree`
  have hdiam_tree : G.diam + 1 ≤ tree := diam_add_one_le_largestInducedTreeSize G hconn
  have h2rad : 2 * rad ≤ tree := by omega
  -- casts to ℝ
  have hδpos : (0 : ℝ) < (δ : ℝ) := by
    have : (0 : ℕ) < δ := hmin
    exact_mod_cast this
  have hδ1 : (1 : ℝ) ≤ (δ : ℝ) := by
    have : (1 : ℕ) ≤ δ := hmin
    exact_mod_cast this
  have hrad0 : (0 : ℝ) ≤ (rad : ℝ) := by positivity
  have hradtree : 2 * (rad : ℝ) ≤ (tree : ℝ) := by exact_mod_cast h2rad
  -- `2 * rad / δ ≤ 2 * rad ≤ tree`
  have hmain : 2 * (rad : ℝ) / (δ : ℝ) ≤ 2 * (rad : ℝ) := by
    rw [div_le_iff₀ hδpos]
    nlinarith [hδ1, hrad0]
  exact le_trans hmain hradtree

end ProofGen.Conjecture84
