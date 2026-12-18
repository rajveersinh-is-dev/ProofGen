module

public import ProofGen.Conjecture84.Conjecture84
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-!
# Written on the Wall II — Conjecture 84, easy cases

We prove the two easy cases of `ProofGen.Conjecture84.Conjecture84Statement`
without touching `Conjecture84.lean`:

1. `conjecture84_case_radius_le_one`: any connected nontrivial `G` with `0 < G.minDegree`
   and `(radius G).toNat ≤ 1` satisfies `2 * rad / δ ≤ tree(G)`, because there is an
   edge `K₂` (an induced tree on `2` vertices).
2. `conjecture84_isTree` (proved in `Conjecture84General`): any nontrivial tree `G`
   with positive minimum degree satisfies `2 * rad / δ ≤ tree(G)`, because
   `tree(G) = Fintype.card α`, `δ = 1`, and `2 * rad(G) ≤ Fintype.card α`.
-/

@[expose] public section

namespace ProofGen.Conjecture84

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## The set of induced-tree sizes -/

/-- The set whose `sSup` is `largestInducedTreeSize`. -/
def inducedTreeSizes (G : SimpleGraph α) : Set ℕ :=
  { k : ℕ | ∃ S : Finset α, (G.induce (S : Set α)).IsTree ∧ S.card = k }

lemma largestInducedTreeSize_def (G : SimpleGraph α) :
    largestInducedTreeSize G = sSup (inducedTreeSizes G) := rfl

/-- Every induced-tree size is at most the number of vertices. -/
lemma inducedTreeSizes_bddAbove (G : SimpleGraph α) : BddAbove (inducedTreeSizes G) := by
  refine ⟨Fintype.card α, ?_⟩
  rintro k ⟨S, _, rfl⟩
  exact Finset.card_le_univ S

/-- Any induced tree on `S` gives a lower bound on `largestInducedTreeSize`. -/
lemma le_largestInducedTreeSize (G : SimpleGraph α) {S : Finset α}
    (hS : (G.induce (S : Set α)).IsTree) : S.card ≤ largestInducedTreeSize G := by
  rw [largestInducedTreeSize_def]
  exact le_csSup (inducedTreeSizes_bddAbove G) ⟨S, hS, rfl⟩

/-! ## An edge `K₂` is an induced tree -/

/-- On a `2`-element set `{v, w}` with `G.Adj v w`, the induced subgraph is a tree (`K₂`). -/
lemma induced_pair_isTree (G : SimpleGraph α) {v w : α} (hvw : G.Adj v w) :
    (G.induce ({v, w} : Set α)).IsTree := by
  classical
  have hne : v ≠ w := hvw.ne
  -- The two vertices are exactly `v` and `w`.
  have hmem : ∀ a : ↥({v, w} : Set α), a.1 = v ∨ a.1 = w := by
    intro a
    have h := a.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    exact h
  have hvmem : v ∈ ({v, w} : Set α) := Set.mem_insert v _
  refine ⟨?_, ?_⟩
  · -- Connected
    apply SimpleGraph.Connected.mk
    · -- Preconnected
      intro a b
      by_cases hab : a = b
      · subst hab; exact Reachable.refl _
      · -- distinct vertices in `{v,w}` are `v` and `w`, adjacent
        have ha := hmem a
        have hb := hmem b
        rw [Subtype.ext_iff] at hab
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · -- a = v, b = w
          have hAdj : (G.induce ({v, w} : Set α)).Adj a b := by
            show G.Adj a.1 b.1
            rw [ha, hb]; exact hvw
          exact hAdj.reachable
        · -- a = w, b = v
          have hAdj : (G.induce ({v, w} : Set α)).Adj a b := by
            show G.Adj a.1 b.1
            rw [ha, hb]; exact hvw.symm
          exact hAdj.reachable
        · exact absurd (ha.trans hb.symm) hab
  · -- Acyclic, because the vertex type has at most two elements
    apply SimpleGraph.IsAcyclic.of_card_le_two
    -- `ENat.card ↥{v,w} = ({v,w}).encard ≤ 2`
    have hcard : ({v, w} : Set α).encard ≤ 2 := by
      have h1 : ({v, w} : Set α) = insert v ({w} : Set α) := rfl
      rw [h1]
      calc (insert v ({w} : Set α)).encard
          ≤ ({w} : Set α).encard + 1 := Set.encard_insert_le _ _
        _ = 1 + 1 := by rw [Set.encard_singleton]
        _ = 2 := rfl
    exact hcard

/-! ## Case (1): radius ≤ 1 -/

/-- With positive minimum degree there is an edge, giving an induced `K₂`. -/
lemma largestInducedTreeSize_two_le_of_minDegree_pos
    (G : SimpleGraph α) [DecidableRel G.Adj] (hmin : 0 < G.minDegree) :
    2 ≤ largestInducedTreeSize G := by
  classical
  -- `0 < minDegree` forces `α` nonempty
  haveI : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : G.minDegree = 0 := by
      letI : Subsingleton α := ⟨fun a _ => h.elim a⟩
      exact SimpleGraph.minDegree_of_subsingleton G
    rw [h0] at hmin
    exact Nat.lt_irrefl 0 hmin
  -- some vertex has positive degree
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hvpos : 0 < G.degree v := by rw [← hv]; exact hmin
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp hvpos
  -- `{v,w}` induces a `K₂`, an induced tree on `2` vertices
  have hne : v ≠ w := hvw.ne
  have hcard : ({v, w} : Finset α).card = 2 := Finset.card_pair hne
  have hS : (G.induce (({v, w} : Finset α) : Set α)).IsTree := by
    have h : (({v, w} : Finset α) : Set α) = ({v, w} : Set α) := by simp
    rw [h]; exact induced_pair_isTree G hvw
  have h2 := le_largestInducedTreeSize G hS
  rwa [hcard] at h2

/-- **Case (1).** Connected nontrivial `G`, `0 < δ`, `rad ≤ 1`. -/
theorem conjecture84_case_radius_le_one
    [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : 0 < G.minDegree)
    (hrad : (radius G).toNat ≤ 1) :
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  have hδ1 : (1 : ℕ) ≤ G.minDegree := hmin
  have hδR : (1 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hδ1
  have hδpos : (0 : ℝ) < (G.minDegree : ℝ) := lt_of_lt_of_le zero_lt_one hδR
  have hradR : ((radius G).toNat : ℝ) ≤ 1 := by exact_mod_cast hrad
  -- `2 * rad / δ ≤ 2`
  have hnum : 2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hδpos]
    have hr : 2 * ((radius G).toNat : ℝ) ≤ 2 := by linarith [hradR]
    have hd : (2 : ℝ) ≤ 2 * (G.minDegree : ℝ) := by linarith [hδR]
    linarith [hr, hd]
  -- `2 ≤ largestInducedTreeSize G`
  have htree : (2 : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
    have h2 : 2 ≤ largestInducedTreeSize G :=
      largestInducedTreeSize_two_le_of_minDegree_pos G hmin
    exact_mod_cast h2
  exact le_trans hnum htree

/-! ## Case (2): trees -/

/-- Our local `radius` coincides with Mathlib's `SimpleGraph.radius`. -/
lemma radius_eq_mathlib (G : SimpleGraph α) :
    ProofGen.Conjecture84.radius G = SimpleGraph.radius G := by
  classical
  unfold ProofGen.Conjecture84.radius SimpleGraph.radius SimpleGraph.eccent
    ProofGen.Conjecture84.eccentricity
  rw [Finset.inf_univ_eq_iInf]
  simp_rw [Finset.sup_univ_eq_iSup]

/-- Connected nontrivial `G`: `diam + 1 ≤ Fintype.card α`. -/
lemma diam_add_one_le_card {G : SimpleGraph α} [Nontrivial α] [DecidableRel G.Adj]
    (hG : G.Connected) : G.diam + 1 ≤ Fintype.card α := by
  classical
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hplen⟩ := (hG u v).exists_path_of_dist
  have hlt : p.length < Nat.card α := hp.length_lt_natCard
  have hcard : Fintype.card α = Nat.card α := Fintype.card_eq_nat_card
  rw [hplen, huv] at hlt
  omega

/-- Whole-graph induced subgraph of a tree is a tree. -/
lemma induced_univ_isTree {G : SimpleGraph α} [Nontrivial α] [DecidableRel G.Adj]
    (hG : G.IsTree) : (G.induce ((Finset.univ : Finset α) : Set α)).IsTree := by
  classical
  rw [Finset.coe_univ]
  exact (SimpleGraph.induceUnivIso G).isTree_iff.mpr hG

/-- A nontrivial tree has `largestInducedTreeSize = Fintype.card α`. -/
lemma largestInducedTreeSize_eq_card_of_isTree {G : SimpleGraph α} [Nontrivial α]
    [DecidableRel G.Adj] (hG : G.IsTree) :
    largestInducedTreeSize G = Fintype.card α := by
  classical
  -- whole graph is an induced tree on `card` vertices, giving `card ∈ inducedTreeSizes G`
  have hwhole : Fintype.card α ∈ inducedTreeSizes G := by
    refine ⟨Finset.univ, induced_univ_isTree hG, Finset.card_univ⟩
  apply le_antisymm
  · -- every induced tree has at most `card` vertices
    rw [largestInducedTreeSize_def]
    apply csSup_le ⟨Fintype.card α, hwhole⟩
    rintro k ⟨S, _, rfl⟩
    exact Finset.card_le_univ S
  · -- `card` itself is an induced-tree size
    rw [largestInducedTreeSize_def]
    exact le_csSup (inducedTreeSizes_bddAbove G) hwhole

end ProofGen.Conjecture84
