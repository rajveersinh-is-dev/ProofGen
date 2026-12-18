module

public import ProofGen.Conjecture84.Conjecture84
public import ProofGen.Conjecture84.Conjecture84Lemmas
public import ProofGen.Conjecture84.Conjecture84Cases
public import Mathlib.Tactic

/-!
# Core helper lemmas for WOWII Conjecture 84

This file collects two general-purpose helpers used throughout the case analysis.

1. `no_one_neighbor_of_lt`: if `S` induces a tree on `k` vertices and no induced tree of
   `G` has more than `k` vertices (`largestInducedTreeSize G < k + 1`), then no vertex
   outside `S` has a *unique* neighbour in `S`.  This generalizes
   `no_one_neighbor_of_lt_six` from `Conjecture84Rad3.lean` from `k = 5` to arbitrary `k`.

2. `two_add_dist_le_tree_of_leaf`: if `u` is a leaf with unique neighbour `v`, then for
   every vertex `w ≠ u` at distance `d = G.dist v w ≥ 1` from `v` there is an induced tree
   on `d + 2` vertices (a shortest `v`–`w` path together with the pendant vertex `u`).
   This generalizes `six_le_of_ecc_v_ge_four` from `Conjecture84Rad3.lean` from the case
   `d ≥ 4` to all distances.

The hypothesis `w ≠ u` in the second lemma is necessary: in the graph `K₂` with vertices
`u, v`, the vertex `u` is a leaf with unique neighbour `v`, `G.dist v u = 1`, but
`largestInducedTreeSize G = 2 < 1 + 2`.  (For `w = u` the shortest path already contains
the leaf, so it cannot be added a second time.)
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

/-! ## Inserting a pendant vertex into an induced tree -/

/-- **Adding a pendant vertex to a tree yields a tree.**
If `T = G.induce S` is a tree, `x ∉ S`, `x` is adjacent to `t ∈ S`, and `x` has no other
neighbour in `S`, then `G.induce (insert x S)` is a tree. -/
lemma isTree_insert_of_unique_adj (G : SimpleGraph α) {S : Finset α} {x t : α}
    (hT : (G.induce (S : Set α)).IsTree)
    (hx : x ∉ S) (ht : t ∈ S) (hxt : G.Adj x t)
    (huniq : ∀ w ∈ S, G.Adj x w → w = t) :
    (G.induce ((insert x S : Finset α) : Set α)).IsTree := by
  classical
  set S' : Finset α := insert x S with hS'
  set T := G.induce (S : Set α) with hTdef
  set T' := G.induce ((S' : Finset α) : Set α) with hT'def
  have hxS' : x ∈ S' := Finset.mem_insert_self x S
  have hSsub : (S : Set α) ⊆ (S' : Set α) := by
    intro a ha
    simp only [hS', Finset.mem_coe, Finset.mem_insert]
    exact Or.inr ha
  -- **Connectedness**: every vertex of `T'` is reachable from `x`.
  have hxt' : T'.Adj ⟨x, hxS'⟩ ⟨t, hSsub ht⟩ := hxt
  have hconn : T'.Connected := by
    have hreach : ∀ a : ↥((S' : Finset α) : Set α), T'.Reachable ⟨x, hxS'⟩ a := by
      intro a
      have ha_mem : a.1 ∈ (S : Set α) ∨ a.1 = x := by
        have hc : a.1 ∈ (S' : Set α) := a.2
        simp only [hS', Finset.mem_coe, Finset.mem_insert] at hc
        tauto
      rcases ha_mem with haS | hax
      · have hreachT := (hT.connected.preconnected ⟨t, ht⟩ ⟨a.1, haS⟩).map
          (G.induceHomOfLE hSsub).toHom
        have e1 : (G.induceHomOfLE hSsub).toHom ⟨t, ht⟩ =
            (⟨t, hSsub ht⟩ : ↥((S' : Finset α) : Set α)) := rfl
        have e2 : (G.induceHomOfLE hSsub).toHom ⟨a.1, haS⟩ = a := Subtype.ext rfl
        rw [e1, e2] at hreachT
        exact hxt'.reachable.trans hreachT
      · have ha' : a = ⟨x, hxS'⟩ := Subtype.ext hax
        rw [ha']
    refine @SimpleGraph.Connected.mk _ _ ?_ ?_
    · intro a b
      exact (hreach a).symm.trans (hreach b)
    · exact ⟨⟨x, hxS'⟩⟩
  -- **Edge count**: `T'` has exactly one more edge than `T`.
  have hTcard : T.edgeFinset.card + 1 = S.card := by
    simpa using hT.card_edgeFinset
  have hfilter : G.edgeFinset ∩ S'.sym2 =
      insert s(x, t) (G.edgeFinset ∩ S.sym2) := by
    rw [hS', Finset.sym2_insert, Finset.inter_union_distrib_left]
    have himg : G.edgeFinset ∩ (insert x S).image (fun b => s(x, b)) = {s(x, t)} := by
      ext e
      rw [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨he, b, hb, rfl⟩
        have hadj : G.Adj x b := by
          rw [← G.mem_edgeSet, ← G.mem_edgeFinset]
          exact he
        rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact absurd hadj (fun h => h.ne rfl)
        · rw [huniq b hbS hadj]
      · intro he
        rw [he]
        exact ⟨by rw [G.mem_edgeFinset, G.mem_edgeSet]; exact hxt,
          t, Finset.mem_insert_of_mem ht, rfl⟩
    rw [himg, Finset.insert_eq]
  have hT'edge : T'.edgeFinset.card = T.edgeFinset.card + 1 := by
    rw [← card_filter_edgeFinset_toFinset_subset (G := G) (s := S')]
    rw [filter_edgeFinset_toFinset_subset, hfilter, Finset.card_insert_of_notMem]
    · rw [← filter_edgeFinset_toFinset_subset, card_filter_edgeFinset_toFinset_subset]
    · rintro hmem
      rw [Finset.mem_inter, Finset.mem_sym2_iff] at hmem
      exact hx (hmem.2 x (Sym2.mem_mk_left x t))
  have hT'card : T'.edgeFinset.card + 1 = S'.card := by
    rw [hT'edge, hTcard, hS', Finset.card_insert_of_notMem hx]
  -- **Conclusion**.
  have hS'card : Fintype.card ↥((S' : Finset α) : Set α) = S'.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    hS'card]
  exact hT'card

/-! ## No unique neighbour outside a maximal induced tree -/

/-- **No-1-neighbour.** If `S` induces a tree on `k` vertices and
`largestInducedTreeSize G < k + 1`, then no vertex `x ∉ S` has exactly one neighbour
in `S`. -/
lemma no_one_neighbor_of_lt (G : SimpleGraph α) {S : Finset α} {k : ℕ}
    (hT : (G.induce (S : Set α)).IsTree) (hS : S.card = k)
    (hlt : largestInducedTreeSize G < k + 1)
    {x : α} (hx : x ∉ S) :
    ¬ (∃! t, t ∈ S ∧ G.Adj x t) := by
  classical
  rintro ⟨t, ⟨ht, hxt⟩, huniq⟩
  have huniq' : ∀ w ∈ S, G.Adj x w → w = t := by
    intro w hw hadj
    exact huniq w ⟨hw, hadj⟩
  have hT' : (G.induce ((insert x S : Finset α) : Set α)).IsTree :=
    isTree_insert_of_unique_adj G hT hx ht hxt huniq'
  have hcard : (insert x S : Finset α).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hx, hS]
  have hle := le_largestInducedTreeSize G hT'
  rw [hcard] at hle
  omega

/-! ## A leaf plus a shortest path -/

/-- **`d + 2 ≤ tree(G)` from a leaf and a vertex at distance `d`.**
Let `G` be connected and let `u` be a leaf whose unique neighbour is `v`.  For every
`w ≠ u` with `1 ≤ G.dist v w`, there is an induced tree on `G.dist v w + 2` vertices:
the support of a shortest `v`–`w` path together with the pendant vertex `u`. -/
lemma two_add_dist_le_tree_of_leaf (G : SimpleGraph α) (hconn : G.Connected) {u v : α}
    (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    {w : α} (hw : 1 ≤ G.dist v w) (hwu : w ≠ u) :
    G.dist v w + 2 ≤ largestInducedTreeSize G := by
  classical
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v w
  set S := p.support.toFinset with hS
  have hT : (G.induce (↑S : Set α)).IsTree :=
    induced_shortest_path_isTree G hp_path hp_len
  have hu_ne_v : u ≠ v := huv.ne
  have hu_ne_w : u ≠ w := hwu.symm
  have hns : (G.neighborSet u).Subsingleton := by
    intro a ha b hb
    exact (huniq a ha).trans (huniq b hb).symm
  have hu_notmem : u ∉ S := by
    have h := hp_path.isTrail.notMem_support_of_subsingleton_neighborSet hu_ne_v hu_ne_w hns
    rwa [hS, List.mem_toFinset]
  have hv_mem : v ∈ S := by
    rw [hS, List.mem_toFinset]
    exact p.start_mem_support
  have huniq' : ∀ x ∈ S, G.Adj u x → x = v := fun x _ h => huniq x h
  have hT' : (G.induce ((insert u S : Finset α) : Set α)).IsTree :=
    isTree_insert_of_unique_adj G hT hu_notmem hv_mem huv huniq'
  have hcard : (insert u S : Finset α).card = G.dist v w + 2 := by
    rw [Finset.card_insert_of_notMem hu_notmem]
    have hnodup : p.support.Nodup := (p.isPath_def).mp hp_path
    have hScard : S.card = p.length + 1 := by
      rw [hS, List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support]
    rw [hScard, hp_len]
  have hle := le_largestInducedTreeSize G hT'
  rwa [hcard] at hle

end ProofGen.Conjecture84
