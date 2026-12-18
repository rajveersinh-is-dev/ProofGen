module

public import ProofGen.Conjecture84.Conjecture84
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.Tactic

/-
Copyright (c) 2026 ProofGen contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Helper lemmas for WOWII Conjecture 84

Machine-verified facts supporting `ProofGen.Conjecture84.Conjecture84Statement`:

1. On a connected finite nontrivial graph, `eccentricity G v < ⊤` and `radius G < ⊤`.
2. `tree(G) ≥ rad(G) + 1` (via a shortest path, which induces a tree).
3. The `δ(G) ≥ 2` case of Conjecture 84.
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

/-! ## Part (1): finiteness of eccentricity and radius -/

/-- On a connected graph, every edist is finite. -/
lemma edist_ne_top_of_connected (G : SimpleGraph α) (hconn : G.Connected) (v w : α) :
    G.edist v w ≠ ⊤ :=
  edist_ne_top_iff_reachable.mpr (hconn.preconnected v w)

/-- On a connected finite graph, eccentricity is finite. -/
lemma eccentricity_ne_top (G : SimpleGraph α) (hconn : G.Connected) (v : α) :
    eccentricity G v ≠ ⊤ := by
  unfold eccentricity
  intro h
  rw [Finset.sup_eq_top_iff] at h
  obtain ⟨w, _, hw⟩ := h
  exact edist_ne_top_of_connected G hconn v w hw

/-- On a connected finite graph, eccentricity is `< ⊤`. -/
lemma eccentricity_lt_top (G : SimpleGraph α) (hconn : G.Connected) (v : α) :
    eccentricity G v < ⊤ :=
  lt_top_iff_ne_top.mpr (eccentricity_ne_top G hconn v)

/-- On a connected finite nonempty graph, radius is finite. -/
lemma radius_ne_top (G : SimpleGraph α) (hconn : G.Connected) :
    radius G ≠ ⊤ := by
  unfold radius
  intro h
  obtain ⟨v⟩ := hconn.nonempty
  have hle : Finset.univ.inf (eccentricity G) ≤ eccentricity G v :=
    Finset.inf_le (Finset.mem_univ v)
  rw [h] at hle
  exact eccentricity_ne_top G hconn v (top_le_iff.mp hle)

/-- On a connected finite nonempty graph, radius is `< ⊤`. -/
lemma radius_lt_top (G : SimpleGraph α) (hconn : G.Connected) :
    radius G < ⊤ :=
  lt_top_iff_ne_top.mpr (radius_ne_top G hconn)

/-! ## Shortest paths are chordless -/

lemma sym2_mem_edges_of_length_one {G : SimpleGraph α} {u v : α} (q : G.Walk u v)
    (h : q.length = 1) : s(u, v) ∈ q.edges := by
  cases q with
  | nil => simp at h
  | cons h1 tail =>
    cases tail with
    | nil => simp [SimpleGraph.Walk.edges_cons]
    | cons h2 t2 => simp [SimpleGraph.Walk.length_cons] at h

/-- If `p` has a chord between two of its vertices, there's a shorter walk with same endpoints. -/
lemma exists_shorter_walk_of_chord (G : SimpleGraph α) {u v u' v' : α} (p : G.Walk u v)
    (hu' : u' ∈ p.support) (hv' : v' ∈ p.support) (hadj : G.Adj u' v')
    (hnot : s(u', v') ∉ p.edges) :
    ∃ w : G.Walk u v, w.length < p.length := by
  classical
  obtain ⟨p1, p2, hp12⟩ := p.mem_support_iff_exists_append.mp hu'
  have hv'12 : v' ∈ p1.support ∨ v' ∈ p2.support := by
    have hv'' : v' ∈ p.support := hv'
    rw [hp12, SimpleGraph.Walk.mem_support_append_iff] at hv''
    exact hv''
  have pedges : p.edges = p1.edges ++ p2.edges := by
    rw [hp12]; exact SimpleGraph.Walk.edges_append _ _
  have hp1sub : p1.edges ⊆ p.edges := by rw [pedges]; intro e he; exact List.mem_append_left _ he
  have hp2sub : p2.edges ⊆ p.edges := by rw [pedges]; intro e he; exact List.mem_append_right _ he
  rcases hv'12 with hv'1 | hv'2
  · obtain ⟨p1a, p1b, hp1ab⟩ := p1.mem_support_iff_exists_append.mp hv'1
    have hnotv'u' : s(v', u') ∉ p.edges := by rw [Sym2.eq_swap]; exact hnot
    have hp1bsub : p1b.edges ⊆ p.edges := by
      have h1 : p1b.edges ⊆ p1.edges := by
        rw [hp1ab, SimpleGraph.Walk.edges_append]; intro e he; exact List.mem_append_right _ he
      exact fun e he => hp1sub (h1 he)
    have hlen0 : p1b.length ≠ 0 := by
      intro h0
      have hn : p1b.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp h0
      have hv'u' : v' = u' := hn.eq
      exact hadj.ne hv'u'.symm
    have hlen1 : p1b.length ≠ 1 := by
      intro h1
      exact hnotv'u' (hp1bsub (sym2_mem_edges_of_length_one p1b h1))
    have hlen2 : 2 ≤ p1b.length := by omega
    let w : G.Walk u v := (p1a.append (SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil)).append p2
    refine ⟨w, ?_⟩
    have hp : p = p1a.append (p1b.append p2) := by rw [hp12, hp1ab, SimpleGraph.Walk.append_assoc]
    have hwlen : w.length = p1a.length + 1 + p2.length := by
      simp [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
    have hplen : (p1a.append (p1b.append p2)).length = p1a.length + p1b.length + p2.length := by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append]; omega
    rw [hp, hwlen, hplen]; omega
  · obtain ⟨p2a, p2b, hp2ab⟩ := p2.mem_support_iff_exists_append.mp hv'2
    have hp2asub : p2a.edges ⊆ p.edges := by
      have h1 : p2a.edges ⊆ p2.edges := by
        rw [hp2ab, SimpleGraph.Walk.edges_append]; intro e he; exact List.mem_append_left _ he
      exact fun e he => hp2sub (h1 he)
    have hlen0 : p2a.length ≠ 0 := by
      intro h0
      have hn : p2a.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp h0
      have hu'v' : u' = v' := hn.eq
      exact hadj.ne hu'v'
    have hlen1 : p2a.length ≠ 1 := by
      intro h1
      exact hnot (hp2asub (sym2_mem_edges_of_length_one p2a h1))
    have hlen2 : 2 ≤ p2a.length := by omega
    let w : G.Walk u v := (p1.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)).append p2b
    refine ⟨w, ?_⟩
    have hp : p = (p1.append p2a).append p2b := by rw [hp12, hp2ab, SimpleGraph.Walk.append_assoc]
    have hwlen : w.length = p1.length + 1 + p2b.length := by
      simp [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
    have hplen : ((p1.append p2a).append p2b).length = p1.length + p2a.length + p2b.length := by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append]
    rw [hp, hwlen, hplen]; omega

/-- A shortest walk is chordless. -/
lemma isChordless_of_length_eq_dist (G : SimpleGraph α) {u v : α} {p : G.Walk u v}
    (h : p.length = G.dist u v) : p.IsChordless := by
  classical
  rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
  intro u' v' hu' hv' hadj
  by_contra hnot
  obtain ⟨w, hw⟩ := exists_shorter_walk_of_chord G p hu' hv' hadj hnot
  have hle : G.dist u v ≤ w.length := G.dist_le w
  rw [← h] at hle
  omega

/-! ## Connectedness of the induced subgraph on a walk's support -/

lemma reachable_induce (G : SimpleGraph α) {S : Finset α} {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (q : G.Walk x y) (hq : ∀ a ∈ q.support, a ∈ S) :
    (G.induce (↑S : Set α)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hw : ∀ a ∈ q.support, a ∈ (↑S : Set α) := by intro a ha; exact hq a ha
  let q' := q.induce (↑S : Set α) hw
  have hx' : (⟨x, hw _ q.start_mem_support⟩ : (↥(↑S : Set α))) = ⟨x, hx⟩ := rfl
  have hy' : (⟨y, hw _ q.end_mem_support⟩ : (↥(↑S : Set α))) = ⟨y, hy⟩ := rfl
  rw [← hx', ← hy']
  exact ⟨q'⟩

lemma exists_subwalk_of_mem_support (G : SimpleGraph α) {u v x y : α}
    (p : G.Walk u v) (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ q : G.Walk x y, ∀ a ∈ q.support, a ∈ p.support := by
  classical
  obtain ⟨p1, p2, hp12⟩ := p.mem_support_iff_exists_append.mp hx
  have hy' : y ∈ p1.support ∨ y ∈ p2.support := by
    have : y ∈ p.support := hy
    rw [hp12, SimpleGraph.Walk.mem_support_append_iff] at this
    exact this
  have hsub1 : p1.support ⊆ p.support := by
    intro a ha; rw [hp12, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl ha
  have hsub2 : p2.support ⊆ p.support := by
    intro a ha; rw [hp12, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inr ha
  cases hy' with
  | inl hy1 =>
    refine ⟨(p1.dropUntil y hy1).reverse, ?_⟩
    intro a ha
    apply hsub1
    have hmem : a ∈ (p1.dropUntil y hy1).support := by
      have := ha
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
      exact this
    exact SimpleGraph.Walk.support_dropUntil_subset_support p1 hy1 hmem
  | inr hy2 =>
    refine ⟨p2.takeUntil y hy2, ?_⟩
    intro a ha
    apply hsub2
    exact SimpleGraph.Walk.support_takeUntil_subset_support p2 hy2 ha

/-- The induced subgraph on the support of a walk is connected. -/
lemma connected_induce_support (G : SimpleGraph α) {u v : α} (p : G.Walk u v) :
    (G.induce (↑(p.support.toFinset) : Set α)).Connected := by
  classical
  set S := p.support.toFinset with hSdef
  set S' := (↑S : Set α) with hS'def
  have hw : ∀ a ∈ p.support, a ∈ S' := by
    intro a ha; rw [hS'def, hSdef]; exact List.mem_toFinset.mpr ha
  have hmem : ∀ (x : ↥S'), x.1 ∈ p.support := by
    intro x
    have hx : x.1 ∈ S := x.2
    rw [hSdef] at hx
    exact List.mem_toFinset.mp hx
  refine @SimpleGraph.Connected.mk _ _ ?_ ?_
  · intro x y
    obtain ⟨q, hq⟩ := exists_subwalk_of_mem_support G p (hmem x) (hmem y)
    have hqS : ∀ a ∈ q.support, a ∈ S := by
      intro a ha
      rw [hSdef]; exact List.mem_toFinset.mpr (hq a ha)
    have hxS : x.1 ∈ S := x.2
    have hyS : y.1 ∈ S := y.2
    have hr := reachable_induce G hxS hyS q hqS
    have hxeq : (⟨x.1, hxS⟩ : ↥S') = x := Subtype.ext rfl
    have hyeq : (⟨y.1, hyS⟩ : ↥S') = y := Subtype.ext rfl
    rw [hxeq, hyeq] at hr
    exact hr
  · exact ⟨⟨u, hw u p.start_mem_support⟩⟩

/-! ## Induced subgraph on a shortest path is a tree -/

/-- `s(a,b)` is an edge of the induced walk iff `G.Adj a.1 b.1`, for a chordless walk. -/
lemma edges_mem_induce_iff {G : SimpleGraph α} {u v : α} (p : G.Walk u v)
    (S : Set α) (hw : ∀ a ∈ p.support, a ∈ S) (a b : ↑S) (hchord : p.IsChordless)
    (ha : a.1 ∈ p.support) (hb : b.1 ∈ p.support) :
    s(a, b) ∈ (p.induce S hw).edges ↔ G.Adj a.1 b.1 := by
  classical
  constructor
  · intro h
    apply SimpleGraph.induce_adj.mp
    apply (G.induce S).mem_edgeSet.mp
    apply SimpleGraph.Walk.edges_subset_edgeSet
    exact h
  · intro hadj
    have hmem : s(a.1, b.1) ∈ p.edges := hchord.mem_edges ha hb hadj
    have hmap := SimpleGraph.Walk.map_induce p hw
    have hedges := SimpleGraph.Walk.edges_map (SimpleGraph.Embedding.induce S).toHom (p.induce S hw)
    rw [hmap] at hedges
    have hmem2 : s(a.1, b.1) ∈ List.map (Sym2.map ⇑(SimpleGraph.Embedding.induce S).toHom) (p.induce S hw).edges :=
      hedges ▸ hmem
    rw [List.mem_map] at hmem2
    obtain ⟨x, hx, hxeq⟩ := hmem2
    have key : s(a, b) = x := by
      apply (Sym2.map.injective Subtype.val_injective)
      rw [Sym2.map_mk]
      exact hxeq.symm
    rw [key]; exact hx

lemma edgeSet_induce_support {G : SimpleGraph α} {u v : α} (p : G.Walk u v) (hchord : p.IsChordless)
    (S' : Set α) (hS' : S' = {x | x ∈ p.support}) (hw : ∀ a ∈ p.support, a ∈ S') :
    (G.induce S').edgeSet = (p.induce S' hw).edgeSet := by
  classical
  have ha_mem : ∀ (x : ↑S'), x.1 ∈ p.support := by
    intro x
    have hx : x.1 ∈ {y | y ∈ p.support} := (Set.ext_iff.mp hS' x.1).mp x.2
    exact hx
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
    constructor
    · intro hadj
      apply (p.induce S' hw).mem_edgeSet.mpr
      apply (edges_mem_induce_iff p S' hw a b hchord (ha_mem a) (ha_mem b)).mpr
      exact hadj
    · intro hmem
      apply (edges_mem_induce_iff p S' hw a b hchord (ha_mem a) (ha_mem b)).mp
      apply (p.induce S' hw).mem_edgeSet.mp
      exact hmem

lemma induced_edgeSet_ncard {G : SimpleGraph α} {u v : α} (p : G.Walk u v) (hp : p.IsPath)
    (hchord : p.IsChordless) :
    (G.induce (↑(p.support.toFinset) : Set α)).edgeSet.ncard = p.length := by
  classical
  set S := p.support.toFinset with hSdef
  set S' := (↑S : Set α) with hS'def
  have hw : ∀ a ∈ p.support, a ∈ S' := by
    intro a ha; rw [hS'def, hSdef]; exact List.mem_toFinset.mpr ha
  have hS'eq : S' = {x | x ∈ p.support} := by
    rw [hS'def, hSdef]; ext x; simp [List.mem_toFinset]
  rw [edgeSet_induce_support p hchord S' hS'eq hw]
  -- edgeSet.ncard of induced walk
  rw [← SimpleGraph.Walk.coe_edges_toFinset, Set.ncard_coe_finset]
  have hndup : (p.induce S' hw).edges.Nodup := by
    apply SimpleGraph.Walk.edges_nodup_of_support_nodup
    rw [SimpleGraph.Walk.support_induce, List.nodup_attachWith]
    exact (p.isPath_def).mp hp
  rw [List.toFinset_card_of_nodup hndup, SimpleGraph.Walk.length_edges, SimpleGraph.Walk.length_induce]

/-- The induced subgraph on the support of a shortest path is a tree. -/
lemma induced_shortest_path_isTree (G : SimpleGraph α) {u v : α} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : p.length = G.dist u v) :
    (G.induce (↑(p.support.toFinset) : Set α)).IsTree := by
  classical
  have hchord : p.IsChordless := isChordless_of_length_eq_dist G hlen
  set S := p.support.toFinset with hSdef
  set S' := (↑S : Set α) with hS'def
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected_induce_support G p, ?_⟩
  -- Nat.card edgeSet + 1 = Nat.card S'
  rw [Nat.card_coe_set_eq, induced_edgeSet_ncard p hp hchord]
  -- Nat.card S' = S.card
  have hcardS : Nat.card (↥S') = S.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcardS]
  -- S.card = p.length + 1
  have hnodup : p.support.Nodup := (p.isPath_def).mp hp
  have hcard : S.card = p.length + 1 := by
    rw [hSdef, List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support]
  rw [hcard]

/-! ## Part (2): `tree(G) ≥ rad(G) + 1` -/

/-- `tree(G) ≥ rad(G) + 1`. -/
lemma rad_add_one_le_largestInducedTreeSize (G : SimpleGraph α) [Nonempty α] (hconn : G.Connected) :
    (radius G).toNat + 1 ≤ largestInducedTreeSize G := by
  classical
  -- find a center c achieving eccentricity = radius
  have huniv : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf Finset.univ huniv (eccentricity G)
  -- hc : Finset.univ.inf (eccentricity G) = eccentricity G c
  have hc_rad : eccentricity G c = radius G := hc.symm.trans rfl
  -- find a far vertex w at distance eccentricity
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun w => G.edist c w)
  -- hw : Finset.univ.sup (fun w => G.edist c w) = G.edist c w
  have hcw : G.edist c w = radius G := by
    have h1 : G.edist c w = eccentricity G c := hw.symm.trans rfl
    exact h1.trans hc_rad
  -- shortest path c → w
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist c w
  -- p.length = G.dist c w = (G.edist c w).toNat = (radius G).toNat
  have hp_length : p.length = (radius G).toNat := by
    rw [hp_len, SimpleGraph.dist, hcw]
  -- induced subtree on p.support
  set S := p.support.toFinset with hSdef
  have hp_len_dist : p.length = G.dist c w := hp_len
  have hIsTree : (G.induce (↑S : Set α)).IsTree := induced_shortest_path_isTree G hp_path hp_len_dist
  have hcard : S.card = (radius G).toNat + 1 := by
    have hnodup : p.support.Nodup := (p.isPath_def).mp hp_path
    rw [hSdef, List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support, hp_length]
  -- sSup bound
  rw [largestInducedTreeSize, ← hcard]
  apply le_csSup
  · -- BddAbove
    refine ⟨Fintype.card α, ?_⟩
    intro k hk
    obtain ⟨T, _, rfl⟩ := hk
    exact Finset.card_le_univ T
  · exact ⟨S, hIsTree, rfl⟩

/-! ## Part (3): the `δ(G) ≥ 2` case of Conjecture 84 -/

/-- Conjecture 84 in the case `2 ≤ δ(G)`. -/
lemma conjecture84_minDegree_two :
    ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 ≤ G.minDegree →
      2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  intro α _ _ _ G _ hconn hδ
  classical
  haveI : Nonempty α := hconn.nonempty
  set rad := (radius G).toNat with hraddef
  set tree := largestInducedTreeSize G with htreedef
  set δ := G.minDegree with hδdef
  have hrad : rad + 1 ≤ tree := rad_add_one_le_largestInducedTreeSize G hconn
  have hδnat : 2 ≤ δ := hδ
  have hδR : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδnat
  have hδpos : (0 : ℝ) < (δ : ℝ) := by linarith
  have hrad0 : (0 : ℝ) ≤ (rad : ℝ) := by positivity
  -- nat facts cast to ℝ
  have hradtree : (rad : ℝ) + 1 ≤ (tree : ℝ) := by exact_mod_cast hrad
  have hradle : (rad : ℝ) ≤ (tree : ℝ) := by linarith
  -- 2 * rad / δ ≤ rad
  have hmain : 2 * (rad : ℝ) / (δ : ℝ) ≤ (rad : ℝ) := by
    rw [div_le_iff₀ hδpos]
    nlinarith [hδR, hrad0]
  -- conclude
  calc 2 * (rad : ℝ) / (δ : ℝ) ≤ (rad : ℝ) := hmain
    _ ≤ (tree : ℝ) := hradle

end ProofGen.Conjecture84
