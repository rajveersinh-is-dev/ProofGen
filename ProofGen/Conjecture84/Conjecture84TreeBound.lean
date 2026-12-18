module

public import ProofGen.Conjecture84.Conjecture84Cases
public import ProofGen.Conjecture84.Conjecture84Trees
public import ProofGen.Conjecture84.Conjecture84DiamBound

/-
Copyright (c) 2026 ProofGen contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Erdős–Saks–Sós (1986), Theorem 2.2, after Fan Chung

Every finite connected simple graph `G` contains an induced tree on at least
`2 * rad(G) - 1` vertices, i.e. `2 * rad(G) - 1 ≤ tree(G)`.

This file is an original Lean 4 formalization of the published proof
(P. Erdős, M. Saks and V. T. Sós, *Maximum Induced Trees in Graphs*,
J. Combin. Theory Ser. B 41 (1986), Theorem 2.2; the proof is due to Fan Chung).
The argument is an induction on the number of vertices:

* delete a non-cut vertex `vr`, obtaining a connected induced subgraph `H`;
* if `rad(H) ≥ rad(G)`, the induction hypothesis in `H` finishes;
* otherwise `rad(H) = rad(G) - 1`.  With a center `v0` of `H`, two geodesics
  `q : v0 → vr` (length `r`) and `p : v0 → w` (length between `r - 2` and
  `r - 1`) are constructed; their supports meet only in `v0` and are joined by
  at most the single edge `q[1]–p[1]`.  This yields a chordless path with at
  least `2 * r - 1` vertices, whose support induces a tree.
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

open SimpleGraph

namespace ProofGen.Conjecture84

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## 1. Metric preliminaries for the local radius -/

/-- The radius is a lower bound for every eccentricity. -/
lemma ess_radius_le_eccentricity (G : SimpleGraph α) (v : α) :
    radius G ≤ eccentricity G v :=
  Finset.inf_le (Finset.mem_univ v)

/-- Every finite nonempty graph has a vertex whose eccentricity is the radius. -/
lemma ess_exists_eccentricity_eq_radius (G : SimpleGraph α) [Nonempty α] :
    ∃ v, eccentricity G v = radius G := by
  obtain ⟨c, -, hc⟩ :=
    Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty (eccentricity G)
  exact ⟨c, hc.symm⟩

/-- Distances can only increase when vertices outside `s` are forbidden. -/
lemma ess_dist_le_dist_induce (s : Set α) {G : SimpleGraph α} (hconn : (G.induce s).Connected)
    (u v : s) : G.dist u.1 v.1 ≤ (G.induce s).dist u v := by
  have h := SimpleGraph.Hom.dist_le
    (f := (SimpleGraph.Embedding.induce (G := G) s).toHom) (hconn u v)
  simpa using h

/-- The distance from `v` to `w` is at most the eccentricity of `v`. -/
lemma ess_dist_le_eccentricity (G : SimpleGraph α) (hconn : G.Connected) (v w : α) :
    G.dist v w ≤ (eccentricity G v).toNat := by
  have hle : G.edist v w ≤ eccentricity G v :=
    Finset.le_sup (s := Finset.univ) (f := fun w => G.edist v w) (Finset.mem_univ w)
  have hcoe : ((G.dist v w : ℕ) : ℕ∞) = G.edist v w := (hconn v w).coe_dist_eq_edist
  rw [← hcoe] at hle
  have h := ENat.toNat_le_toNat hle (eccentricity_ne_top G hconn v)
  simpa using h

/-- Distances from a center are bounded by the natural-valued radius. -/
lemma ess_dist_le_radius (G : SimpleGraph α) (hconn : G.Connected) {c : α}
    (hc : eccentricity G c = radius G) (x : α) :
    G.dist c x ≤ (radius G).toNat := by
  rw [← hc]
  exact ess_dist_le_eccentricity G hconn c x

/-- A witness realizing the eccentricity of `v`. -/
lemma ess_exists_edist_eq_eccentricity (G : SimpleGraph α) [Nonempty α] (v : α) :
    ∃ w, G.edist v w = eccentricity G v := by
  obtain ⟨w, -, hw⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun w => G.edist v w)
  exact ⟨w, hw.symm⟩

/-- A vertex realizing the eccentricity of `v` is at distance at least the radius. -/
lemma ess_radius_toNat_le_dist_of_edist_eq_eccentricity (G : SimpleGraph α)
    (hconn : G.Connected) {v w : α} (hw : G.edist v w = eccentricity G v) :
    (radius G).toNat ≤ G.dist v w := by
  have h1 : radius G ≤ G.edist v w := by
    rw [hw]
    exact ess_radius_le_eccentricity G v
  have h2 : (radius G).toNat ≤ (G.edist v w).toNat :=
    ENat.toNat_le_toNat h1 (edist_ne_top_iff_reachable.mpr (hconn v w))
  simpa [SimpleGraph.dist] using h2

/-- Strict monotonicity of `toNat` on `ℕ∞`. -/
lemma ess_toNat_lt_toNat {m n : ℕ∞} (h : m < n) (hn : n ≠ ⊤) : m.toNat < n.toNat := by
  have hmono : m.toNat ≤ n.toNat := ENat.toNat_le_toNat h.le hn
  rcases lt_or_eq_of_le hmono with hlt | heq
  · exact hlt
  · exfalso
    have hm : m ≠ ⊤ := ne_top_of_lt h
    have h1 : ((m.toNat : ℕ) : ℕ∞) = m := ENat.natCast_toNat hm
    have h2 : ((n.toNat : ℕ) : ℕ∞) = n := ENat.natCast_toNat hn
    rw [← h1, ← h2, heq] at h
    exact lt_irrefl _ h

/-! ## 2. Deleting one vertex drops the radius by at most one -/

/-- If deleting `v` leaves a connected graph `H`, then `rad(G) ≤ rad(H) + 1`. -/
lemma ess_radius_le_radius_induce_compl_add_one {G : SimpleGraph α} {v : α}
    [Nontrivial α] (hconn : G.Connected)
    (hdel : (G.induce {v}ᶜ).Connected) :
    radius G ≤ radius (G.induce {v}ᶜ) + 1 := by
  classical
  let H := G.induce ({v}ᶜ : Set α)
  have hHconn : H.Connected := hdel
  haveI : Nonempty {x : α // x ∈ ({v}ᶜ : Set α)} := hHconn.nonempty
  obtain ⟨c, hc⟩ := ess_exists_eccentricity_eq_radius H
  have hHne : radius H ≠ ⊤ := radius_ne_top H hHconn
  have hedist_le : ∀ a b : {x : α // x ∈ ({v}ᶜ : Set α)}, G.edist a.1 b.1 ≤ H.edist a b := by
    intro a b
    have h := SimpleGraph.Hom.edist_le
      (f := (SimpleGraph.Embedding.induce (G := G) ({v}ᶜ : Set α)).toHom) a b
    simpa using h
  change radius G ≤ radius H + 1
  have hmain : radius G ≤ radius H + 1 := by
    refine le_trans (ess_radius_le_eccentricity G c.1) ?_
    rw [eccentricity, Finset.sup_le_iff]
    intro x _
    by_cases hxv : x = v
    · rw [hxv]
      obtain ⟨y, hvy⟩ := hconn.preconnected.exists_adj_of_nontrivial v
      have hyv : y ≠ v := hvy.ne.symm
      have h3 : G.edist c.1 y ≤ H.edist c ⟨y, hyv⟩ := hedist_le c ⟨y, hyv⟩
      have h4 : H.edist c ⟨y, hyv⟩ ≤ radius H :=
        (Finset.le_sup (s := Finset.univ) (f := fun w => H.edist c w)
          (Finset.mem_univ ⟨y, hyv⟩)).trans (le_of_eq hc)
      calc G.edist c.1 v ≤ G.edist c.1 y + G.edist y v := G.edist_triangle
        _ = G.edist c.1 y + 1 := by rw [edist_eq_one_iff_adj.mpr hvy.symm]
        _ ≤ radius H + 1 := add_le_add (le_trans h3 h4) le_rfl
    · have hx : x ∈ ({v}ᶜ : Set α) := by simpa using hxv
      have h3 : G.edist c.1 x ≤ H.edist c ⟨x, hx⟩ := hedist_le c ⟨x, hx⟩
      have h4 : H.edist c ⟨x, hx⟩ ≤ radius H :=
        (Finset.le_sup (s := Finset.univ) (f := fun w => H.edist c w)
          (Finset.mem_univ ⟨x, hx⟩)).trans (le_of_eq hc)
      exact le_trans h3 (le_trans h4 le_self_add)
  exact hmain

/-- Natural-number form: deleting one vertex raises the `toNat` radius by at most one. -/
lemma ess_toNat_radius_le_radius_induce_compl_add_one {G : SimpleGraph α} {v : α}
    [Nontrivial α] (hconn : G.Connected)
    (hdel : (G.induce {v}ᶜ).Connected) :
    (radius G).toNat ≤ (radius (G.induce {v}ᶜ)).toNat + 1 := by
  have h := ess_radius_le_radius_induce_compl_add_one (G := G) (v := v) hconn hdel
  have hHne : radius (G.induce {v}ᶜ) ≠ ⊤ := radius_ne_top _ hdel
  have h2 : (((radius (G.induce {v}ᶜ)).toNat + 1 : ℕ) : ℕ∞) = radius (G.induce {v}ᶜ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ENat.natCast_toNat hHne]
  exact ENat.toNat_le_of_le_natCast (h2.symm ▸ h)

/-- If the radius strictly drops after deleting `v`, it drops by exactly one. -/
lemma ess_toNat_radius_eq_radius_induce_compl_add_one {G : SimpleGraph α} {v : α}
    [Nontrivial α] (hconn : G.Connected)
    (hdel : (G.induce {v}ᶜ).Connected)
    (hlt : radius (G.induce {v}ᶜ) < radius G) :
    (radius G).toNat = (radius (G.induce {v}ᶜ)).toNat + 1 := by
  have hle := ess_toNat_radius_le_radius_induce_compl_add_one (G := G) (v := v) hconn hdel
  have hlt' : (radius (G.induce {v}ᶜ)).toNat < (radius G).toNat :=
    ess_toNat_lt_toNat hlt (radius_ne_top G hconn)
  omega

/-! ## 3. Monotonicity of `largestInducedTreeSize` under induced subgraphs -/

/-- The graph induced by a subtype and then by a finset is isomorphic to the
graph induced by the image finset. -/
noncomputable def ess_induceInduceIso (G : SimpleGraph α) (s : Set α) (T : Set s) :
    (G.induce s).induce T ≃g G.induce (Subtype.val '' T) where
  toEquiv :=
    (Equiv.subtypeSubtypeEquivSubtypeExists (· ∈ s) (fun x => x ∈ T)).trans
      (Equiv.subtypeEquivRight fun x => by
        constructor
        · rintro ⟨hxs, hxT⟩
          exact ⟨⟨x, hxs⟩, hxT, rfl⟩
        · rintro ⟨y, hyT, hyx⟩
          refine ⟨hyx ▸ y.2, ?_⟩
          have hsub : (⟨x, hyx ▸ y.2⟩ : s) = y := by
            apply Subtype.ext
            exact hyx.symm
          rw [hsub]
          exact hyT)
  map_rel_iff' := Iff.rfl

/-- A singleton induces a tree. -/
lemma ess_isTree_induce_singleton (G : SimpleGraph α) (x : α) :
    (G.induce ({x} : Set α)).IsTree := by
  haveI : Nonempty ↥({x} : Set α) := ⟨⟨x, rfl⟩⟩
  haveI : Subsingleton ↥({x} : Set α) :=
    ⟨fun a b => Subtype.ext (by
      have ha : a.1 = x := a.2
      have hb : b.1 = x := b.2
      rw [ha, hb])⟩
  exact IsTree.of_subsingleton

/-- Every nonempty graph has an induced tree with at least one vertex. -/
lemma ess_one_le_largestInducedTreeSize [Nonempty α] (G : SimpleGraph α) :
    1 ≤ largestInducedTreeSize G := by
  obtain ⟨x⟩ := ‹Nonempty α›
  have h : (G.induce (↑({x} : Finset α) : Set α)).IsTree := by
    rw [Finset.coe_singleton]
    exact ess_isTree_induce_singleton G x
  have h2 := le_largestInducedTreeSize G (S := {x}) h
  simpa using h2

/-- `largestInducedTreeSize` is monotone for induced subgraphs. -/
lemma ess_largestInducedTreeSize_induce_le (G : SimpleGraph α) (s : Set α)
    [Fintype s] [DecidableEq s] [Nonempty s] :
    largestInducedTreeSize (G.induce s) ≤ largestInducedTreeSize G := by
  classical
  rw [largestInducedTreeSize_def, largestInducedTreeSize_def]
  apply csSup_le
  · obtain ⟨x⟩ := ‹Nonempty s›
    refine ⟨1, ⟨{x}, ?_, by simp⟩⟩
    have h : ((G.induce s).induce ({x} : Set s)).IsTree :=
      ess_isTree_induce_singleton (G.induce s) x
    rwa [Finset.coe_singleton]
  · rintro k ⟨T, hT, rfl⟩
    have hT' : (G.induce ((T.image Subtype.val : Finset α) : Set α)).IsTree := by
      have hiso := ess_induceInduceIso G s (T : Set s)
      have h' : (G.induce (Subtype.val '' (T : Set s))).IsTree := hiso.isTree_iff.mp hT
      rwa [← Finset.coe_image] at h'
    exact le_csSup (inducedTreeSizes_bddAbove G)
      ⟨T.image Subtype.val, hT', by rw [Finset.card_image_of_injective _ Subtype.val_injective]⟩

/-! ## 4. The induced subgraph on the support of a chordless path is a tree -/

/-- A chordless path's support induces a tree. -/
lemma ess_isTree_induce_support_of_isChordless {G : SimpleGraph α} {u v : α}
    {p : G.Walk u v} (hp : p.IsPath) (hc : p.IsChordless) :
    (G.induce (↑p.support.toFinset : Set α)).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_induce_support G p, ?_⟩
  rw [Nat.card_coe_set_eq, induced_edgeSet_ncard p hp hc]
  have hcard : Nat.card ↥(↑p.support.toFinset : Set α) = p.support.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard, List.toFinset_card_of_nodup (p.isPath_def.mp hp), Walk.length_support]

/-! ## 5. Basic closure properties of chordless walks -/

/-- Reversing a chordless walk preserves chordlessness. -/
lemma ess_isChordless_reverse {G : SimpleGraph α} {u v : α} {p : G.Walk u v}
    (hp : p.IsChordless) : p.reverse.IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges] at hp ⊢
  intro a b ha hb hadj
  rw [Walk.support_reverse, List.mem_reverse] at ha hb
  rw [Walk.edges_reverse, Sym2.eq_swap]
  exact List.mem_reverse.mpr (hp hb ha hadj.symm)

/-- In a duplicate-free list, an element of a dropped suffix has index at least `n`. -/
lemma ess_le_idxOf_of_mem_drop {l : List α} (h : l.Nodup) {a : α} {n : ℕ}
    (ha : a ∈ l.drop n) : n ≤ l.idxOf a := by
  rw [List.mem_iff_getElem] at ha
  obtain ⟨i, hi, hix⟩ := ha
  rw [List.getElem_drop] at hix
  rw [List.length_drop] at hi
  have hpos : l.idxOf a = n + i := by
    rw [← hix]
    have h2 := List.get_idxOf h ⟨n + i, by omega⟩
    rwa [List.get_eq_getElem] at h2
  omega

/-- Dropping a prefix of a chordless path preserves chordlessness. -/
lemma ess_isChordless_drop {G : SimpleGraph α} {u v : α} {p : G.Walk u v}
    (hp : p.IsChordless) (hpp : p.IsPath) {n : ℕ} (hn : n ≤ p.length) :
    (p.drop n).IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges] at hp ⊢
  intro a b ha hb hadj
  have hsub : (p.drop n).IsSubwalk p := Walk.isSubwalk_drop p n
  have ha' : a ∈ p.support := hsub.support_subset ha
  have hb' : b ∈ p.support := hsub.support_subset hb
  have hedge : s(a, b) ∈ p.edges := hp ha' hb' hadj
  rw [Walk.edges_drop]
  rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hn] at ha hb
  have hsp : p.support.Nodup := (p.isPath_def).mp hpp
  have hapos : n ≤ p.support.idxOf a := ess_le_idxOf_of_mem_drop hsp ha
  have hbpos : n ≤ p.support.idxOf b := ess_le_idxOf_of_mem_drop hsp hb
  rw [Walk.mk_mem_edges_iff_exists p] at hedge
  obtain ⟨i, hi, hiedge⟩ := hedge
  have hi' : i ≤ p.length := le_of_lt hi
  have hpos : p.getVert i = a ∨ p.getVert i = b := by
    have h := Sym2.eq_iff.mp hiedge
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hidxi : p.support.idxOf (p.getVert i) = i := by
    rw [Walk.getVert_eq_support_getElem p hi']
    have h2 := List.get_idxOf hsp ⟨i, by rw [Walk.length_support]; omega⟩
    rwa [List.get_eq_getElem] at h2
  have hni : n ≤ i := by
    rcases hpos with h | h
    · rw [h] at hidxi; omega
    · rw [h] at hidxi; omega
  have hmem : s(p.getVert i, p.getVert (i + 1)) ∈ p.edges.drop n := by
    rw [List.mem_iff_getElem]
    refine ⟨i - n, ?_, ?_⟩
    · rw [List.length_drop, Walk.length_edges]; omega
    · rw [List.getElem_drop]
      have h1 : p.edges[n + (i - n)]'(by rw [Walk.length_edges]; omega) =
          p.edges[i]'(by rw [Walk.length_edges]; exact hi) := by
        simp only [Nat.add_sub_cancel' hni]
      rw [h1]
      exact Walk.getElem_edges (p := p) (i := i) (h := by rw [Walk.length_edges]; exact hi)
  rwa [hiedge] at hmem

/-- Appending two chordless walks with no cross edges between their interiors
preserves chordlessness. -/
lemma ess_isChordless_append {G : SimpleGraph α} {u v w : α} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsChordless) (hq : q.IsChordless)
    (hcross : ∀ a b, a ∈ p.support → b ∈ q.support → a ≠ v → b ≠ v → ¬G.Adj a b) :
    (p.append q).IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges] at hp hq ⊢
  intro a b ha hb hadj
  rw [Walk.support_append] at ha hb
  rw [Walk.edges_append]
  have hmem : s(a, b) ∈ p.edges ∨ s(a, b) ∈ q.edges := by
    rcases List.mem_append.mp ha with hap | haq
    · rcases List.mem_append.mp hb with hbp | hbq
      · exact Or.inl (hp hap hbp hadj)
      · have hbq' : b ∈ q.support := List.mem_of_mem_tail hbq
        by_cases hav : a = v
        · rw [hav] at hadj ⊢
          exact Or.inr (hq (Walk.start_mem_support q) hbq' hadj)
        · by_cases hbv : b = v
          · rw [hbv] at hadj ⊢
            exact Or.inl (hp hap (Walk.end_mem_support p) hadj)
          · exact absurd hadj (hcross a b hap hbq' hav hbv)
    · have haq' : a ∈ q.support := List.mem_of_mem_tail haq
      rcases List.mem_append.mp hb with hbp | hbq
      · by_cases hbv : b = v
        · rw [hbv] at hadj ⊢
          have h2 := hq haq' (Walk.start_mem_support q) hadj
          exact Or.inr (by simpa [Sym2.eq_swap] using h2)
        · by_cases hav : a = v
          · rw [hav] at hadj ⊢
            exact Or.inl (hp (Walk.end_mem_support p) hbp hadj)
          · exact absurd hadj.symm (hcross b a hbp haq' hbv hav)
      · have hbq' : b ∈ q.support := List.mem_of_mem_tail hbq
        exact Or.inr (hq haq' hbq' hadj)
  rcases hmem with h | h
  · exact List.mem_append_left q.edges h
  · exact List.mem_append_right p.edges h

/-- Prepending an edge whose far endpoint only meets the walk at its start
preserves chordlessness. -/
lemma ess_isChordless_cons {G : SimpleGraph α} {u v w : α} {h : G.Adj u v} {q : G.Walk v w}
    (hq : q.IsChordless) (hq' : q.IsPath) (hu : u ∉ q.support)
    (hno : ∀ b, b ∈ q.support → b ≠ v → ¬G.Adj u b) :
    (Walk.cons h q).IsChordless := by
  have heq : (h.toWalk).append q = Walk.cons h q := by
    rw [SimpleGraph.Adj.toWalk, Walk.cons_append, Walk.nil_append]
  rw [← heq]
  refine ess_isChordless_append h.isChordless_toWalk hq ?_
  · intro a b ha hb ha_ne hb_ne hadj
    rw [SimpleGraph.Adj.support_toWalk] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hno b hb hb_ne hadj
    · rw [List.mem_singleton] at ha
      exact ha_ne ha

/-- Appending two paths with disjoint interiors (except the junction) gives a path. -/
lemma ess_isPath_append {G : SimpleGraph α} {u v w : α} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ a, a ∈ p.support → a ∈ q.support → a = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def] at hp hq ⊢
  rw [Walk.support_append]
  refine List.Nodup.append hp (List.Nodup.tail hq) ?_
  intro a ha hb
  have hbq : a ∈ q.support := List.mem_of_mem_tail hb
  have hav : a = v := hdisj a ha hbq
  rw [hav] at hb
  have hnd : q.support.Nodup := hq
  rw [← Walk.cons_tail_support q] at hnd
  exact (List.nodup_cons.mp hnd).1 hb

/-! ## 6. Distances along a geodesic -/

/-- Along a geodesic the distance between two indexed vertices is the index difference. -/
lemma ess_dist_getVert_eq_sub {G : SimpleGraph α} {u v : α} {p : G.Walk u v}
    (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hsub : ((p.drop i).take (j - i)).IsSubwalk p :=
    (Walk.isSubwalk_take _ _).trans (Walk.isSubwalk_drop _ _)
  have hlen := length_eq_dist_of_subwalk hp hsub
  rw [Walk.take_length, Walk.drop_length, Nat.min_eq_left (by omega)] at hlen
  have hend : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  rw [hend] at hlen
  exact hlen.symm

/-- Every vertex of a walk's support is an indexed vertex. -/
lemma ess_mem_support_get {G : SimpleGraph α} {u v : α} {p : G.Walk u v} {a : α}
    (ha : a ∈ p.support) : ∃ j ≤ p.length, p.getVert j = a := by
  obtain ⟨j, hj, hle⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  exact ⟨j, hle, hj⟩

/-- A vertex of a dropped suffix is an indexed vertex at an index at least `n`. -/
lemma ess_mem_support_drop_get {G : SimpleGraph α} {u v : α} {p : G.Walk u v} {a : α}
    (hp : p.IsPath) {n : ℕ} (ha : a ∈ p.support.drop n) :
    ∃ j, n ≤ j ∧ j ≤ p.length ∧ p.getVert j = a := by
  obtain ⟨j, hj, hle⟩ :=
    Walk.mem_support_iff_exists_getVert.mp ((List.drop_sublist n p.support).subset ha)
  have hsp : p.support.Nodup := (p.isPath_def).mp hp
  have hpos : n ≤ j := by
    have h1 : n ≤ p.support.idxOf a := ess_le_idxOf_of_mem_drop hsp ha
    have h2 : p.support.idxOf a = j := by
      rw [← hj, Walk.getVert_eq_support_getElem p hle]
      have h3 := List.get_idxOf hsp ⟨j, by rw [Walk.length_support]; omega⟩
      rwa [List.get_eq_getElem] at h3
    omega
  exact ⟨j, hpos, hle, hj⟩

/-! ## 7. The radius-drop kernel: Chung's two-geodesic construction -/

theorem ess_radius_drop_kernel [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected) (vr : α)
    (hdel : (G.induce {vr}ᶜ).Connected)
    (hradius : radius (G.induce {vr}ᶜ) < radius G)
    (hrtwo : 2 ≤ (radius G).toNat) :
    2 * (radius G).toNat - 1 ≤ largestInducedTreeSize G := by
  classical
  let H := G.induce ({vr}ᶜ : Set α)
  have hHconn : H.Connected := hdel
  haveI : Nonempty {x : α // x ∈ ({vr}ᶜ : Set α)} := hHconn.nonempty
  have hHne : radius H ≠ ⊤ := radius_ne_top H hHconn
  have hrEq : (radius G).toNat = (radius H).toNat + 1 := by
    have h := ess_toNat_radius_eq_radius_induce_compl_add_one hconn hdel hradius
    simpa only [H] using h
  obtain ⟨v0, hv0⟩ := ess_exists_eccentricity_eq_radius H
  -- the center of `H` is exactly `rad(G)` away from the deleted vertex
  have hd0r : G.dist v0.1 vr = (radius G).toNat := by
    apply le_antisymm
    · obtain ⟨y, hvy⟩ := hconn.preconnected.exists_adj_of_nontrivial vr
      have hyv : y ≠ vr := hvy.ne.symm
      have h1 : G.dist v0.1 vr ≤ G.dist v0.1 y + G.dist y vr := hconn.dist_triangle
      have h2 : G.dist y vr = 1 := dist_eq_one_iff_adj.mpr hvy.symm
      have h3 : G.dist v0.1 y ≤ (radius H).toNat := by
        calc G.dist v0.1 y ≤ H.dist v0 ⟨y, hyv⟩ := ess_dist_le_dist_induce _ hHconn v0 ⟨y, hyv⟩
          _ ≤ (radius H).toNat := ess_dist_le_radius H hHconn hv0 _
      omega
    · obtain ⟨z, hz⟩ := ess_exists_edist_eq_eccentricity G v0.1
      have h1 : (radius G).toNat ≤ G.dist v0.1 z :=
        ess_radius_toNat_le_dist_of_edist_eq_eccentricity G hconn hz
      by_cases hzv : z = vr
      · rwa [hzv] at h1
      · exfalso
        have hzH : z ∈ ({vr}ᶜ : Set α) := by simpa using hzv
        have h3 : G.dist v0.1 z ≤ (radius H).toNat := by
          calc G.dist v0.1 z ≤ H.dist v0 ⟨z, hzH⟩ :=
                ess_dist_le_dist_induce _ hHconn v0 ⟨z, hzH⟩
            _ ≤ (radius H).toNat := ess_dist_le_radius H hHconn hv0 _
        omega
  obtain ⟨q, hqpath, hqdist⟩ := hconn.exists_path_of_dist v0.1 vr
  have hqrad : q.length = (radius G).toNat := hqdist.trans hd0r
  have hqchord : q.IsChordless := isChordless_of_length_eq_dist G hqdist
  -- a vertex far from `q[2]`
  obtain ⟨w, hw⟩ := ess_exists_edist_eq_eccentricity G (q.getVert 2)
  have hfar : (radius G).toNat ≤ G.dist (q.getVert 2) w :=
    ess_radius_toNat_le_dist_of_edist_eq_eccentricity G hconn hw
  obtain ⟨p, hppath, hpdist⟩ := hconn.exists_path_of_dist v0.1 w
  have hpchord : p.IsChordless := isChordless_of_length_eq_dist G hpdist
  have hr2 : 2 ≤ q.length := by omega
  have hwne : w ≠ vr := by
    intro hwr
    have h2 : G.dist (q.getVert 2) vr = (radius G).toNat - 2 := by
      have h := ess_dist_getVert_eq_sub hqdist (i := 2) (j := q.length) (by omega) (le_refl _)
      rw [Walk.getVert_length] at h
      rw [hqrad] at h
      exact h
    rw [hwr] at hfar
    omega
  have hpupper : p.length ≤ (radius G).toNat - 1 := by
    have h1 : G.dist v0.1 w ≤ (radius H).toNat := by
      calc G.dist v0.1 w ≤ H.dist v0 ⟨w, by simpa using hwne⟩ :=
            ess_dist_le_dist_induce _ hHconn v0 ⟨w, by simpa using hwne⟩
        _ ≤ (radius H).toNat := ess_dist_le_radius H hHconn hv0 _
    omega
  have hplower : (radius G).toNat - 2 ≤ p.length := by
    have h2 : G.dist (q.getVert 2) v0.1 = 2 := by
      have h := ess_dist_getVert_eq_sub hqdist (i := 0) (j := 2) (Nat.zero_le _) (by omega)
      rw [SimpleGraph.dist_comm]
      simpa using h
    have htri : G.dist (q.getVert 2) w ≤ G.dist (q.getVert 2) v0.1 + G.dist v0.1 w :=
      hconn.dist_triangle
    omega
  -- cross vertices of the two geodesics are distinct
  have hcross_ne : ∀ {j k : ℕ}, 1 ≤ j → j ≤ q.length → 1 ≤ k → k ≤ p.length →
      q.getVert j ≠ p.getVert k := by
    intro j k hjpos hj hkpos hk heq
    have hq0j : G.dist v0.1 (q.getVert j) = j := by
      simpa only [Walk.getVert_zero, Nat.sub_zero] using
        ess_dist_getVert_eq_sub hqdist (i := 0) (j := j) (Nat.zero_le _) hj
    have hp0k : G.dist v0.1 (p.getVert k) = k := by
      simpa only [Walk.getVert_zero, Nat.sub_zero] using
        ess_dist_getVert_eq_sub hpdist (i := 0) (j := k) (Nat.zero_le _) hk
    have hjk : j = k := by
      rw [heq] at hq0j
      omega
    have hpkw : G.dist (p.getVert j) w = p.length - j := by
      rw [hjk]
      simpa only [Walk.getVert_length] using
        ess_dist_getVert_eq_sub hpdist (i := k) (j := p.length) hk (le_refl _)
    have htri : G.dist (q.getVert 2) w ≤
        G.dist (q.getVert 2) (q.getVert j) + G.dist (q.getVert j) w := hconn.dist_triangle
    have hqjw : G.dist (q.getVert j) w = p.length - j := by
      rw [heq, hjk]
      simpa only [Walk.getVert_length] using
        ess_dist_getVert_eq_sub hpdist (i := k) (j := p.length) hk (le_refl _)
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have hj1 : j = 1 := by omega
      have hq21 : G.dist (q.getVert 2) (q.getVert j) = 1 := by
        rw [hj1, SimpleGraph.dist_comm]
        have h := ess_dist_getVert_eq_sub hqdist (i := 1) (j := 2) (by omega) (by omega)
        simpa using h
      rw [hq21, hqjw] at htri
      omega
    · have hq2j : G.dist (q.getVert 2) (q.getVert j) = j - 2 :=
        ess_dist_getVert_eq_sub hqdist (i := 2) (j := j) hj2 hj
      rw [hq2j, hqjw] at htri
      omega
  -- any edge between the positive parts is the boundary edge `q[1]–p[1]`
  have hcross_adj : ∀ {j k : ℕ}, 1 ≤ j → j ≤ q.length → 1 ≤ k → k ≤ p.length →
      G.Adj (q.getVert j) (p.getVert k) → j = 1 ∧ k = 1 ∧ p.length = (radius G).toNat - 1 := by
    intro j k hjpos hj hkpos hk hadj
    have hq0j : G.dist v0.1 (q.getVert j) = j := by
      simpa only [Walk.getVert_zero, Nat.sub_zero] using
        ess_dist_getVert_eq_sub hqdist (i := 0) (j := j) (Nat.zero_le _) hj
    have hp0k : G.dist v0.1 (p.getVert k) = k := by
      simpa only [Walk.getVert_zero, Nat.sub_zero] using
        ess_dist_getVert_eq_sub hpdist (i := 0) (j := k) (Nat.zero_le _) hk
    have hpkw : G.dist (p.getVert k) w = p.length - k := by
      simpa only [Walk.getVert_length] using
        ess_dist_getVert_eq_sub hpdist (i := k) (j := p.length) hk (le_refl _)
    have hpq : G.dist (p.getVert k) (q.getVert j) = 1 := by
      rw [SimpleGraph.dist_comm]
      exact dist_eq_one_iff_adj.mpr hadj
    have hle1 : j ≤ k + 1 := by
      have htri := hconn.dist_triangle (u := v0.1) (v := p.getVert k) (w := q.getVert j)
      rw [hq0j, hp0k, hpq] at htri
      omega
    have hle2 : k ≤ j + 1 := by
      have htri := hconn.dist_triangle (u := v0.1) (v := q.getVert j) (w := p.getVert k)
      rw [hp0k, hq0j, dist_eq_one_iff_adj.mpr hadj] at htri
      omega
    have hj1 : j = 1 := by
      by_contra hne
      have hj2 : 2 ≤ j := by omega
      have hq2j : G.dist (q.getVert 2) (q.getVert j) = j - 2 :=
        ess_dist_getVert_eq_sub hqdist (i := 2) (j := j) hj2 hj
      have hcross1 : G.dist (q.getVert j) (p.getVert k) = 1 :=
        dist_eq_one_iff_adj.mpr hadj
      have hd1 : G.dist (q.getVert 2) w ≤
          G.dist (q.getVert 2) (p.getVert k) + G.dist (p.getVert k) w := hconn.dist_triangle
      have hd2 : G.dist (q.getVert 2) (p.getVert k) ≤
          G.dist (q.getVert 2) (q.getVert j) + G.dist (q.getVert j) (p.getVert k) :=
        hconn.dist_triangle
      rw [hq2j, hcross1] at hd2
      rw [hpkw] at hd1
      omega
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have hk2' : k = 2 := by omega
      have hq21 : G.dist (q.getVert 2) (q.getVert 1) = 1 := by
        have h := ess_dist_getVert_eq_sub hqdist (i := 1) (j := 2) (by omega) (by omega)
        rw [SimpleGraph.dist_comm]
        simpa using h
      have hp2w : G.dist (p.getVert 2) w = p.length - 2 := by
        simpa only [hk2'] using hpkw
      have h12 : G.dist (q.getVert 1) (p.getVert 2) = 1 := by
        refine dist_eq_one_iff_adj.mpr ?_
        rw [hj1, hk2'] at hadj
        exact hadj
      have hd1 : G.dist (q.getVert 2) w ≤
          G.dist (q.getVert 2) (p.getVert 2) + G.dist (p.getVert 2) w := hconn.dist_triangle
      have hd2 : G.dist (q.getVert 2) (p.getVert 2) ≤
          G.dist (q.getVert 2) (q.getVert 1) + G.dist (q.getVert 1) (p.getVert 2) :=
        hconn.dist_triangle
      rw [hq21, h12] at hd2
      rw [hp2w] at hd1
      omega
    refine ⟨hj1, hk1, ?_⟩
    have hq21 : G.dist (q.getVert 2) (q.getVert 1) = 1 := by
      have h := ess_dist_getVert_eq_sub hqdist (i := 1) (j := 2) (by omega) (by omega)
      rw [SimpleGraph.dist_comm]
      simpa using h
    have hp1w : G.dist (p.getVert 1) w = p.length - 1 := by
      simpa only [hk1] using hpkw
    have h11 : G.dist (q.getVert 1) (p.getVert 1) = 1 := by
      refine dist_eq_one_iff_adj.mpr ?_
      rw [hj1, hk1] at hadj
      exact hadj
    have hd1 : G.dist (q.getVert 2) w ≤
        G.dist (q.getVert 2) (p.getVert 1) + G.dist (p.getVert 1) w := hconn.dist_triangle
    have hd2 : G.dist (q.getVert 2) (p.getVert 1) ≤
        G.dist (q.getVert 2) (q.getVert 1) + G.dist (q.getVert 1) (p.getVert 1) :=
      hconn.dist_triangle
    rw [hq21, h11] at hd2
    rw [hp1w] at hd1
    omega
  -- case analysis: is the exceptional edge `q[1]–p[1]` present (with `p[1]` distinct from `v0`)?
  by_cases hb : G.Adj (q.getVert 1) (p.getVert 1) ∧ 1 ≤ p.length
  · -- boundary edge present: use `q[1..]` and `p[1..]` joined by that edge
    obtain ⟨hboundary, hp1⟩ := hb
    have hplen : p.length = (radius G).toNat - 1 := by
      obtain ⟨-, -, h⟩ := hcross_adj (j := 1) (k := 1)
        (by omega) (by omega) (by omega) hp1 hboundary
      exact h
    have hq1notp : q.getVert 1 ∉ p.support := by
      intro hmem
      obtain ⟨k, hk, hkb⟩ := ess_mem_support_get hmem
      have hkpos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · exfalso
          have hq1 : q.getVert 1 = v0.1 := by rw [← hkb, hk0, Walk.getVert_zero]
          have h1 : G.dist v0.1 (q.getVert 1) = 1 := by
            simpa using ess_dist_getVert_eq_sub hqdist (i := 0) (j := 1) (Nat.zero_le _) (by omega)
          rw [hq1] at h1
          simp at h1
        · exact hkpos
      exact hcross_ne (j := 1) (k := k) (by omega) (by omega) hkpos hk (by rw [hkb])
    have hqdrop_path : (q.drop 1).IsPath := hqpath.drop 1
    have hqdrop_chord : (q.drop 1).IsChordless :=
      ess_isChordless_drop hqchord hqpath (n := 1) (by omega)
    have hpdrop_path : (p.drop 1).IsPath := hppath.drop 1
    have hpdrop_chord : (p.drop 1).IsChordless :=
      ess_isChordless_drop hpchord hppath (n := 1) (by omega)
    have hcons_chord : (Walk.cons hboundary (p.drop 1)).IsChordless := by
      apply ess_isChordless_cons hpdrop_chord hpdrop_path
      · -- `q[1]` does not occur in `p.tail`
        intro hmem
        obtain ⟨k, hk, hkb⟩ := ess_mem_support_get ((Walk.isSubwalk_drop p 1).support_subset hmem)
        have hkpos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · exfalso
            have hq1 : q.getVert 1 = v0.1 := by rw [← hkb, hk0, Walk.getVert_zero]
            have h1 : G.dist v0.1 (q.getVert 1) = 1 := by
              simpa using ess_dist_getVert_eq_sub hqdist (i := 0) (j := 1) (Nat.zero_le _) (by omega)
            rw [hq1] at h1
            simp at h1
          · exact hkpos
        exact hcross_ne (j := 1) (k := k) (by omega) (by omega) hkpos hk (by rw [hkb])
      · -- no edge from `q[1]` into `p.tail` except at `p[1]`
        intro b hmem hbne hadj
        obtain ⟨k, hk, hkb⟩ := ess_mem_support_get ((Walk.isSubwalk_drop p 1).support_subset hmem)
        have hkpos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · exfalso
            have hb0 : b = v0.1 := by rw [← hkb, hk0, Walk.getVert_zero]
            have hnd : p.support.Nodup := (p.isPath_def).mp hppath
            rw [← Walk.cons_tail_support p] at hnd
            rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left (by omega)] at hmem
            rw [hb0] at hmem
            have hd1 : p.support.drop 1 = p.support.tail := by
              rw [← Walk.cons_tail_support p]
              rfl
            rw [hd1] at hmem
            exact (List.nodup_cons.mp hnd).1 hmem
          · exact hkpos
        obtain ⟨-, hk1, -⟩ := hcross_adj (j := 1) (k := k)
          (by omega) (by omega) hkpos hk (by rw [hkb]; exact hadj)
        exact hbne (by rw [← hkb, hk1])
    have hcons_path : (Walk.cons hboundary (p.drop 1)).IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨hpdrop_path, fun h => hq1notp ((Walk.isSubwalk_drop p 1).support_subset h)⟩
    let c := (q.drop 1).reverse.append (Walk.cons hboundary (p.drop 1))
    have hcpath : c.IsPath := by
      apply ess_isPath_append
      · exact hqdrop_path.reverse
      · exact hcons_path
      · intro a ha hb
        rw [Walk.support_reverse, List.mem_reverse] at ha
        rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left (by omega)] at ha
        obtain ⟨j, hj1, hj, hja⟩ := ess_mem_support_drop_get hqpath ha
        rw [Walk.support_cons] at hb
        rcases List.mem_cons.mp hb with hb0 | hb'
        · exact hb0
        · obtain ⟨k, hkpos, hk, hkb⟩ := ess_mem_support_drop_get hppath (by
            rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left (by omega)] at hb'
            exact hb')
          exact absurd (by rw [hja, hkb]) (hcross_ne hj1 hj hkpos hk)
    have hcchord : c.IsChordless := by
      apply ess_isChordless_append (ess_isChordless_reverse hqdrop_chord) hcons_chord
      intro a b ha hb ha_ne hb_ne hadj
      rw [Walk.support_reverse, List.mem_reverse] at ha
      rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left (by omega)] at ha
      obtain ⟨j, hj1, hj, hja⟩ := ess_mem_support_drop_get hqpath ha
      rw [Walk.support_cons] at hb
      rcases List.mem_cons.mp hb with hb0 | hb'
      · exact hb_ne hb0
      · obtain ⟨k, hkpos, hk, hkb⟩ := ess_mem_support_drop_get hppath (by
          rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left (by omega)] at hb'
          exact hb')
        have hja1 : j ≠ 1 := by
          intro hj0
          exact ha_ne (by rw [← hja, hj0])
        obtain ⟨hjone, -, -⟩ := hcross_adj (j := j) (k := k)
          (by omega) hj hkpos hk (by rw [hja, hkb]; exact hadj)
        omega
    have htree : (G.induce (↑c.support.toFinset : Set α)).IsTree :=
      ess_isTree_induce_support_of_isChordless hcpath hcchord
    have hcard : c.support.toFinset.card = 2 * (radius G).toNat - 1 := by
      rw [List.toFinset_card_of_nodup ((c.isPath_def).mp hcpath), Walk.length_support]
      simp only [c, Walk.length_append, Walk.length_reverse, Walk.drop_length, Walk.length_cons]
      omega
    have hle := le_largestInducedTreeSize G htree
    rw [hcard] at hle
    exact hle
  · -- no boundary edge: `q.reverse ++ p` is a chordless path
    let c := q.reverse.append p
    have hcpath : c.IsPath := by
      apply ess_isPath_append
      · exact hqpath.reverse
      · exact hppath
      · intro a ha hb
        rw [Walk.support_reverse, List.mem_reverse] at ha
        obtain ⟨j, hj, hja⟩ := ess_mem_support_get ha
        obtain ⟨k, hk, hkb⟩ := ess_mem_support_get hb
        by_cases hk0 : k = 0
        · rw [← hkb, hk0, Walk.getVert_zero]
        · by_cases hj0 : j = 0
          · rw [← hja, hj0, Walk.getVert_zero]
          · exact absurd (by rw [hja, hkb]) (hcross_ne (by omega) hj (by omega) hk)
    have hcchord : c.IsChordless := by
      apply ess_isChordless_append (ess_isChordless_reverse hqchord) hpchord
      intro a b ha hb2 ha_ne hb_ne hadj
      rw [Walk.support_reverse, List.mem_reverse] at ha
      obtain ⟨j, hj, hja⟩ := ess_mem_support_get ha
      obtain ⟨k, hk, hkb⟩ := ess_mem_support_get hb2
      have hjpos : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · exfalso
          apply ha_ne
          rw [← hja, hj0, Walk.getVert_zero]
        · exact hjpos
      have hkpos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · exfalso
          apply hb_ne
          rw [← hkb, hk0, Walk.getVert_zero]
        · exact hkpos
      obtain ⟨hj1, hk1, hplen⟩ := hcross_adj hjpos hj hkpos hk (by
        rw [← hja, ← hkb] at hadj
        exact hadj)
      have hadj11 : G.Adj (q.getVert 1) (p.getVert 1) := by
        rw [← hja, ← hkb, hj1, hk1] at hadj
        exact hadj
      exact hb ⟨hadj11, by omega⟩
    have htree : (G.induce (↑c.support.toFinset : Set α)).IsTree :=
      ess_isTree_induce_support_of_isChordless hcpath hcchord
    have hcard : c.support.toFinset.card = (radius G).toNat + p.length + 1 := by
      rw [List.toFinset_card_of_nodup ((c.isPath_def).mp hcpath), Walk.length_support]
      simp only [c, Walk.length_append, Walk.length_reverse]
      omega
    have hle := le_largestInducedTreeSize G htree
    rw [hcard] at hle
    omega

/-! ## 8. Induction on the number of vertices -/

/-- The Erdős–Saks–Sós bound, in natural-number form, by induction on `|V|`. -/
theorem ess_two_mul_rad_sub_one_le_tree_nat_aux (n : ℕ) :
    ∀ {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β] (H : SimpleGraph β),
      Fintype.card β = n → H.Connected →
      2 * (radius H).toNat - 1 ≤ largestInducedTreeSize H := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro β _ _ _ G hcard hconn
    by_cases hsub : Subsingleton β
    · have hr0 : radius G = 0 := by
        rw [radius_eq_simpleGraph_radius]
        exact SimpleGraph.radius_eq_zero_iff.mpr ⟨inferInstance, hsub⟩
      rw [hr0]
      simp
    · haveI : Nontrivial β := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨vr, hdel⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
      have hcardlt : Fintype.card {x : β // x ∈ ({vr}ᶜ : Set β)} < n := by
        rw [← hcard]
        change Fintype.card {x : β // ¬x = vr} < Fintype.card β
        rw [Fintype.card_subtype_compl]
        simp
        exact Fintype.card_pos
      have hIH : 2 * (radius (G.induce {vr}ᶜ)).toNat - 1 ≤
          largestInducedTreeSize (G.induce {vr}ᶜ) :=
        ih _ hcardlt (G.induce {vr}ᶜ) rfl hdel
      by_cases hle : radius G ≤ radius (G.induce {vr}ᶜ)
      · have hmono : largestInducedTreeSize (G.induce {vr}ᶜ) ≤ largestInducedTreeSize G :=
          ess_largestInducedTreeSize_induce_le G {vr}ᶜ
        have htoNat : (radius G).toNat ≤ (radius (G.induce {vr}ᶜ)).toNat :=
          ENat.toNat_le_toNat hle (radius_ne_top _ hdel)
        omega
      · rw [not_le] at hle
        by_cases hrtwo : 2 ≤ (radius G).toNat
        · exact ess_radius_drop_kernel G hconn vr hdel hle hrtwo
        · have h1 : 1 ≤ largestInducedTreeSize G := ess_one_le_largestInducedTreeSize G
          omega

/-- The Erdős–Saks–Sós bound `2 rad(G) - 1 ≤ tree(G)` in natural-number form. -/
theorem ess_two_mul_rad_sub_one_le_tree_nat {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected) :
    2 * (radius G).toNat - 1 ≤ largestInducedTreeSize G := by
  haveI : Nonempty α := hconn.nonempty
  exact ess_two_mul_rad_sub_one_le_tree_nat_aux (Fintype.card α) G rfl hconn

/-! ## 9. The main theorem -/

/-- **Erdős–Saks–Sós (1986), Theorem 2.2 (proof by Fan Chung).**
Every finite connected simple graph has an induced tree on at least
`2 * rad(G) - 1` vertices. -/
theorem two_mul_rad_sub_one_le_largestInducedTreeSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected) :
    2 * ProofGen.Conjecture84.radius G - 1 ≤ ProofGen.Conjecture84.largestInducedTreeSize G := by
  have hnat := ess_two_mul_rad_sub_one_le_tree_nat G hconn
  have hGne : radius G ≠ ⊤ := radius_ne_top G hconn
  have hcast : 2 * radius G - 1 = ((2 * (radius G).toNat - 1 : ℕ) : ℕ∞) := by
    conv_lhs => rw [← ENat.natCast_toNat hGne]
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by norm_num,
      show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by norm_num,
      ← Nat.cast_mul, ← ENat.natCast_sub]
  rw [hcast]
  exact ENat.natCast_le_natCast.mpr hnat

end ProofGen.Conjecture84
