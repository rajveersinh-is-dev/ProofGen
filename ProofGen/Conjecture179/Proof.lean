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

public import ProofGen.Conjecture179.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Star

set_option linter.style.header false

/-!
# Written on the Wall II - Conjecture 179: Proof

We formalize the unconditional proof of WOWII Conjecture 179: for every finite simple
connected graph `G` on at least two vertices,
`L_s(G) + b(G) ≥ Δ(G) + γ(G) + max_v l(v)`,
and in fact the strengthening
`L_s(G) + b(G) ≥ Δ(G) + i(G) + max_v l(v) ≥ Δ(G) + γ(G) + max_v l(v)`.

The argument follows the proof attached to the task (`Open Mathematical Conjecture Resolution (3).pdf`,
WOWII Conjecture 179) and is split into four lemmas:

- Lemma 1 (`exists_indep_dominating_containing`): every vertex lies in a maximal independent
  set, which is independent dominating and avoids the vertex's open neighborhood.
- Lemma 2 (`bipartiteNumber_ge_indepDom_add_maxLocal`): `b(G) ≥ i(G) + λ(G)`.
- Lemma 3 (`exists_spanningTree_ge_leafCount_of_isTreeOn`): a subtree on at least two
  vertices extends to a spanning tree without decreasing the number of leaves.
- Lemma 4 (`exists_spanningTree_leafCount_ge_maxDegree`): `L_s(G) ≥ Δ(G)` using the star
  centered at a maximum-degree vertex.

The main results are `strengthened179` and `conjecture179` at the end of the file.
-/

@[expose] public section

namespace ProofGen.Conjecture179

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Auxiliary lemmas on the leaf count -/

private noncomputable def graphDeg (H : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => H.Adj v w)).card

private lemma graphDeg_eq_degree (H : SimpleGraph V) (v : V) :
    graphDeg H v = H.degree v := by
  unfold graphDeg SimpleGraph.degree
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma leafCount_eq_filter (T : SimpleGraph V) :
    leafCount T = (Finset.univ.filter (fun v => graphDeg T v = 1)).card := by
  unfold leafCount
  congr 1
  apply Finset.filter_congr
  intro v _
  rw [graphDeg_eq_degree]

/-! ### Lemma 1: maximal independent sets containing a prescribed vertex -/

private lemma exists_indep_dominating_containing (G : SimpleGraph V) (w : V) :
    ∃ X : Finset V, w ∈ X ∧ G.IsIndependentDominatingSet X ∧
      independentDominationNumber G ≤ X.card := by
  let 𝒜 : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter (fun S => w ∈ S ∧ G.IsIndepSet (S : Set V))
  have hw_ind : G.IsIndepSet (({w} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    subst ha
    subst hb
    exact hab rfl
  have hne : 𝒜.Nonempty := by
    refine ⟨{w}, ?_⟩
    simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.mem_singleton_self w, hw_ind⟩
  obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_max_image 𝒜 (fun S => S.card) hne
  have hXprop : w ∈ X ∧ G.IsIndepSet (X : Set V) :=
    (Finset.mem_filter.mp hXmem).2
  have hdom : G.IsDominatingSet X := by
    intro v hvX
    by_contra hno
    push_neg at hno
    have hX'ind : G.IsIndepSet ((X ∪ {v} : Finset V) : Set V) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union,
        Set.mem_singleton_iff] at ha hb
      rcases ha with haX | rfl
      · rcases hb with hbX | rfl
        · exact hXprop.2 (by simpa using haX) (by simpa using hbX) hab hadj
        · exact hno a haX hadj.symm
      · rcases hb with hbX | rfl
        · exact hno b hbX hadj
        · exact hab rfl
    have hX'mem : X ∪ {v} ∈ 𝒜 := by
      simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.mem_union_left _ hXprop.1, hX'ind⟩
    have hle : (X ∪ {v}).card ≤ X.card := hXmax _ hX'mem
    have hcard : (X ∪ {v}).card = X.card + 1 := by
      rw [Finset.card_union_of_disjoint]
      · simp
      · rw [Finset.disjoint_singleton_right]
        exact hvX
    omega
  have hXid : G.IsIndependentDominatingSet X := ⟨hdom, hXprop.2⟩
  exact ⟨X, hXprop.1, hXid, independentDominationNumber_le hXid⟩

private lemma dominationNumber_le_independentDominationNumber_of_witness
    {G : SimpleGraph V} {X : Finset V} (hX : G.IsIndependentDominatingSet X) :
    dominationNumber G ≤ independentDominationNumber G := by
  let s : Set ℕ :=
    {k : ℕ | ∃ D : Finset V, D.card = k ∧ G.IsIndependentDominatingSet D}
  have hne : s.Nonempty := ⟨X.card, X, rfl, hX⟩
  have hmem : sInf s ∈ s := Nat.sInf_mem hne
  obtain ⟨D, hDcard, hDid⟩ := hmem
  have hγ : dominationNumber G ≤ D.card := dominationNumber_le hDid.1
  have hi : independentDominationNumber G = sInf s := by
    unfold independentDominationNumber
    rfl
  rw [hi, ← hDcard]
  exact hγ

/-! ### Lemma 2: the bipartite-number bound -/

private lemma bipartiteNumber_ge_indepDom_add_maxLocal (G : SimpleGraph V) [Nonempty V] :
    independentDominationNumber G + maxLocalIndepNumber G ≤ bipartiteNumber G := by
  obtain ⟨w, hw⟩ := exists_maxLocalIndepNumber G
  obtain ⟨X, hwX, hXid, hXi⟩ := exists_indep_dominating_containing G w
  obtain ⟨Y, hYcard, hYadj, hYind⟩ := exists_localIndep_witness G w
  have hYcard' : Y.card = maxLocalIndepNumber G := by
    rw [hYcard, hw]
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro y hyX hyY
    have hwy : G.Adj w y := hYadj y hyY
    exact hXid.2 (by simpa using hwX) (by simpa using hyX) hwy.ne hwy
  let S : Finset V := X ∪ Y
  have hScard : S.card = X.card + Y.card := by
    rw [Finset.card_union_of_disjoint hdisj]
  have hSbip : (G.induce (S : Set V)).IsBipartite := by
    let Xs : Set S := {x | (x : V) ∈ X}
    let Ys : Set S := {x | (x : V) ∈ Y}
    have hbw : (G.induce (S : Set V)).IsBipartiteWith Xs Ys := by
      refine ⟨?_, ?_⟩
      · rw [Set.disjoint_left]
        intro x hxX hxY
        exact Finset.disjoint_left.mp hdisj hxX hxY
      · intro x y hxy
        have hxyG : G.Adj (x : V) (y : V) := hxy
        have hxyne : (x : V) ≠ (y : V) := fun h => hxy.ne (Subtype.ext h)
        have hxS : (x : V) ∈ X ∪ Y := x.2
        have hyS : (y : V) ∈ X ∪ Y := y.2
        rw [Finset.mem_union] at hxS hyS
        rcases hxS with hxX | hxY
        · rcases hyS with hyX | hyY
          · exact (hXid.2 (by simpa using hxX) (by simpa using hyX) hxyne hxyG).elim
          · exact Or.inl ⟨hxX, hyY⟩
        · rcases hyS with hyX | hyY
          · exact Or.inr ⟨hxY, hyX⟩
          · exact (hYind (by simpa using hxY) (by simpa using hyY) hxyne hxyG).elim
    exact hbw.isBipartite
  have hble : S.card ≤ bipartiteNumber G := le_bipartiteNumber hSbip
  omega

private lemma bipartiteNumber_ge_dom_add_maxLocal (G : SimpleGraph V) [Nonempty V] :
    dominationNumber G + maxLocalIndepNumber G ≤ bipartiteNumber G := by
  obtain ⟨w⟩ := ‹Nonempty V›
  obtain ⟨X, -, hXid, -⟩ := exists_indep_dominating_containing G w
  have hγi := dominationNumber_le_independentDominationNumber_of_witness hXid
  have hb := bipartiteNumber_ge_indepDom_add_maxLocal G
  omega

/-! ### Lemma 3: leaf-monotone spanning-tree extension -/

/-- `F` is a tree on the vertex set `S` (its edges are supported on `S`, it is acyclic, and
connected on `S`), with `|S| ≥ 2`. -/
private def IsTreeOn (F : SimpleGraph V) (S : Finset V) : Prop :=
  2 ≤ S.card ∧ F.IsAcyclic ∧ (∀ v ∈ S, ∀ w ∈ S, F.Reachable v w) ∧
    (∀ v w, F.Adj v w → v ∈ S ∧ w ∈ S)

private lemma walk_mem_of_mem {F : SimpleGraph V} {S : Finset V}
    (hsupp : ∀ v w, F.Adj v w → v ∈ S ∧ w ∈ S) :
    ∀ {u v : V} (p : F.Walk u v), u ∈ S → v ∈ S := by
  intro u v p
  induction p with
  | nil => intro hu; exact hu
  | cons hadj rest ih =>
      intro hu
      exact ih (hsupp _ _ hadj).2

private lemma exists_cross_edge_of_walk {G : SimpleGraph V} :
    ∀ {x y : V} (p : G.Walk x y) {S : Finset V}, x ∈ S → y ∉ S →
      ∃ a ∈ S, ∃ b ∉ S, G.Adj a b
  | _, _, .nil, _, hx, hy => (hy hx).elim
  | _, _, .cons' u v _ hadj rest, S, hx, hy => by
      by_cases hv : v ∈ S
      · exact exists_cross_edge_of_walk rest hv hy
      · exact ⟨u, hx, v, hv, hadj⟩

private lemma leafCount_le_leafCount_sup_edge {F : SimpleGraph V} {S : Finset V} {a b : V}
    (hFcard : 2 ≤ S.card) (hconn : ∀ v ∈ S, ∀ w ∈ S, F.Reachable v w)
    (hsupp : ∀ v w, F.Adj v w → v ∈ S ∧ w ∈ S)
    (ha : a ∈ S) (hb : b ∉ S) :
    leafCount F ≤ leafCount (F ⊔ SimpleGraph.edge a b) := by
  have hexF' : ∃ F' : SimpleGraph V, F' = F ⊔ SimpleGraph.edge a b := ⟨_, rfl⟩
  obtain ⟨F', hF'def⟩ := hexF'
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hba : b ≠ a := hab.symm
  have hleaf_mem_S : ∀ v, graphDeg F v = 1 → v ∈ S := by
    intro v hv
    have hpos : 0 < graphDeg F v := by omega
    unfold graphDeg at hpos
    obtain ⟨w, hwmem⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
    exact (hsupp v w hwmem).1
  have hdeg_eq : ∀ v, v ≠ a → v ≠ b → graphDeg F' v = graphDeg F v := by
    intro v hva hvb
    unfold graphDeg
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hF'def, SimpleGraph.sup_adj,
      SimpleGraph.edge_adj]
    constructor
    · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩)
      · exact h
      · exact (hva h1).elim
      · exact (hvb h1).elim
    · intro h
      exact Or.inl h
  have hdegb : graphDeg F' b = 1 := by
    unfold graphDeg
    have hfil : (Finset.univ.filter (fun x => F'.Adj b x)) = {a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hF'def, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
        · exact (hb (hsupp b x h).1).elim
        · exact (hba h1).elim
        · exact h2
      · intro hx
        subst hx
        exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hba⟩
    rw [hfil]
    simp
  have hbnot : b ∉ Finset.univ.filter (fun x => F.Adj a x) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    exact hb (hsupp a b h).2
  have hdega : graphDeg F' a = graphDeg F a + 1 := by
    unfold graphDeg
    have hfil : (Finset.univ.filter (fun x => F'.Adj a x)) =
        insert b (Finset.univ.filter (fun x => F.Adj a x)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [hF'def, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · rintro (h | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hne⟩)
        · exact Or.inr h
        · exact Or.inl h2
        · exact (hab h1).elim
      · rintro (hxb | h)
        · subst hxb
          exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
        · exact Or.inl h
    rw [hfil, Finset.card_insert_of_notMem hbnot]
  have hdega_pos : 0 < graphDeg F a := by
    obtain ⟨a', ha'S, ha'ne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) a
    obtain ⟨p⟩ := hconn a ha a' ha'S
    cases p with
    | nil => exact (ha'ne rfl).elim
    | cons hadj rest =>
        obtain ⟨v, hv⟩ : ∃ v, F.Adj a v := ⟨_, hadj⟩
        unfold graphDeg
        exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩
  let L : Finset V := Finset.univ.filter (fun v => graphDeg F v = 1)
  let L' : Finset V := Finset.univ.filter (fun v => graphDeg F' v = 1)
  let f : V → V := fun v => if v = a then b else v
  have hMaps : Set.MapsTo f (L : Set V) (L' : Set V) := by
    intro v hv
    simp only [L, L', Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hv ⊢
    by_cases hva : v = a
    · subst v
      have hfa : f a = b := by simp [f]
      exact hfa.symm ▸ hdegb
    · have hfv : f v = v := by simp [f, hva]
      have hvS : v ∈ S := hleaf_mem_S v hv
      have hvb : v ≠ b := fun h => hb (h ▸ hvS)
      have ht : graphDeg F' v = 1 := by
        rw [hdeg_eq v hva hvb]
        exact hv
      exact hfv.symm ▸ ht
  have hInj : Set.InjOn f (L : Set V) := by
    intro u hu v hv hfuv
    simp only [L, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu hv
    dsimp only [f] at hfuv
    by_cases hua : u = a
    · by_cases hva : v = a
      · rw [hua, hva]
      · rw [if_pos hua, if_neg hva] at hfuv
        have hvS : v ∈ S := hleaf_mem_S v hv
        exact (hb (hfuv.symm ▸ hvS)).elim
    · by_cases hva : v = a
      · rw [if_neg hua, if_pos hva] at hfuv
        have huS : u ∈ S := hleaf_mem_S u hu
        exact (hb (hfuv ▸ huS)).elim
      · rw [if_neg hua, if_neg hva] at hfuv
        exact hfuv
  have hcardle : L.card ≤ L'.card := Finset.card_le_card_of_injOn f hMaps hInj
  have hL : leafCount F = L.card := leafCount_eq_filter F
  have hL' : leafCount (F ⊔ SimpleGraph.edge a b) = L'.card := by
    rw [← hF'def]
    exact leafCount_eq_filter F'
  rw [hL, hL']
  exact hcardle

private lemma exists_spanningTree_ge_leafCount_of_isTreeOn (G : SimpleGraph V)
    (hG : G.Connected) {F : SimpleGraph V} {S : Finset V}
    (hFle : F ≤ G) (hF : IsTreeOn F S) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount F ≤ leafCount T := by
  suffices ∀ k : ℕ, ∀ (F : SimpleGraph V) (S : Finset V), IsTreeOn F S → F ≤ G →
      Fintype.card V - S.card = k →
      ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount F ≤ leafCount T from
    this _ F S hF hFle rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro F S hF hFle hk
      by_cases hSuniv : S = Finset.univ
      · subst hSuniv
        have hcardV : 2 ≤ Fintype.card V := by
          simpa using hF.1
        have hnonemptyV : Nonempty V :=
          Fintype.card_pos_iff.mp (by omega)
        have hconnF : F.Connected :=
          { preconnected := fun v w =>
              hF.2.2.1 v (Finset.mem_univ v) w (Finset.mem_univ w)
            nonempty := hnonemptyV }
        exact ⟨F, hFle, ⟨hconnF, hF.2.1⟩, le_rfl⟩
      · have hSpos : 0 < S.card := by have := hF.1; omega
        obtain ⟨x, hxS⟩ := Finset.card_pos.mp hSpos
        have hex : ∃ y : V, y ∉ S := by
          by_contra h
          push_neg at h
          exact hSuniv (Finset.eq_univ_of_forall h)
        obtain ⟨y, hyS⟩ := hex
        obtain ⟨p⟩ := hG x y
        obtain ⟨a, haS, b, hbS, hab⟩ := exists_cross_edge_of_walk p hxS hyS
        have hexF' : ∃ F' : SimpleGraph V, F' = F ⊔ SimpleGraph.edge a b := ⟨_, rfl⟩
        obtain ⟨F', hF'def⟩ := hexF'
        set S' := insert b S with hS'def
        have hab_ne : a ≠ b := fun h => hbS (h ▸ haS)
        have hFF' : F ≤ F' := by
          rw [hF'def]
          exact le_sup_left
        have hF'_le : F' ≤ G := by
          intro v w hvw
          rw [hF'def, SimpleGraph.sup_adj] at hvw
          rcases hvw with h | h
          · exact hFle h
          · rw [SimpleGraph.edge_adj] at h
            rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact hab.symm
        have hnotreach : ¬ F.Reachable a b := by
          intro hr
          obtain ⟨p⟩ := hr
          exact hbS (walk_mem_of_mem hF.2.2.2 p haS)
        have hacyc' : F'.IsAcyclic := by
          rw [hF'def]
          exact SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hnotreach hF.2.1
        have hsupp' : ∀ v w, F'.Adj v w → v ∈ S' ∧ w ∈ S' := by
          intro v w hvw
          rw [hF'def, SimpleGraph.sup_adj] at hvw
          rcases hvw with h | h
          · have := hF.2.2.2 v w h
            exact ⟨Finset.mem_insert_of_mem this.1, Finset.mem_insert_of_mem this.2⟩
          · rw [SimpleGraph.edge_adj] at h
            rcases h.1 with ⟨hv_eq, hw_eq⟩ | ⟨hv_eq, hw_eq⟩
            · subst v
              subst w
              exact ⟨Finset.mem_insert_of_mem haS, Finset.mem_insert_self b S⟩
            · subst v
              subst w
              exact ⟨Finset.mem_insert_self b S, Finset.mem_insert_of_mem haS⟩
        have hba : F'.Adj b a := by
          rw [hF'def, SimpleGraph.sup_adj]
          right
          rw [SimpleGraph.edge_adj]
          exact ⟨Or.inr ⟨rfl, rfl⟩, hab_ne.symm⟩
        have hconn' : ∀ v ∈ S', ∀ w ∈ S', F'.Reachable v w := by
          intro v hv w hw
          rw [hS'def, Finset.mem_insert] at hv hw
          rcases hv with hv_eq | hv
          · subst v
            rcases hw with hw_eq | hw
            · subst w
              exact SimpleGraph.Reachable.refl b
            · exact (SimpleGraph.Adj.reachable hba).trans
                (SimpleGraph.Reachable.mono hFF' (hF.2.2.1 a haS w hw))
          · rcases hw with hw_eq | hw
            · subst w
              exact (SimpleGraph.Reachable.mono hFF'
                (hF.2.2.1 v hv a haS)).trans (SimpleGraph.Adj.reachable hba.symm)
            · exact SimpleGraph.Reachable.mono hFF' (hF.2.2.1 v hv w hw)
        have hS'card : S'.card = S.card + 1 := by
          rw [hS'def, Finset.card_insert_of_notMem hbS]
        have hF' : IsTreeOn F' S' := by
          refine ⟨?_, hacyc', hconn', hsupp'⟩
          rw [hS'card]
          have := hF.1
          omega
        have hSlt : S.card < Fintype.card V := by
          have hssub : S ⊂ (Finset.univ : Finset V) :=
            Finset.ssubset_univ_iff.mpr hSuniv
          simpa using Finset.card_lt_card hssub
        have hS'le : S'.card ≤ Fintype.card V := Finset.card_le_univ S'
        have hklt : Fintype.card V - S'.card < k := by
          rw [← hk, hS'card]
          omega
        have hleafF' : leafCount F ≤ leafCount F' := by
          rw [hF'def]
          exact leafCount_le_leafCount_sup_edge hF.1 hF.2.2.1 hF.2.2.2 haS hbS
        obtain ⟨T, hTle, hTtree, hTleaf⟩ := ih (Fintype.card V - S'.card) hklt F' S' hF' hF'_le rfl
        exact ⟨T, hTle, hTtree, le_trans hleafF' hTleaf⟩

/-! ### Lemma 4: maximum-degree star extension -/

private def starAt (G : SimpleGraph V) (u : V) : SimpleGraph V :=
  SimpleGraph.fromRel (fun v w => v = u ∧ G.Adj u w)

@[simp] private lemma starAt_adj {G : SimpleGraph V} {u x y : V} :
    (starAt G u).Adj x y ↔
      x ≠ y ∧ ((x = u ∧ G.Adj u y) ∨ (y = u ∧ G.Adj u x)) :=
  SimpleGraph.fromRel_adj _ x y

private lemma starAt_le (G : SimpleGraph V) (u : V) : starAt G u ≤ G := by
  intro v w hvw
  rw [starAt_adj] at hvw
  rcases hvw with ⟨-, h | h⟩
  · rcases h with ⟨rfl, h⟩
    exact h
  · rcases h with ⟨rfl, h⟩
    exact h.symm

private lemma starAt_isAcyclic (G : SimpleGraph V) (u : V) : (starAt G u).IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_
  intro v w hadj
  rw [starAt_adj] at hadj
  rcases hadj with ⟨hvw, h | h⟩
  · obtain ⟨hv_eq, huw⟩ := h
    subst v
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    have hneigh : ((starAt G u).deleteEdges {s(u, w)}).neighborSet w = ∅ := by
      ext x
      simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hx
      rw [SimpleGraph.deleteEdges_adj] at hx
      rw [starAt_adj] at hx
      rcases hx with ⟨⟨hwx_ne, hwx⟩, hnotmem⟩
      rcases hwx with h1 | h2
      · exact hvw h1.1.symm
      · obtain ⟨hxu, hux⟩ := h2
        have hmem : s(w, x) ∈ ({s(u, w)} : Set (Sym2 V)) := by
          simp only [Set.mem_singleton_iff]
          rw [hxu]
          exact Sym2.eq_swap.symm
        exact hnotmem hmem
    exact SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hvw hneigh hreach

  · obtain ⟨hw_eq, huv⟩ := h
    subst w
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    have hneigh : ((starAt G u).deleteEdges {s(v, u)}).neighborSet v = ∅ := by
      ext x
      simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hx
      rw [SimpleGraph.deleteEdges_adj] at hx
      rw [starAt_adj] at hx
      rcases hx with ⟨⟨hvx_ne, hvx⟩, hnotmem⟩
      rcases hvx with h1 | h2
      · exact hvw h1.1
      · obtain ⟨hxu, hux⟩ := h2
        exact hnotmem (by simp [hxu])
    exact SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hvw hneigh hreach

private lemma exists_spanningTree_leafCount_ge_maxDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) [Nontrivial V] :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ G.maxDegree ≤ leafCount T := by
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  obtain ⟨v, huv⟩ := hG.preconnected.exists_adj_of_nontrivial u
  let S : Finset V := insert u (G.neighborFinset u)
  have huS : u ∈ S := Finset.mem_insert_self u _
  have hvS : v ∈ S := by
    refine Finset.mem_insert_of_mem ?_
    simpa [SimpleGraph.mem_neighborFinset] using huv
  have hS_card : 2 ≤ S.card := by
    have hsub : ({u, v} : Finset V) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxu | hxv
      · subst x
        exact huS
      · subst x
        exact hvS
    have h2 : ({u, v} : Finset V).card = 2 := by
      rw [Finset.card_pair huv.ne]
    rw [← h2]
    exact Finset.card_le_card hsub
  have hT0le : starAt G u ≤ G := starAt_le G u
  have hT0acyc : (starAt G u).IsAcyclic := starAt_isAcyclic G u
  have hT0conn : ∀ x ∈ S, ∀ y ∈ S, (starAt G u).Reachable x y := by
    intro x hx y hy
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx hy
    rcases hx with hxu | hx
    · subst x
      rcases hy with hyu | hy
      · subst y
        exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable (show (starAt G u).Adj u y from by
          rw [starAt_adj]
          exact ⟨hy.ne, Or.inl ⟨rfl, hy⟩⟩)
    · rcases hy with hyu | hy
      · subst y
        exact SimpleGraph.Adj.reachable (show (starAt G u).Adj x u from by
          rw [starAt_adj]
          exact ⟨hx.ne', Or.inr ⟨rfl, hx⟩⟩)
      · exact (SimpleGraph.Adj.reachable (show (starAt G u).Adj x u from by
          rw [starAt_adj]
          exact ⟨hx.ne', Or.inr ⟨rfl, hx⟩⟩)).trans
            (SimpleGraph.Adj.reachable (show (starAt G u).Adj u y from by
              rw [starAt_adj]
              exact ⟨hy.ne, Or.inl ⟨rfl, hy⟩⟩))
  have hT0supp : ∀ x y, (starAt G u).Adj x y → x ∈ S ∧ y ∈ S := by
    intro x y hxy
    rw [starAt_adj] at hxy
    rcases hxy with ⟨-, h | h⟩
    · obtain ⟨hxu, huy⟩ := h
      subst x
      exact ⟨huS, Finset.mem_insert_of_mem (by simpa [SimpleGraph.mem_neighborFinset] using huy)⟩
    · obtain ⟨hyu, hux⟩ := h
      subst y
      exact ⟨Finset.mem_insert_of_mem (by simpa [SimpleGraph.mem_neighborFinset] using hux), huS⟩
  have hT0 : IsTreeOn (starAt G u) S := ⟨hS_card, hT0acyc, hT0conn, hT0supp⟩
  obtain ⟨T, hTle, hTtree, hTleaf⟩ :=
    exists_spanningTree_ge_leafCount_of_isTreeOn G hG hT0le hT0
  have hleaf_ge : G.maxDegree ≤ leafCount (starAt G u) := by
    rw [hu, SimpleGraph.degree, leafCount_eq_filter]
    apply Finset.card_le_card
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold graphDeg
    have hfil : (Finset.univ.filter (fun x => (starAt G u).Adj y x)) = {u} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, starAt_adj]
      constructor
      · rintro ⟨hyx, h | h⟩
        · exact (hy.ne' h.1).elim
        · exact h.1
      · intro hx
        rw [hx]
        exact ⟨hy.ne', Or.inr ⟨rfl, hy⟩⟩
    rw [hfil]
    simp
  exact ⟨T, hTle, hTtree, le_trans hleaf_ge hTleaf⟩

/-! ## Main theorem -/

/-- **WOWII Conjecture 179, strengthened form.** For every finite simple connected graph
`G` on at least two vertices, `L_s(G) + b(G) ≥ Δ(G) + i(G) + max_v l(v)`. -/
theorem strengthened179 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    spanningTreeLeafNumber G + bipartiteNumber G ≥
      G.maxDegree + independentDominationNumber G + maxLocalIndepNumber G := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nonempty V := inferInstance
  obtain ⟨T, hTle, hTtree, hTlow⟩ := exists_spanningTree_leafCount_ge_maxDegree G hG
  have hLs : G.maxDegree ≤ spanningTreeLeafNumber G :=
    le_trans hTlow (le_spanningTreeLeafNumber hTle hTtree)
  have hb : independentDominationNumber G + maxLocalIndepNumber G ≤ bipartiteNumber G :=
    bipartiteNumber_ge_indepDom_add_maxLocal G
  omega

/-- **WOWII Conjecture 179, proved unconditionally.** For every finite simple connected graph
`G` on at least two vertices, `L_s(G) + b(G) ≥ Δ(G) + γ(G) + max_v l(v)`, where
`L_s(G)` is the maximum number of leaves in a spanning tree of `G`, `b(G)` is the maximum
order of an induced bipartite subgraph of `G`, `γ(G)` is the domination number, and
`max_v l(v) = max_v α(G[N_G(v)])`. -/
theorem conjecture179 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    spanningTreeLeafNumber G + bipartiteNumber G ≥
      G.maxDegree + dominationNumber G + maxLocalIndepNumber G := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nonempty V := inferInstance
  have hstr := strengthened179 G hG hcard
  obtain ⟨w⟩ := ‹Nonempty V›
  obtain ⟨X, -, hXid, -⟩ := exists_indep_dominating_containing G w
  have hγi : dominationNumber G ≤ independentDominationNumber G :=
    dominationNumber_le_independentDominationNumber_of_witness hXid
  omega

#print axioms ProofGen.Conjecture179.strengthened179
#print axioms ProofGen.Conjecture179.conjecture179

end ProofGen.Conjecture179
