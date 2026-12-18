module

public import ProofGen.Conjecture84.Conjecture84
public import ProofGen.Conjecture84.Conjecture84Lemmas
public import ProofGen.Conjecture84.Conjecture84Rad2
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Tactic

set_option maxHeartbeats 4000000

/-!
# Written on the Wall II — Conjecture 84, the `rad = 3`, `δ = 1` case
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

/-- **Adding a pendant vertex to a tree yields a tree.**
If `T = G.induce S` is a tree, `x ∉ S`, `x` is adjacent to `t ∈ S`, and `x` has no other
neighbor in `S`, then `G.induce (insert x S)` is a tree. -/
lemma isTree_insert_leaf (G : SimpleGraph α) {S : Finset α} {x t : α}
    (hT : (G.induce (S : Set α)).IsTree)
    (hx : x ∉ S) (ht : t ∈ S) (hxt : G.Adj x t)
    (huniq : ∀ w ∈ S, G.Adj x w → w = t) :
    (G.induce ((insert x S : Finset α) : Set α)).IsTree := by
  classical
  set S' : Finset α := insert x S with hS'
  set T := G.induce (S : Set α) with hTdef
  set T' := G.induce ((S' : Finset α) : Set α) with hT'def
  have hxS' : x ∈ S' := Finset.mem_insert_self x S
  have htS' : t ∈ S' := Finset.mem_insert_of_mem ht
  have htS'_mem : t ∈ (S' : Set α) := htS'
  have hSsub : (S : Set α) ⊆ (S' : Set α) := by
    intro a ha; simp only [hS', Finset.mem_coe, Finset.mem_insert]; exact Or.inr ha
  have hconnT : T.Connected := hT.connected
  let ι : SimpleGraph.Embedding T T' := G.induceHomOfLE hSsub
  have hreachS : ∀ c d : α, ∀ (hc : c ∈ (S : Set α)) (hd : d ∈ (S : Set α)),
      T'.Reachable ⟨c, hSsub hc⟩ ⟨d, hSsub hd⟩ := by
    intro c d hc hd
    have hm := (hconnT.preconnected ⟨c, hc⟩ ⟨d, hd⟩).map ι.toHom
    have e1 : ι.toHom ⟨c, hc⟩ = (⟨c, hSsub hc⟩ : ↥((S' : Finset α) : Set α)) := rfl
    have e2 : ι.toHom ⟨d, hd⟩ = (⟨d, hSsub hd⟩ : ↥((S' : Finset α) : Set α)) := rfl
    rw [e1, e2] at hm; exact hm
  have hxt' : T'.Adj ⟨x, hxS'⟩ ⟨t, hSsub ht⟩ := hxt
  have htx' : T'.Adj ⟨t, hSsub ht⟩ ⟨x, hxS'⟩ := hxt.symm
  have hxtG : G.Adj x t := hxt
  have hconn : T'.Connected := by
    rw [connected_iff]
    constructor
    · intro a b
      have hmem : ∀ c : ↥((S' : Finset α) : Set α), c.1 ∈ (S : Set α) ∨ c.1 = x := by
        intro c
        have hc : c.1 ∈ (S' : Set α) := c.2
        simp only [hS', Finset.mem_coe, Finset.mem_insert] at hc
        tauto
      have ha := hmem a
      have hb := hmem b
      rcases ha with haS | ha <;> rcases hb with hbS | hb
      · have ha' : a = ⟨a.1, hSsub haS⟩ := Subtype.ext rfl
        have hb' : b = ⟨b.1, hSsub hbS⟩ := Subtype.ext rfl
        rw [ha', hb']; exact hreachS a.1 b.1 haS hbS
      · have ha' : a = ⟨a.1, hSsub haS⟩ := Subtype.ext rfl
        have hb' : b = ⟨x, hxS'⟩ := Subtype.ext hb
        rw [ha', hb']
        exact (hreachS a.1 t haS ht).trans htx'.reachable
      · have ha' : a = ⟨x, hxS'⟩ := Subtype.ext ha
        have hb' : b = ⟨b.1, hSsub hbS⟩ := Subtype.ext rfl
        rw [ha', hb']
        exact hxt'.reachable.trans (hreachS t b.1 ht hbS)
      · have ha' : a = ⟨x, hxS'⟩ := Subtype.ext ha
        have hb' : b = ⟨x, hxS'⟩ := Subtype.ext hb
        rw [ha', hb']
    · exact ⟨⟨t, htS'_mem⟩⟩
  -- **Edge count.**
  have hconnT_card : Nat.card T.edgeSet + 1 = Nat.card (↥((S : Finset α) : Set α)) :=
    (SimpleGraph.isTree_iff_connected_and_card).mp hT |>.2
  let f : (↥((S : Finset α) : Set α)) → (↥((S' : Finset α) : Set α)) := fun c => ⟨c.1, hSsub c.2⟩
  have hfinj : Function.Injective f := by
    intro a b hab; apply Subtype.ext; have := congrArg Subtype.val hab; exact this
  let e : Sym2 (↥((S' : Finset α) : Set α)) := s(⟨x, hxS'⟩, ⟨t, htS'_mem⟩)
  have hfmapinj : Function.Injective (Sym2.map f) := Sym2.map.injective hfinj
  have ha_mem : ∀ a : ↥((S' : Finset α) : Set α), a.1 ∈ (S : Set α) ∨ a.1 = x := by
    intro a
    have hc : a.1 ∈ (S' : Set α) := a.2
    simp only [hS', Finset.mem_coe, Finset.mem_insert] at hc
    tauto
  have hedgeset : T'.edgeSet = insert e (Sym2.map f '' T.edgeSet) := by
    ext e0
    induction e0 using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_insert_iff, Set.mem_image, mem_edgeSet, Sym2.map_mk, e, Sym2.eq_iff, f]
      change G.Adj a.1 b.1 ↔ _
      constructor
      · intro hadj
        by_cases ha_x : a.1 = x
        · have hbS : b.1 ∈ (S : Set α) := by
            rcases ha_mem b with hb | hb
            · exact hb
            · exact absurd hb (fun h => hadj.ne (by rw [ha_x, h]))
          have hbt : b.1 = t := huniq b.1 hbS (ha_x ▸ hadj)
          have ha' : a = (⟨x, hxS'⟩ : ↥((S' : Finset α) : Set α)) := Subtype.ext ha_x
          have hb' : b = (⟨t, htS'_mem⟩ : ↥((S' : Finset α) : Set α)) := Subtype.ext hbt
          left; left; exact ⟨ha', hb'⟩
        · by_cases hb_x : b.1 = x
          · have haS : a.1 ∈ (S : Set α) := by
              rcases ha_mem a with ha | ha
              · exact ha
              · exact absurd ha ha_x
            have hat : a.1 = t := huniq a.1 haS (hb_x ▸ hadj.symm)
            have ha' : a = (⟨t, htS'_mem⟩ : ↥((S' : Finset α) : Set α)) := Subtype.ext hat
            have hb' : b = (⟨x, hxS'⟩ : ↥((S' : Finset α) : Set α)) := Subtype.ext hb_x
            left; right; exact ⟨ha', hb'⟩
          · have haS : a.1 ∈ (S : Set α) := by
              rcases ha_mem a with ha | ha
              · exact ha
              · exact absurd ha ha_x
            have hbS : b.1 ∈ (S : Set α) := by
              rcases ha_mem b with hb | hb
              · exact hb
              · exact absurd hb hb_x
            right
            refine ⟨s(⟨a.1, haS⟩, ⟨b.1, hbS⟩), ?_, ?_⟩
            · rw [mem_edgeSet]; exact hadj
            · rw [Sym2.map_mk, Sym2.eq_iff]; left; exact ⟨rfl, rfl⟩
      · intro h
        rcases h with hxe | himg
        · rcases hxe with (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · rw [ha, hb]; exact hxtG
          · rw [ha, hb]; exact hxtG.symm
        · obtain ⟨e0, he0T, heq⟩ := himg
          induction e0 using Sym2.ind with
          | _ c1 c2 =>
            have hcT : G.Adj c1.1 c2.1 := by
              have hmem : s(c1, c2) ∈ T.edgeSet := he0T
              rw [mem_edgeSet] at hmem; exact hmem
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · have h1' : a.1 = c1.1 := (congrArg Subtype.val h1).symm
              have h2' : b.1 = c2.1 := (congrArg Subtype.val h2).symm
              rw [h1', h2']; exact hcT
            · have h1' : b.1 = c1.1 := (congrArg Subtype.val h1).symm
              have h2' : a.1 = c2.1 := (congrArg Subtype.val h2).symm
              rw [h1', h2']; exact hcT.symm
  have henotmem : e ∉ Sym2.map f '' T.edgeSet := by
    rintro ⟨e0, he0T, heq⟩
    induction e0 using Sym2.ind with
    | _ c1 c2 =>
      simp only [Sym2.map_mk, e, Sym2.eq_iff, f] at heq
      have hcx : c1.1 ≠ x := fun h => hx (h ▸ c1.2)
      have hcx2 : c2.1 ≠ x := fun h => hx (h ▸ c2.2)
      rcases heq with (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have : c1.1 = x := congrArg Subtype.val h1; exact hcx this
      · have : c2.1 = x := congrArg Subtype.val h2; exact hcx2 this
  have hncard_img : (Sym2.map f '' T.edgeSet).ncard = T.edgeSet.ncard :=
    Set.ncard_image_of_injective _ hfmapinj
  have hncard_T' : T'.edgeSet.ncard = T.edgeSet.ncard + 1 := by
    rw [hedgeset, Set.ncard_insert_of_notMem henotmem, hncard_img]
  have hcardS : Nat.card (↥((S : Finset α) : Set α)) = S.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcardS' : Nat.card (↥((S' : Finset α) : Set α)) = S'.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcard_Te : Nat.card T.edgeSet = T.edgeSet.ncard := Nat.card_coe_set_eq _
  have hcard_T'e : Nat.card T'.edgeSet = T'.edgeSet.ncard := Nat.card_coe_set_eq _
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn, ?_⟩
  rw [hcard_T'e, hncard_T', hcardS']
  rw [hS', Finset.card_insert_of_notMem hx]
  have hTn : T.edgeSet.ncard + 1 = S.card := by
    have := hconnT_card; rwa [hcard_Te, hcardS] at this
  omega

/-- **An induced `P₅` is a tree.** The induced subgraph on `{u, v, x, y, w}` `u–v–x–y–w`. -/
lemma isTree_induced_P5 (G : SimpleGraph α)
    {u v x y w : α}
    (huv : G.Adj u v) (hvx : G.Adj v x) (hxy : G.Adj x y) (hyw : G.Adj y w)
    (hu_ne_v : u ≠ v) (hu_ne_x : u ≠ x) (hu_ne_y : u ≠ y) (hu_ne_w : u ≠ w)
    (hv_ne_x : v ≠ x) (hv_ne_y : v ≠ y) (hv_ne_w : v ≠ w)
    (hx_ne_y : x ≠ y) (hx_ne_w : x ≠ w) (hy_ne_w : y ≠ w)
    (hu_x : ¬ G.Adj u x) (hu_y : ¬ G.Adj u y) (hu_w : ¬ G.Adj u w)
    (hv_y : ¬ G.Adj v y) (hv_w : ¬ G.Adj v w) (hx_w : ¬ G.Adj x w) :
    (G.induce (↑({u, v, x, y, w} : Finset α) : Set α)).IsTree := by
  classical
  have hP4 : (G.induce (↑({v, x, y, w} : Finset α) : Set α)).IsTree :=
    isTree_induced_P4 G hvx hxy hyw hv_ne_x hv_ne_y hv_ne_w hx_ne_y hx_ne_w hy_ne_w hv_y hv_w hx_w
  have hu_notmem : u ∉ ({v, x, y, w} : Finset α) := by
    simp [Finset.mem_insert, Finset.mem_singleton, hu_ne_v, hu_ne_x, hu_ne_y, hu_ne_w]
  have hv_mem : v ∈ ({v, x, y, w} : Finset α) := Finset.mem_insert_self _ _
  have hins : insert u ({v, x, y, w} : Finset α) = ({u, v, x, y, w} : Finset α) := by
    ext a; simp [Finset.mem_insert]
  have huniq : ∀ w_1 ∈ ({v, x, y, w} : Finset α), G.Adj u w_1 → w_1 = v := by
    intro w' hw' hadj
    simp at hw'
    rcases hw' with h | h | h | h
    · subst h; rfl
    · subst h; exact absurd hadj hu_x
    · subst h; exact absurd hadj hu_y
    · subst h; exact absurd hadj hu_w
  have hP5 := isTree_insert_leaf G hP4 hu_notmem hv_mem huv huniq
  rwa [hins] at hP5

/-- **No-1-neighbor.** If `largestInducedTreeSize G < 6`, `T0` is induced tree on `S`, `S.card=5`,
no `x ∉ S` has exactly one neighbor in `S`. -/
lemma no_one_neighbor_of_lt_six (G : SimpleGraph α) {S : Finset α}
    (hT : (G.induce (S : Set α)).IsTree) (hS : S.card = 5) (hlt : largestInducedTreeSize G < 6)
    {x : α} (hx : x ∉ S) :
    ¬ (∃! t, t ∈ S ∧ G.Adj x t) := by
  classical
  rintro ⟨t, ⟨ht, hxt⟩, huniq⟩
  have huniq' : ∀ w ∈ S, G.Adj x w → w = t := by
    intro w hw hadj; exact huniq w ⟨hw, hadj⟩
  have hT' : (G.induce ((insert x S : Finset α) : Set α)).IsTree :=
    isTree_insert_leaf G hT hx ht hxt huniq'
  have hcard : (insert x S : Finset α).card = 6 := by
    rw [Finset.card_insert_of_notMem hx, hS]
  have hle := le_largestInducedTreeSize_aux G hT'
  rw [hcard] at hle
  omega

/-- **Case `ecc(v) ≥ 4`.** A leaf `u` (`v` its unique neighbor), if `G.edist v w₀ ≥ 4` for some
`w₀`, gives a `6`-vertex induced tree: shortest `v→w₀` + `u`. -/
lemma six_le_of_ecc_v_ge_four (G : SimpleGraph α) [Nonempty α] {u v : α}
    (hconn : G.Connected) (huv : G.Adj u v) (huniq : ∀ w, G.Adj u w → w = v)
    (hw : ∃ w₀ : α, 4 ≤ G.edist v w₀) : 6 ≤ largestInducedTreeSize G := by
  classical
  obtain ⟨w₀, hw₀⟩ := hw
  have hreach : G.Reachable v w₀ := hconn v w₀
  have hedist_eq : (G.dist v w₀ : ℕ∞) = G.edist v w₀ := hreach.coe_dist_eq_edist
  have hdist4 : 4 ≤ G.dist v w₀ := by
    have h4 : (4 : ℕ∞) ≤ (G.dist v w₀ : ℕ∞) := hw₀.trans_eq hedist_eq.symm
    exact ENat.natCast_le_natCast.mp h4
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v w₀
  have hp_length : p.length = G.dist v w₀ := hp_len
  have hlen4 : 4 ≤ p.length := by rw [hp_length]; exact hdist4
  have hp_len_dist : p.length = G.dist v w₀ := hp_len
  set S : Finset α := p.support.toFinset with hSdef
  have hIsTree : (G.induce (↑S : Set α)).IsTree := induced_shortest_path_isTree G hp_path hp_len_dist
  have hnodup : p.support.Nodup := (p.isPath_def).mp hp_path
  have hcardS : S.card = p.length + 1 := by
    rw [hSdef, List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support]
  have hv_mem : v ∈ S := by rw [hSdef, List.mem_toFinset]; exact p.start_mem_support
  have hu_ne_v : u ≠ v := huv.ne
  have hu_ne_w₀ : u ≠ w₀ := by
    intro h
    have hreach' : G.Reachable v u := hconn v u
    have he' : (G.dist v u : ℕ∞) = G.edist v u := hreach'.coe_dist_eq_edist
    have hd1 : G.dist v u ≤ 1 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil)
    have h4u : (4 : ℕ∞) ≤ G.edist v u := h ▸ hw₀
    have hle : (4 : ℕ∞) ≤ (G.dist v u : ℕ∞) := h4u.trans_eq he'.symm
    have hle' : 4 ≤ G.dist v u := ENat.natCast_le_natCast.mp hle
    omega
  have hns : (G.neighborSet u).Subsingleton := by
    intro a ha b hb
    have ha' : G.Adj u a := ha
    have hb' : G.Adj u b := hb
    rw [huniq a ha', huniq b hb']
  have hu_notmem : u ∉ S := by
    have h := hp_path.isTrail.notMem_support_of_subsingleton_neighborSet hu_ne_v hu_ne_w₀ hns
    rwa [hSdef, List.mem_toFinset]
  have hu_notmem' : u ∉ S := hu_notmem
  have huniq_u : ∀ w ∈ S, G.Adj u w → w = v := by
    intro w _ hadj; exact huniq w hadj
  have hT' : (G.induce ((insert u S : Finset α) : Set α)).IsTree :=
    isTree_insert_leaf G hIsTree hu_notmem' hv_mem huv huniq_u
  have hcard' : 6 ≤ (insert u S : Finset α).card := by
    have hScard : S.card = p.length + 1 := hcardS
    have h4 : 4 ≤ p.length := hlen4
    rw [Finset.card_insert_of_notMem hu_notmem']; omega
  have hle := le_largestInducedTreeSize_aux G hT'
  omega

/-- **`ecc(v) ≥ radius`.** With `radius G = 3`, `3 ≤ eccentricity G v`. -/
lemma three_le_ecc_of_radius_three (G : SimpleGraph α) {v : α} (hrad : radius G = 3) :
    3 ≤ eccentricity G v := by
  have hle : radius G ≤ eccentricity G v := Finset.inf_le (Finset.mem_univ v)
  rw [hrad] at hle; exact hle

/-- **Extracting `z`.** `3 ≤ eccentricity G a`, `eccentricity = sup edist`, so `∃ z, 3 ≤ G.edist a z`. -/
lemma exists_z_edist_three (G : SimpleGraph α) [Nonempty α] {a : α} (h : 3 ≤ eccentricity G a) :
    ∃ z : α, 3 ≤ G.edist a z := by
  classical
  have huniv : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  have hecc : Finset.univ.sup (fun w => G.edist a w) ≥ 3 := h
  obtain ⟨z, _, hz⟩ := (Finset.le_sup_iff (a := 3) (by decide)).mp hecc
  exact ⟨z, hz⟩

/-! ## Helper lemmas for the `rad = 3`, `δ = 1` case -/

/-- A leaf `u` adjacent only to `v`, `x ≠ v` ⇒ `¬ G.Adj u x`. -/
lemma not_adj_leaf (G : SimpleGraph α) {u v x : α}
    (huniq : ∀ w, G.Adj u w → w = v) (hx : x ≠ v) : ¬ G.Adj u x :=
  fun h => hx (huniq x h)

/-- `3 ≤ G.edist a z` ⇒ `¬ G.Adj a z`. -/
lemma not_adj_of_edist_ge_three (G : SimpleGraph α) {a z : α}
    (hconn : G.Connected) (h : 3 ≤ G.edist a z) : ¬ G.Adj a z := by
  intro hadj
  have hreach : G.Reachable a z := hconn a z
  have hedist_eq : (G.dist a z : ℕ∞) = G.edist a z := hreach.coe_dist_eq_edist
  have hle : G.dist a z ≤ 1 := by
    simpa [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] using
      (SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil))
  have h3 : 3 ≤ G.dist a z := by
    have h3' : (3 : ℕ∞) ≤ (G.dist a z : ℕ∞) := h.trans_eq hedist_eq.symm
    exact ENat.natCast_le_natCast.mp h3'
  omega

/-- `m` adjacent to both `v` and `w`, `G.dist v w = 3` ⇒ contradiction. -/
lemma not_adj_adj_of_dist_three (G : SimpleGraph α) {v w m : α}
    (hmv : G.Adj m v) (hmw : G.Adj m w) (hvw3 : G.dist v w = 3) : False := by
  have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hmv.symm (SimpleGraph.Walk.cons hmw SimpleGraph.Walk.nil))
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
  omega

/-- **Case `ecc v = 3`.** Build `T0 = P₅` `u–v–a1–a2–w` with `G.dist v w = 3`. -/
lemma caseB_T0 (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α] (hconn : G.Connected) {u v : α}
    (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v) (huv_ne : u ≠ v)
    (hecc3 : eccentricity G v = 3) :
    ∃ a1 a2 w : α, G.dist v w = 3 ∧ (G.induce (↑({u, v, a1, a2, w} : Finset α) : Set α)).IsTree
      ∧ G.Adj v a1 ∧ G.Adj a1 a2 ∧ G.Adj a2 w ∧ ¬ G.Adj v a2 ∧ ¬ G.Adj v w ∧ ¬ G.Adj a1 w
      ∧ u ≠ a1 ∧ u ≠ a2 ∧ u ≠ w ∧ v ≠ a1 ∧ v ≠ a2 ∧ v ≠ w ∧ a1 ≠ a2 ∧ a1 ≠ w ∧ a2 ≠ w := by
  classical
  have huniv : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun w => G.edist v w)
  have hw_sup : Finset.univ.sup (fun w => G.edist v w) = G.edist v w := hw
  have hecc : eccentricity G v = Finset.univ.sup (fun w => G.edist v w) := rfl
  have hvw_edist : G.edist v w = 3 := by
    have : G.edist v w = eccentricity G v := hw_sup.symm.trans hecc.symm
    rw [this, hecc3]
  have hvw3 : G.dist v w = 3 := by
    have hreach : G.Reachable v w := hconn v w
    have hedist_eq : (G.dist v w : ℕ∞) = G.edist v w := hreach.coe_dist_eq_edist
    -- dist = toNat edist
    have hdist : G.dist v w = (G.edist v w).toNat := rfl
    rw [hdist, hvw_edist]; norm_num
  -- shortest path v→w length3
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v w
  have hlen : p.length = 3 := by rw [hp_len, hvw3]
  have hchord : p.IsChordless := isChordless_of_length_eq_dist G hp_len
  have ha1mem : p.getVert 1 ∈ p.support := p.getVert_mem_support 1
  have ha2mem : p.getVert 2 ∈ p.support := p.getVert_mem_support 2
  set a1 : α := p.getVert 1 with ha1def
  set a2 : α := p.getVert 2 with ha2def
  have hv_a1 : G.Adj v a1 := by
    have := p.adj_getVert_succ (i := 0) (by omega : 0 < p.length)
    rwa [p.getVert_zero] at this
  have ha1_a2 : G.Adj a1 a2 := p.adj_getVert_succ (i := 1) (by omega : 1 < p.length)
  have ha2_w : G.Adj a2 w := by
    have := p.adj_getVert_succ (i := 2) (by omega : 2 < p.length)
    rwa [show p.getVert 3 = w from by rw [← hlen]; exact p.getVert_length] at this
  have hinj : Set.InjOn p.getVert {i | i ≤ p.length} := hp_path.getVert_injOn
  have hv_ne_a1 : v ≠ a1 := by
    intro h; have := hinj (x₁ := 0) (x₂ := 1) (by simp) (by simp [hlen]) (by rw [p.getVert_zero]; exact h); omega
  have hv_ne_a2 : v ≠ a2 := by
    intro h; have := hinj (x₁ := 0) (x₂ := 2) (by simp) (by simp [hlen]) (by rw [p.getVert_zero]; exact h); omega
  have hv_ne_w : v ≠ w := fun h => by
    rw [h, SimpleGraph.dist_self] at hvw3
    exact absurd hvw3 (by decide)
  have ha1_ne_a2 : a1 ≠ a2 := by
    intro h; have := hinj (x₁ := 1) (x₂ := 2) (by simp [hlen]) (by simp [hlen]) h; omega
  have hv_a2 : ¬ G.Adj v a2 := by
    intro hadj
    have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons ha2_w SimpleGraph.Walk.nil))
    rw [hvw3] at hle
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    omega
  have hv_w : ¬ G.Adj v w := by
    intro hadj
    have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    rw [hvw3] at hle
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    omega
  have ha1_w : ¬ G.Adj a1 w := by
    intro hadj
    have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hv_a1 (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil))
    rw [hvw3] at hle
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
    omega
  have ha2_ne_w : a2 ≠ w := ha2_w.ne
  have hu_a1 : ¬ G.Adj u a1 := not_adj_leaf G huniq hv_ne_a1.symm
  have hu_a2 : ¬ G.Adj u a2 := not_adj_leaf G huniq hv_ne_a2.symm
  have hu_w : ¬ G.Adj u w := not_adj_leaf G huniq hv_ne_w.symm
  have hu_ne_a1 : u ≠ a1 := by
    intro h; have ha2v : a2 = v := huniq a2 (h ▸ ha1_a2); exact hv_ne_a2.symm ha2v
  have hu_ne_a2 : u ≠ a2 := by intro h; exact hv_a2 (h ▸ huv).symm
  have hu_ne_w : u ≠ w := by intro h; exact hv_w (h ▸ huv).symm
  have ha1_ne_w : a1 ≠ w := by intro h; exact hv_w (h ▸ hv_a1)
  refine ⟨a1, a2, w, hvw3, ?_, hv_a1, ha1_a2, ha2_w, hv_a2, hv_w, ha1_w,
    hu_ne_a1, hu_ne_a2, hu_ne_w, hv_ne_a1, hv_ne_a2, hv_ne_w, ha1_ne_a2, ha1_ne_w, ha2_ne_w⟩
  exact isTree_induced_P5 G huv hv_a1 ha1_a2 ha2_w
    huv_ne hu_ne_a1 hu_ne_a2 hu_ne_w hv_ne_a1 hv_ne_a2 hv_ne_w ha1_ne_a2 ha1_ne_w ha2_ne_w
    hu_a1 hu_a2 hu_w hv_a2 hv_w ha1_w


/-- **Case `ecc v = 3`.** `6 ≤ largestInducedTreeSize G`. -/
theorem six_le_of_ecc_v_eq_three (G : SimpleGraph α) [DecidableRel G.Adj] [Nonempty α]
    (hconn : G.Connected) {u v : α}
    (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v) (huv_ne : u ≠ v)
    (hrad3 : radius G = 3) (hecc3 : eccentricity G v = 3) :
    6 ≤ largestInducedTreeSize G := by
  classical
  obtain ⟨a1, a2, w, hvw3, hT0, hva1, ha1a2, ha2w, hva2, hvw, ha1w,
    hu_a1ne, hu_a2ne, hu_wne, hv_a1ne, hv_a2ne, hv_wne, ha1_a2ne, ha1_wne, ha2_wne⟩ :=
    caseB_T0 G hconn huv huniq huv_ne hecc3
  set T0 : Finset α := {u, v, a1, a2, w} with hT0def
  have hT0' : (G.induce (↑T0 : Set α)).IsTree := hT0
  have hT0card : T0.card = 5 := by
    have h1 : u ∉ ({v, a1, a2, w} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv_ne, hu_a1ne, hu_a2ne, hu_wne⟩
    have h2 : v ∉ ({a1, a2, w} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hv_a1ne, hv_a2ne, hv_wne⟩
    have h3 : a1 ∉ ({a2, w} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha1_a2ne, ha1_wne⟩
    have h4 : a2 ∉ ({w} : Finset α) := by simp only [Finset.mem_singleton]; exact ha2_wne
    rw [hT0def, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]
  have hu_mem : u ∈ T0 := by simp [hT0def]
  have hv_mem : v ∈ T0 := by simp [hT0def]
  have ha1_mem : a1 ∈ T0 := by simp [hT0def]
  have ha2_mem : a2 ∈ T0 := by simp [hT0def]
  have hw_mem : w ∈ T0 := by simp [hT0def]
  by_contra hlt
  -- `z` with `3 ≤ edist a1 z`
  have ha1_ecc : 3 ≤ eccentricity G a1 := three_le_ecc_of_radius_three G hrad3
  obtain ⟨z, hza1⟩ := exists_z_edist_three G ha1_ecc
  have ha1_z : ¬ G.Adj a1 z := not_adj_of_edist_ge_three G hconn hza1
  have hz_a1 : ¬ G.Adj z a1 := fun h => ha1_z h.symm
  have ha1_z_edist : 3 ≤ G.dist a1 z := by
    have hreach : G.Reachable a1 z := hconn a1 z
    have hedist_eq : (G.dist a1 z : ℕ∞) = G.edist a1 z := hreach.coe_dist_eq_edist
    have h3' : (3 : ℕ∞) ≤ (G.dist a1 z : ℕ∞) := hza1.trans_eq hedist_eq.symm
    exact ENat.natCast_le_natCast.mp h3'
  -- ¬ adj a2 z
  have ha2_z : ¬ G.Adj a2 z := by
    intro h
    have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons ha1a2 (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle; omega
  have hz_a2 : ¬ G.Adj z a2 := fun h => ha2_z h.symm
  -- ¬ adj v z
  have hv_z : ¬ G.Adj v z := by
    intro h
    have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hva1.symm (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle; omega
  -- `hlt` form for no1
  have hlt6 : largestInducedTreeSize G < 6 := lt_of_not_ge hlt
  have hno1 : ∀ {x : α}, x ∉ T0 → ¬ (∃! t, t ∈ T0 ∧ G.Adj x t) :=
    fun hx => no_one_neighbor_of_lt_six G hT0' hT0card hlt6 hx
  -- d(v,z) ∈ {2,3}
  have hz_ne_v : z ≠ v := by
    intro h; subst h
    have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hva1.symm SimpleGraph.Walk.nil); simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle; omega
  have hv_ne_z : v ≠ z := hz_ne_v.symm
  have hdvz_le : G.dist v z ≤ 3 := by
    have hreach : G.Reachable v z := hconn v z
    have hedist_eq : (G.dist v z : ℕ∞) = G.edist v z := hreach.coe_dist_eq_edist
    have hle : G.edist v z ≤ 3 := by rw [← hecc3]; exact Finset.le_sup (Finset.mem_univ z)
    exact ENat.natCast_le_natCast.mp (hedist_eq.le.trans hle)
  have hdvz_ne0 : G.dist v z ≠ 0 := by
    intro h0
    rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp h0 with h | h
    · exact hz_ne_v h.symm
    · exact absurd (hconn v z) h
  have hdvz_ne1 : G.dist v z ≠ 1 := fun h => hv_z ((SimpleGraph.dist_eq_one_iff_adj).mp h)
  have hdvz_ge2 : 2 ≤ G.dist v z := by omega
  -- ¬ adj z u,v + z ∉ T0 + ¬ adj z w
  have hz_ne_u : z ≠ u := by
    intro h; subst h
    have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hva1.symm (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil)); simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle; omega
  have hz_ne_a1 : z ≠ a1 := by intro h; subst h; rw [SimpleGraph.dist_self] at ha1_z_edist; omega
  have hz_ne_a2 : z ≠ a2 := by intro h; subst h; exact ha1_z ha1a2
  have hz_ne_w : z ≠ w := by intro h; subst h; exact ha2_z ha2w
  have hz_notmem : z ∉ T0 := by
    simp only [hT0def, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hz_ne_u, hz_ne_v, hz_ne_a1, hz_ne_a2, hz_ne_w⟩
  have hz_u : ¬ G.Adj z u := fun h => hz_notmem (by rw [huniq z h.symm]; exact hv_mem)
  have hz_v : ¬ G.Adj z v := fun h => hv_z h.symm
  have hz_w : ¬ G.Adj z w := by
    intro hzw
    apply hno1 hz_notmem
    refine ⟨w, ⟨hw_mem, hzw⟩, ?_⟩
    intro y hy
    simp only [hT0def, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy.1 with rfl | rfl | rfl | rfl | rfl
    · exact absurd hy.2 hz_u
    · exact absurd hy.2 hz_v
    · exact absurd hy.2 hz_a1
    · exact absurd hy.2 hz_a2
    · rfl
  have hm_not_adj_u : ∀ {m : α}, G.Adj m v → ¬ G.Adj m u := by
    intro m hmv h; exact hmv.ne (huniq m h.symm)
  by_cases h2 : G.dist v z = 2
  · -- d(v,z) = 2
    obtain ⟨p2, hp2_path, hp2_len⟩ := hconn.exists_path_of_dist v z
    have hp2_len2 : p2.length = 2 := by rw [hp2_len, h2]
    set m : α := p2.getVert 1 with hmdef
    have hmv : G.Adj v m := by
      have hh := p2.adj_getVert_succ (i := 0) (by omega : 0 < p2.length); rwa [p2.getVert_zero] at hh
    have hmz : G.Adj m z := by
      have hh := p2.adj_getVert_succ (i := 1) (by omega : 1 < p2.length)
      rwa [show p2.getVert 2 = z from by rw [← hp2_len2]; exact p2.getVert_length] at hh
    have hm_ne_v : m ≠ v := hmv.ne.symm
    have hv_ne_m : v ≠ m := hmv.ne
    have hm_ne_z : m ≠ z := hmz.ne
    have hmv' : G.Adj m v := hmv.symm
    have hmz' : G.Adj z m := hmz.symm
    -- ¬ adj m a1
    have hma1 : ¬ G.Adj m a1 := by
      intro h
      have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons h.symm (SimpleGraph.Walk.cons hmz SimpleGraph.Walk.nil))
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle; omega
    -- ¬ adj m w (m adj v + d(v,w)=3)
    have hmw : ¬ G.Adj m w := fun hmw' => not_adj_adj_of_dist_three G hmv' hmw' hvw3
    -- m ∉ T0
    have hm_notmem : m ∉ T0 := by
      simp only [hT0def, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, hm_ne_v, ?_, ?_, ?_⟩
      · intro h; subst h; exact hz_ne_v (huniq z hmz)
      · intro h; subst h; exact ha1_z hmz
      · intro h; subst h; exact ha2_z hmz
      · intro h; subst h; exact hvw hmv
    -- no1 on m ⇒ m adjacent to a2
    have hno1m := hno1 hm_notmem
    have hm2 : ∃ t ∈ T0, G.Adj m t ∧ t ≠ v := by
      by_contra hne; push Not at hne
      apply hno1m; refine ⟨v, ⟨hv_mem, hmv'⟩, ?_⟩; intro y hy; exact hne y hy.1 hy.2
    obtain ⟨t, ht_mem, ht_adj, ht_nev⟩ := hm2
    have hma2 : G.Adj m a2 := by
      simp only [hT0def, Finset.mem_insert, Finset.mem_singleton] at ht_mem
      rcases ht_mem with rfl | rfl | rfl | rfl | rfl
      · exact absurd ht_adj (hm_not_adj_u hmv')
      · exact (ht_nev rfl).elim
      · exact absurd ht_adj hma1
      · exact ht_adj
      · exact absurd ht_adj hmw
    have hma2' : G.Adj a2 m := hma2.symm
    -- `¬ adj z w` facts used for tree; already have hz_w, hz_u, hz_v, hz_a1, hz_a2
    -- 6-vertex induced tree {u,v,m,z,a2,w}
    have hm_not_adj_u' : ¬ G.Adj u m := not_adj_leaf G huniq hm_ne_v
    have hu_ne_m : u ≠ m := by intro h; subst h; exact hv_ne_z (huniq z hmz).symm
    have hu_ne_z : u ≠ z := by intro h; subst h; exact hv_z huv.symm
    have hP4 : (G.induce (↑({u, v, m, z} : Finset α) : Set α)).IsTree :=
      isTree_induced_P4 G huv hmv hmz huv_ne hu_ne_m hu_ne_z hv_ne_m hv_ne_z hm_ne_z hm_not_adj_u' (not_adj_leaf G huniq hz_ne_v) hv_z
    set S0 : Finset α := {u, v, m, z} with hS0
    have ha2_ne_m : a2 ≠ m := hma2.ne.symm
    have ha2_ne_u : a2 ≠ u := by intro h; subst h; exact hva2 huv.symm
    have ha2_ne_v : a2 ≠ v := hv_a2ne.symm
    have ha2_ne_z : a2 ≠ z := by intro h; subst h; exact ha1_z ha1a2
    have ha2_notmem : a2 ∉ S0 := by
      simp only [hS0, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha2_ne_u, ha2_ne_v, ha2_ne_m, ha2_ne_z⟩
    have ha2_mem_m : m ∈ S0 := by simp [hS0]
    have ha2_uniq : ∀ x ∈ S0, G.Adj a2 x → x = m := by
      intro x hx ha
      simp only [hS0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd ha.symm (not_adj_leaf G huniq hv_a2ne.symm)
      · exact absurd ha.symm hva2
      · rfl
      · exact absurd ha ha2_z
    have hT1 : (G.induce (↑(insert a2 S0) : Set α)).IsTree := isTree_insert_leaf G hP4 ha2_notmem ha2_mem_m hma2' ha2_uniq
    -- add w
    have hw_ne_m : w ≠ m := by intro h; subst h; exact hvw hmv
    have hw_ne_z : w ≠ z := by intro h; subst h; exact ha2_z ha2w
    have hw_ne_u : w ≠ u := by intro h; subst h; exact hvw huv.symm
    have hw_ne_v : w ≠ v := hv_wne.symm
    have hw_ne_a2 : w ≠ a2 := ha2_wne.symm
    have hw_notmem : w ∉ insert a2 S0 := by
      simp only [Finset.mem_insert, hS0, Finset.mem_singleton, not_or]; exact ⟨hw_ne_a2, hw_ne_u, hw_ne_v, hw_ne_m, hw_ne_z⟩
    have hw_mem : a2 ∈ insert a2 S0 := Finset.mem_insert_self _ _
    have hw_uniq : ∀ x ∈ insert a2 S0, G.Adj w x → x = a2 := by
      intro x hx ha
      simp only [Finset.mem_insert, hS0, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd ha (fun h => (not_adj_leaf G huniq hw_ne_v) h.symm)
      · exact absurd ha (fun h => hvw h.symm)
      · exact absurd ha (fun h => hmw h.symm)
      · exact absurd ha.symm hz_w
    have hT2 : (G.induce (↑(insert w (insert a2 S0)) : Set α)).IsTree := isTree_insert_leaf G hT1 hw_notmem hw_mem ha2w.symm hw_uniq
    have hset : insert w (insert a2 S0) = ({u, v, m, z, a2, w} : Finset α) := by
      ext x; simp [hS0, Finset.mem_insert]; tauto
    have hT6 : (G.induce (↑({u, v, m, z, a2, w} : Finset α) : Set α)).IsTree := by rwa [← hset]
    have hcard6 : ({u, v, m, z, a2, w} : Finset α).card = 6 := by
      have e1 : u ∉ ({v, m, z, a2, w} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv_ne, hu_ne_m, hu_ne_z, ha2_ne_u.symm, hw_ne_u.symm⟩
      have e2 : v ∉ ({m, z, a2, w} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hv_ne_m, hv_ne_z, ha2_ne_v.symm, hw_ne_v.symm⟩
      have e3 : m ∉ ({z, a2, w} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hm_ne_z, ha2_ne_m.symm, hw_ne_m.symm⟩
      have e4 : z ∉ ({a2, w} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha2_ne_z.symm, hw_ne_z.symm⟩
      have e5 : a2 ∉ ({w} : Finset α) := by simp only [Finset.mem_singleton]; exact ha2_wne
      rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2, Finset.card_insert_of_notMem e3, Finset.card_insert_of_notMem e4, Finset.card_insert_of_notMem e5, Finset.card_singleton]
    have h6 := le_largestInducedTreeSize_aux G hT6
    rw [hcard6] at h6; omega
  · -- d(v,z) = 3
    have h3 : G.dist v z = 3 := by omega
    obtain ⟨p3, hp3_path, hp3_len⟩ := hconn.exists_path_of_dist v z
    have hp3_len3 : p3.length = 3 := by rw [hp3_len, h3]
    have hchord3 : p3.IsChordless := isChordless_of_length_eq_dist G hp3_len
    have hinj3 : Set.InjOn p3.getVert {i | i ≤ p3.length} := hp3_path.getVert_injOn
    set b : α := p3.getVert 1 with hbdef
    set m : α := p3.getVert 2 with hmdef
    have hv_b : G.Adj v b := by
      have hh := p3.adj_getVert_succ (i := 0) (by omega : 0 < p3.length); rwa [p3.getVert_zero] at hh
    have hb_m : G.Adj b m := p3.adj_getVert_succ (i := 1) (by omega : 1 < p3.length)
    have hm_z : G.Adj m z := by
      have hh := p3.adj_getVert_succ (i := 2) (by omega : 2 < p3.length)
      rwa [show p3.getVert 3 = z from by rw [← hp3_len3]; exact p3.getVert_length] at hh
    have hb_ne_v : b ≠ v := hv_b.ne.symm
    have hv_ne_b : v ≠ b := hv_b.ne
    have hb_ne_m : b ≠ m := hb_m.ne
    have hm_ne_z : m ≠ z := hm_z.ne
    have hv_ne_m3 : v ≠ m := by intro h; have hh := hinj3 (x₁ := 0) (x₂ := 2) (by simp) (by simp [hp3_len3]) (by rw [p3.getVert_zero]; exact h); omega
    have hv_m : ¬ G.Adj v m := by
      intro h; have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons hm_z SimpleGraph.Walk.nil)); simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle; rw [h3] at hle; omega
    have hv_z3 : ¬ G.Adj v z := by
      intro h; have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil); simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle; rw [h3] at hle; omega
    have hb_z : ¬ G.Adj b z := by
      intro h; have hle3 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hv_b (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)); simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle3; rw [h3] at hle3; omega
    have hu_ne_b : u ≠ b := by
      intro h; subst h
      have hmv_eq : m = v := huniq m hb_m
      exact hv_z3 (hmv_eq ▸ hm_z)
    have hu_ne_m : u ≠ m := by intro h; subst h; exact hv_ne_z (huniq z hm_z).symm
    have hu_ne_z3 : u ≠ z := by intro h; exact hv_z3 (h ▸ huv.symm)
    have hv_ne_z3 : v ≠ z := by intro h; rw [h, SimpleGraph.dist_self] at h3; omega
    have hb_ne_z : b ≠ z := by intro h; exact hv_z3 (h ▸ hv_b)
    have hu_b : ¬ G.Adj u b := not_adj_leaf G huniq hb_ne_v
    have hu_m : ¬ G.Adj u m := by intro h; exact hv_z3 (huniq m h |> fun e => e ▸ hm_z)
    have hu_z : ¬ G.Adj u z := by intro h; exact hv_ne_z (huniq z h).symm
    have hP5 : (G.induce (↑({u, v, b, m, z} : Finset α) : Set α)).IsTree :=
      isTree_induced_P5 G huv hv_b hb_m hm_z huv_ne hu_ne_b hu_ne_m hu_ne_z3 hv_ne_b hv_ne_m3 hv_ne_z3 hb_ne_m hb_ne_z hm_ne_z hu_b hu_m hu_z hv_m hv_z3 hb_z
    have ha1_z3 : ¬ G.Adj a1 z := ha1_z
    have hz_a13 : ¬ G.Adj z a1 := hz_a1
    have ha1_m : ¬ G.Adj a1 m := by
      intro h; have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons h (SimpleGraph.Walk.cons hm_z SimpleGraph.Walk.nil)); simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle; have h3' := ha1_z_edist; omega
    have ha1_u : ¬ G.Adj a1 u := fun h => (not_adj_leaf G huniq hv_a1ne.symm) h.symm
    have ha1_ne_b : a1 ≠ b := by intro h; subst h; exact ha1_m hb_m
    have ha1_ne_m : a1 ≠ m := by intro h; exact ha1_z (h ▸ hm_z)
    have ha1_ne_z : a1 ≠ z := by intro h; rw [h, SimpleGraph.dist_self] at ha1_z_edist; omega
    have ha1_ne_u : a1 ≠ u := hu_a1ne.symm
    by_cases ha1_b : G.Adj a1 b
    · have hm_ne_u : m ≠ u := hu_ne_m.symm
      have hm_ne_v : m ≠ v := hv_ne_m3.symm
      have hm_ne_a1 : m ≠ a1 := ha1_ne_m.symm
      have hm_ne_a2 : m ≠ a2 := by intro h; subst h; exact hz_a2 hm_z.symm
      have hm_ne_w : m ≠ w := by intro h; subst h; exact hz_w hm_z.symm
      have hm_notmem : m ∉ T0 := by
        simp only [hT0def, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hm_ne_u, hm_ne_v, hm_ne_a1, hm_ne_a2, hm_ne_w⟩
      have hm_v : ¬ G.Adj m v := fun h => hv_m h.symm
      have hm_a1 : ¬ G.Adj m a1 := fun h => ha1_m h.symm
      have hm_u : ¬ G.Adj m u := fun h => hu_m h.symm
      by_cases hm_a2 : G.Adj m a2
      · have hu_a1' : ¬ G.Adj u a1 := not_adj_leaf G huniq hv_a1ne.symm
        have hu_a2' : ¬ G.Adj u a2 := not_adj_leaf G huniq hv_a2ne.symm
        have hP5' : (G.induce (↑({u, v, a1, a2, m} : Finset α) : Set α)).IsTree :=
          isTree_induced_P5 G huv hva1 ha1a2 hm_a2.symm huv_ne hu_a1ne hu_a2ne hu_ne_m
            hv_a1ne hv_a2ne hv_ne_m3 ha1_a2ne ha1_ne_m hm_ne_a2.symm
            hu_a1' hu_a2' hu_m hva2 hv_m ha1_m
        have hz_notmem' : z ∉ ({u, v, a1, a2, m} : Finset α) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hu_ne_z3.symm, hv_ne_z3.symm, hz_ne_a1, hz_ne_a2, hm_ne_z.symm⟩
        have hm_mem' : m ∈ ({u, v, a1, a2, m} : Finset α) := by simp
        have hz_uniq' : ∀ x ∈ ({u, v, a1, a2, m} : Finset α), G.Adj z x → x = m := by
          intro x hx ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact absurd ha hz_u
          · exact absurd ha hz_v
          · exact absurd ha hz_a1
          · exact absurd ha hz_a2
          · rfl
        have hT3 := isTree_insert_leaf G hP5' hz_notmem' hm_mem' hm_z.symm hz_uniq'
        have hcard6 : (insert z ({u, v, a1, a2, m} : Finset α)).card = 6 := by
          rw [Finset.card_insert_of_notMem hz_notmem']
          have e1 : u ∉ ({v, a1, a2, m} : Finset α) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨huv_ne, hu_a1ne, hu_a2ne, hu_ne_m⟩
          have e2 : v ∉ ({a1, a2, m} : Finset α) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hv_a1ne, hv_a2ne, hv_ne_m3⟩
          have e3 : a1 ∉ ({a2, m} : Finset α) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨ha1_a2ne, ha1_ne_m⟩
          have e4 : a2 ∉ ({m} : Finset α) := by
            simp only [Finset.mem_singleton]; exact hm_ne_a2.symm
          rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
              Finset.card_insert_of_notMem e3, Finset.card_insert_of_notMem e4,
              Finset.card_singleton]
        have h6 := le_largestInducedTreeSize_aux G hT3
        rw [hcard6] at h6; omega
      · have hm_w : ¬ G.Adj m w := by
          intro hmw
          apply hno1 hm_notmem
          refine ⟨w, ⟨hw_mem, hmw⟩, ?_⟩
          intro y hy
          simp only [hT0def, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy.1 with rfl | rfl | rfl | rfl | rfl
          · exact absurd hy.2 hm_u
          · exact absurd hy.2 hm_v
          · exact absurd hy.2 hm_a1
          · exact absurd hy.2 hm_a2
          · rfl
        by_cases hb_a2 : G.Adj b a2
        · have ha2_ne_b : a2 ≠ b := hb_a2.ne.symm
          have ha2_ne_m : a2 ≠ m := hm_ne_a2.symm
          have ha2_ne_z : a2 ≠ z := hz_ne_a2.symm
          have ha2_notmem : a2 ∉ ({u, v, b, m, z} : Finset α) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hu_a2ne.symm, hv_a2ne.symm, ha2_ne_b, ha2_ne_m, ha2_ne_z⟩
          have hb_mem' : b ∈ ({u, v, b, m, z} : Finset α) := by simp
          have ha2_u : ¬ G.Adj a2 u := fun h => (not_adj_leaf G huniq hv_a2ne.symm) h.symm
          have ha2_v : ¬ G.Adj a2 v := fun h => hva2 h.symm
          have ha2_m : ¬ G.Adj a2 m := fun h => hm_a2 h.symm
          have ha2_uniq : ∀ x ∈ ({u, v, b, m, z} : Finset α), G.Adj a2 x → x = b := by
            intro x hx ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact absurd ha ha2_u
            · exact absurd ha ha2_v
            · rfl
            · exact absurd ha ha2_m
            · exact absurd ha ha2_z
          have hT3 := isTree_insert_leaf G hP5 ha2_notmem hb_mem' hb_a2.symm ha2_uniq
          have hcard6 : (insert a2 ({u, v, b, m, z} : Finset α)).card = 6 := by
            rw [Finset.card_insert_of_notMem ha2_notmem]
            have e1 : u ∉ ({v, b, m, z} : Finset α) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv_ne, hu_ne_b, hu_ne_m, hu_ne_z3⟩
            have e2 : v ∉ ({b, m, z} : Finset α) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hv_ne_b, hv_ne_m3, hv_ne_z3⟩
            have e3 : b ∉ ({m, z} : Finset α) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hb_ne_m, hb_ne_z⟩
            have e4 : m ∉ ({z} : Finset α) := by simp only [Finset.mem_singleton]; exact hm_ne_z
            rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
                Finset.card_insert_of_notMem e3, Finset.card_insert_of_notMem e4, Finset.card_singleton]
          have h6 := le_largestInducedTreeSize_aux G hT3
          rw [hcard6] at h6; omega
        · by_cases hb_w : G.Adj b w
          · have hw_ne_b : w ≠ b := hb_w.ne.symm
            have hw_ne_m : w ≠ m := hm_ne_w.symm
            have hw_ne_z : w ≠ z := hz_ne_w.symm
            have hw_notmem : w ∉ ({u, v, b, m, z} : Finset α) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hu_wne.symm, hv_wne.symm, hw_ne_b, hw_ne_m, hw_ne_z⟩
            have hb_mem' : b ∈ ({u, v, b, m, z} : Finset α) := by simp
            have hw_u : ¬ G.Adj w u := fun h => (not_adj_leaf G huniq hv_wne.symm) h.symm
            have hw_v : ¬ G.Adj w v := fun h => hvw h.symm
            have hw_m : ¬ G.Adj w m := fun h => hm_w h.symm
            have hw_uniq : ∀ x ∈ ({u, v, b, m, z} : Finset α), G.Adj w x → x = b := by
              intro x hx ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · exact absurd ha hw_u
              · exact absurd ha hw_v
              · rfl
              · exact absurd ha hw_m
              · exact absurd ha.symm hz_w
            have hT3 := isTree_insert_leaf G hP5 hw_notmem hb_mem' hb_w.symm hw_uniq
            have hcard6 : (insert w ({u, v, b, m, z} : Finset α)).card = 6 := by
              rw [Finset.card_insert_of_notMem hw_notmem]
              have e1 : u ∉ ({v, b, m, z} : Finset α) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv_ne, hu_ne_b, hu_ne_m, hu_ne_z3⟩
              have e2 : v ∉ ({b, m, z} : Finset α) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hv_ne_b, hv_ne_m3, hv_ne_z3⟩
              have e3 : b ∉ ({m, z} : Finset α) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hb_ne_m, hb_ne_z⟩
              have e4 : m ∉ ({z} : Finset α) := by simp only [Finset.mem_singleton]; exact hm_ne_z
              rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
                  Finset.card_insert_of_notMem e3, Finset.card_insert_of_notMem e4, Finset.card_singleton]
            have h6 := le_largestInducedTreeSize_aux G hT3
            rw [hcard6] at h6; omega
          · have hb_ne_a1 : b ≠ a1 := ha1_ne_b.symm
            have hb_ne_a2 : b ≠ a2 := by intro h; subst h; exact hm_a2 hb_m.symm
            have hb_ne_w : b ≠ w := by intro h; subst h; exact hm_w hb_m.symm
            have hP4' : (G.induce (↑({b, a1, a2, w} : Finset α) : Set α)).IsTree :=
              isTree_induced_P4 G ha1_b.symm ha1a2 ha2w
                hb_ne_a1 hb_ne_a2 hb_ne_w ha1_a2ne ha1_wne ha2_wne
                hb_a2 hb_w ha1w
            have hm_notmem4 : m ∉ ({b, a1, a2, w} : Finset α) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hb_ne_m.symm, hm_ne_a1, hm_ne_a2, hm_ne_w⟩
            have hb_mem4 : b ∈ ({b, a1, a2, w} : Finset α) := by simp
            have hm_uniq4 : ∀ x ∈ ({b, a1, a2, w} : Finset α), G.Adj m x → x = b := by
              intro x hx ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · rfl
              · exact absurd ha hm_a1
              · exact absurd ha hm_a2
              · exact absurd ha hm_w
            have hT5' := isTree_insert_leaf G hP4' hm_notmem4 hb_mem4 hb_m.symm hm_uniq4
            have hz_notmem5 : z ∉ insert m ({b, a1, a2, w} : Finset α) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hm_ne_z.symm, hb_ne_z.symm, hz_ne_a1, hz_ne_a2, hz_ne_w⟩
            have hm_mem5 : m ∈ insert m ({b, a1, a2, w} : Finset α) := by simp
            have hz_uniq5 : ∀ x ∈ insert m ({b, a1, a2, w} : Finset α), G.Adj z x → x = m := by
              intro x hx ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · rfl
              · exact absurd ha (fun h => hb_z h.symm)
              · exact absurd ha hz_a1
              · exact absurd ha hz_a2
              · exact absurd ha hz_w
            have hT6' := isTree_insert_leaf G hT5' hz_notmem5 hm_mem5 hm_z.symm hz_uniq5
            have hcard6 : (insert z (insert m ({b, a1, a2, w} : Finset α))).card = 6 := by
              rw [Finset.card_insert_of_notMem hz_notmem5, Finset.card_insert_of_notMem hm_notmem4]
              have e1 : b ∉ ({a1, a2, w} : Finset α) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hb_ne_a1, hb_ne_a2, hb_ne_w⟩
              have e2 : a1 ∉ ({a2, w} : Finset α) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha1_a2ne, ha1_wne⟩
              have e3 : a2 ∉ ({w} : Finset α) := by simp only [Finset.mem_singleton]; exact ha2_wne
              rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
                  Finset.card_insert_of_notMem e3, Finset.card_singleton]
            have h6 := le_largestInducedTreeSize_aux G hT6'
            rw [hcard6] at h6; omega
    · have ha1_notmem : a1 ∉ ({u, v, b, m, z} : Finset α) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha1_ne_u, hv_a1ne.symm, ha1_ne_b, ha1_ne_m, ha1_ne_z⟩
      have ha1_mem_v : v ∈ ({u, v, b, m, z} : Finset α) := by simp
      have ha1_uniq : ∀ x ∈ ({u, v, b, m, z} : Finset α), G.Adj a1 x → x = v := by
        intro x hx ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact absurd ha ha1_u
        · rfl
        · exact absurd ha ha1_b
        · exact absurd ha ha1_m
        · exact absurd ha ha1_z3
      have hT3 : (G.induce (↑(insert a1 ({u, v, b, m, z} : Finset α)) : Set α)).IsTree :=
        isTree_insert_leaf G hP5 ha1_notmem ha1_mem_v hva1.symm ha1_uniq
      have hset3 : insert a1 ({u, v, b, m, z} : Finset α) = ({u, v, a1, b, m, z} : Finset α) := by
        ext x; simp [Finset.mem_insert]; tauto
      have hT6 : (G.induce (↑({u, v, a1, b, m, z} : Finset α) : Set α)).IsTree := by rwa [← hset3]
      have hcard6 : ({u, v, a1, b, m, z} : Finset α).card = 6 := by
        have e1 : u ∉ ({v, a1, b, m, z} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨huv_ne, hu_a1ne, hu_ne_b, hu_ne_m, hu_ne_z3⟩
        have e2 : v ∉ ({a1, b, m, z} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hv_a1ne, hv_ne_b, hv_ne_m3, hv_ne_z3⟩
        have e3 : a1 ∉ ({b, m, z} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha1_ne_b, ha1_ne_m, ha1_ne_z⟩
        have e4 : b ∉ ({m, z} : Finset α) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hb_ne_m, hb_ne_z⟩
        have e5 : m ∉ ({z} : Finset α) := by simp only [Finset.mem_singleton]; exact hm_ne_z
        rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2, Finset.card_insert_of_notMem e3, Finset.card_insert_of_notMem e4, Finset.card_insert_of_notMem e5, Finset.card_singleton]
      have h6 := le_largestInducedTreeSize_aux G hT6
      rw [hcard6] at h6; omega

/-- For any finite simple connected graph `G` with `G.minDegree = 1` and `(radius G).toNat = 3`,
the largest induced subtree has at least `6` vertices. -/
theorem conjecture84_rad3_minDeg1_six_le_largestInducedTreeSize
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1) (hrad : (radius G).toNat = 3) :
    6 ≤ largestInducedTreeSize G := by
  classical
  haveI : Nonempty α := hconn.nonempty
  obtain ⟨u, hdeg_u⟩ := G.exists_minimal_degree_vertex
  have hu1 : G.degree u = 1 := hdeg_u.symm.trans hmin
  obtain ⟨v, huv, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hu1
  have huv_ne : u ≠ v := huv.ne
  have hrad_ne_top : radius G ≠ ⊤ := radius_ne_top G hconn
  have hrad3 : radius G = 3 := by
    rw [← ENat.natCast_toNat hrad_ne_top, hrad]
    rfl
  have hecc_ge3 : 3 ≤ eccentricity G v := three_le_ecc_of_radius_three G hrad3
  have hecc_ne_top : eccentricity G v ≠ ⊤ := eccentricity_ne_top G hconn v
  by_cases hecc4 : (4 : ℕ∞) ≤ eccentricity G v
  · obtain ⟨w₀, _, hw₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun w => G.edist v w)
    have h4 : (4 : ℕ∞) ≤ G.edist v w₀ := by
      have : eccentricity G v = G.edist v w₀ := hw₀
      rw [← this]
      exact hecc4
    exact six_le_of_ecc_v_ge_four G hconn huv huniq ⟨w₀, h4⟩
  · have hlt4 : (eccentricity G v).toNat < 4 := by
      rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat hecc_ne_top]
      exact lt_of_not_ge hecc4
    have hle3_nat : (eccentricity G v).toNat ≤ 3 := Nat.le_of_lt_succ hlt4
    have hecc_le3 : eccentricity G v ≤ 3 := by
      rw [← ENat.natCast_toNat hecc_ne_top]
      exact_mod_cast hle3_nat
    have hecc3 : eccentricity G v = 3 := le_antisymm hecc_le3 hecc_ge3
    exact six_le_of_ecc_v_eq_three G hconn huv huniq huv_ne hrad3 hecc3

/-- Real-valued form of WOWII Conjecture 84 for `G.minDegree = 1` and `(radius G).toNat = 3`. -/
theorem conjecture84_rad3_minDeg1
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1) (hrad : (radius G).toNat = 3) :
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  have h6 : 6 ≤ largestInducedTreeSize G :=
    conjecture84_rad3_minDeg1_six_le_largestInducedTreeSize G hconn hmin hrad
  have h6R : (6 : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by exact_mod_cast h6
  rw [hmin, hrad]
  norm_num
  linarith

end ProofGen.Conjecture84








