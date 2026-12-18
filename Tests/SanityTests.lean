import ProofGen
import ProofGen.Conjecture84.Conjecture84TreeBound
import ProofGen.Conjecture199.Conjecture199

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open SimpleGraph

namespace SanityTests

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Helpers -/

/-- `eccentricity` is Mathlib's `eccent`. -/
lemma eccentricity_eq_eccent (G : SimpleGraph α) (v : α) :
    ProofGen.Conjecture84.eccentricity G v = G.eccent v := by
  unfold ProofGen.Conjecture84.eccentricity SimpleGraph.eccent
  rw [Finset.sup_univ_eq_iSup]

/-- The ProofGen radius is Mathlib's radius. -/
lemma radius_eq_sg_radius (G : SimpleGraph α) :
    ProofGen.Conjecture84.radius G = SimpleGraph.radius G :=
  ProofGen.Conjecture84.radius_eq_mathlib G

/-- In a complete graph every eccentricity is `1` (nontrivial vertex type). -/
lemma eccentricity_top_of_nontrivial [Nontrivial α] (v : α) :
    ProofGen.Conjecture84.eccentricity (⊤ : SimpleGraph α) v = 1 := by
  rw [eccentricity_eq_eccent]
  exact SimpleGraph.eccent_top v

/-- In a one-vertex complete graph the eccentricity is `0`. -/
lemma eccentricity_top_subsingleton [Subsingleton α] (v : α) :
    ProofGen.Conjecture84.eccentricity (⊤ : SimpleGraph α) v = 0 := by
  rw [eccentricity_eq_eccent]
  exact SimpleGraph.eccent_eq_zero_of_subsingleton v

lemma radius_top_of_nontrivial [Nontrivial α] :
    ProofGen.Conjecture84.radius (⊤ : SimpleGraph α) = 1 := by
  rw [radius_eq_sg_radius]
  exact SimpleGraph.radius_top

/-- `r ≤ 2`, `r ≠ 0`, `r ≠ 1` force `r = 2` in `ℕ∞`. -/
lemma eq_two_of_le_two_of_ne_zero_of_ne_one {r : ℕ∞} (h2 : r ≤ 2) (h0 : r ≠ 0) (h1 : r ≠ 1) :
    r = 2 := by
  have ht : r ≠ ⊤ := by
    intro h
    rw [h] at h2
    exact ENat.natCast_ne_top 2 (top_le_iff.mp h2)
  have hto2 : r.toNat ≤ 2 := by
    simpa using ENat.toNat_le_toNat h2 (by norm_num : (2 : ℕ∞) ≠ ⊤)
  have hto0 : r.toNat ≠ 0 := by
    intro h
    rcases ENat.toNat_eq_zero.mp h with h' | h'
    · exact h0 h'
    · exact ht h'
  have hto1 : r.toNat ≠ 1 := by
    intro h
    exact h1 ((ENat.toNat_eq_iff (by norm_num : (1 : ℕ) ≠ 0)).mp h)
  have hto : r.toNat = 2 := by omega
  exact (ENat.toNat_eq_iff_eq_natCast r 2).mp hto

/-- `r ≤ 1` and `r ≠ 0` force `r = 1` in `ℕ∞`. -/
lemma eq_one_of_le_one_of_ne_zero {r : ℕ∞} (h1 : r ≤ 1) (h0 : r ≠ 0) :
    r = 1 := by
  have ht : r ≠ ⊤ := by
    intro h
    rw [h] at h1
    exact ENat.one_ne_top (top_le_iff.mp h1)
  have hto1 : r.toNat ≤ 1 := by
    simpa using ENat.toNat_le_toNat h1 (by norm_num : (1 : ℕ∞) ≠ ⊤)
  have hto0 : r.toNat ≠ 0 := by
    intro h
    rcases ENat.toNat_eq_zero.mp h with h' | h'
    · exact h0 h'
    · exact ht h'
  have hto : r.toNat = 1 := by omega
  exact (ENat.toNat_eq_iff_eq_natCast r 1).mp hto

lemma radius_ne_zero_of_nontrivial [Nontrivial α] (G : SimpleGraph α) :
    ProofGen.Conjecture84.radius G ≠ 0 := by
  rw [radius_eq_sg_radius]
  exact SimpleGraph.radius_ne_zero_of_nontrivial

/-- If no vertex is adjacent to all other vertices, the radius is not `1`. -/
lemma radius_ne_one_of_no_universal [Nontrivial α] (G : SimpleGraph α)
    (h : ¬ ∃ u, ∀ v, u ≠ v → G.Adj u v) : ProofGen.Conjecture84.radius G ≠ 1 := by
  intro hr
  rw [radius_eq_sg_radius] at hr
  obtain ⟨u, hu⟩ := SimpleGraph.exists_eccent_eq_radius (G := G)
  have h1 : G.eccent u = 1 := by rw [hu, hr]
  exact h ⟨u, (SimpleGraph.eccent_eq_one_iff u).mp h1⟩

/-- A walk of length at most `k` bounds the extended distance by `k`. -/
lemma edist_le_of_walk {G : SimpleGraph α} {u v : α} {k : ℕ} (p : G.Walk u v) (hk : p.length ≤ k) :
    G.edist u v ≤ (k : ℕ∞) := by
  calc G.edist u v ≤ (p.length : ℕ∞) := SimpleGraph.edist_le p
    _ ≤ (k : ℕ∞) := by exact_mod_cast hk

/-! ## Complete graphs `K1 = ⊤` on `Fin 1`, `K2` on `Fin 2`, ... -/

example : ProofGen.Conjecture84.radius (⊤ : SimpleGraph (Fin 1)) = 0 := by
  unfold ProofGen.Conjecture84.radius
  simp [eccentricity_top_subsingleton]

example : ProofGen.Conjecture84.radius (⊤ : SimpleGraph (Fin 2)) = 1 := radius_top_of_nontrivial
example : ProofGen.Conjecture84.radius (⊤ : SimpleGraph (Fin 3)) = 1 := radius_top_of_nontrivial
example : ProofGen.Conjecture84.radius (⊤ : SimpleGraph (Fin 4)) = 1 := radius_top_of_nontrivial

example : ProofGen.Conjecture84.eccentricity (⊤ : SimpleGraph (Fin 1)) 0 = 0 := eccentricity_top_subsingleton 0
example : ProofGen.Conjecture84.eccentricity (⊤ : SimpleGraph (Fin 4)) 2 = 1 := eccentricity_top_of_nontrivial 2

example : (⊤ : SimpleGraph (Fin 4)).minDegree = 3 := by simp
example : (pathGraph 4).minDegree = 1 := by decide

/-! ## Largest induced tree -/

lemma largestInducedTreeSize_le_card (G : SimpleGraph α) :
    ProofGen.Conjecture84.largestInducedTreeSize G ≤ Fintype.card α := by
  rw [ProofGen.Conjecture84.largestInducedTreeSize_def]
  by_cases h : (ProofGen.Conjecture84.inducedTreeSizes G).Nonempty
  · exact csSup_le h (by rintro k ⟨S, _, rfl⟩; exact Finset.card_le_univ S)
  · rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, csSup_empty]
    exact Nat.zero_le _

lemma le_largestInducedTreeSize_of_isTree {G : SimpleGraph α} (hG : G.IsTree) :
    Fintype.card α ≤ ProofGen.Conjecture84.largestInducedTreeSize G := by
  have h := ProofGen.Conjecture84.le_largestInducedTreeSize G (S := Finset.univ) ?_
  · simpa using h
  · rw [Finset.coe_univ]
    exact (SimpleGraph.induceUnivIso G).isTree_iff.mpr hG

/-- A complete graph has no induced tree on more than two vertices. -/
lemma largestInducedTreeSize_top_le_two (h : 3 ≤ Fintype.card α) :
    ProofGen.Conjecture84.largestInducedTreeSize (⊤ : SimpleGraph α) ≤ 2 := by
  rw [ProofGen.Conjecture84.largestInducedTreeSize_def]
  apply csSup_le
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    refine ⟨1, {v}, ?_, by simp⟩
    rw [Finset.coe_singleton]
    exact SimpleGraph.IsTree.of_subsingleton
  · rintro k ⟨S, hS, rfl⟩
    by_contra hk
    have h3 : 3 ≤ S.card := by
      have := Finset.card_le_univ S
      omega
    haveI : Nontrivial ↥(S : Set α) := by
      rw [← Fintype.one_lt_card_iff_nontrivial]
      have hcard : Fintype.card ↥(S : Set α) = S.card := by simp
      omega
    have hSTree : (⊤ : SimpleGraph ↥(S : Set α)).IsTree := by
      simpa using hS
    have hmin : (⊤ : SimpleGraph ↥(S : Set α)).minDegree = 1 :=
      hSTree.minDegree_eq_one_of_nontrivial
    have hmin2 : (⊤ : SimpleGraph ↥(S : Set α)).minDegree = S.card - 1 := by
      rw [SimpleGraph.minDegree_top]
      simp
    omega

lemma two_le_largestInducedTreeSize_top (h : 2 ≤ Fintype.card α) :
    2 ≤ ProofGen.Conjecture84.largestInducedTreeSize (⊤ : SimpleGraph α) := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  have hT : ((⊤ : SimpleGraph α).induce (({a, b} : Finset α) : Set α)).IsTree := by
    have hset : (({a, b} : Finset α) : Set α) = ({a, b} : Set α) := by simp
    rw [hset]
    exact ProofGen.Conjecture84.induced_pair_isTree (⊤ : SimpleGraph α) (by simpa using hab)
  have h2 := ProofGen.Conjecture84.le_largestInducedTreeSize (⊤ : SimpleGraph α) hT
  rwa [Finset.card_pair hab] at h2

example : ProofGen.Conjecture84.largestInducedTreeSize (⊤ : SimpleGraph (Fin 1)) = 1 := by
  have h1 : 1 ≤ ProofGen.Conjecture84.largestInducedTreeSize (⊤ : SimpleGraph (Fin 1)) := by
    have := le_largestInducedTreeSize_of_isTree (G := (⊤ : SimpleGraph (Fin 1)))
      SimpleGraph.IsTree.of_subsingleton
    simpa using this
  have h2 := largestInducedTreeSize_le_card (⊤ : SimpleGraph (Fin 1))
  simpa using le_antisymm h2 h1

example : ProofGen.Conjecture84.largestInducedTreeSize (⊤ : SimpleGraph (Fin 2)) = 2 := by
  have htree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    rw [← SimpleGraph.pathGraph_two_eq_top]
    exact SimpleGraph.isTree_pathGraph_add_one 1
  rw [ProofGen.Conjecture84.largestInducedTreeSize_eq_card_of_isTree htree]
  simp

lemma largestInducedTreeSize_top_fin_three :
    ProofGen.Conjecture84.largestInducedTreeSize (⊤ : SimpleGraph (Fin 3)) = 2 := by
  apply le_antisymm (largestInducedTreeSize_top_le_two (by simp))
  exact two_le_largestInducedTreeSize_top (by simp)

lemma largestInducedTreeSize_top_fin_four :
    ProofGen.Conjecture84.largestInducedTreeSize (⊤ : SimpleGraph (Fin 4)) = 2 := by
  apply le_antisymm (largestInducedTreeSize_top_le_two (by simp))
  exact two_le_largestInducedTreeSize_top (by simp)

lemma isTree_pathGraph_three : (pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph_add_one 2
lemma isTree_pathGraph_four : (pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph_add_one 3

lemma largestInducedTreeSize_pathGraph_three :
    ProofGen.Conjecture84.largestInducedTreeSize (pathGraph 3) = 3 := by
  rw [ProofGen.Conjecture84.largestInducedTreeSize_eq_card_of_isTree isTree_pathGraph_three]
  simp

lemma largestInducedTreeSize_pathGraph_four :
    ProofGen.Conjecture84.largestInducedTreeSize (pathGraph 4) = 4 := by
  rw [ProofGen.Conjecture84.largestInducedTreeSize_eq_card_of_isTree isTree_pathGraph_four]
  simp

/-! ## Paths and cycles: radius / eccentricity -/

lemma eccentricity_pathGraph_three_center :
    ProofGen.Conjecture84.eccentricity (pathGraph 3) 1 = 1 := by
  rw [eccentricity_eq_eccent, SimpleGraph.eccent_eq_one_iff]
  intro v hv
  fin_cases v <;> first | decide | exact absurd rfl hv

lemma eccentricity_pathGraph_three_endpoint :
    ProofGen.Conjecture84.eccentricity (pathGraph 3) 0 = 2 := by
  rw [eccentricity_eq_eccent]
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    fin_cases v
    · simp
    · exact edist_le_of_walk (SimpleGraph.Walk.cons (by decide : (pathGraph 3).Adj 0 1) SimpleGraph.Walk.nil) (by decide)
    · exact edist_le_of_walk (SimpleGraph.Walk.cons (by decide : (pathGraph 3).Adj 0 1)
        (SimpleGraph.Walk.cons (by decide : (pathGraph 3).Adj 1 2) SimpleGraph.Walk.nil)) (by decide)
  · have h02 : (pathGraph 3).edist 0 2 = 2 := by
      rw [SimpleGraph.edist_eq_two_iff]
      refine ⟨by decide, by decide, ?_⟩
      exact ⟨1, by simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.pathGraph_adj]⟩
    calc (2 : ℕ∞) = (pathGraph 3).edist 0 2 := h02.symm
      _ ≤ (pathGraph 3).eccent 0 := SimpleGraph.edist_le_eccent

lemma radius_pathGraph_three : ProofGen.Conjecture84.radius (pathGraph 3) = 1 := by
  apply eq_one_of_le_one_of_ne_zero
  · calc ProofGen.Conjecture84.radius (pathGraph 3)
        ≤ ProofGen.Conjecture84.eccentricity (pathGraph 3) 1 := Finset.inf_le (Finset.mem_univ 1)
      _ = 1 := eccentricity_pathGraph_three_center
  · exact radius_ne_zero_of_nontrivial _

lemma eccentricity_pathGraph_four_center :
    ProofGen.Conjecture84.eccentricity (pathGraph 4) 1 = 2 := by
  rw [eccentricity_eq_eccent]
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    fin_cases v
    · exact edist_le_of_walk (SimpleGraph.Walk.cons (by decide : (pathGraph 4).Adj 1 0) SimpleGraph.Walk.nil) (by decide)
    · simp
    · exact edist_le_of_walk (SimpleGraph.Walk.cons (by decide : (pathGraph 4).Adj 1 2) SimpleGraph.Walk.nil) (by decide)
    · exact edist_le_of_walk (SimpleGraph.Walk.cons (by decide : (pathGraph 4).Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : (pathGraph 4).Adj 2 3) SimpleGraph.Walk.nil)) (by decide)
  · have h13 : (pathGraph 4).edist 1 3 = 2 := by
      rw [SimpleGraph.edist_eq_two_iff]
      refine ⟨by decide, by decide, ?_⟩
      exact ⟨2, by simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.pathGraph_adj]⟩
    calc (2 : ℕ∞) = (pathGraph 4).edist 1 3 := h13.symm
      _ ≤ (pathGraph 4).eccent 1 := SimpleGraph.edist_le_eccent

lemma radius_pathGraph_four : ProofGen.Conjecture84.radius (pathGraph 4) = 2 := by
  apply eq_two_of_le_two_of_ne_zero_of_ne_one
  · calc ProofGen.Conjecture84.radius (pathGraph 4)
        ≤ ProofGen.Conjecture84.eccentricity (pathGraph 4) 1 := Finset.inf_le (Finset.mem_univ 1)
      _ = 2 := eccentricity_pathGraph_four_center
  · exact radius_ne_zero_of_nontrivial _
  · apply radius_ne_one_of_no_universal
    decide

lemma eccentricity_cycleGraph_four_zero :
    ProofGen.Conjecture84.eccentricity (cycleGraph 4) 0 = 2 := by
  rw [eccentricity_eq_eccent]
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    fin_cases v
    · simp
    · exact edist_le_of_walk (SimpleGraph.Walk.cons (by decide : (cycleGraph 4).Adj 0 1) SimpleGraph.Walk.nil) (by decide)
    · exact edist_le_of_walk (SimpleGraph.Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
        (SimpleGraph.Walk.cons (by decide : (cycleGraph 4).Adj 1 2) SimpleGraph.Walk.nil)) (by decide)
    · exact edist_le_of_walk (SimpleGraph.Walk.cons (by decide : (cycleGraph 4).Adj 0 3) SimpleGraph.Walk.nil) (by decide)
  · have h02 : (cycleGraph 4).edist 0 2 = 2 := by
      rw [SimpleGraph.edist_eq_two_iff]
      refine ⟨by decide, by decide, ?_⟩
      exact ⟨1, by simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.cycleGraph_adj']⟩
    calc (2 : ℕ∞) = (cycleGraph 4).edist 0 2 := h02.symm
      _ ≤ (cycleGraph 4).eccent 0 := SimpleGraph.edist_le_eccent

lemma radius_cycleGraph_four : ProofGen.Conjecture84.radius (cycleGraph 4) = 2 := by
  apply eq_two_of_le_two_of_ne_zero_of_ne_one
  · calc ProofGen.Conjecture84.radius (cycleGraph 4)
        ≤ ProofGen.Conjecture84.eccentricity (cycleGraph 4) 0 := Finset.inf_le (Finset.mem_univ 0)
      _ = 2 := eccentricity_cycleGraph_four_zero
  · exact radius_ne_zero_of_nontrivial _
  · apply radius_ne_one_of_no_universal
    decide

/-! ## `C4`: the largest induced tree has `3` vertices -/

lemma largestInducedTreeSize_cycleGraph_four :
    ProofGen.Conjecture84.largestInducedTreeSize (cycleGraph 4) = 3 := by
  apply le_antisymm
  · rw [ProofGen.Conjecture84.largestInducedTreeSize_def]
    apply csSup_le
    · refine ⟨1, {0}, ?_, by simp⟩
      rw [Finset.coe_singleton]
      exact SimpleGraph.IsTree.of_subsingleton
    · rintro k ⟨S, hS, rfl⟩
      by_contra hk
      have h4 : S.card = 4 := by
        have := Finset.card_le_univ S
        simp at this ⊢
        omega
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h4)
      have hcoe : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) = Set.univ := by simp
      have hS' : (cycleGraph 4).induce (Set.univ : Set (Fin 4)) |>.IsTree := by
        rw [hS_univ, hcoe] at hS
        exact hS
      have htree : (cycleGraph 4).IsTree :=
        (SimpleGraph.induceUnivIso (cycleGraph 4)).isTree_iff.mp hS'
      exact htree.isAcyclic (SimpleGraph.cycleGraph.cycle 1) SimpleGraph.cycleGraph.isCycle_cycle
  · have h := ProofGen.Conjecture84.rad_add_one_le_largestInducedTreeSize (cycleGraph 4)
      (SimpleGraph.connected_cycleGraph_add_one (n := 3))
    rw [radius_cycleGraph_four] at h
    norm_num at h
    exact h

/-! ## Vertex connectivity -/

/-- Induced subgraph of a complete graph is complete. -/
lemma induce_top_eq_top (s : Set α) : (⊤ : SimpleGraph α).induce s = ⊤ := by
  ext a b
  simp

lemma vertexConnectivity_eq_of_connected {G : SimpleGraph α} (hconn : G.Connected) {c : ℕ}
    (hmem : c ∈ {k : ℕ | ∃ S : Finset α, S.card = k ∧
      (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)})
    (hmin : ∀ k, k ∈ {k : ℕ | ∃ S : Finset α, S.card = k ∧
      (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)} → c ≤ k) :
    ProofGen.Conjecture199.vertexConnectivity G = c := by
  unfold ProofGen.Conjecture199.vertexConnectivity
  rw [ite_eq_left hconn]
  exact le_antisymm (csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ hmem)
    (le_csInf ⟨c, hmem⟩ hmin)

lemma vertexConnectivity_top (n : ℕ) :
    ProofGen.Conjecture199.vertexConnectivity (⊤ : SimpleGraph (Fin n)) = n - 1 := by
  cases n with
  | zero =>
    unfold ProofGen.Conjecture199.vertexConnectivity
    rw [ite_eq_right ?_]
    intro h
    exact (not_nonempty_iff.mpr inferInstance) h.nonempty
  | succ n =>
    have hconn : (⊤ : SimpleGraph (Fin (n + 1))).Connected := SimpleGraph.connected_top
    have hmem : n ∈ {k : ℕ | ∃ S : Finset (Fin (n + 1)), S.card = k ∧
        (¬ ((⊤ : SimpleGraph (Fin (n + 1))).induce (S : Set (Fin (n + 1)))ᶜ).Connected ∨
          S.card = Fintype.card (Fin (n + 1)) - 1)} := by
      refine ⟨Finset.univ.erase ⟨0, Nat.succ_pos n⟩, ?_, Or.inr ?_⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp
      · simp
    have hmin : ∀ k, k ∈ {k : ℕ | ∃ S : Finset (Fin (n + 1)), S.card = k ∧
        (¬ ((⊤ : SimpleGraph (Fin (n + 1))).induce (S : Set (Fin (n + 1)))ᶜ).Connected ∨
          S.card = Fintype.card (Fin (n + 1)) - 1)} → n ≤ k := by
      rintro k hk
      obtain ⟨S, hScard, hor⟩ := hk
      rcases hor with hbad | hlast
      · by_contra hk
        have hk' : k < n := by omega
        have hlt : S.card < (Finset.univ : Finset (Fin (n + 1))).card := by
          simp
          omega
        obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        haveI : Nonempty ↥((S : Set (Fin (n + 1)))ᶜ) := ⟨⟨x, by simpa using hx⟩⟩
        exact hbad (by rw [induce_top_eq_top]; exact SimpleGraph.connected_top)
      · have : S.card = n := by simpa using hlast
        omega
    exact vertexConnectivity_eq_of_connected hconn hmem hmin

example : ProofGen.Conjecture199.vertexConnectivity (⊤ : SimpleGraph (Fin 1)) = 0 := by
  simpa using vertexConnectivity_top 1
example : ProofGen.Conjecture199.vertexConnectivity (⊤ : SimpleGraph (Fin 2)) = 1 := by
  simpa using vertexConnectivity_top 2
example : ProofGen.Conjecture199.vertexConnectivity (⊤ : SimpleGraph (Fin 3)) = 2 := by
  simpa using vertexConnectivity_top 3
example : ProofGen.Conjecture199.vertexConnectivity (⊤ : SimpleGraph (Fin 4)) = 3 := by
  simpa using vertexConnectivity_top 4

lemma not_connected_of_isolated {β : Type*} {G : SimpleGraph β} {a b : β}
    (hab : a ≠ b) (ha : ∀ x, ¬ G.Adj a x) : ¬ G.Connected := by
  intro h
  obtain ⟨p⟩ := h a b
  cases p with
  | nil => exact hab rfl
  | cons hadj _ => exact ha _ hadj

lemma connected_of_reachable_root {β : Type*} [Fintype β] {G : SimpleGraph β} (r : β)
    (h : ∀ v, G.Reachable r v) : G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨r, h⟩

lemma vertexConnectivity_pathGraph_three :
    ProofGen.Conjecture199.vertexConnectivity (pathGraph 3) = 1 := by
  have hconn : (pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  apply vertexConnectivity_eq_of_connected hconn
  · refine ⟨{1}, rfl, Or.inl ?_⟩
    have hbot : (pathGraph 3).induce (({1} : Finset (Fin 3)) : Set (Fin 3))ᶜ = ⊥ := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj]
    rw [hbot]
    haveI : Nontrivial ↥((({1} : Finset (Fin 3)) : Set (Fin 3))ᶜ) :=
      ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩⟩
    exact SimpleGraph.not_connected_bot
  · intro k hk
    obtain ⟨S, hScard, hor⟩ := hk
    rcases hor with hbad | hlast
    · have hk0 : k ≠ 0 := by
        intro h0
        apply hbad
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (hScard.trans h0)
        have hcomp : (S : Set (Fin 3))ᶜ = Set.univ := by simp [hS0]
        rw [hcomp]
        exact (SimpleGraph.induceUnivIso (pathGraph 3)).connected_iff.mpr hconn
      omega
    · have h2 : k = 2 := by
        rw [← hScard]
        simpa using hlast
      omega

lemma vertexConnectivity_pathGraph_four :
    ProofGen.Conjecture199.vertexConnectivity (pathGraph 4) = 1 := by
  have hconn : (pathGraph 4).Connected := SimpleGraph.connected_pathGraph_add_one 3
  apply vertexConnectivity_eq_of_connected hconn
  · refine ⟨{1}, rfl, Or.inl ?_⟩
    let a : ↥(({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ := ⟨0, by decide⟩
    let b : ↥(({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ := ⟨2, by decide⟩
    apply not_connected_of_isolated (a := a) (b := b) (by decide)
    intro x hx
    have hx' : (pathGraph 4).Adj 0 x.1 := hx
    have hx1 : x.1 ≠ 1 := by simpa using x.2
    simp [SimpleGraph.pathGraph_adj] at hx'
    exact hx1 (Fin.ext hx'.symm)
  · intro k hk
    obtain ⟨S, hScard, hor⟩ := hk
    rcases hor with hbad | hlast
    · have hk0 : k ≠ 0 := by
        intro h0
        apply hbad
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (hScard.trans h0)
        have hcomp : (S : Set (Fin 4))ᶜ = Set.univ := by simp [hS0]
        rw [hcomp]
        exact (SimpleGraph.induceUnivIso (pathGraph 4)).connected_iff.mpr hconn
      omega
    · have h3 : k = 3 := by
        rw [← hScard]
        simpa using hlast
      omega

lemma cycleGraph_four_remove_vertex_connected (v : Fin 4) :
    ((cycleGraph 4).induce (({v} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Connected := by
  fin_cases v
  · apply connected_of_reachable_root (r := ⟨1, by decide⟩)
    intro w
    fin_cases w
    · exact Reachable.refl _
    · exact (by decide : ((cycleGraph 4).induce (({0} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
        ⟨1, by decide⟩ ⟨2, by decide⟩).reachable
    · exact (by decide : ((cycleGraph 4).induce (({0} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
        ⟨1, by decide⟩ ⟨2, by decide⟩).reachable |>.trans
        (by decide : ((cycleGraph 4).induce (({0} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
          ⟨2, by decide⟩ ⟨3, by decide⟩).reachable
  · apply connected_of_reachable_root (r := ⟨2, by decide⟩)
    intro w
    fin_cases w
    · exact (by decide : ((cycleGraph 4).induce (({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
        ⟨2, by decide⟩ ⟨3, by decide⟩).reachable |>.trans
        (by decide : ((cycleGraph 4).induce (({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
          ⟨3, by decide⟩ ⟨0, by decide⟩).reachable
    · exact Reachable.refl _
    · exact (by decide : ((cycleGraph 4).induce (({1} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
        ⟨2, by decide⟩ ⟨3, by decide⟩).reachable
  · apply connected_of_reachable_root (r := ⟨1, by decide⟩)
    intro w
    fin_cases w
    · exact (by decide : ((cycleGraph 4).induce (({2} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
        ⟨1, by decide⟩ ⟨0, by decide⟩).reachable
    · exact Reachable.refl _
    · exact (by decide : ((cycleGraph 4).induce (({2} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
        ⟨1, by decide⟩ ⟨0, by decide⟩).reachable |>.trans
        (by decide : ((cycleGraph 4).induce (({2} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
          ⟨0, by decide⟩ ⟨3, by decide⟩).reachable
  · apply connected_of_reachable_root (r := ⟨0, by decide⟩)
    intro w
    fin_cases w
    · exact Reachable.refl _
    · exact (by decide : ((cycleGraph 4).induce (({3} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
        ⟨0, by decide⟩ ⟨1, by decide⟩).reachable
    · exact (by decide : ((cycleGraph 4).induce (({3} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
        ⟨0, by decide⟩ ⟨1, by decide⟩).reachable |>.trans
        (by decide : ((cycleGraph 4).induce (({3} : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
          ⟨1, by decide⟩ ⟨2, by decide⟩).reachable

lemma vertexConnectivity_cycleGraph_four :
    ProofGen.Conjecture199.vertexConnectivity (cycleGraph 4) = 2 := by
  have hconn : (cycleGraph 4).Connected := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  apply vertexConnectivity_eq_of_connected hconn
  · refine ⟨{0, 2}, rfl, Or.inl ?_⟩
    have hbot : (cycleGraph 4).induce (({0, 2} : Finset (Fin 4)) : Set (Fin 4))ᶜ = ⊥ := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [SimpleGraph.cycleGraph_adj']
    rw [hbot]
    haveI : Nontrivial ↥((({0, 2} : Finset (Fin 4)) : Set (Fin 4))ᶜ) :=
      ⟨⟨⟨1, by decide⟩, ⟨3, by decide⟩, by decide⟩⟩
    exact SimpleGraph.not_connected_bot
  · intro k hk
    obtain ⟨S, hScard, hor⟩ := hk
    rcases hor with hbad | hlast
    · by_contra hk
      have hk2 : k ≤ 1 := by omega
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with h0 | h1
      · apply hbad
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (hScard.trans h0)
        have hcomp : (S : Set (Fin 4))ᶜ = Set.univ := by simp [hS0]
        rw [hcomp]
        exact (SimpleGraph.induceUnivIso (cycleGraph 4)).connected_iff.mpr hconn
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hScard.trans h1)
        rw [hv] at hbad
        exact hbad (cycleGraph_four_remove_vertex_connected v)
    · have h3 : k = 3 := by
        rw [← hScard]
        simpa using hlast
      omega

/-! ## Applying the verified theorems on concrete witnesses -/

/-- `K4` lies in the `δ ≥ 2` regime of `conjecture84_verified_regimes`. -/
theorem application_k4_verified_regimes :
    2 * ((ProofGen.Conjecture84.radius (⊤ : SimpleGraph (Fin 4))).toNat : ℝ) /
      ((⊤ : SimpleGraph (Fin 4)).minDegree : ℝ) ≤
      (ProofGen.Conjecture84.largestInducedTreeSize (⊤ : SimpleGraph (Fin 4)) : ℝ) :=
  ProofGen.Conjecture84.conjecture84_verified_regimes (⊤ : SimpleGraph (Fin 4))
    SimpleGraph.connected_top (by simp) (Or.inl (by simp))

/-- `P4` has `δ = 1`, `rad = 2`, so `conjecture84_rad2_minDeg1` applies. -/
theorem application_p4_rad2_minDeg1 :
    2 * ((ProofGen.Conjecture84.radius (pathGraph 4)).toNat : ℝ) /
      ((pathGraph 4).minDegree : ℝ) ≤
      (ProofGen.Conjecture84.largestInducedTreeSize (pathGraph 4) : ℝ) := by
  apply ProofGen.Conjecture84.conjecture84_rad2_minDeg1
  · exact SimpleGraph.connected_pathGraph_add_one 3
  · decide
  · rw [radius_pathGraph_four]; rfl

/-- `K3` has `tree = 2 ≤ 3`, so `conjecture199_of_tree_le_three` applies. -/
theorem application_k3_conj199_tree_le_three :
    ∃ a b : Fin 3, ∃ p : (⊤ : SimpleGraph (Fin 3)).Walk a b, p.IsHamiltonian := by
  apply ProofGen.Conjecture199.conjecture199_of_tree_le_three
  · exact SimpleGraph.connected_top
  · rw [largestInducedTreeSize_top_fin_three]
    norm_num

/-- `P3` has `κ = 1` and `tree - 2 = 1 ≤ κ`, so `conjecture199_of_kappa_le_one` applies. -/
theorem application_p3_conj199_kappa_le_one :
    ∃ a b : Fin 3, ∃ p : (pathGraph 3).Walk a b, p.IsHamiltonian := by
  apply ProofGen.Conjecture199.conjecture199_of_kappa_le_one
  · exact SimpleGraph.connected_pathGraph_add_one 2
  · exact le_of_eq vertexConnectivity_pathGraph_three
  · simp [largestInducedTreeSize_pathGraph_three, vertexConnectivity_pathGraph_three]

/-! ## Erdős–Saks–Sós tree bound on `C4` and `P4` -/

/-- `C4` has radius `2`, so the ESS bound gives an induced tree on `3` vertices. -/
example : (2 * (2 : ℕ∞) - 1) ≤
    ProofGen.Conjecture84.largestInducedTreeSize (cycleGraph 4) := by
  simpa [radius_cycleGraph_four] using
    ProofGen.Conjecture84.two_mul_rad_sub_one_le_largestInducedTreeSize (cycleGraph 4)
      (SimpleGraph.connected_cycleGraph_add_one (n := 3))

/-- `P4` has radius `2`, so the ESS bound gives an induced tree on `3` vertices. -/
example : (2 * (2 : ℕ∞) - 1) ≤
    ProofGen.Conjecture84.largestInducedTreeSize (pathGraph 4) := by
  simpa [radius_pathGraph_four] using
    ProofGen.Conjecture84.two_mul_rad_sub_one_le_largestInducedTreeSize (pathGraph 4)
      (SimpleGraph.connected_pathGraph_add_one 3)

/-! ## Unconditional Conjecture 84 and the cut-vertex theorem -/

/-- In `P4`, vertex `1` is a cut vertex: `0` and `2` lie in different components
of `P4.induce {1}ᶜ` (`0` is isolated there). -/
lemma not_connected_pathGraph_four_induce_compl_one :
    ¬ ((pathGraph 4).induce (({1} : Set (Fin 4))ᶜ)).Connected := by
  let a : ↥(({1} : Set (Fin 4))ᶜ) := ⟨0, by simp⟩
  let b : ↥(({1} : Set (Fin 4))ᶜ) := ⟨2, by simp⟩
  apply not_connected_of_isolated (a := a) (b := b) (by decide)
  intro x hx
  have hx' : (pathGraph 4).Adj 0 x.1 := hx
  have hx1 : x.1 ≠ 1 := by
    have h := x.2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at h
    exact h
  simp [SimpleGraph.pathGraph_adj] at hx'
  exact hx1 (Fin.ext hx'.symm)

/-- Gebendorfer's cut-vertex theorem applies to `P4` at the cut vertex `1`:
`2 * rad(P4) = 4 ≤ tree(P4) = 4`. -/
theorem application_p4_cut_vertex :
    2 * (ProofGen.Conjecture84.radius (pathGraph 4)).toNat ≤
      ProofGen.Conjecture84.largestInducedTreeSize (pathGraph 4) :=
  ProofGen.Conjecture84.two_mul_rad_le_largestInducedTreeSize_of_cut_vertex (pathGraph 4)
    (SimpleGraph.connected_pathGraph_add_one 3)
    ⟨1, not_connected_pathGraph_four_induce_compl_one⟩

/-- The unconditional theorem `conjecture84` applies to `P4`. -/
example : 2 * ((ProofGen.Conjecture84.radius (pathGraph 4)).toNat : ℝ) /
    ((pathGraph 4).minDegree : ℝ) ≤
    (ProofGen.Conjecture84.largestInducedTreeSize (pathGraph 4) : ℝ) :=
  ProofGen.Conjecture84.conjecture84 (pathGraph 4)
    (SimpleGraph.connected_pathGraph_add_one 3) (by decide)

/-- The unconditional theorem `conjecture84` applies to `K4`. -/
example : 2 * ((ProofGen.Conjecture84.radius (⊤ : SimpleGraph (Fin 4))).toNat : ℝ) /
    ((⊤ : SimpleGraph (Fin 4)).minDegree : ℝ) ≤
    (ProofGen.Conjecture84.largestInducedTreeSize (⊤ : SimpleGraph (Fin 4)) : ℝ) :=
  ProofGen.Conjecture84.conjecture84 (⊤ : SimpleGraph (Fin 4))
    SimpleGraph.connected_top (by simp)

/-! ## `vertexConnectivity` agrees with the upstream definition -/

/-- `K1`. -/
example : ProofGen.Conjecture199.vertexConnectivity (⊤ : SimpleGraph (Fin 1)) =
    ProofGen.Conjecture199.upstreamVertexConnectivity (⊤ : SimpleGraph (Fin 1)) :=
  ProofGen.Conjecture199.vertexConnectivity_eq_upstream (⊤ : SimpleGraph (Fin 1))

example : ProofGen.Conjecture199.upstreamVertexConnectivity (⊤ : SimpleGraph (Fin 1)) = 0 := by
  rw [← ProofGen.Conjecture199.vertexConnectivity_eq_upstream]
  simpa using vertexConnectivity_top 1

/-- `K4`. -/
example : ProofGen.Conjecture199.vertexConnectivity (⊤ : SimpleGraph (Fin 4)) =
    ProofGen.Conjecture199.upstreamVertexConnectivity (⊤ : SimpleGraph (Fin 4)) :=
  ProofGen.Conjecture199.vertexConnectivity_eq_upstream (⊤ : SimpleGraph (Fin 4))

example : ProofGen.Conjecture199.upstreamVertexConnectivity (⊤ : SimpleGraph (Fin 4)) = 3 := by
  rw [← ProofGen.Conjecture199.vertexConnectivity_eq_upstream]
  simpa using vertexConnectivity_top 4

/-- `C4`. -/
example : ProofGen.Conjecture199.vertexConnectivity (cycleGraph 4) =
    ProofGen.Conjecture199.upstreamVertexConnectivity (cycleGraph 4) :=
  ProofGen.Conjecture199.vertexConnectivity_eq_upstream (cycleGraph 4)

example : ProofGen.Conjecture199.upstreamVertexConnectivity (cycleGraph 4) = 2 := by
  rw [← ProofGen.Conjecture199.vertexConnectivity_eq_upstream]
  exact vertexConnectivity_cycleGraph_four

end SanityTests
