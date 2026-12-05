module

public import ProofGen.Conjecture84
public import ProofGen.Conjecture84Lemmas
public import ProofGen.Conjecture84Rad2
public import ProofGen.Conjecture84Rad3
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Tactic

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

-- Test chaining: P4 u–v–m–z + a2 + w → {u,v,m,z,a2,w}
example (G : SimpleGraph α) {u v m z a1 a2 w : α}
    (huv : G.Adj u v) (hvm : G.Adj v m) (hmz : G.Adj m z)
    (hma2 : G.Adj m a2) (ha2w : G.Adj a2 w) (hmw : ¬ G.Adj m w)
    (hu_ne_v : u ≠ v) (hu_ne_m : u ≠ m) (hu_ne_z : u ≠ z) (hv_ne_m : v ≠ m) (hv_ne_z : v ≠ z) (hm_ne_z : m ≠ z)
    (hu_a : ¬ G.Adj u m) (hu_z : ¬ G.Adj u z) (hv_z : ¬ G.Adj v z)
    -- z no T0 neighbors:
    (hz_u : ¬ G.Adj z u) (hz_v : ¬ G.Adj z v) (hz_a1 : ¬ G.Adj z a1) (hz_a2 : ¬ G.Adj z a2) (hz_w : ¬ G.Adj z w)
    -- a2 facts:
    (ha2_u : ¬ G.Adj a2 u) (ha2_v : ¬ G.Adj a2 v) (ha2_z : ¬ G.Adj a2 z) (ha2_m_ne : a2 ≠ m) (ha2_ne_u : a2 ≠ u) (ha2_ne_v : a2 ≠ v) (ha2_ne_z : a2 ≠ z)
    (ha2_m : G.Adj a2 m)
    -- w facts:
    (hw_u : ¬ G.Adj w u) (hw_v : ¬ G.Adj w v) (hw_m : ¬ G.Adj w m) (hw_z : ¬ G.Adj w z) (hw_a2_ne : w ≠ a2)
    (hw_ne_u : w ≠ u) (hw_ne_v : w ≠ v) (hw_ne_m : w ≠ m) (hw_ne_z : w ≠ z) (hw_a2 : G.Adj w a2)
    (huv_ne_u : u ≠ v) :
    (G.induce (↑({u, v, m, z, a2, w} : Finset α) : Set α)).IsTree := by
  classical
  -- base P4 {u,v,m,z}
  have hP4 : (G.induce (↑({u, v, m, z} : Finset α) : Set α)).IsTree :=
    isTree_induced_P4 G huv hvm hmz huv_ne_u hu_ne_m hu_ne_z hv_ne_m hv_ne_z hm_ne_z hu_a hu_z hv_z
  set S0 : Finset α := {u, v, m, z} with hS0
  have hP4' : (G.induce (↑S0 : Set α)).IsTree := hP4
  -- add a2
  have ha2_notmem : a2 ∉ S0 := by
    simp only [hS0, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ha2_ne_u, ha2_ne_v, ha2_m_ne, ha2_ne_z⟩
  have ha2_mem : m ∈ S0 := by simp [hS0]
  have ha2_uniq : ∀ w_1 ∈ S0, G.Adj a2 w_1 → w_1 = m := by
    intro w_1 hw ha
    simp only [hS0, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact absurd ha ha2_u
    · exact absurd ha ha2_v
    · rfl
    · exact absurd ha ha2_z
  have hT1 : (G.induce (↑(insert a2 S0) : Set α)).IsTree :=
    isTree_insert_leaf G hP4' ha2_notmem ha2_mem ha2_m ha2_uniq
  -- add w
  have hw_notmem : w ∉ insert a2 S0 := by
    simp only [Finset.mem_insert, hS0, Finset.mem_singleton, not_or]
    exact ⟨hw_a2_ne, hw_ne_u, hw_ne_v, hw_ne_m, hw_ne_z⟩
  have hw_mem : a2 ∈ insert a2 S0 := Finset.mem_insert_self _ _
  have hw_adj : G.Adj w a2 := hw_a2
  have hw_uniq : ∀ w_1 ∈ insert a2 S0, G.Adj w w_1 → w_1 = a2 := by
    intro w_1 hw ha
    simp only [Finset.mem_insert, hS0, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd ha hw_u
    · exact absurd ha hw_v
    · exact absurd ha (fun h => hmw h.symm)
    · exact absurd ha hw_z
  have hT2 : (G.induce (↑(insert w (insert a2 S0)) : Set α)).IsTree :=
    isTree_insert_leaf G hT1 hw_notmem hw_mem hw_adj hw_uniq
  have hset : insert w (insert a2 S0) = ({u, v, m, z, a2, w} : Finset α) := by
    ext x; simp only [Finset.mem_insert, hS0, Finset.mem_singleton]; tauto
  rwa [hset] at hT2

-- Lemma: a leaf `u` adjacent only to `v`, `x ≠ v` ⇒ ¬ adj u x
lemma not_adj_leaf (G : SimpleGraph α) {u v x : α}
    (huniq : ∀ w, G.Adj u w → w = v) (hx : x ≠ v) : ¬ G.Adj u x :=
  fun h => hx (huniq x h)

-- Case B: T0 = P5 u–v–a1–a2–w with d(v,w)=3
example (G : SimpleGraph α) [DecidableRel G.Adj] (hconn : G.Connected) {u v w : α}
    (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    (huv_ne : u ≠ v)
    (hvw3 : G.dist v w = 3) :
    ∃ a1 a2 : α, (G.induce (↑({u, v, a1, a2, w} : Finset α) : Set α)).IsTree := by
  classical
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v w
  have hlen : p.length = 3 := by rw [hp_len, hvw3]
  have hchord : p.IsChordless := isChordless_of_length_eq_dist G hp_len
  have hvmem : v ∈ p.support := p.start_mem_support
  have hwmem : w ∈ p.support := p.end_mem_support
  have ha1mem : p.getVert 1 ∈ p.support := p.getVert_mem_support 1
  have ha2mem : p.getVert 2 ∈ p.support := p.getVert_mem_support 2
  set a1 : α := p.getVert 1 with ha1def
  set a2 : α := p.getVert 2 with ha2def
  -- adjacencies
  have hv_a1 : G.Adj v a1 := by
    have := p.adj_getVert_succ (i := 0) (by omega : 0 < p.length)
    rwa [p.getVert_zero] at this
  have ha1_a2 : G.Adj a1 a2 := p.adj_getVert_succ (i := 1) (by omega : 1 < p.length)
  have ha2_w : G.Adj a2 w := by
    have := p.adj_getVert_succ (i := 2) (by omega : 2 < p.length)
    rwa [show p.getVert 3 = w from by rw [← hlen]; exact p.getVert_length] at this
  -- distinctness via injOn
  have hinj : Set.InjOn p.getVert {i | i ≤ p.length} := hp_path.getVert_injOn
  have hv_ne_a1 : v ≠ a1 := by
    intro h; have := hinj (x₁ := 0) (x₂ := 1) (by simp) (by simp [hlen]) (by rw [p.getVert_zero]; exact h); omega
  have hv_ne_a2 : v ≠ a2 := by
    intro h; have := hinj (x₁ := 0) (x₂ := 2) (by simp) (by simp [hlen]) (by rw [p.getVert_zero]; exact h); omega
  have hv_ne_w : v ≠ w := by
    intro h; rw [h, SimpleGraph.dist_self] at hvw3; omega
  have ha1_ne_a2 : a1 ≠ a2 := by
    intro h; have := hinj (x₁ := 1) (x₂ := 2) (by simp [hlen]) (by simp [hlen]) h; omega
  -- non-adjacency for shortest path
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
  -- distinctness from leaf
  have ha2_ne_w : a2 ≠ w := ha2_w.ne
  have hu_a1 : ¬ G.Adj u a1 := not_adj_leaf G huniq hv_ne_a1.symm
  have hu_a2 : ¬ G.Adj u a2 := not_adj_leaf G huniq hv_ne_a2.symm
  have hu_w : ¬ G.Adj u w := not_adj_leaf G huniq hv_ne_w.symm
  have hu_ne_a1 : u ≠ a1 := by
    intro h
    have ha2v : a2 = v := huniq a2 (h ▸ ha1_a2)
    exact hv_ne_a2.symm ha2v
  have hu_ne_a2 : u ≠ a2 := by
    intro h
    exact hv_a2 (h ▸ huv).symm
  have hu_ne_w : u ≠ w := by
    intro h
    exact hv_w (h ▸ huv).symm
  have ha1_ne_w : a1 ≠ w := by
    intro h; exact hv_w (h ▸ hv_a1)
  -- build P5
  refine ⟨a1, a2, ?_⟩
  exact isTree_induced_P5 G huv hv_a1 ha1_a2 ha2_w
    huv_ne hu_ne_a1 hu_ne_a2 hu_ne_w hv_ne_a1 hv_ne_a2 hv_ne_w ha1_ne_a2 ha1_ne_w ha2_ne_w
    hu_a1 hu_a2 hu_w hv_a2 hv_w ha1_w

end ProofGen.Conjecture84
