module

public import ProofGen.Conjecture84.Conjecture84Rad3
public import ProofGen.Conjecture84.Conjecture84Trees
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Tactic

/-!
# Written on the Wall II — Conjecture 84, the `rad = 4`, `δ = 1` case

For every finite simple connected graph `G` on a nontrivial vertex type `α` with
`G.minDegree = 1` and `(radius G).toNat = 4`, we want `8 ≤ largestInducedTreeSize G`,
and hence `2 * rad(G) / δ(G) ≤ largestInducedTreeSize G`.

## What is proved in this file

`G.minDegree = 1` gives a leaf `u` whose unique neighbor is `v`.  Write `d = G.diam`.

* **`ecc(v) ≥ 6`** (`eight_le_of_ecc_v_ge_six`): a shortest path `v → w` of length `≥ 6`
  together with the leaf `u` induces a tree on `≥ 6 + 2 = 8` vertices
  (`isTree_insert_leaf`).  This is the "easy" subcase.
* **`d ≠ 4`** (`five_le_diam`): `ecc(u) ≥ ecc(v) + 1 ≥ rad + 1 = 5`, but every
  eccentricity is at most `d`; hence `d ≥ 5`.  In particular a `rad = 4`, `δ = 1`
  graph has diameter `5` or `6` unless it already satisfies the wanted bound through
  its diameter (`d ≥ 7`, see below).
* **`d ≥ 7`** (`eight_le_of_diam_ge_seven`): a diametral path induces a tree on
  `d + 1 ≥ 8` vertices.

The remaining hard cases combine `ecc(v) ∈ {4, 5}` with `d ∈ {5, 6}` (when `d ≥ 7` the
diameter subcase above already applies).  They are now closed in
`Conjecture84Rad4Ecc4.lean` (`ecc(v) = 4`) and `Conjecture84Rad4Ecc5.lean`
(`ecc(v) = 5`), which together complete the `rad = 4`, `δ = 1` case.  This file itself
only proves the reductions above and makes no unproved claim about them.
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

/-! ## The easy subcase `ecc(v) ≥ 6`: `8 ≤ tree(G)` -/

/-- **Case `ecc(v) ≥ 6`.** A leaf `u` (`v` its unique neighbor), if `G.edist v w₀ ≥ 6` for some
`w₀`, gives an `8`-vertex induced tree: a shortest `v→w₀` path (`≥ 7` vertices) plus `u`. -/
lemma eight_le_of_ecc_v_ge_six (G : SimpleGraph α) [Nonempty α] {u v : α}
    (hconn : G.Connected) (huv : G.Adj u v) (huniq : ∀ w, G.Adj u w → w = v)
    (hw : ∃ w₀ : α, 6 ≤ G.edist v w₀) : 8 ≤ largestInducedTreeSize G := by
  classical
  obtain ⟨w₀, hw₀⟩ := hw
  have hreach : G.Reachable v w₀ := hconn v w₀
  have hedist_eq : (G.dist v w₀ : ℕ∞) = G.edist v w₀ := hreach.coe_dist_eq_edist
  have hdist6 : 6 ≤ G.dist v w₀ := by
    have h6 : (6 : ℕ∞) ≤ (G.dist v w₀ : ℕ∞) := hw₀.trans_eq hedist_eq.symm
    exact ENat.natCast_le_natCast.mp h6
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v w₀
  have hp_length : p.length = G.dist v w₀ := hp_len
  have hlen6 : 6 ≤ p.length := by rw [hp_length]; exact hdist6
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
    have h6u : (6 : ℕ∞) ≤ G.edist v u := h ▸ hw₀
    have hle : (6 : ℕ∞) ≤ (G.dist v u : ℕ∞) := h6u.trans_eq he'.symm
    have hle' : 6 ≤ G.dist v u := ENat.natCast_le_natCast.mp hle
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
  have hcard' : 8 ≤ (insert u S : Finset α).card := by
    have hScard : S.card = p.length + 1 := hcardS
    have h6 : 6 ≤ p.length := hlen6
    rw [Finset.card_insert_of_notMem hu_notmem']; omega
  have hle := le_largestInducedTreeSize_aux G hT'
  omega

/-- Pull a witness out of an eccentricity bound: `6 ≤ ecc(v)` gives `w₀` with `6 ≤ edist v w₀`. -/
lemma exists_edist_six_of_ecc_ge_six (G : SimpleGraph α) [Nonempty α] {v : α}
    (hecc : (6 : ℕ∞) ≤ eccentricity G v) : ∃ w₀ : α, 6 ≤ G.edist v w₀ := by
  classical
  have huniv : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  have hecc' : Finset.univ.sup (fun w => G.edist v w) ≥ 6 := hecc
  obtain ⟨z, _, hz⟩ := (Finset.le_sup_iff (a := 6) (by decide)).mp hecc'
  exact ⟨z, hz⟩

/-! ## Diameter lower bound `5 ≤ d` for `rad = 4`, `δ = 1` -/

/-- **`5 ≤ diam(G)`** when `G` is connected with `minDegree = 1` and `radius = 4`.

Indeed let `u` be a leaf with unique neighbour `v`. Since `radius G = 4`, there is `w`
with `4 ≤ dist(v, w)`; `w ≠ u`, and every `u–w` walk is `u–v` followed by a `v–w` walk,
so `dist(u, w) = dist(v, w) + 1 ≥ 5`.  Hence the diameter is at least `5`. -/
lemma five_le_diam (G : SimpleGraph α) [Nontrivial α] [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1) (hrad : (radius G).toNat = 4) :
    5 ≤ G.diam := by
  classical
  haveI : Nonempty α := hconn.nonempty
  obtain ⟨u, hdeg_u⟩ := G.exists_minimal_degree_vertex
  have hu1 : G.degree u = 1 := hdeg_u.symm.trans hmin
  obtain ⟨v, huv, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hu1
  have hrad_ne_top : radius G ≠ ⊤ := radius_ne_top G hconn
  have hrad4 : radius G = 4 := by
    rw [← ENat.natCast_toNat hrad_ne_top, hrad]
    rfl
  have hecc_ge4 : 4 ≤ eccentricity G v := by
    have hle : radius G ≤ eccentricity G v := Finset.inf_le (Finset.mem_univ v)
    rwa [hrad4] at hle
  obtain ⟨w, _, hw⟩ := (Finset.le_sup_iff (a := 4) (by decide)).mp hecc_ge4
  have hwu : w ≠ u := by
    intro h
    rw [h] at hw
    have h1 : G.edist v u = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr huv.symm
    rw [h1] at hw
    exact absurd hw (by decide)
  have hreach : G.Reachable v w := hconn v w
  have hedist_eq : (G.dist v w : ℕ∞) = G.edist v w := hreach.coe_dist_eq_edist
  have hdist4 : 4 ≤ G.dist v w := by
    have h4 : (4 : ℕ∞) ≤ (G.dist v w : ℕ∞) := hw.trans_eq hedist_eq.symm
    exact ENat.natCast_le_natCast.mp h4
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u w
  have hne : u ≠ w := hwu.symm
  have h5 : 5 ≤ G.dist u w := by
    have hnp : ¬ p.Nil := by
      intro h
      exact hne h.eq
    have hstep : G.Adj u (p.getVert 1) := p.adj_snd hnp
    have hvert : p.getVert 1 = v := huniq _ hstep
    have hq : G.dist v w ≤ p.tail.length := by
      rw [← hvert]
      exact SimpleGraph.dist_le p.tail
    have hlen : p.length = p.tail.length + 1 := (p.length_tail_add_one hnp).symm
    have hlen_dist : p.length = G.dist u w := hp_len
    omega
  have hediam : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hle := SimpleGraph.dist_le_diam hediam (u := u) (v := w)
  omega

/-! ## The diameter subcase `d ≥ 7`: `8 ≤ tree(G)` -/

/-- **Case `d ≥ 7`.** A diametral path induces a tree on `d + 1 ≥ 8` vertices. -/
lemma eight_le_of_diam_ge_seven (G : SimpleGraph α) [Nontrivial α] [DecidableRel G.Adj]
    (hconn : G.Connected) (hdiam : 7 ≤ G.diam) : 8 ≤ largestInducedTreeSize G := by
  have h := diam_add_one_le_largestInducedTreeSize G hconn
  omega

/-! ## Real-valued corollaries for the verified regimes -/

/-- Real-valued form of Conjecture 84 in the `rad = 4`, `δ = 1`, `ecc(v) ≥ 6` regime,
where `u` is a leaf with unique neighbor `v`. -/
theorem conjecture84_rad4_minDeg1_of_ecc_ge_six
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1) (hrad : (radius G).toNat = 4)
    {u v : α} (huv : G.Adj u v) (huniq : ∀ w, G.Adj u w → w = v)
    (hecc : (6 : ℕ∞) ≤ eccentricity G v) :
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  classical
  haveI : Nonempty α := hconn.nonempty
  have h8 : 8 ≤ largestInducedTreeSize G :=
    eight_le_of_ecc_v_ge_six G hconn huv huniq (exists_edist_six_of_ecc_ge_six G hecc)
  have h8R : (8 : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by exact_mod_cast h8
  rw [hmin, hrad]
  norm_num
  linarith

/-- Real-valued form of Conjecture 84 in the `rad = 4`, `δ = 1`, `diam ≥ 7` regime. -/
theorem conjecture84_rad4_minDeg1_of_diam_ge_seven
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1) (hrad : (radius G).toNat = 4)
    (hdiam : 7 ≤ G.diam) :
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  have h8 : 8 ≤ largestInducedTreeSize G := eight_le_of_diam_ge_seven G hconn hdiam
  have h8R : (8 : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by exact_mod_cast h8
  rw [hmin, hrad]
  norm_num
  linarith

end ProofGen.Conjecture84
