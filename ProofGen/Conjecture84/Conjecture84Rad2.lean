module

public import ProofGen.Conjecture84.Conjecture84
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Tactic

/-!
# Written on the Wall II — Conjecture 84, the `rad = 2`, `δ = 1` case

For every finite simple connected graph `G` on a nontrivial vertex type `α` with
`G.minDegree = 1` and `(radius G).toNat = 2`, we have `4 ≤ largestInducedTreeSize G`,
and hence `2 * rad(G) / δ(G) ≤ largestInducedTreeSize G` (since then `rad = 2`, `δ = 1`).

## Proof sketch

* `G.minDegree = 1` gives a vertex `u` with `G.degree u = 1`; let `v` be its **unique**
  neighbor (`SimpleGraph.degree_eq_one_iff_existsUnique_adj`).
* `(radius G).toNat = 2` means `radius G = 2`.  Since `radius G = inf_v eccentricity v`
  and `eccentricity G v = sup_w G.edist v w`, `eccentricity G v ≥ 2`, so there is a vertex
  `w₀` with `G.edist v w₀ ≥ 2`.  As `G` is connected, a shortest `v`–`w₀` walk has length
  `G.dist v w₀ ≥ 2`.
* `SimpleGraph.Walk.exists_adj_adj_not_adj_ne` extracts vertices `x`, `w` with
  `G.Adj v x`, `G.Adj x w`, `¬ G.Adj v w`, `v ≠ w`.
* Because `u`'s only neighbor is `v`, `u` is adjacent to nothing in `{v, x, w}` besides `v`;
  hence `{u, v, x, w}` has cardinality `4` and induces the path `P₄` `u–v–x–w`, a tree.
  (`isTree_induced_P4`, proved by exhibiting an explicit isomorphism to `SimpleGraph.pathGraph 4`.)
* `le_largestInducedTreeSize_aux` then gives `4 ≤ largestInducedTreeSize G`.
-/

@[expose] public section

namespace ProofGen.Conjecture84

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## An induced `P₄` is a tree -/

omit [Fintype α] in
/-- The induced subgraph on a 4-element set `{u, v, x, w}` whose only edges are
`u–v`, `v–x`, `x–w` is a tree (it is `P₄`). -/
lemma isTree_induced_P4 (G : SimpleGraph α)
    {u v x w : α}
    (huv : G.Adj u v) (hvx : G.Adj v x) (hxw : G.Adj x w)
    (huv_ne : u ≠ v) (huv_x : u ≠ x) (huv_w : u ≠ w)
    (hvx_ne : v ≠ x) (hvw_ne : v ≠ w) (hxw_ne : x ≠ w)
    (hux : ¬ G.Adj u x) (huw : ¬ G.Adj u w) (hvw : ¬ G.Adj v w) :
    (G.induce (↑({u, v, x, w} : Finset α) : Set α)).IsTree := by
  classical
  set S : Finset α := {u, v, x, w} with hS
  set T : Set α := (↑S : Set α) with hT
  have hu_mem : u ∈ T := by simp [hT, hS]
  have hv_mem : v ∈ T := by simp [hT, hS]
  have hx_mem : x ∈ T := by simp [hT, hS]
  have hw_mem : w ∈ T := by simp [hT, hS]
  have huv_ne' : v ≠ u := huv_ne.symm
  have huv_x' : x ≠ u := huv_x.symm
  have huv_w' : w ≠ u := huv_w.symm
  have hvx_ne' : x ≠ v := hvx_ne.symm
  have hvw_ne' : w ≠ v := hvw_ne.symm
  have hxw_ne' : w ≠ x := hxw_ne.symm
  have hux' : ¬ G.Adj x u := fun h => hux h.symm
  have huw' : ¬ G.Adj w u := fun h => huw h.symm
  have hvw' : ¬ G.Adj w v := fun h => hvw h.symm
  have ha_mem : ∀ a : ↥T, a.1 = u ∨ a.1 = v ∨ a.1 = x ∨ a.1 = w := by
    intro a
    have h := a.2
    simp only [hT, hS, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h
    tauto
  -- explicit equivalence `↥T ≃ Fin 4`, sending `u↦0`, `v↦1`, `x↦2`, `w↦3`
  let e : ↥T ≃ Fin 4 :=
    { toFun := fun a => if a.1 = u then 0 else if a.1 = v then 1 else if a.1 = x then 2 else 3
      invFun := fun i => match i with
        | 0 => ⟨u, hu_mem⟩ | 1 => ⟨v, hv_mem⟩ | 2 => ⟨x, hx_mem⟩ | _ => ⟨w, hw_mem⟩
      left_inv := by
        intro a
        apply Subtype.ext
        rcases ha_mem a with ha | ha | ha | ha <;> simp_all
      right_inv := by
        intro i
        fin_cases i <;> simp_all }
  -- isomorphism with the path graph `P₄`
  have hiso : (G.induce T).Iso (pathGraph 4) :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [induce_adj, pathGraph_adj, e]
        rcases ha_mem a with ha | ha | ha | ha <;> rcases ha_mem b with hb | hb | hb | hb <;>
          simp_all [huv.symm, hvx.symm, hxw.symm] }
  exact (SimpleGraph.Iso.isTree_iff hiso).mpr (SimpleGraph.isTree_pathGraph_add_one 3)

/-! ## Any induced tree gives a lower bound on `largestInducedTreeSize` -/

omit [DecidableEq α] in
/-- `largestInducedTreeSize` is `sSup` of the set of induced-tree sizes, which is bounded above. -/
lemma le_largestInducedTreeSize_aux (G : SimpleGraph α) {S : Finset α}
    (hS : (G.induce (S : Set α)).IsTree) : S.card ≤ largestInducedTreeSize G := by
  classical

  have hbdd : BddAbove {k : ℕ | ∃ S : Finset α, (G.induce (S : Set α)).IsTree ∧ S.card = k} := by
    refine ⟨Fintype.card α, ?_⟩
    rintro k ⟨S, _, rfl⟩
    exact Finset.card_le_univ S
  rw [largestInducedTreeSize]
  exact le_csSup hbdd ⟨S, hS, rfl⟩

/-! ## Cardinality `4` -/

omit [Fintype α] in
/-- Four distinct elements form a `4`-element `Finset`. -/
lemma card_quad {u v x w : α}
    (huv : u ≠ v) (hux : u ≠ x) (huw : u ≠ w)
    (hvx : v ≠ x) (hvw : v ≠ w) (hxw : x ≠ w) :
    ({u, v, x, w} : Finset α).card = 4 := by
  classical
  have h1 : u ∉ insert v (insert x ({w} : Finset α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto
  have h2 : v ∉ insert x ({w} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; tauto
  have h3 : x ∉ ({w} : Finset α) := by simp only [Finset.mem_singleton]; exact hxw
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-! ## A shortest-path `P₄` prefix -/

omit [Fintype α] [DecidableEq α] in
/-- Variant of `SimpleGraph.Walk.exists_adj_adj_not_adj_ne` whose conclusion keeps the
starting vertex `v` explicit: for a shortest `v`–`w` walk of length `≥ 2`, there are vertices
`a`, `b` with `G.Adj v a`, `G.Adj a b`, `¬ G.Adj v b`, `v ≠ b`. -/
lemma exists_adj_adj_not_adj_ne' {G : SimpleGraph α} {v w : α}
    {p : G.Walk v w} (hp : p.length = G.dist v w)
    (hl : 1 < G.dist v w) : ∃ a b : α, G.Adj v a ∧ G.Adj a b ∧ ¬ G.Adj v b ∧ v ≠ b := by
  classical
  use p.getVert 1, p.getVert 2
  have hnp : ¬ p.Nil := by grind [SimpleGraph.Walk.Nil.length_eq_zero]
  have hp_len : p.tail.length + 1 = p.length := p.length_tail_add_one hnp
  have h1l : 1 < p.length := hp.symm ▸ hl
  have hpt : ¬ p.tail.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hlen : p.tail.tail.length + 1 = p.tail.length := p.tail.length_tail_add_one hpt
  have h1 : p.tail.tail.length < p.tail.length := by omega
  have h2 : p.tail.length < p.length := by omega
  by_cases hv : v = p.getVert 2
  · have : G.dist v w ≤ p.tail.tail.length := by
      simpa [hv, p.getVert_tail] using SimpleGraph.dist_le p.tail.tail
    omega
  by_cases hadj : G.Adj v (p.getVert 2)
  · have : G.dist v w ≤ p.tail.tail.length + 1 :=
      SimpleGraph.dist_le <| p.tail.tail.cons <| p.getVert_tail ▸ hadj
    omega
  exact ⟨p.adj_snd hnp, p.adj_getVert_succ (hp ▸ hl), hadj, hv⟩

/-! ## Main theorem -/

/-- **WOWII Conjecture 84, case `rad = 2`, `δ = 1`.**
For any finite simple connected graph `G` on a nontrivial vertex type `α` with
`G.minDegree = 1` and `(radius G).toNat = 2`, `4 ≤ largestInducedTreeSize G`. -/
theorem conjecture84_rad2_minDeg1_four_le_largestInducedTreeSize
    [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1) (hrad : (radius G).toNat = 2) :
    4 ≤ largestInducedTreeSize G := by
  classical
  /- **A leaf `u` with unique neighbor `v`.** -/
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  have hu1 : G.degree u = 1 := by rw [← hu]; exact hmin
  obtain ⟨v, huv, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hu1
  /- **`radius G = 2`.** -/
  have hrad2 : radius G = 2 := (ENat.toNat_eq_iff_eq_natCast _ _).mp hrad
  /- **`eccentricity G v ≥ 2`.** -/
  have hecc : eccentricity G v ≥ 2 := by
    have hle : radius G ≤ eccentricity G v := Finset.inf_le (Finset.mem_univ v)
    rw [hrad2] at hle; exact hle
  have hecc2 : Finset.univ.sup (fun w => G.edist v w) ≥ 2 := hecc
  /- **Some `w₀` has `G.edist v w₀ ≥ 2`.** -/
  obtain ⟨w₀, _, hw₀⟩ := (Finset.le_sup_iff (a := 2) (by decide)).mp hecc2
  have hreach : G.Reachable v w₀ := hconn v w₀
  have hedist_eq : (G.dist v w₀ : ℕ∞) = G.edist v w₀ := hreach.coe_dist_eq_edist
  have hdist2 : 2 ≤ G.dist v w₀ := by
    have h2 : (2 : ℕ∞) ≤ (G.dist v w₀ : ℕ∞) := hw₀.trans_eq hedist_eq.symm
    exact ENat.natCast_le_natCast.mp h2
  /- **A shortest path `v → x → w → …`, giving `v–x–w` not `v–w`.** -/
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w₀
  obtain ⟨x, w, hvx, hxw, hvw, hvwne⟩ :=
    exists_adj_adj_not_adj_ne' hp (by omega : 1 < G.dist v w₀)
  /- **`u`'s only neighbor is `v`, so `u ∉ {v, x, w}` and `u` is adjacent only to `v`.** -/
  have huv_w : u ≠ w := fun h => hvw (h ▸ huv.symm)
  have huv_x : u ≠ x := fun hu_x => hvwne.symm (huniq w (hu_x.symm ▸ hxw))
  have hux : ¬ G.Adj u x := fun h => hvx.ne (huniq x h).symm
  have huw : ¬ G.Adj u w := fun h => hvwne.symm (huniq w h)
  have huv_ne : u ≠ v := huv.ne
  have hvx_ne : v ≠ x := hvx.ne
  have hvw_ne : v ≠ w := hvwne
  have hxw_ne : x ≠ w := hxw.ne
  /- **`{u, v, x, w}` induces `P₄`, a tree on `4` vertices.** -/
  have hS : (G.induce (↑({u, v, x, w} : Finset α) : Set α)).IsTree :=
    isTree_induced_P4 G huv hvx hxw huv_ne huv_x huv_w hvx_ne hvw_ne hxw_ne hux huw hvw
  have hcard : ({u, v, x, w} : Finset α).card = 4 :=
    card_quad huv_ne huv_x huv_w hvx_ne hvw_ne hxw_ne
  have h4 := le_largestInducedTreeSize_aux G hS
  rwa [hcard] at h4

/-- **WOWII Conjecture 84, case `rad = 2`, `δ = 1`, real form.**
`2 * rad(G) / δ(G) ≤ tree(G)`. -/
theorem conjecture84_rad2_minDeg1
    [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1) (hrad : (radius G).toNat = 2) :
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  have h4 : 4 ≤ largestInducedTreeSize G :=
    conjecture84_rad2_minDeg1_four_le_largestInducedTreeSize G hconn hmin hrad
  have h4R : (4 : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by exact_mod_cast h4
  -- `rad = 2`, `δ = 1`  ⇒  `2 * rad / δ = 4`
  have hradR : ((radius G).toNat : ℝ) = 2 := by exact_mod_cast hrad
  have hminR : (G.minDegree : ℝ) = 1 := by exact_mod_cast hmin
  rw [hradR, hminR]
  norm_num
  nlinarith [h4R]

end ProofGen.Conjecture84
