module

public import ProofGen.Conjecture84.Conjecture84Trees
public import ProofGen.Conjecture84.Conjecture84Rad3

/-!
# Written on the Wall II — Conjecture 84, general radius bounds

This file proves two further ingredients for WOWII Conjecture 84:

1. `two_mul_rad_le_tree_of_leaf_ecc`: if `G` is connected, `u` is a leaf with unique
   neighbour `v`, and `2 * rad(G) - 2 ≤ ecc(v)`, then `2 * rad(G) ≤ tree(G)`.
   A shortest path from `v` to a farthest vertex has length at least `2 * rad - 2`;
   adding the pendant leaf `u` at `v` gives an induced tree with at least `2 * rad`
   vertices.

2. `conjecture84_isTree`: every nontrivial tree with positive minimum degree satisfies
   Conjecture 84.  In a tree the midpoint of a diametral path has eccentricity at most
   `⌈diam / 2⌉`, hence `2 * rad - 1 ≤ diam`, and the general theorem
   `conjecture84_of_two_rad_sub_one_le_diam` applies.
-/

set_option maxHeartbeats 2000000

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

/-! ## Eccentricity agrees with Mathlib's `eccent` -/

lemma eccentricity_eq_eccent (G : SimpleGraph α) (v : α) :
    eccentricity G v = G.eccent v := by
  unfold eccentricity SimpleGraph.eccent
  rw [Finset.sup_univ_eq_iSup]

/-! ## Part (1): a leaf whose neighbour has large eccentricity -/

/-- **`2 * rad ≤ tree(G)` from a leaf with a far neighbour.**
Let `G` be connected and `u` a leaf whose unique neighbour is `v`.  If
`2 * rad(G) - 2 ≤ ecc(v)`, then `2 * rad(G) ≤ tree(G)`.

Proof: take `w` at distance `ecc(v)` from `v` and a shortest path `p` from `v` to `w`.
Then `p` has at least `2 * rad - 2` edges, and since `u`'s only neighbour is `v`
(and `u` is neither endpoint of `p` when the radius is at least `2`), adding `u` to the
vertices of `p` yields an induced tree with at least `2 * rad` vertices. -/
theorem two_mul_rad_le_tree_of_leaf_ecc
    (G : SimpleGraph α) (hconn : G.Connected) {u v : α}
    (huv : G.Adj u v) (huniq : ∀ w, G.Adj u w → w = v)
    (hecc : 2 * (radius G).toNat - 2 ≤ (eccentricity G v).toNat) :
    2 * (radius G).toNat ≤ largestInducedTreeSize G := by
  classical
  haveI : Nonempty α := ⟨u⟩
  set r := (radius G).toNat with hr
  set d := (eccentricity G v).toNat with hd
  by_cases hr1 : r ≤ 1
  · -- small radius: an edge already gives an induced tree on two vertices
    have h2 : 2 ≤ largestInducedTreeSize G := by
      have hS : (G.induce ((({u, v} : Finset α) : Set α))).IsTree := by
        have h : (({u, v} : Finset α) : Set α) = ({u, v} : Set α) := by simp
        rw [h]
        exact induced_pair_isTree G huv
      have hle := le_largestInducedTreeSize G hS
      rwa [Finset.card_pair huv.ne] at hle
    omega
  · have hr2 : 1 < r := Nat.lt_of_not_le hr1
    -- a farthest vertex `w` from `v`
    obtain ⟨w, _, hw⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun w => G.edist v w)
    have hw_ecc : G.edist v w = eccentricity G v := by
      have h1 : Finset.univ.sup (fun w => G.edist v w) = G.edist v w := hw
      exact h1.symm.trans rfl
    have hreach : G.Reachable v w := hconn v w
    have hdist_d : G.dist v w = d := by
      have h1 : G.dist v w = (G.edist v w).toNat := rfl
      rw [h1, hw_ecc]
    have hu_ne_v : u ≠ v := huv.ne
    have hu_ne_w : u ≠ w := by
      intro huw
      have hle : G.dist v w ≤ 1 := by
        rw [← huw]
        simpa using
          (SimpleGraph.dist_le (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil))
      have hd2 : 2 ≤ d := by omega
      omega
    -- shortest path from `v` to `w`
    obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v w
    have hp_len' : p.length = d := hp_len.trans hdist_d
    set S := p.support.toFinset with hS
    have hT : (G.induce (↑S : Set α)).IsTree :=
      induced_shortest_path_isTree G hp_path hp_len
    -- `u` is not on `p`
    have hns : (G.neighborSet u).Subsingleton := by
      intro a ha b hb
      exact (huniq a ha).trans (huniq b hb).symm
    have hu_notmem : u ∉ S := by
      have h := hp_path.isTrail.notMem_support_of_subsingleton_neighborSet hu_ne_v hu_ne_w hns
      rwa [hS, List.mem_toFinset]
    -- insert the leaf
    have hv_mem : v ∈ S := by
      rw [hS, List.mem_toFinset]
      exact p.start_mem_support
    have huniq' : ∀ x ∈ S, G.Adj u x → x = v := fun x _ h => huniq x h
    have hT' : (G.induce ((insert u S : Finset α) : Set α)).IsTree :=
      isTree_insert_leaf G hT hu_notmem hv_mem huv huniq'
    have hcard : (insert u S).card = d + 2 := by
      rw [Finset.card_insert_of_notMem hu_notmem]
      have hnodup : p.support.Nodup := (p.isPath_def).mp hp_path
      have hScard : S.card = p.length + 1 := by
        rw [hS, List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support]
      rw [hScard, hp_len']
    have hle := le_largestInducedTreeSize_aux G hT'
    rw [hcard] at hle
    omega

/-! ## Part (2): trees satisfy Conjecture 84 -/

/-- A subwalk of a path between two of its vertices which is again a path. -/
lemma exists_isPath_subwalk_of_mem_support {G : SimpleGraph α} {u v x y : α}
    (p : G.Walk u v) (hp : p.IsPath) (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ q : G.Walk x y, q.IsPath ∧ ∀ a ∈ q.support, a ∈ p.support := by
  classical
  obtain ⟨p1, p2, hp12⟩ := p.mem_support_iff_exists_append.mp hx
  have hp1 : p1.IsPath := hp12 ▸ hp |>.of_append_left
  have hp2 : p2.IsPath := hp12 ▸ hp |>.of_append_right
  have hsub1 : p1.support ⊆ p.support := by
    intro a ha; rw [hp12, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl ha
  have hsub2 : p2.support ⊆ p.support := by
    intro a ha; rw [hp12, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inr ha
  have hy' : y ∈ p1.support ∨ y ∈ p2.support := by
    have : y ∈ p.support := hy
    rw [hp12, SimpleGraph.Walk.mem_support_append_iff] at this
    exact this
  cases hy' with
  | inl hy1 =>
    refine ⟨(p1.dropUntil y hy1).reverse, ?_, ?_⟩
    · exact (SimpleGraph.Walk.isPath_of_isSubwalk
        (SimpleGraph.Walk.isSubwalk_dropUntil p1 hy1) hp1).reverse
    · intro a ha
      apply hsub1
      have hmem : a ∈ (p1.dropUntil y hy1).support := by
        have := ha
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        exact this
      exact SimpleGraph.Walk.support_dropUntil_subset_support p1 hy1 hmem
  | inr hy2 =>
    refine ⟨p2.takeUntil y hy2, ?_, ?_⟩
    · exact SimpleGraph.Walk.isPath_of_isSubwalk
        (SimpleGraph.Walk.isSubwalk_takeUntil p2 hy2) hp2
    · intro a ha
      exact hsub2 (SimpleGraph.Walk.support_takeUntil_subset_support p2 hy2 ha)

/-- The distance from a fixed vertex to the `j`-th vertex of a shortest path is V-shaped:
it is realized by the projection of the vertex onto the path. -/
lemma exists_dist_eq_add_of_isTree {G : SimpleGraph α} (hG : G.IsTree) {u v : α}
    {p : G.Walk u v} (hp : p.IsPath) (w : α) :
    ∃ s ∈ p.support, ∀ x ∈ p.support, G.dist w x = G.dist w s + G.dist s x := by
  classical
  have hconn := hG.connected
  have hne : p.support.toFinset.Nonempty := ⟨u, by simp [p.start_mem_support]⟩
  obtain ⟨s, hs_mem, hs_min⟩ :=
    p.support.toFinset.exists_min_image (fun x => G.dist w x) hne
  have hs_supp : s ∈ p.support := by simpa using hs_mem
  refine ⟨s, hs_supp, fun x hx => ?_⟩
  -- a shortest path from `w` to `s`
  obtain ⟨q, hq_path, hq_len⟩ := hconn.exists_path_of_dist w s
  -- it meets `p` only in `s`
  have hq_meet : ∀ z ∈ q.support, z ∈ p.support → z = s := by
    intro z hz hzp
    by_contra hzs
    obtain ⟨q1, q2, hq_eq⟩ := q.mem_support_iff_exists_append.mp hz
    have hq2_pos : 0 < q2.length := by
      rcases Nat.eq_zero_or_pos q2.length with h0 | hpos
      · exfalso
        exact hzs (SimpleGraph.Walk.length_eq_zero_iff.mp h0).eq
      · exact hpos
    have h1 : G.dist w z ≤ q1.length := SimpleGraph.dist_le q1
    have h2 : q1.length < q.length := by
      rw [hq_eq, SimpleGraph.Walk.length_append]
      omega
    have h3 : G.dist w s ≤ G.dist w z := hs_min z (by simpa using hzp)
    have h4 : G.dist w s = q.length := hq_len.symm
    omega
  -- the subpath of `p` from `s` to `x`
  obtain ⟨q', hq'_path, hq'_supp⟩ :=
    exists_isPath_subwalk_of_mem_support p hp hs_supp hx
  have hq'_tail : q'.tail.IsPath :=
    SimpleGraph.Walk.isPath_of_isSubwalk (SimpleGraph.Walk.isSubwalk_drop q' 1) hq'_path
  have hs_not_tail : s ∉ q'.support.tail := by
    have hnd := hq'_path.support_nodup
    cases q' with
    | nil => simp
    | cons h t => exact (List.nodup_cons.mp hnd).1
  have hdisj : q.support.Disjoint q'.support.tail := by
    rw [List.disjoint_left]
    intro z hz hz'
    have hzp : z ∈ p.support := hq'_supp z (List.mem_of_mem_tail hz')
    have hzs : z = s := hq_meet z hz hzp
    subst hzs
    exact hs_not_tail hz'
  have hconcat : (q.append q').IsPath :=
    (SimpleGraph.Walk.isPath_append q q').mpr ⟨hq_path, hq'_tail, hdisj⟩
  -- uniqueness of simple paths identifies the concatenation with a shortest path
  obtain ⟨r, hr_path, hr_len⟩ := hconn.exists_path_of_dist w x
  have heq : q.append q' = r := (hG.existsUnique_path w x).unique hconcat hr_path
  have hqx : G.dist w x = q.length + q'.length := by
    rw [← hr_len, ← heq, SimpleGraph.Walk.length_append]
  have hq'_len : q'.length = G.dist s x := by
    obtain ⟨r', hr'_path, hr'_len⟩ := hconn.exists_path_of_dist s x
    have heq' : q' = r' := (hG.existsUnique_path s x).unique hq'_path hr'_path
    rw [heq', hr'_len]
  rw [hqx, hq'_len, hq_len]

/-- On a shortest path, the distance between the `i`-th and `j`-th vertices is `j - i`. -/
lemma dist_getVert_eq {G : SimpleGraph α} (hG : G.IsTree) {u v : α} {p : G.Walk u v}
    (hp : p.IsPath) (hD : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ p.length) : G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hconn := hG.connected
  refine le_antisymm ?_ ?_
  · -- an explicit subwalk of `p`
    have hlen : ((p.drop i).take (j - i)).length = j - i := by
      rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
      have hle : j - i ≤ p.length - i := Nat.sub_le_sub_right hj i
      rw [Nat.min_eq_left hle]
    have hstart : (p.drop i).getVert 0 = p.getVert i := by
      rw [SimpleGraph.Walk.drop_getVert, Nat.add_zero]
    have hend : (p.drop i).getVert (j - i) = p.getVert j := by
      rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hij]
    have hle := SimpleGraph.dist_le ((p.drop i).take (j - i))
    rw [hlen, hend] at hle
    exact hle
  · -- a shorter path would give a shorter `u`–`v` walk
    by_contra hlt
    have hlt' : G.dist (p.getVert i) (p.getVert j) < j - i := Nat.lt_of_not_le hlt
    obtain ⟨r, hr_path, hr_len⟩ := hconn.exists_path_of_dist (p.getVert i) (p.getVert j)
    have hlen : ((p.take i).append (r.append (p.drop j))).length
        = i + r.length + (p.length - j) := by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
      have hi : i ≤ p.length := le_trans hij hj
      rw [Nat.min_eq_left hi]
      omega
    have hle := SimpleGraph.dist_le ((p.take i).append (r.append (p.drop j)))
    rw [← hD] at hle
    have hltlen : ((p.take i).append (r.append (p.drop j))).length < p.length := by
      rw [hlen, hr_len]
      omega
    omega

/-- In a tree, the midpoint of a shortest path between a diametral pair has eccentricity
at most `⌈diam / 2⌉`: every vertex is within `p.length - p.length / 2` of it. -/
lemma dist_getVert_div_two_le {G : SimpleGraph α} (hG : G.IsTree) {u v : α}
    {p : G.Walk u v} (hp : p.IsPath) (hD : p.length = G.dist u v)
    (hdiam : G.dist u v = G.diam) (w : α) :
    G.dist w (p.getVert (p.length / 2)) ≤ p.length - p.length / 2 := by
  classical
  have hconn := hG.connected
  haveI : Nonempty α := hconn.nonempty
  set D := p.length with hDdef
  set t := D / 2 with htdef
  have htD : t ≤ D := Nat.div_le_self D 2
  have hDdiam : D = G.diam := hD.trans hdiam
  -- projection of `w` onto `p`, at index `i`
  obtain ⟨s, hs_supp, hs_formula⟩ := exists_dist_eq_add_of_isTree hG hp w
  obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hs_supp
  have hspos : G.dist u s = i := by
    rw [← hi_eq]
    simpa [SimpleGraph.Walk.getVert_zero] using
      dist_getVert_eq hG hp hD (i := 0) (j := i) (Nat.zero_le i) hi_le
  have hsv : G.dist s v = D - i := by
    rw [← hi_eq]
    have h := dist_getVert_eq hG hp hD (i := i) (j := p.length) hi_le (le_refl p.length)
    rw [SimpleGraph.Walk.getVert_length, ← hDdef] at h
    exact h
  -- distances through the projection
  have hdu : G.dist w u = G.dist w s + i := by
    have h := hs_formula u p.start_mem_support
    have hsuc : G.dist s u = i := by
      rw [SimpleGraph.dist_comm]
      exact hspos
    rw [hsuc] at h
    exact h
  have hdv : G.dist w v = G.dist w s + (D - i) := by
    have h := hs_formula v p.end_mem_support
    rw [hsv] at h
    exact h
  have hdm : G.dist w (p.getVert t) = G.dist w s + G.dist s (p.getVert t) :=
    hs_formula _ (p.getVert_mem_support t)
  have hsm : G.dist s (p.getVert t) = if i ≤ t then t - i else i - t := by
    by_cases hit : i ≤ t
    · rw [if_pos hit, ← hi_eq]
      exact dist_getVert_eq hG hp hD hit htD
    · rw [if_neg hit]
      have hti : t < i := Nat.lt_of_not_le hit
      rw [SimpleGraph.dist_comm, ← hi_eq]
      exact dist_getVert_eq hG hp hD (le_of_lt hti) hi_le
  -- all distances are bounded by the diameter
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  have hduD : G.dist w u ≤ D := by
    have h : G.dist u w ≤ G.diam := SimpleGraph.dist_le_diam hediam
    rw [← hDdiam] at h
    rwa [SimpleGraph.dist_comm] at h
  have hdvD : G.dist w v ≤ D := by
    have h : G.dist v w ≤ G.diam := SimpleGraph.dist_le_diam hediam
    rw [← hDdiam] at h
    rwa [SimpleGraph.dist_comm] at h
  -- the V-shape bound
  have hmain : G.dist w (p.getVert t) ≤ D - t := by
    rw [hdm, hsm]
    by_cases hit : i ≤ t
    · rw [if_pos hit]
      have hle : G.dist w s + (D - i) ≤ D := hdv ▸ hdvD
      omega
    · rw [if_neg hit]
      have hti : t < i := Nat.lt_of_not_le hit
      have hle : G.dist w s + i ≤ D := hdu ▸ hduD
      omega
  exact hmain

/-- In a tree, twice the radius is at most the diameter plus one. -/
lemma two_mul_radius_le_diam_add_one_of_isTree {G : SimpleGraph α} (hG : G.IsTree) :
    2 * (radius G).toNat ≤ G.diam + 1 := by
  classical
  have hconn := hG.connected
  haveI : Nonempty α := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hp_len⟩ := hconn.exists_path_of_dist u v
  have hD : p.length = G.dist u v := hp_len
  have hdiam : G.dist u v = G.diam := huv
  set D := G.diam with hDdef
  have hplen : p.length = D := hp_len.trans huv
  -- the midpoint has eccentricity at most `(D + 1) / 2`
  have hecc : eccentricity G (p.getVert (p.length / 2))
      ≤ ((((D + 1) / 2) : ℕ) : ℕ∞) := by
    unfold eccentricity
    apply Finset.sup_le
    intro w _
    have hreach : G.Reachable (p.getVert (p.length / 2)) w := hconn _ w
    rw [← hreach.coe_dist_eq_edist]
    have h1 : G.dist (p.getVert (p.length / 2)) w ≤ p.length - p.length / 2 := by
      rw [SimpleGraph.dist_comm]
      exact dist_getVert_div_two_le hG hp hD hdiam w
    have h2 : p.length - p.length / 2 = (D + 1) / 2 := by
      rw [hplen]
      omega
    rw [h2] at h1
    exact_mod_cast h1
  have hrad : radius G ≤ ((((D + 1) / 2) : ℕ) : ℕ∞) :=
    le_trans (Finset.inf_le (Finset.mem_univ (p.getVert (p.length / 2)))) hecc
  have htoNat : (radius G).toNat ≤ (D + 1) / 2 := by
    have h := ENat.toNat_le_toNat hrad (by simp)
    simpa using h
  omega

/-- **Conjecture 84 for trees.** A nontrivial tree with positive minimum degree satisfies
`2 * rad(G) / δ(G) ≤ tree(G)`. -/
theorem conjecture84_isTree
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.IsTree) (hmin : 0 < G.minDegree) :
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  have hconn := hG.connected
  have h2 : 2 * (radius G).toNat ≤ G.diam + 1 :=
    two_mul_radius_le_diam_add_one_of_isTree (G := G) hG
  have hdiam : 2 * (radius G).toNat - 1 ≤ G.diam := Nat.sub_le_iff_le_add.mpr h2
  exact conjecture84_of_two_rad_sub_one_le_diam G hconn hmin hdiam

end ProofGen.Conjecture84
