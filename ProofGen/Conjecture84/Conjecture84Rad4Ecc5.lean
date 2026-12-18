module

public import ProofGen.Conjecture84.Conjecture84Rad4
public import ProofGen.Conjecture84.Conjecture84DiamBound
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

/-!
# Written on the Wall II — Conjecture 84, the `rad = 4`, `δ = 1`, `ecc(v) = 5` case

For a finite simple connected graph `G` on a nontrivial vertex type, with `G.minDegree = 1`,
`(radius G).toNat = 4`, a leaf `u` whose unique neighbour is `v`, and
`(eccentricity G v).toNat = 5`, we prove `8 ≤ largestInducedTreeSize G`.

## Proof outline

Let `T₀ = {u, v, a₁, …, a₄, w}` be the induced path `u–v–a₁–a₂–a₃–a₄–w`, where `w` is at
distance `5` from `v`.  So `T₀` is an induced tree on `7` vertices.

Assume that no induced tree of `G` has `8` vertices.  Since `radius G = 4`, the
eccentricity of `a₂` is at least `4`, so there is `z` with `G.dist a₂ z ≥ 4`.  Every vertex
of `T₀` is at distance at most `3` from `a₂`, hence `z ∉ T₀`.  If `z` had a neighbour in
`T₀`, it would be at distance at most `4` from `a₂`, forcing it to be at distance exactly
`4` and adjacent to a far end of `T₀`; a unique neighbour would extend `T₀` to an
`8`-vertex tree, a contradiction, so `z` has no neighbour in `T₀`.

Take a shortest path `R` from `z` to `T₀`, of length `m ≥ 2`, ending at `t ∈ T₀`.  Only its
last vertex `x` before `t` can have neighbours in `T₀`, and by the maximality of `T₀` it has
at least two, all pairwise at distance at most `2` on the path `T₀`.  This pins `x`'s
neighbours in `T₀` inside three consecutive vertices of `T₀`.  Combining a suitable end
segment of `T₀` (or the two sides of `T₀` around the middle, when `x` sits around the
middle) with the path `R` then gives an induced tree on `8` vertices in all cases,
contradiction.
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

/-! ## Distances on shortest paths -/

/-- On a shortest path `p` from `a` to `b`, the distance between the `i`-th and `j`-th
vertices is the index difference `Nat.dist i j`. -/
lemma dist_getVert_eq_of_length_eq_dist {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    (hp : p.length = G.dist a b) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = Nat.dist i j := by
  have key : ∀ {i j : ℕ}, i ≤ j → j ≤ p.length → G.dist (p.getVert i) (p.getVert j) = j - i := by
    intro i j hij hj
    have hsub : ((p.drop i).take (j - i)).IsSubwalk p :=
      (SimpleGraph.Walk.isSubwalk_take _ _).trans (SimpleGraph.Walk.isSubwalk_drop p i)
    have hdist := SimpleGraph.length_eq_dist_of_subwalk hp hsub
    have hlen : ((p.drop i).take (j - i)).length = j - i := by
      rw [SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
      have hle : j - i ≤ p.length - i := Nat.sub_le_sub_right hj i
      rw [Nat.min_eq_left hle]
    have hend : (p.drop i).getVert (j - i) = p.getVert j := by
      rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hij]
    have hres : G.dist (p.getVert i) (p.getVert j) = j - i :=
      calc G.dist (p.getVert i) (p.getVert j)
          = G.dist (p.getVert i) ((p.drop i).getVert (j - i)) := by rw [hend]
        _ = ((p.drop i).take (j - i)).length := hdist.symm
        _ = j - i := hlen
    exact hres
  rcases le_total i j with h | h
  · rw [key h hj, Nat.dist_eq_sub_of_le h]
  · rw [SimpleGraph.dist_comm, key h hi, Nat.dist_eq_sub_of_le_right h]

/-- On a shortest path, two vertices at index distance at least `2` are not adjacent. -/
lemma not_adj_getVert_of_two_le_dist {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    (hp : p.length = G.dist a b) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : 2 ≤ Nat.dist i j) : ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro hadj
  have h1 : G.dist (p.getVert i) (p.getVert j) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  rw [dist_getVert_eq_of_length_eq_dist hp hi hj] at h1
  omega

/-- Vertices of a shortest path are pairwise distinct. -/
lemma getVert_injOn_of_length_eq_dist {G : SimpleGraph α} {a b : α} {p : G.Walk a b}
    (hp : p.length = G.dist a b) : Set.InjOn p.getVert {i | i ≤ p.length} :=
  (p.isPath_of_length_eq_dist hp).getVert_injOn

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
    isTree_insert_leaf G hT hx ht hxt huniq'
  have hcard : (insert x S : Finset α).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hx, hS]
  have hle := le_largestInducedTreeSize_aux G hT'
  rw [hcard] at hle
  omega

/-! ## Inserting a shortest path into an induced tree -/

/-- **Inserting a shortest path into an induced tree.**
Let `S` induce a tree, `c ∈ S`, and `q` a shortest path starting at `c`.  If the vertices of
`q` beyond `c` are outside `S`, the first one has no neighbour in `S` other than `c`, and the
later ones have no neighbour in `S` at all, then adding the first `j` vertices of `q` keeps
an induced tree. -/
lemma isTree_insert_shortest_path_aux {G : SimpleGraph α} {S : Finset α} {c b : α}
    (hT : (G.induce (S : Set α)).IsTree) (hc : c ∈ S)
    {q : G.Walk c b} (hq : q.length = G.dist c b)
    (hnotmem : ∀ i, 1 ≤ i → i ≤ q.length → q.getVert i ∉ S)
    (hno1 : ∀ s ∈ S, G.Adj (q.getVert 1) s → s = c)
    (hno : ∀ i, 2 ≤ i → i ≤ q.length → ∀ s ∈ S, ¬ G.Adj (q.getVert i) s) :
    ∀ j, j ≤ q.length →
      (G.induce ((↑S : Set α) ∪ ↑((Finset.range j).image (fun i => q.getVert (i + 1))) : Set α)).IsTree := by
  have hq_path : q.IsPath := q.isPath_of_length_eq_dist hq
  intro j hj
  induction j with
  | zero =>
    have h : ((↑S : Set α) ∪ ↑((Finset.range 0).image (fun i => q.getVert (i + 1))) : Set α) = ↑S := by
      simp
    rw [h]
    exact hT
  | succ j ih =>
    have hj' : j ≤ q.length := by omega
    have hTj := ih hj'
    set Sj : Finset α := S ∪ (Finset.range j).image (fun i => q.getVert (i + 1)) with hSj
    have hTj' : (G.induce (↑Sj : Set α)).IsTree := by
      rw [hSj, Finset.coe_union]
      exact hTj
    -- the vertex to insert
    have hnotmem' : q.getVert (j + 1) ∉ Sj := by
      rw [hSj]
      intro h
      rcases Finset.mem_union.mp h with hS | hImg
      · exact hnotmem (j + 1) (by omega) hj hS
      · rw [Finset.mem_image] at hImg
        obtain ⟨i, hi, hi_eq⟩ := hImg
        rw [Finset.mem_range] at hi
        have hinj := hq_path.getVert_injOn
        have h1 : i + 1 ≤ q.length := by omega
        have h2 : j + 1 ≤ q.length := hj
        have := hinj (x₁ := i + 1) (x₂ := j + 1) h1 h2 hi_eq
        omega
    -- the attachment vertex
    have hattach : q.getVert j ∈ Sj := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        rw [hSj]
        exact Finset.mem_union_left _ (by simpa using hc)
      · rw [hSj]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨j - 1, by rw [Finset.mem_range]; omega, by rw [show j - 1 + 1 = j by omega]⟩)
    have hadj : G.Adj (q.getVert (j + 1)) (q.getVert j) :=
      (q.adj_getVert_succ (i := j) (by omega)).symm
    have huniq : ∀ s ∈ Sj, G.Adj (q.getVert (j + 1)) s → s = q.getVert j := by
      intro s hs hadjs
      rw [hSj] at hs
      rcases Finset.mem_union.mp hs with hS | hImg
      · rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0
          rw [SimpleGraph.Walk.getVert_zero]
          exact hno1 s hS (by simpa using hadjs)
        · exact absurd hadjs (hno (j + 1) (by omega) hj s hS)
      · rw [Finset.mem_image] at hImg
        obtain ⟨i, hi, hi_eq⟩ := hImg
        rw [Finset.mem_range] at hi
        have hd := dist_getVert_eq_of_length_eq_dist hq (by omega : j + 1 ≤ q.length)
          (by omega : i + 1 ≤ q.length)
        rw [← hi_eq] at hadjs
        have h1 : G.dist (q.getVert (j + 1)) (q.getVert (i + 1)) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadjs
        rw [hd] at h1
        have hji : i + 1 = j := by unfold Nat.dist at h1; omega
        rw [← hi_eq, hji]
    have hins := isTree_insert_leaf G hTj' hnotmem' hattach hadj huniq
    have hset : ((insert (q.getVert (j + 1)) Sj : Finset α) : Set α)
        = (↑S : Set α) ∪ ↑((Finset.range (j + 1)).image (fun i => q.getVert (i + 1))) := by
      rw [hSj, Finset.range_add_one, Finset.image_insert]
      ext y
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Set.mem_union,
        Set.mem_insert_iff]
      tauto
    rw [← hset]
    exact hins

/-- **WOWII Conjecture 84, the `rad = 4`, `δ = 1`, `ecc(v) = 5` case.**
For a finite simple connected graph `G` on a nontrivial vertex type with `G.minDegree = 1`,
`(radius G).toNat = 4`, a leaf `u` whose unique neighbour is `v`, and
`(eccentricity G v).toNat = 5`, the largest induced subtree has at least `8` vertices. -/
theorem conjecture84_rad4_minDeg1_of_ecc_eq_five
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1) (hrad : (radius G).toNat = 4)
    {u v : α} (huv : G.Adj u v) (huniq : ∀ w, G.Adj u w → w = v)
    (hecc : (eccentricity G v).toNat = 5) :
    8 ≤ largestInducedTreeSize G := by
  classical
  haveI : Nonempty α := hconn.nonempty
  -- ## `radius = 4` and `ecc v = 5` as equalities in `ℕ∞`
  have hrad_ne : radius G ≠ ⊤ := radius_ne_top G hconn
  have hrad4 : radius G = 4 := by
    rw [← ENat.natCast_toNat hrad_ne, hrad]
    rfl
  have hecc_ne : eccentricity G v ≠ ⊤ := eccentricity_ne_top G hconn v
  have hecc5 : eccentricity G v = 5 := by
    rw [← ENat.natCast_toNat hecc_ne, hecc]
    rfl
  -- ## A vertex `w` at distance `5` from `v`
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun x => G.edist v x)
  have hw_ecc : G.edist v w = eccentricity G v := hw.symm.trans rfl
  have hvw5 : G.dist v w = 5 := by
    have h1 : G.dist v w = (G.edist v w).toNat := rfl
    rw [h1, hw_ecc, hecc5]
    rfl
  -- ## A shortest path `p : v → w`
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v w
  have hp_len5 : p.length = 5 := by rw [hp_len, hvw5]
  -- ## The indexed path `t 0 = u`, `t (i+1) = p.getVert i`
  let t : ℕ → α := fun i => if i = 0 then u else p.getVert (i - 1)
  have t_zero : t 0 = u := by simp [t]
  have t_succ : ∀ i, t (i + 1) = p.getVert i := by intro i; simp [t]
  -- `u` is not on `p`
  have hu_ne_w : u ≠ w := by
    intro h
    have h1 : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm
    rw [h, hvw5] at h1
    omega
  have hns : (G.neighborSet u).Subsingleton := by
    intro a ha b hb
    exact (huniq a ha).trans (huniq b hb).symm
  have hu_notmem : u ∉ p.support.toFinset := by
    rw [List.mem_toFinset]
    exact hp_path.isTrail.notMem_support_of_subsingleton_neighborSet huv.ne hu_ne_w hns
  -- ## The induced tree `T0` on seven vertices
  set T0 : Finset α := insert u p.support.toFinset with hT0
  have hvT : v ∈ T0 := by
    rw [hT0]
    exact Finset.mem_insert_of_mem (by rw [List.mem_toFinset]; exact p.start_mem_support)
  have hT0tree : (G.induce (↑T0 : Set α)).IsTree := by
    have h := isTree_insert_leaf G (induced_shortest_path_isTree G hp_path hp_len)
      hu_notmem (by rw [List.mem_toFinset]; exact p.start_mem_support) huv
      (fun x _ hx => huniq x hx)
    rwa [hT0]
  have hT0card : T0.card = 7 := by
    rw [hT0, Finset.card_insert_of_notMem hu_notmem,
      List.toFinset_card_of_nodup ((p.isPath_def).mp hp_path), SimpleGraph.Walk.length_support,
      hp_len5]
  -- ## Membership in `T0` through `t`
  have ht_mem_iff : ∀ x, x ∈ T0 ↔ ∃ j ≤ 6, t j = x := by
    intro x
    rw [hT0, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro (rfl | hx)
      · exact ⟨0, by norm_num, t_zero⟩
      · obtain ⟨i, hi_eq, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
        exact ⟨i + 1, by omega, by rw [t_succ]; exact hi_eq⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h
        rw [t_zero]
        exact Or.inl rfl
      · right
        have hj' : j = (j - 1) + 1 := by omega
        rw [hj', t_succ]
        exact p.getVert_mem_support (j - 1)
  -- ## Distances between the `t i`
  have hdist_p : ∀ k ≤ p.length, G.dist v (p.getVert k) = k := by
    intro k hk
    have h := dist_getVert_eq_of_length_eq_dist hp_len (i := 0) (j := k) (by omega) hk
    rw [show p.getVert 0 = v from p.getVert_zero, Nat.dist_eq_sub_of_le (Nat.zero_le k),
      Nat.sub_zero] at h
    exact h
  have ht_dist : ∀ i j, i ≤ 6 → j ≤ 6 → G.dist (t i) (t j) = Nat.dist i j := by
    intro i j hi hj
    rcases i with _ | i <;> rcases j with _ | j
    · rw [t_zero, SimpleGraph.dist_self]
      unfold Nat.dist
      omega
    · rw [t_zero, t_succ]
      have hxu : p.getVert j ≠ u := by
        intro h
        exact hu_notmem (by rw [List.mem_toFinset, ← h]; exact p.getVert_mem_support j)
      rw [dist_eq_one_add_dist_of_unique_adj huv huniq hconn hxu, hdist_p j (by omega)]
      have h1 : Nat.dist 0 (j + 1) = j + 1 := by unfold Nat.dist; omega
      omega
    · rw [t_zero, t_succ, SimpleGraph.dist_comm]
      have hxu : p.getVert i ≠ u := by
        intro h
        exact hu_notmem (by rw [List.mem_toFinset, ← h]; exact p.getVert_mem_support i)
      rw [dist_eq_one_add_dist_of_unique_adj huv huniq hconn hxu, hdist_p i (by omega)]
      have h1 : Nat.dist (i + 1) 0 = i + 1 := by unfold Nat.dist; omega
      omega
    · rw [t_succ, t_succ, dist_getVert_eq_of_length_eq_dist hp_len (by omega) (by omega)]
      have h : Nat.dist (i + 1) (j + 1) = Nat.dist i j := by unfold Nat.dist; omega
      rw [h]
  -- ## Adjacency between the `t i`
  have ht_adj : ∀ i j, i ≤ 6 → j ≤ 6 → (G.Adj (t i) (t j) ↔ Nat.dist i j = 1) := by
    intro i j hi hj
    constructor
    · intro hadj
      have h1 : G.dist (t i) (t j) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      rwa [ht_dist i j hi hj] at h1
    · intro h
      exact SimpleGraph.dist_eq_one_iff_adj.mp (by rw [ht_dist i j hi hj, h])
  -- ## `z` with `dist a₂ z ≥ 4`
  have ha2_ecc : 4 ≤ eccentricity G (t 3) := by
    have hle : radius G ≤ eccentricity G (t 3) := Finset.inf_le (Finset.mem_univ _)
    rwa [hrad4] at hle
  obtain ⟨z, -, hz⟩ := (Finset.le_sup_iff (a := 4) (by decide)).mp ha2_ecc
  have hzdist : 4 ≤ G.dist (t 3) z := by
    have hcoe : ((G.dist (t 3) z : ℕ) : ℕ∞) = G.edist (t 3) z :=
      (hconn _ _).coe_dist_eq_edist
    have h4 : (4 : ℕ∞) ≤ ((G.dist (t 3) z : ℕ) : ℕ∞) := hz.trans_eq hcoe.symm
    exact ENat.natCast_le_natCast.mp h4
  have ht_dist_a2 : ∀ j ≤ 6, G.dist (t 3) (t j) = Nat.dist 3 j :=
    fun j hj => ht_dist 3 j (by norm_num) hj
  -- ## Under the assumption `tree < 8`
  by_contra hge
  have hlt8 : largestInducedTreeSize G < 8 := Nat.lt_of_not_le hge
  -- `z ∉ T0`
  have hz_notmem : z ∉ T0 := by
    intro hmem
    obtain ⟨j, hj, hjt⟩ := (ht_mem_iff z).mp hmem
    have hdj : G.dist (t 3) z = Nat.dist 3 j := by rw [← hjt]; exact ht_dist_a2 j hj
    rw [hdj] at hzdist
    unfold Nat.dist at hzdist
    omega
  -- `z` has at most one neighbour in `T0`
  have hz_adj_T0 : ∀ s ∈ T0, G.Adj z s → s = t 6 := by
    intro s hs hzs
    obtain ⟨j, hj, rfl⟩ := (ht_mem_iff s).mp hs
    have h1 : G.dist (t 3) z ≤ Nat.dist 3 j + 1 := by
      calc G.dist (t 3) z ≤ G.dist (t 3) (t j) + G.dist (t j) z := hconn.dist_triangle
        _ = Nat.dist 3 j + G.dist (t j) z := by rw [ht_dist_a2 j hj]
        _ = Nat.dist 3 j + 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hzs.symm]
    have h2 : Nat.dist 3 j ≤ 3 := by unfold Nat.dist; omega
    have h3 : Nat.dist 3 j = 3 := by omega
    have hj6 : j = 0 ∨ j = 6 := by unfold Nat.dist at h3; omega
    rcases hj6 with rfl | rfl
    · exfalso
      rw [t_zero] at hzs
      exact hz_notmem ((huniq z hzs.symm) ▸ hvT)
    · rfl
  -- `z` has no neighbour in `T0`
  have hz_no_adj : ∀ s ∈ T0, ¬ G.Adj z s := by
    intro s hs hzs
    refine no_one_neighbor_of_lt G hT0tree hT0card hlt8 hz_notmem ?_
    refine ⟨s, ⟨hs, hzs⟩, ?_⟩
    intro q hq
    rw [hz_adj_T0 q hq.1 hq.2, hz_adj_T0 s hs hzs]
  -- ## The nearest point `tstar` of `T0` and a shortest path `q : z → tstar`
  have hT0_nonempty : T0.Nonempty := ⟨u, by rw [hT0]; exact Finset.mem_insert_self _ _⟩
  obtain ⟨tstar, htstar_mem, htstar_min⟩ :=
    T0.exists_min_image (fun s => G.dist z s) hT0_nonempty
  set m : ℕ := G.dist z tstar with hm
  have hm2 : 2 ≤ m := by
    have h0 : m ≠ 0 := by
      intro h
      rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h with h' | h'
      · exact hz_notmem (h' ▸ htstar_mem)
      · exact h' (hconn z tstar)
    have h1 : m ≠ 1 := by
      intro h
      exact hz_no_adj tstar htstar_mem (SimpleGraph.dist_eq_one_iff_adj.mp h)
    omega
  obtain ⟨q, hq_path, hq_len⟩ := hconn.exists_path_of_dist z tstar
  have hq_lenm : q.length = m := by rw [hm]; exact hq_len
  have hq_dist : ∀ i, i ≤ q.length → G.dist z (q.getVert i) = i := by
    intro i hi
    have h := dist_getVert_eq_of_length_eq_dist hq_len (i := 0) (j := i) (by omega) hi
    rw [SimpleGraph.Walk.getVert_zero] at h
    have h0 : Nat.dist 0 i = i := by unfold Nat.dist; omega
    rwa [h0] at h
  have hq_notmem : ∀ i, i < m → q.getVert i ∉ T0 := by
    intro i hi hmem
    have hmin := htstar_min (q.getVert i) hmem
    have hdi : G.dist z (q.getVert i) = i := hq_dist i (by omega)
    omega
  -- ## `x = q.getVert (m-1)` and its neighbours in `T0`
  set x : α := q.getVert (m - 1) with hx
  have hx_notmem : x ∉ T0 := hq_notmem (m - 1) (by omega)
  have hq_last : q.getVert m = tstar := by rw [← hq_lenm]; exact q.getVert_length
  have hx_adj_tstar : G.Adj x tstar := by
    have h := q.adj_getVert_succ (i := m - 1) (by omega : m - 1 < q.length)
    rwa [show m - 1 + 1 = m by omega, hq_last] at h
  have hx_z : G.dist x z = m - 1 := by
    have h := hq_dist (m - 1) (by omega)
    rwa [SimpleGraph.dist_comm] at h
  -- ## The index set `I = {i | x ~ t i}`
  let I : Finset ℕ := (Finset.range 7).filter (fun i => G.Adj x (t i))
  have hI_mem : ∀ i, i ∈ I ↔ i ≤ 6 ∧ G.Adj x (t i) := by
    intro i
    simp only [I, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  have hI_nonempty : I.Nonempty := by
    obtain ⟨j, hj, hjt⟩ := (ht_mem_iff tstar).mp htstar_mem
    exact ⟨j, (hI_mem j).mpr ⟨hj, by rw [hjt]; exact hx_adj_tstar⟩⟩
  have hI_card : 2 ≤ I.card := by
    rcases Nat.lt_or_ge I.card 2 with h | h
    · exfalso
      have hpos : 0 < I.card := Finset.card_pos.mpr hI_nonempty
      have h1 : I.card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hiI : i ∈ I := by rw [hi]; exact Finset.mem_singleton_self i
      have hti : t i ∈ T0 := (ht_mem_iff (t i)).mpr
        ⟨i, by have := (hI_mem i).mp hiI; omega, rfl⟩
      have hxi : G.Adj x (t i) := ((hI_mem i).mp hiI).2
      refine no_one_neighbor_of_lt G hT0tree hT0card hlt8 hx_notmem ?_
      refine ⟨t i, ⟨hti, hxi⟩, ?_⟩
      intro s hs
      obtain ⟨j, hj, rfl⟩ := (ht_mem_iff s).mp hs.1
      have hjI : j ∈ I := (hI_mem j).mpr ⟨hj, hs.2⟩
      rw [hi, Finset.mem_singleton] at hjI
      rw [hjI]
    · exact h
  set i0 : ℕ := I.min' hI_nonempty with hi0def
  set i1 : ℕ := I.max' hI_nonempty with hi1def
  have hi0 : i0 ∈ I := Finset.min'_mem I hI_nonempty
  have hi1 : i1 ∈ I := Finset.max'_mem I hI_nonempty
  have hi0_le : i0 ≤ 6 := by have := (hI_mem i0).mp hi0; omega
  have hi1_le : i1 ≤ 6 := by have := (hI_mem i1).mp hi1; omega
  have hi0_le_i1 : i0 ≤ i1 := Finset.min'_le I i1 hi1
  have hspan : i1 - i0 ≤ 2 := by
    have h0 : G.Adj x (t i0) := ((hI_mem i0).mp hi0).2
    have h1 : G.Adj x (t i1) := ((hI_mem i1).mp hi1).2
    have hle : G.dist (t i0) (t i1) ≤ 2 := by
      have e1 : G.dist (t i0) x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h0.symm
      have e2 : G.dist x (t i1) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h1
      have h3 := hconn.dist_triangle (u := t i0) (v := x) (w := t i1)
      omega
    rw [ht_dist i0 i1 hi0_le hi1_le, Nat.dist_eq_sub_of_le hi0_le_i1] at hle
    omega
  clear_value i0 i1
  -- ## The distance from `a₂` to `z` bounds `|3 - s|` for `s ∈ I`
  have hI_far : ∀ s ∈ I, 4 - m ≤ Nat.dist 3 s := by
    intro s hs
    have hxs : G.Adj x (t s) := ((hI_mem s).mp hs).2
    have hs6 : s ≤ 6 := by have := (hI_mem s).mp hs; omega
    have h1 : G.dist (t 3) z ≤ G.dist (t 3) (t s) + G.dist (t s) x + G.dist x z := by
      have h2 : G.dist (t 3) z ≤ G.dist (t 3) (t s) + G.dist (t s) z := hconn.dist_triangle
      have h3 : G.dist (t s) z ≤ G.dist (t s) x + G.dist x z := hconn.dist_triangle
      omega
    rw [ht_dist_a2 s hs6, SimpleGraph.dist_eq_one_iff_adj.mpr hxs.symm, hx_z] at h1
    omega
  -- ## Segments of `T0` induce trees
  have hseg : ∀ l r, l ≤ r → r ≤ 6 →
      (G.induce (↑((Finset.Icc l r).image t) : Set α)).IsTree := by
    have aux : ∀ d l r, r - l = d → l ≤ r → r ≤ 6 →
        (G.induce (↑((Finset.Icc l r).image t) : Set α)).IsTree := by
      intro d
      induction d with
      | zero =>
        intro l r hd hlr hr
        have hrl : r = l := by omega
        rw [hrl]
        rw [Finset.Icc_self, Finset.image_singleton]
        haveI : Nonempty ↥(({t l} : Finset α) : Set α) := ⟨⟨t l, Finset.mem_singleton_self _⟩⟩
        haveI : Subsingleton ↥(({t l} : Finset α) : Set α) :=
          ⟨fun a b => Subtype.ext (by
            have ha : a.1 = t l := by simpa using a.2
            have hb : b.1 = t l := by simpa using b.2
            rw [ha, hb])⟩
        exact SimpleGraph.IsTree.of_subsingleton
      | succ d ih =>
        intro l r hd hlr hr
        have hlr' : l ≤ r - 1 := by omega
        have hr' : r - 1 ≤ 6 := by omega
        have hd' : r - 1 - l = d := by omega
        have hprev := ih l (r - 1) hd' hlr' hr'
        have hIcc : Finset.Icc l r = insert r (Finset.Icc l (r - 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.image_insert]
        have hx_not : t r ∉ (Finset.Icc l (r - 1)).image t := by
          intro h
          obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
          have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
          have hd2 : G.dist (t r) (t j) = Nat.dist r j := ht_dist r j hr hjle
          rw [← hjt, SimpleGraph.dist_self] at hd2
          have hrj : r = j := Nat.eq_of_dist_eq_zero hd2.symm
          have := (Finset.mem_Icc.mp hj).2
          omega
        have hattach : t (r - 1) ∈ (Finset.Icc l (r - 1)).image t :=
          Finset.mem_image.mpr ⟨r - 1, Finset.mem_Icc.mpr ⟨hlr', le_rfl⟩, rfl⟩
        have hadj : G.Adj (t r) (t (r - 1)) := by
          rw [ht_adj r (r - 1) hr (by omega)]
          unfold Nat.dist
          omega
        have huniq : ∀ s ∈ (Finset.Icc l (r - 1)).image t, G.Adj (t r) s → s = t (r - 1) := by
          intro s hs hxs
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
          have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
          rw [ht_adj r j hr hjle] at hxs
          have hjr : j ≤ r := by have := (Finset.mem_Icc.mp hj).2; omega
          rw [Nat.dist_eq_sub_of_le_right hjr] at hxs
          have : r - 1 = j := by omega
          rw [this]
        exact isTree_insert_leaf G hprev hx_not hattach hadj huniq
    intro l r hlr hr
    exact aux (r - l) l r rfl hlr hr
  -- ## The shortest path `q' : x → z`
  set q' : G.Walk x z := (q.take (m - 1)).reverse with hq'def
  have hq'_len : q'.length = G.dist x z := by
    rw [hq'def, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.take_length,
      Nat.min_eq_left (by omega : m - 1 ≤ q.length), hx_z]
  have hq'_get : ∀ i, i ≤ q'.length → q'.getVert i = q.getVert (m - 1 - i) := by
    intro i hi
    rw [hq'def, SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.take_length,
      Nat.min_eq_left (by omega : m - 1 ≤ q.length), SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right (by omega : m - 1 - i ≤ m - 1)]
  have hk_no : ∀ k, k ≤ m - 2 → ∀ s ∈ T0, ¬ G.Adj (q.getVert k) s := by
    intro k hk s hs hadj
    have hmin := htstar_min s hs
    have hdz : G.dist z (q.getVert k) = k := hq_dist k (by omega)
    have hle : G.dist z s ≤ G.dist z (q.getVert k) + G.dist (q.getVert k) s :=
      hconn.dist_triangle
    rw [hdz, SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hle
    omega
  -- ## Building a tree from a segment of `T0` plus the path to `z`
  have buildSide : ∀ (l r c : ℕ), l ≤ r → r ≤ 6 → c ∈ Finset.Icc l r →
      G.Adj x (t c) → (∀ s ∈ Finset.Icc l r, G.Adj x (t s) → s = c) →
      8 ≤ r - l + 1 + m → 8 ≤ largestInducedTreeSize G := by
    intro l r c hlr hr hc hxc huniqc hlen
    have hsegT : (G.induce (↑((Finset.Icc l r).image t) : Set α)).IsTree := hseg l r hlr hr
    have hx_not : x ∉ (Finset.Icc l r).image t := by
      intro h
      obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
      have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
      exact hx_notmem (hjt ▸ ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩))
    have hc_mem : t c ∈ (Finset.Icc l r).image t := Finset.mem_image.mpr ⟨c, hc, rfl⟩
    have hxuniq : ∀ s ∈ (Finset.Icc l r).image t, G.Adj x s → s = t c := by
      intro s hs hxs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      rw [huniqc j hj hxs]
    have hT1 : (G.induce (↑(insert x ((Finset.Icc l r).image t)) : Set α)).IsTree :=
      isTree_insert_leaf G hsegT hx_not hc_mem hxc hxuniq
    have hseg_sub : ((Finset.Icc l r).image t) ⊆ T0 := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      exact (ht_mem_iff (t j)).mpr ⟨j, by have := (Finset.mem_Icc.mp hj).2; omega, rfl⟩
    have hq'_notmem : ∀ i, 1 ≤ i → i ≤ q'.length →
        q'.getVert i ∉ insert x ((Finset.Icc l r).image t) := by
      intro i hi1 hil
      rw [hq'_get i hil, Finset.mem_insert]
      rintro (hx' | hseg')
      · have heq : q.getVert (m - 1 - i) = q.getVert (m - 1) := by rw [hx']
        have h1 : m - 1 - i ≤ q.length := by omega
        have h2 : m - 1 ≤ q.length := by omega
        have := hq_path.getVert_injOn h1 h2 heq
        omega
      · exact hq_notmem (m - 1 - i) (by omega) (hseg_sub hseg')
    have hq'_no1 : ∀ s ∈ insert x ((Finset.Icc l r).image t),
        G.Adj (q'.getVert 1) s → s = x := by
      intro s hs hadj
      have h1 : q'.getVert 1 = q.getVert (m - 2) := by
        rw [hq'_get 1 (by rw [hq'_len, hx_z]; omega), show m - 1 - 1 = m - 2 by omega]
      rw [h1] at hadj
      rcases Finset.mem_insert.mp hs with hx' | hseg'
      · exact hx'
      · exact (hk_no (m - 2) (by omega) s (hseg_sub hseg') hadj).elim
    have hq'_no : ∀ i, 2 ≤ i → i ≤ q'.length →
        ∀ s ∈ insert x ((Finset.Icc l r).image t), ¬ G.Adj (q'.getVert i) s := by
      intro i hi2 hil s hs hadj
      rw [hq'_get i hil] at hadj
      rcases Finset.mem_insert.mp hs with hx' | hseg'
      · rw [hx'] at hadj
        have hd := dist_getVert_eq_of_length_eq_dist hq_len (by omega : m - 1 - i ≤ q.length)
          (by omega : m - 1 ≤ q.length)
        have h1 : G.dist (q.getVert (m - 1 - i)) (q.getVert (m - 1)) = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        rw [hd] at h1
        unfold Nat.dist at h1
        omega
      · exact hk_no (m - 1 - i) (by omega) s (hseg_sub hseg') hadj
    have hfinal := isTree_insert_shortest_path_aux (G := G) hT1 (Finset.mem_insert_self x _)
      hq'_len hq'_notmem hq'_no1 hq'_no q'.length le_rfl
    rw [← Finset.coe_union] at hfinal
    have hcard_seg : ((Finset.Icc l r).image t).card = r - l + 1 := by
      rw [Finset.card_image_of_injOn]
      · have hc : (Finset.Icc l r).card = r - l + 1 := by
          rw [show (Finset.Icc l r).card = r + 1 - l by simp]
          omega
        exact hc
      · intro a ha b hb heq
        have hale : a ≤ 6 := by have := (Finset.mem_Icc.mp ha).2; omega
        have hble : b ≤ 6 := by have := (Finset.mem_Icc.mp hb).2; omega
        have hd2 : G.dist (t a) (t b) = Nat.dist a b := ht_dist a b hale hble
        rw [heq, SimpleGraph.dist_self] at hd2
        exact Nat.eq_of_dist_eq_zero hd2.symm
    have hcard_q : ((Finset.range q'.length).image (fun i => q'.getVert (i + 1))).card
        = q'.length := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb heq
        have ha' : a < q'.length := by simpa using ha
        have hb' : b < q'.length := by simpa using hb
        change q'.getVert (a + 1) = q'.getVert (b + 1) at heq
        have h1 : a + 1 ≤ q'.length := by omega
        have h2 : b + 1 ≤ q'.length := by omega
        rw [hq'_get (a + 1) h1, hq'_get (b + 1) h2] at heq
        have := hq_path.getVert_injOn (by omega : m - 1 - (a + 1) ≤ q.length)
          (by omega : m - 1 - (b + 1) ≤ q.length) heq
        omega
    have hdisj : Disjoint (insert x ((Finset.Icc l r).image t))
        ((Finset.range q'.length).image (fun i => q'.getVert (i + 1))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_image] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      rw [Finset.mem_range] at hi
      exact hq'_notmem (i + 1) (by omega) (by omega) ha
    have hcardF : (insert x ((Finset.Icc l r).image t)
        ∪ (Finset.range q'.length).image (fun i => q'.getVert (i + 1))).card
        = r - l + 1 + m := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_q, hq'_len, hx_z,
        Finset.card_insert_of_notMem hx_not, hcard_seg]
      omega
    have hle := le_largestInducedTreeSize_aux G hfinal
    rw [hcardF] at hle
    omega
  -- ## Building the two-sided tree when `x` sits around the middle
  have buildStraddle : ∀ (_ : i0 = 2) (_ : i1 = 4), 3 ≤ m →
      8 ≤ largestInducedTreeSize G := by
    intro hi02 hi14 hm3
    have h2I : 2 ∈ I := hi02 ▸ hi0
    have h4I : 4 ∈ I := hi14 ▸ hi1
    have hseg02 : (G.induce (↑((Finset.Icc 0 2).image t) : Set α)).IsTree :=
      hseg 0 2 (by norm_num) (by norm_num)
    have hx_not : x ∉ (Finset.Icc 0 2).image t := by
      intro h
      obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
      have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
      exact hx_notmem (hjt ▸ ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩))
    have h2mem : t 2 ∈ (Finset.Icc 0 2).image t :=
      Finset.mem_image.mpr ⟨2, by norm_num, rfl⟩
    have hx2 : G.Adj x (t 2) := ((hI_mem 2).mp h2I).2
    have huniq2 : ∀ s ∈ (Finset.Icc 0 2).image t, G.Adj x s → s = t 2 := by
      intro s hs hxs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have hjI : j ∈ I := (hI_mem j).mpr ⟨by have := (Finset.mem_Icc.mp hj).2; omega, hxs⟩
      have h1 : i0 ≤ j := hi0def.symm ▸ Finset.min'_le I j hjI
      have h2 : j ≤ 2 := (Finset.mem_Icc.mp hj).2
      have hj2 : j = 2 := le_antisymm h2 (hi02 ▸ h1)
      rw [hj2]
    have hT1 : (G.induce (↑(insert x ((Finset.Icc 0 2).image t)) : Set α)).IsTree :=
      isTree_insert_leaf G hseg02 hx_not h2mem hx2 huniq2
    -- insert `a₃ = t 4`
    have h4_adj : G.Adj (t 4) x := ((hI_mem 4).mp h4I).2.symm
    have h4_not : t 4 ∉ insert x ((Finset.Icc 0 2).image t) := by
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, ?_⟩
      · intro h
        exact hx_notmem (h ▸ ((ht_mem_iff (t 4)).mpr ⟨4, by norm_num, rfl⟩))
      · intro h
        obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
        have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
        have hd2 : G.dist (t 4) (t j) = Nat.dist 4 j := ht_dist 4 j (by norm_num) hjle
        rw [← hjt, SimpleGraph.dist_self] at hd2
        have h4j : 4 = j := Nat.eq_of_dist_eq_zero hd2.symm
        have := (Finset.mem_Icc.mp hj).2
        omega
    have h4uniq : ∀ s ∈ insert x ((Finset.Icc 0 2).image t), G.Adj (t 4) s → s = x := by
      intro s hs hxs
      rcases Finset.mem_insert.mp hs with hxe | hse
      · exact hxe
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hse
        have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
        rw [ht_adj 4 j (by norm_num) hjle] at hxs
        unfold Nat.dist at hxs
        have := (Finset.mem_Icc.mp hj).2
        omega
    have hT2 : (G.induce (↑(insert (t 4) (insert x ((Finset.Icc 0 2).image t))) : Set α)).IsTree :=
      isTree_insert_leaf G hT1 h4_not (Finset.mem_insert_self x _) h4_adj h4uniq
    -- insert `a₄ = t 5`
    have h5_adj : G.Adj (t 5) (t 4) := by
      rw [ht_adj 5 4 (by norm_num) (by norm_num)]
      unfold Nat.dist
      omega
    have h5_not : t 5 ∉ insert (t 4) (insert x ((Finset.Icc 0 2).image t)) := by
      rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hd2 : G.dist (t 5) (t 4) = Nat.dist 5 4 := ht_dist 5 4 (by norm_num) (by norm_num)
        rw [← h, SimpleGraph.dist_self] at hd2
        have := Nat.eq_of_dist_eq_zero hd2.symm
        omega
      · intro h
        exact hx_notmem (h ▸ ((ht_mem_iff (t 5)).mpr ⟨5, by norm_num, rfl⟩))
      · intro h
        obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
        have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
        have hd2 : G.dist (t 5) (t j) = Nat.dist 5 j := ht_dist 5 j (by norm_num) hjle
        rw [← hjt, SimpleGraph.dist_self] at hd2
        have h5j : 5 = j := Nat.eq_of_dist_eq_zero hd2.symm
        have := (Finset.mem_Icc.mp hj).2
        omega
    have h5uniq : ∀ s ∈ insert (t 4) (insert x ((Finset.Icc 0 2).image t)),
        G.Adj (t 5) s → s = t 4 := by
      intro s hs hxs
      rcases Finset.mem_insert.mp hs with hxe | hse
      · exact hxe
      rcases Finset.mem_insert.mp hse with hxe | hse
      · rw [hxe] at hxs
        exact absurd hxs (by
          intro h
          have h5I : 5 ∈ I := (hI_mem 5).mpr ⟨by norm_num, h.symm⟩
          have := Finset.le_max' I 5 h5I
          omega)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hse
        have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
        rw [ht_adj 5 j (by norm_num) hjle] at hxs
        unfold Nat.dist at hxs
        have := (Finset.mem_Icc.mp hj).2
        omega
    have hT3 : (G.induce (↑(insert (t 5) (insert (t 4) (insert x ((Finset.Icc 0 2).image t)))) : Set α)).IsTree :=
      isTree_insert_leaf G hT2 h5_not (Finset.mem_insert_self (t 4) _) h5_adj h5uniq
    -- insert `w = t 6`
    have h6_adj : G.Adj (t 6) (t 5) := by
      rw [ht_adj 6 5 (by norm_num) (by norm_num)]
      unfold Nat.dist
      omega
    have h6_not : t 6 ∉ insert (t 5) (insert (t 4) (insert x ((Finset.Icc 0 2).image t))) := by
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, not_or, not_or, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        have hd2 : G.dist (t 6) (t 5) = Nat.dist 6 5 := ht_dist 6 5 (by norm_num) (by norm_num)
        rw [← h, SimpleGraph.dist_self] at hd2
        have := Nat.eq_of_dist_eq_zero hd2.symm
        omega
      · intro h
        have hd2 : G.dist (t 6) (t 4) = Nat.dist 6 4 := ht_dist 6 4 (by norm_num) (by norm_num)
        rw [← h, SimpleGraph.dist_self] at hd2
        have := Nat.eq_of_dist_eq_zero hd2.symm
        omega
      · intro h
        exact hx_notmem (h ▸ ((ht_mem_iff (t 6)).mpr ⟨6, by norm_num, rfl⟩))
      · intro h
        obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
        have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
        have hd2 : G.dist (t 6) (t j) = Nat.dist 6 j := ht_dist 6 j (by norm_num) hjle
        rw [← hjt, SimpleGraph.dist_self] at hd2
        have h6j : 6 = j := Nat.eq_of_dist_eq_zero hd2.symm
        have := (Finset.mem_Icc.mp hj).2
        omega
    have h6uniq : ∀ s ∈ insert (t 5) (insert (t 4) (insert x ((Finset.Icc 0 2).image t))),
        G.Adj (t 6) s → s = t 5 := by
      intro s hs hxs
      rcases Finset.mem_insert.mp hs with hxe | hse
      · exact hxe
      rcases Finset.mem_insert.mp hse with hxe | hse
      · rw [hxe] at hxs
        exact absurd hxs (by
          rw [ht_adj 6 4 (by norm_num) (by norm_num)] at *
          unfold Nat.dist at *; omega)
      rcases Finset.mem_insert.mp hse with hxe | hse
      · rw [hxe] at hxs
        exact absurd hxs (by
          intro h
          have h6I : 6 ∈ I := (hI_mem 6).mpr ⟨by norm_num, h.symm⟩
          have := Finset.le_max' I 6 h6I
          omega)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hse
        have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
        rw [ht_adj 6 j (by norm_num) hjle] at hxs
        unfold Nat.dist at hxs
        have := (Finset.mem_Icc.mp hj).2
        omega
    have hT4 : (G.induce (↑(insert (t 6) (insert (t 5) (insert (t 4) (insert x ((Finset.Icc 0 2).image t))))) : Set α)).IsTree :=
      isTree_insert_leaf G hT3 h6_not (Finset.mem_insert_self (t 5) _) h6_adj h6uniq
    -- insert `q'_1`
    set S7 : Finset α := insert (t 6) (insert (t 5) (insert (t 4) (insert x ((Finset.Icc 0 2).image t)))) with hS7
    have hT4' : (G.induce (↑S7 : Set α)).IsTree := by rw [hS7]; exact hT4
    have hq'1 : q'.getVert 1 = q.getVert (m - 2) := by
      rw [hq'_get 1 (by rw [hq'_len, hx_z]; omega), show m - 1 - 1 = m - 2 by omega]
    have hq1_not : q'.getVert 1 ∉ S7 := by
      rw [hS7, hq'1]
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h
        have hmem : t 6 ∈ T0 := (ht_mem_iff (t 6)).mpr ⟨6, by norm_num, rfl⟩
        rw [← h] at hmem
        exact hq_notmem (m - 2) (by omega) hmem
      · intro h
        have hmem : t 5 ∈ T0 := (ht_mem_iff (t 5)).mpr ⟨5, by norm_num, rfl⟩
        rw [← h] at hmem
        exact hq_notmem (m - 2) (by omega) hmem
      · intro h
        have hmem : t 4 ∈ T0 := (ht_mem_iff (t 4)).mpr ⟨4, by norm_num, rfl⟩
        rw [← h] at hmem
        exact hq_notmem (m - 2) (by omega) hmem
      · intro h
        have heq : q.getVert (m - 2) = q.getVert (m - 1) := by rw [h]
        have h1 : m - 2 ≤ q.length := by omega
        have h2 : m - 1 ≤ q.length := by omega
        have := hq_path.getVert_injOn h1 h2 heq
        omega
      · intro h
        obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
        have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
        have hmem : t j ∈ T0 := (ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩
        rw [hjt] at hmem
        exact hq_notmem (m - 2) (by omega) hmem
    have hq1_adj : G.Adj (q'.getVert 1) x := by
      rw [hq'1]
      have h := q.adj_getVert_succ (i := m - 2) (by omega : m - 2 < q.length)
      rwa [show m - 2 + 1 = m - 1 by omega] at h
    have hq1_uniq : ∀ s ∈ S7, G.Adj (q'.getVert 1) s → s = x := by
      intro s hs hadj
      rw [hq'1] at hadj
      rw [hS7] at hs
      simp only [Finset.mem_insert] at hs
      rcases hs with h | h | h | h | h
      · rw [h] at hadj
        exact (hk_no (m - 2) (by omega) (t 6)
          ((ht_mem_iff (t 6)).mpr ⟨6, by norm_num, rfl⟩) hadj).elim
      · rw [h] at hadj
        exact (hk_no (m - 2) (by omega) (t 5)
          ((ht_mem_iff (t 5)).mpr ⟨5, by norm_num, rfl⟩) hadj).elim
      · rw [h] at hadj
        exact (hk_no (m - 2) (by omega) (t 4)
          ((ht_mem_iff (t 4)).mpr ⟨4, by norm_num, rfl⟩) hadj).elim
      · exact h
      · obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
        have hjle : j ≤ 6 := by have := (Finset.mem_Icc.mp hj).2; omega
        have hmem : t j ∈ T0 := (ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩
        rw [← hjt] at hadj
        exact (hk_no (m - 2) (by omega) (t j) hmem hadj).elim
    have hT5 := isTree_insert_leaf G hT4' hq1_not
      (by rw [hS7]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self x _)))) hq1_adj hq1_uniq
    have hseg_card : ((Finset.Icc 0 2).image t).card = 3 := by
      rw [Finset.card_image_of_injOn]
      · have hc : (Finset.Icc 0 2).card = 3 := by simp
        exact hc
      · intro a ha b hb heq
        have hale : a ≤ 6 := by have := (Finset.mem_Icc.mp ha).2; omega
        have hble : b ≤ 6 := by have := (Finset.mem_Icc.mp hb).2; omega
        have hd2 : G.dist (t a) (t b) = Nat.dist a b := ht_dist a b hale hble
        rw [heq, SimpleGraph.dist_self] at hd2
        exact Nat.eq_of_dist_eq_zero hd2.symm
    have hcard : (insert (q'.getVert 1) S7).card = 8 := by
      rw [Finset.card_insert_of_notMem hq1_not, hS7, Finset.card_insert_of_notMem h6_not,
        Finset.card_insert_of_notMem h5_not, Finset.card_insert_of_notMem h4_not,
        Finset.card_insert_of_notMem hx_not, hseg_card]
    have h8 := le_largestInducedTreeSize_aux G hT5
    rw [hcard] at h8
    exact h8
  -- ## Final dispatch
  have hx_at : ∀ c ∈ I, G.Adj x (t c) := fun c hc => ((hI_mem c).mp hc).2
  have huniq_left : ∀ s ∈ Finset.Icc 0 i0, G.Adj x (t s) → s = i0 := by
    intro s hs hxs
    have hsI : s ∈ I := (hI_mem s).mpr ⟨by have := (Finset.mem_Icc.mp hs).2; omega, hxs⟩
    have h1 := Finset.min'_le I s hsI
    have h2 := (Finset.mem_Icc.mp hs).2
    omega
  have huniq_right : ∀ s ∈ Finset.Icc i1 6, G.Adj x (t s) → s = i1 := by
    intro s hs hxs
    have hsI : s ∈ I := (hI_mem s).mpr ⟨by have := (Finset.mem_Icc.mp hs).2; omega, hxs⟩
    have h1 := Finset.le_max' I s hsI
    have h2 := (Finset.mem_Icc.mp hs).1
    omega
  by_cases hm5 : 5 ≤ m
  · by_cases hL : 3 ≤ i0 + 1
    · exact hge (buildSide 0 i0 i0 (Nat.zero_le _) hi0_le
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) (hx_at i0 hi0) huniq_left (by omega))
    · have hR : 4 ≤ 7 - i1 := by
        have h1 : i0 ≤ 1 := by omega
        omega
      exact hge (buildSide i1 6 i1 hi1_le (le_refl 6)
        (Finset.mem_Icc.mpr ⟨le_rfl, hi1_le⟩) (hx_at i1 hi1) huniq_right (by omega))
  · push Not at hm5
    have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm_cases with hm2' | hm3' | hm4'
    · -- `m = 2`
      have h2far : ∀ s ∈ I, 2 ≤ Nat.dist 3 s := by
        intro s hs
        have := hI_far s hs
        omega
      have hcase : i1 ≤ 1 ∨ 5 ≤ i0 := by
        by_cases h : i1 ≤ 1
        · exact Or.inl h
        · right
          have h1 := h2far i1 hi1
          have h0 := h2far i0 hi0
          unfold Nat.dist at h1 h0
          omega
      rcases hcase with h | h
      · exact hge (buildSide i1 6 i1 hi1_le (le_refl 6)
          (Finset.mem_Icc.mpr ⟨le_rfl, hi1_le⟩) (hx_at i1 hi1) huniq_right (by omega))
      · exact hge (buildSide 0 i0 i0 (Nat.zero_le _) hi0_le
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) (hx_at i0 hi0) huniq_left (by omega))
    · -- `m = 3`
      have h3notI : ∀ s ∈ I, s ≠ 3 := by
        intro s hs h3
        have hfar := hI_far s hs
        rw [h3] at hfar
        have h0 : Nat.dist 3 3 = 0 := by unfold Nat.dist; omega
        rw [h0] at hfar
        omega
      by_cases hL : 5 ≤ i0 + 1
      · exact hge (buildSide 0 i0 i0 (Nat.zero_le _) hi0_le
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) (hx_at i0 hi0) huniq_left (by omega))
      · by_cases hR : 5 ≤ 7 - i1
        · exact hge (buildSide i1 6 i1 hi1_le (le_refl 6)
            (Finset.mem_Icc.mpr ⟨le_rfl, hi1_le⟩) (hx_at i1 hi1) huniq_right (by omega))
        · have hi02 : i0 = 2 := by
            have h1 : i0 ≤ 3 := by omega
            have h2 : 3 ≤ i1 := by omega
            have h3 : i0 ≠ 3 := h3notI i0 hi0
            have h4 : i1 ≠ 3 := h3notI i1 hi1
            omega
          have hi14 : i1 = 4 := by
            have h1 : 3 ≤ i1 := by omega
            have h2 : i1 ≠ 3 := h3notI i1 hi1
            have h3 : i1 ≤ 4 := by
              have h := (Nat.sub_le_iff_le_add).mp hspan
              omega
            omega
          exact hge (buildStraddle hi02 hi14 (by omega))
    · -- `m = 4`
      by_cases hL : 4 ≤ i0 + 1
      · exact hge (buildSide 0 i0 i0 (Nat.zero_le _) hi0_le
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) (hx_at i0 hi0) huniq_left (by omega))
      · by_cases hR : 4 ≤ 7 - i1
        · exact hge (buildSide i1 6 i1 hi1_le (le_refl 6)
            (Finset.mem_Icc.mpr ⟨le_rfl, hi1_le⟩) (hx_at i1 hi1) huniq_right (by omega))
        · have hi02 : i0 = 2 := by omega
          have hi14 : i1 = 4 := by omega
          exact hge (buildStraddle hi02 hi14 (by omega))

end ProofGen.Conjecture84
