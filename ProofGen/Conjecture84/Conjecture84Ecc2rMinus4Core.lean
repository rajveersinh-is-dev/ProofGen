module

public import ProofGen.Conjecture84.Conjecture84Rad4Ecc5
public import ProofGen.Conjecture84.Conjecture84General
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

/-!
# Written on the Wall II — Conjecture 84, `rad = r ≥ 4`, `ecc(v) = 2r - 4` Reduction to `(S1)`

For a finite simple connected graph `G` on a nontrivial vertex type, with `(radius G).toNat = r`
(`4 ≤ r`), a leaf `u` whose unique neighbour is `v`, and `(eccentricity G v).toNat = 2 * r - 4`,
we prove that if `largestInducedTreeSize G < 2 * r`, then `G` must realize the single span-1
residual configuration `S1Config G r u v`:
- An induced path `T0` of `2 * r - 2` vertices (`t 0 = u, t 1 = v, ..., t (2 * r - 3) = w`),
- A far vertex `z` outside `T0` at distance `m = k + 2` (`1 ≤ k ≤ r - 2`) from `T0`,
- A shortest path `q` from `z` to `T0` whose penultimate vertex `x = q.getVert (k + 1)`
  has neighbours `{t k, t (k + 1)}` in `T0`,
- An induced `(2 * r - 1)`-vertex path `P = [k+1, 2r-3] ∪ {x, q_k, ..., q_1, z}` such that
  `t k ∉ P` has neighbours `{x, t (k + 1)}` in `P`, and `{t 0, ..., t (k - 1)}` have no
  neighbours in `P`.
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

/-- The single span-1 residual configuration `(S1)` for `rad = r ≥ 4`, `ecc(v) = 2r - 4`. -/
structure S1Config {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (r : ℕ) (u v : α) where
  t : ℕ → α
  ht_zero : t 0 = u
  ht_one : t 1 = v
  ht_dist : ∀ i j, i ≤ 2 * r - 3 → j ≤ 2 * r - 3 → G.dist (t i) (t j) = Nat.dist i j
  k : ℕ
  hk1 : 1 ≤ k
  hkr : k ≤ r - 2
  z : α
  tstar : α
  q : G.Walk z tstar
  hq_path : q.IsPath
  hq_len_dist : q.length = G.dist z tstar
  hq_len : q.length = k + 2
  hq_dist : ∀ i, i ≤ q.length → G.dist z (q.getVert i) = i
  x : α
  hx_eq : x = q.getVert (k + 1)
  hx_adj_succ : G.Adj x (t (k + 1))
  hx_R_nbrs : ∀ j, k + 1 ≤ j → j ≤ 2 * r - 3 → G.Adj x (t j) → j = k + 1
  P : Finset α
  hP_def : P = (Finset.Icc (k + 1) (2 * r - 3)).image t ∪
    insert x ((Finset.range (k + 1)).image q.getVert)
  hP_tree : (G.induce (↑P : Set α)).IsTree
  hP_card : P.card = 2 * r - 1
  htk_not_P : t k ∉ P
  htk_adj_x : G.Adj (t k) x
  htk_adj_succ : G.Adj (t k) (t (k + 1))
  htk_nbrs : ∀ y ∈ P, G.Adj (t k) y → y = x ∨ y = t (k + 1)
  hk_no_T0 : ∀ a ≤ k, ∀ j ≤ 2 * r - 3, ¬ G.Adj (q.getVert a) (t j)
  hQ_no_P : ∀ j ≤ k - 1, ∀ y ∈ P, ¬ G.Adj (t j) y

/-- **Reduction of `rad = r ≥ 4`, `ecc(v) = 2r - 4` to `(S1)`.**
If `largestInducedTreeSize G < 2 * r`, then `G` realizes `S1Config G r u v`. -/
theorem ecc_two_mul_rad_sub_four_reduces_to_S1
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) {r : ℕ} (hr : 4 ≤ r)
    (hrad : (radius G).toNat = r)
    {u v : α} (huv : G.Adj u v) (huniq : ∀ w, G.Adj u w → w = v)
    (hecc : (eccentricity G v).toNat = 2 * r - 4)
    (hlt : largestInducedTreeSize G < 2 * r) :
    Nonempty (S1Config G r u v) := by
  classical
  haveI : Nonempty α := hconn.nonempty
  have hrpos : 0 < r := by omega
  have hrad_ne : radius G ≠ ⊤ := radius_ne_top G hconn
  have hradEq : radius G = (r : ℕ∞) := by
    rw [← ENat.natCast_toNat hrad_ne, hrad]
  have hecc_ne : eccentricity G v ≠ ⊤ := eccentricity_ne_top G hconn v
  have heccEq : eccentricity G v = ((2 * r - 4 : ℕ) : ℕ∞) := by
    rw [← ENat.natCast_toNat hecc_ne, hecc]
  -- Farthest vertex `w` from `v`
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun x => G.edist v x)
  have hw_ecc : G.edist v w = eccentricity G v := hw.symm.trans rfl
  have hvw : G.dist v w = 2 * r - 4 := by
    have h1 : G.dist v w = (G.edist v w).toNat := rfl
    rw [h1, hw_ecc, heccEq]
    rfl
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v w
  have hp_len' : p.length = 2 * r - 4 := by rw [hp_len, hvw]
  -- Indexed path `t 0 = u`, `t (i+1) = p.getVert i`
  let t : ℕ → α := fun i => if i = 0 then u else p.getVert (i - 1)
  have t_zero : t 0 = u := by simp [t]
  have t_succ : ∀ i, t (i + 1) = p.getVert i := by intro i; simp [t]
  have t_one : t 1 = v := by rw [t_succ 0, p.getVert_zero]
  have hu_ne_w : u ≠ w := by
    intro h
    have h1 : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm
    rw [h, hvw] at h1
    omega
  have hns : (G.neighborSet u).Subsingleton := by
    intro a ha b hb
    exact (huniq a ha).trans (huniq b hb).symm
  have hu_notmem : u ∉ p.support.toFinset := by
    rw [List.mem_toFinset]
    exact hp_path.isTrail.notMem_support_of_subsingleton_neighborSet huv.ne hu_ne_w hns
  set T0 : Finset α := insert u p.support.toFinset with hT0
  have hT0tree : (G.induce (↑T0 : Set α)).IsTree := by
    have h := isTree_insert_leaf G (induced_shortest_path_isTree G hp_path hp_len)
      hu_notmem (by rw [List.mem_toFinset]; exact p.start_mem_support) huv
      (fun x _ hx => huniq x hx)
    rwa [hT0]
  have hT0card : T0.card = 2 * r - 2 := by
    rw [hT0, Finset.card_insert_of_notMem hu_notmem,
      List.toFinset_card_of_nodup ((p.isPath_def).mp hp_path), SimpleGraph.Walk.length_support,
      hp_len']
    omega
  have ht_mem_iff : ∀ x, x ∈ T0 ↔ ∃ j ≤ 2 * r - 3, t j = x := by
    intro x
    rw [hT0, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro (rfl | hx)
      · exact ⟨0, by omega, t_zero⟩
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
  have hdist_p : ∀ k ≤ p.length, G.dist v (p.getVert k) = k := by
    intro k hk
    have h := dist_getVert_eq_of_length_eq_dist hp_len (i := 0) (j := k) (by omega) hk
    rw [show p.getVert 0 = v from p.getVert_zero, Nat.dist_eq_sub_of_le (Nat.zero_le k),
      Nat.sub_zero] at h
    exact h
  have ht_dist : ∀ i j, i ≤ 2 * r - 3 → j ≤ 2 * r - 3 → G.dist (t i) (t j) = Nat.dist i j := by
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
  have ht_adj : ∀ i j, i ≤ 2 * r - 3 → j ≤ 2 * r - 3 → (G.Adj (t i) (t j) ↔ Nat.dist i j = 1) := by
    intro i j hi hj
    constructor
    · intro hadj
      have h1 : G.dist (t i) (t j) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      rwa [ht_dist i j hi hj] at h1
    · intro h
      exact SimpleGraph.dist_eq_one_iff_adj.mp (by rw [ht_dist i j hi hj, h])
  -- Centre `c = r - 1` and far vertex `z`
  let c : ℕ := r - 1
  have hc_le : c ≤ 2 * r - 3 := by omega
  have hc_ecc : (r : ℕ∞) ≤ eccentricity G (t c) := by
    have hle : radius G ≤ eccentricity G (t c) := Finset.inf_le (Finset.mem_univ _)
    rwa [hradEq] at hle
  have hr_bot : (⊥ : ℕ∞) < (r : ℕ∞) := by
    calc (⊥ : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
      _ < (r : ℕ∞) := by exact_mod_cast hrpos
  obtain ⟨z, -, hz⟩ := (Finset.le_sup_iff (a := (r : ℕ∞)) hr_bot).mp hc_ecc
  have hzdist : r ≤ G.dist (t c) z := by
    have hcoe : ((G.dist (t c) z : ℕ) : ℕ∞) = G.edist (t c) z :=
      (hconn _ _).coe_dist_eq_edist
    have h4 : (r : ℕ∞) ≤ ((G.dist (t c) z : ℕ) : ℕ∞) := hz.trans_eq hcoe.symm
    exact ENat.natCast_le_natCast.mp h4
  have ht_dist_c : ∀ j ≤ 2 * r - 3, G.dist (t c) (t j) = Nat.dist c j :=
    fun j hj => ht_dist c j hc_le hj
  have hz_notmem : z ∉ T0 := by
    intro hmem
    obtain ⟨j, hj, hjt⟩ := (ht_mem_iff z).mp hmem
    have hdj : G.dist (t c) z = Nat.dist c j := by rw [← hjt]; exact ht_dist_c j hj
    rw [hdj] at hzdist
    unfold Nat.dist at hzdist
    omega
  -- Wait: here `max_j Nat.dist c j = r - 1`, wait: `d(t c, t j) ≤ r - 1`!
  -- Could `z` be adjacent to `t j`? `d(t c, z) ≤ (r - 1) + 1 = r`, wait: CAN `z` be adjacent to `t 0` or `t 1`?
  -- Wait: `c = r - 1`, `Nat.dist (r - 1) 0 = r - 1`, `Nat.dist (r - 1) 1 = r - 2`, `Nat.dist (r - 1) (2r - 3) = r - 2`!
  -- So ONLY `j = 0` has `Nat.dist c j = r - 1`, and `t 0 = u` has unique neighbor `v = t 1`!
  have hz_no_adj : ∀ s ∈ T0, ¬ G.Adj z s := by
    intro s hs hzs
    obtain ⟨j, hj, rfl⟩ := (ht_mem_iff s).mp hs
    have h1 : G.dist (t c) z ≤ Nat.dist c j + 1 := by
      calc G.dist (t c) z ≤ G.dist (t c) (t j) + G.dist (t j) z := hconn.dist_triangle
        _ = Nat.dist c j + G.dist (t j) z := by rw [ht_dist_c j hj]
        _ = Nat.dist c j + 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hzs.symm]
    have h2 : Nat.dist c j ≤ r - 1 := by unfold Nat.dist; omega
    have hj0 : j = 0 := by unfold Nat.dist at h1; omega
    subst hj0
    rw [t_zero] at hzs
    have hzv : z = v := huniq z hzs.symm
    exact hz_notmem (hzv ▸ ((ht_mem_iff v).mpr ⟨1, by omega, t_one⟩))
  -- Nearest point `tstar` of `T0` and shortest path `q : z → tstar`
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
  set x : α := q.getVert (m - 1) with hx
  have hx_notmem : x ∉ T0 := hq_notmem (m - 1) (by omega)
  have hq_last : q.getVert m = tstar := by rw [← hq_lenm]; exact q.getVert_length
  have hx_adj_tstar : G.Adj x tstar := by
    have h := q.adj_getVert_succ (i := m - 1) (by omega : m - 1 < q.length)
    rwa [show m - 1 + 1 = m by omega, hq_last] at h
  have hx_z : G.dist x z = m - 1 := by
    have h := hq_dist (m - 1) (by omega)
    rwa [SimpleGraph.dist_comm] at h
  have hk_no : ∀ k, k ≤ m - 2 → ∀ s ∈ T0, ¬ G.Adj (q.getVert k) s := by
    intro k hk s hs hadj
    have hmin := htstar_min s hs
    have hdz : G.dist z (q.getVert k) = k := hq_dist k (by omega)
    have hle : G.dist z s ≤ G.dist z (q.getVert k) + G.dist (q.getVert k) s :=
      hconn.dist_triangle
    rw [hdz, SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hle
    omega
  -- Index set `I = {i | x ~ t i}`
  let I : Finset ℕ := (Finset.range (2 * r - 2)).filter (fun i => G.Adj x (t i))
  have hI_mem : ∀ i, i ∈ I ↔ i ≤ 2 * r - 3 ∧ G.Adj x (t i) := by
    intro i
    simp only [I, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have hI_nonempty : I.Nonempty := by
    obtain ⟨j, hj, hjt⟩ := (ht_mem_iff tstar).mp htstar_mem
    exact ⟨j, (hI_mem j).mpr ⟨hj, by rw [hjt]; exact hx_adj_tstar⟩⟩
  have h0_not_I : 0 ∉ I := by
    intro h0
    have hadj : G.Adj x (t 0) := ((hI_mem 0).mp h0).2
    rw [t_zero] at hadj
    have hxv : x = v := huniq x hadj.symm
    exact hx_notmem (hxv ▸ ((ht_mem_iff v).mpr ⟨1, by omega, t_one⟩))
  -- If `I.card = 1`, `T0 ∪ {x, q.getVert (m - 2)}` is a `2 * r`-tree (contradicts `hlt`)
  have hI_card : 2 ≤ I.card := by
    rcases Nat.lt_or_ge I.card 2 with h | h
    · exfalso
      have hpos : 0 < I.card := Finset.card_pos.mpr hI_nonempty
      have h1 : I.card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hiI : i ∈ I := by rw [hi]; exact Finset.mem_singleton_self i
      have hi_le : i ≤ 2 * r - 3 := ((hI_mem i).mp hiI).1
      have hti : t i ∈ T0 := (ht_mem_iff (t i)).mpr ⟨i, hi_le, rfl⟩
      have hxi : G.Adj x (t i) := ((hI_mem i).mp hiI).2
      have hx_uniq : ∀ s ∈ T0, G.Adj x s → s = t i := by
        intro s hs hxs
        obtain ⟨j, hj, rfl⟩ := (ht_mem_iff s).mp hs
        have hjI : j ∈ I := (hI_mem j).mpr ⟨hj, hxs⟩
        rw [hi, Finset.mem_singleton] at hjI
        rw [hjI]
      have hT1 : (G.induce (↑(insert x T0) : Set α)).IsTree :=
        isTree_insert_leaf G hT0tree hx_notmem hti hxi hx_uniq
      set y : α := q.getVert (m - 2) with hy
      have hy_not : y ∉ insert x T0 := by
        rw [Finset.mem_insert, not_or]
        refine ⟨?_, hq_notmem (m - 2) (by omega)⟩
        intro heq
        have h1' : m - 2 ≤ q.length := by omega
        have h2' : m - 1 ≤ q.length := by omega
        have := hq_path.getVert_injOn h1' h2' heq
        omega
      have hy_adj : G.Adj y x := by
        have h' := q.adj_getVert_succ (i := m - 2) (by omega : m - 2 < q.length)
        rwa [show m - 2 + 1 = m - 1 by omega] at h'
      have hy_uniq : ∀ s ∈ insert x T0, G.Adj y s → s = x := by
        intro s hs hys
        rcases Finset.mem_insert.mp hs with hxe | hsT0
        · exact hxe
        · exact (hk_no (m - 2) (by omega) s hsT0 hys).elim
      have hT2 : (G.induce (↑(insert y (insert x T0)) : Set α)).IsTree :=
        isTree_insert_leaf G hT1 hy_not (Finset.mem_insert_self x T0) hy_adj hy_uniq
      have hcard2 : (insert y (insert x T0)).card = 2 * r := by
        rw [Finset.card_insert_of_notMem hy_not, Finset.card_insert_of_notMem hx_notmem, hT0card]
        omega
      have hle := le_largestInducedTreeSize_aux G hT2
      rw [hcard2] at hle
      omega
    · exact h
  set i0 : ℕ := I.min' hI_nonempty with hi0def
  set i1 : ℕ := I.max' hI_nonempty with hi1def
  have hi0 : i0 ∈ I := Finset.min'_mem I hI_nonempty
  have hi1 : i1 ∈ I := Finset.max'_mem I hI_nonempty
  have hi0_ge1 : 1 ≤ i0 := by
    by_contra h0
    have : i0 = 0 := by omega
    exact h0_not_I (this ▸ hi0)
  have hi0_le : i0 ≤ 2 * r - 3 := ((hI_mem i0).mp hi0).1
  have hi1_le : i1 ≤ 2 * r - 3 := ((hI_mem i1).mp hi1).1
  have hi0_lt_i1 : i0 < i1 := by
    by_contra hle
    have hi0_eq_i1 : i0 = i1 := le_antisymm (Finset.min'_le I i1 hi1) (by omega)
    have hI1 : I.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha1 := Finset.min'_le I a ha
      have ha2 := Finset.le_max' I a ha
      have hb1 := Finset.min'_le I b hb
      have hb2 := Finset.le_max' I b hb
      omega
    omega
  have hspan : i1 - i0 ≤ 2 := by
    have h0 : G.Adj x (t i0) := ((hI_mem i0).mp hi0).2
    have h1 : G.Adj x (t i1) := ((hI_mem i1).mp hi1).2
    have hle : G.dist (t i0) (t i1) ≤ 2 := by
      have e1 : G.dist (t i0) x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h0.symm
      have e2 : G.dist x (t i1) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h1
      have h3 := hconn.dist_triangle (u := t i0) (v := x) (w := t i1)
      omega
    rw [ht_dist i0 i1 hi0_le hi1_le, Nat.dist_eq_sub_of_le (le_of_lt hi0_lt_i1)] at hle
    omega
  have hI_far : ∀ s ∈ I, r - m ≤ Nat.dist c s := by
    intro s hs
    have hxs : G.Adj x (t s) := ((hI_mem s).mp hs).2
    have hs_le : s ≤ 2 * r - 3 := ((hI_mem s).mp hs).1
    have h1 : G.dist (t c) z ≤ G.dist (t c) (t s) + G.dist (t s) x + G.dist x z := by
      have h2 : G.dist (t c) z ≤ G.dist (t c) (t s) + G.dist (t s) z := hconn.dist_triangle
      have h3 : G.dist (t s) z ≤ G.dist (t s) x + G.dist x z := hconn.dist_triangle
      omega
    rw [ht_dist_c s hs_le, SimpleGraph.dist_eq_one_iff_adj.mpr hxs.symm, hx_z] at h1
    omega
  -- Segments of `T0` induce trees
  have hseg : ∀ l r', l ≤ r' → r' ≤ 2 * r - 3 →
      (G.induce (↑((Finset.Icc l r').image t) : Set α)).IsTree := by
    have aux : ∀ d l r', r' - l = d → l ≤ r' → r' ≤ 2 * r - 3 →
        (G.induce (↑((Finset.Icc l r').image t) : Set α)).IsTree := by
      intro d
      induction d with
      | zero =>
        intro l r' hd hlr hr'
        have hrl : r' = l := by omega
        rw [hrl, Finset.Icc_self, Finset.image_singleton]
        haveI : Nonempty ↥(({t l} : Finset α) : Set α) := ⟨⟨t l, Finset.mem_singleton_self _⟩⟩
        haveI : Subsingleton ↥(({t l} : Finset α) : Set α) :=
          ⟨fun a b => Subtype.ext (by
            have ha : a.1 = t l := by simpa using a.2
            have hb : b.1 = t l := by simpa using b.2
            rw [ha, hb])⟩
        exact SimpleGraph.IsTree.of_subsingleton
      | succ d ih =>
        intro l r' hd hlr hr'
        have hlr' : l ≤ r' - 1 := by omega
        have hr'' : r' - 1 ≤ 2 * r - 3 := by omega
        have hd' : r' - 1 - l = d := by omega
        have hprev := ih l (r' - 1) hd' hlr' hr''
        have hIcc : Finset.Icc l r' = insert r' (Finset.Icc l (r' - 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.image_insert]
        have hx_not : t r' ∉ (Finset.Icc l (r' - 1)).image t := by
          intro h
          obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
          have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
          have hd2 : G.dist (t r') (t j) = Nat.dist r' j := ht_dist r' j hr' hjle
          rw [← hjt, SimpleGraph.dist_self] at hd2
          have hrj : r' = j := Nat.eq_of_dist_eq_zero hd2.symm
          have := (Finset.mem_Icc.mp hj).2
          omega
        have hattach : t (r' - 1) ∈ (Finset.Icc l (r' - 1)).image t :=
          Finset.mem_image.mpr ⟨r' - 1, Finset.mem_Icc.mpr ⟨hlr', le_rfl⟩, rfl⟩
        have hadj : G.Adj (t r') (t (r' - 1)) := by
          rw [ht_adj r' (r' - 1) hr' (by omega)]
          unfold Nat.dist
          omega
        have huniq_seg : ∀ s ∈ (Finset.Icc l (r' - 1)).image t, G.Adj (t r') s → s = t (r' - 1) := by
          intro s hs hxs
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
          have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
          rw [ht_adj r' j hr' hjle] at hxs
          have hjr : j ≤ r' := by have := (Finset.mem_Icc.mp hj).2; omega
          rw [Nat.dist_eq_sub_of_le_right hjr] at hxs
          have : r' - 1 = j := by omega
          rw [this]
        exact isTree_insert_leaf G hprev hx_not hattach hadj huniq_seg
    intro l r' hlr hr'
    exact aux (r' - l) l r' rfl hlr hr'
  -- Shortest path `q' : x → z`
  set q' : G.Walk x z := (q.take (m - 1)).reverse with hq'def
  have hq'_len : q'.length = G.dist x z := by
    rw [hq'def, SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.take_length,
      Nat.min_eq_left (by omega : m - 1 ≤ q.length), hx_z]
  have hq'_get : ∀ i, i ≤ q'.length → q'.getVert i = q.getVert (m - 1 - i) := by
    intro i hi
    rw [hq'def, SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.take_length,
      Nat.min_eq_left (by omega : m - 1 ≤ q.length), SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right (by omega : m - 1 - i ≤ m - 1)]
  -- `buildSide`: segment `[l, r']` + `x` + `q'` gives `r' - l + 1 + m` vertices
  have buildSide : ∀ (l r' cidx : ℕ), l ≤ r' → r' ≤ 2 * r - 3 → cidx ∈ Finset.Icc l r' →
      G.Adj x (t cidx) → (∀ s ∈ Finset.Icc l r', G.Adj x (t s) → s = cidx) →
      2 * r ≤ r' - l + 1 + m → False := by
    intro l r' cidx hlr hr' hc hxc huniqc hlen
    have hsegT : (G.induce (↑((Finset.Icc l r').image t) : Set α)).IsTree := hseg l r' hlr hr'
    have hx_not : x ∉ (Finset.Icc l r').image t := by
      intro h
      obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
      have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
      exact hx_notmem (hjt ▸ ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩))
    have hc_mem : t cidx ∈ (Finset.Icc l r').image t := Finset.mem_image.mpr ⟨cidx, hc, rfl⟩
    have hxuniq : ∀ s ∈ (Finset.Icc l r').image t, G.Adj x s → s = t cidx := by
      intro s hs hxs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      rw [huniqc j hj hxs]
    have hT1 : (G.induce (↑(insert x ((Finset.Icc l r').image t)) : Set α)).IsTree :=
      isTree_insert_leaf G hsegT hx_not hc_mem hxc hxuniq
    have hseg_sub : ((Finset.Icc l r').image t) ⊆ T0 := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      exact (ht_mem_iff (t j)).mpr ⟨j, by have := (Finset.mem_Icc.mp hj).2; omega, rfl⟩
    have hq'_notmem : ∀ i, 1 ≤ i → i ≤ q'.length →
        q'.getVert i ∉ insert x ((Finset.Icc l r').image t) := by
      intro i hi1 hil
      rw [hq'_get i hil, Finset.mem_insert]
      rintro (hx' | hseg')
      · have heq : q.getVert (m - 1 - i) = q.getVert (m - 1) := by rw [hx']
        have h1 : m - 1 - i ≤ q.length := by omega
        have h2 : m - 1 ≤ q.length := by omega
        have := hq_path.getVert_injOn h1 h2 heq
        omega
      · exact hq_notmem (m - 1 - i) (by omega) (hseg_sub hseg')
    have hq'_no1 : ∀ s ∈ insert x ((Finset.Icc l r').image t),
        G.Adj (q'.getVert 1) s → s = x := by
      intro s hs hadj
      have h1 : q'.getVert 1 = q.getVert (m - 2) := by
        rw [hq'_get 1 (by rw [hq'_len, hx_z]; omega), show m - 1 - 1 = m - 2 by omega]
      rw [h1] at hadj
      rcases Finset.mem_insert.mp hs with hx' | hseg'
      · exact hx'
      · exact (hk_no (m - 2) (by omega) s (hseg_sub hseg') hadj).elim
    have hq'_no : ∀ i, 2 ≤ i → i ≤ q'.length →
        ∀ s ∈ insert x ((Finset.Icc l r').image t), ¬ G.Adj (q'.getVert i) s := by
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
    have hcard_seg : ((Finset.Icc l r').image t).card = r' - l + 1 := by
      rw [Finset.card_image_of_injOn]
      · have hc' : (Finset.Icc l r').card = r' - l + 1 := by
          rw [show (Finset.Icc l r').card = r' + 1 - l by simp]
          omega
        exact hc'
      · intro a ha b hb heq
        have hale : a ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp ha).2; omega
        have hble : b ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hb).2; omega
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
    have hdisj : Disjoint (insert x ((Finset.Icc l r').image t))
        ((Finset.range q'.length).image (fun i => q'.getVert (i + 1))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_image] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      rw [Finset.mem_range] at hi
      exact hq'_notmem (i + 1) (by omega) (by omega) ha
    have hcardF : (insert x ((Finset.Icc l r').image t)
        ∪ (Finset.range q'.length).image (fun i => q'.getVert (i + 1))).card
        = r' - l + 1 + m := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_q, hq'_len, hx_z,
        Finset.card_insert_of_notMem hx_not, hcard_seg]
      omega
    have hle := le_largestInducedTreeSize_aux G hfinal
    rw [hcardF] at hle
    omega
  -- `buildStraddle`: when `i1 = i0 + 2` and `3 ≤ m`, `[0, i0] ∪ {x} ∪ [i1, 2r-3] ∪ {q'_1, q'_2}` has `2r` vertices
  have buildStraddle : i1 = i0 + 2 → 3 ≤ m → False := by
    intro hgap hm3
    have hseg_left : (G.induce (↑((Finset.Icc 0 i0).image t) : Set α)).IsTree :=
      hseg 0 i0 (Nat.zero_le _) hi0_le
    have hx_not_left : x ∉ (Finset.Icc 0 i0).image t := by
      intro h
      obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
      have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
      exact hx_notmem (hjt ▸ ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩))
    have hi0_mem : t i0 ∈ (Finset.Icc 0 i0).image t :=
      Finset.mem_image.mpr ⟨i0, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, rfl⟩
    have hx_left : G.Adj x (t i0) := ((hI_mem i0).mp hi0).2
    have huniq_left_seg : ∀ s ∈ (Finset.Icc 0 i0).image t, G.Adj x s → s = t i0 := by
      intro s hs hxs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have hjI : j ∈ I := (hI_mem j).mpr ⟨by have := (Finset.mem_Icc.mp hj).2; omega, hxs⟩
      have h1 : i0 ≤ j := hi0def.symm ▸ Finset.min'_le I j hjI
      have h2 : j ≤ i0 := (Finset.mem_Icc.mp hj).2
      rw [le_antisymm h2 h1]
    have hT1 : (G.induce (↑(insert x ((Finset.Icc 0 i0).image t)) : Set α)).IsTree :=
      isTree_insert_leaf G hseg_left hx_not_left hi0_mem hx_left huniq_left_seg
    -- Insert `t i1, ..., t k` inductively for `i1 ≤ k ≤ 2 * r - 3`
    have hright_chain : ∀ d k, k - i1 = d → i1 ≤ k → k ≤ 2 * r - 3 →
        (G.induce (↑(insert x ((Finset.Icc 0 i0).image t) ∪ (Finset.Icc i1 k).image t) :
          Set α)).IsTree := by
      intro d
      induction d with
      | zero =>
        intro k hd hik hk_le
        have hki1 : k = i1 := by omega
        subst k
        have hIcc : (Finset.Icc i1 i1).image t = {t i1} := by
          rw [Finset.Icc_self, Finset.image_singleton]
        rw [hIcc, Finset.union_singleton]
        have hi1_adj : G.Adj (t i1) x := ((hI_mem i1).mp hi1).2.symm
        have hi1_not : t i1 ∉ insert x ((Finset.Icc 0 i0).image t) := by
          rw [Finset.mem_insert, not_or]
          refine ⟨?_, ?_⟩
          · intro h
            exact hx_notmem (h ▸ ((ht_mem_iff (t i1)).mpr ⟨i1, hi1_le, rfl⟩))
          · intro h
            obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
            have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
            have hd2 : G.dist (t i1) (t j) = Nat.dist i1 j := ht_dist i1 j hi1_le hjle
            rw [← hjt, SimpleGraph.dist_self] at hd2
            have := Nat.eq_of_dist_eq_zero hd2.symm
            have := (Finset.mem_Icc.mp hj).2
            omega
        have hi1_uniq : ∀ s ∈ insert x ((Finset.Icc 0 i0).image t), G.Adj (t i1) s → s = x := by
          intro s hs hxs
          rcases Finset.mem_insert.mp hs with hxe | hse
          · exact hxe
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hse
            have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
            rw [ht_adj i1 j hi1_le hjle] at hxs
            unfold Nat.dist at hxs
            have := (Finset.mem_Icc.mp hj).2
            omega
        exact isTree_insert_leaf G hT1 hi1_not (Finset.mem_insert_self x _) hi1_adj hi1_uniq
      | succ d ih =>
        intro k hd hik hk_le
        have hik' : i1 ≤ k - 1 := by omega
        have hk' : k - 1 ≤ 2 * r - 3 := by omega
        have hd' : k - 1 - i1 = d := by omega
        have hprev := ih (k - 1) hd' hik' hk'
        have hIcc : Finset.Icc i1 k = insert k (Finset.Icc i1 (k - 1)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.image_insert, Finset.union_insert]
        have hk_not : t k ∉ insert x ((Finset.Icc 0 i0).image t) ∪
            (Finset.Icc i1 (k - 1)).image t := by
          rw [Finset.mem_union, Finset.mem_insert, not_or, not_or]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro h
            exact hx_notmem (h ▸ ((ht_mem_iff (t k)).mpr ⟨k, hk_le, rfl⟩))
          · intro h
            obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
            have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
            have hd2 : G.dist (t k) (t j) = Nat.dist k j := ht_dist k j hk_le hjle
            rw [← hjt, SimpleGraph.dist_self] at hd2
            have := Nat.eq_of_dist_eq_zero hd2.symm
            have := (Finset.mem_Icc.mp hj).2
            omega
          · intro h
            obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
            have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
            have hd2 : G.dist (t k) (t j) = Nat.dist k j := ht_dist k j hk_le hjle
            rw [← hjt, SimpleGraph.dist_self] at hd2
            have := Nat.eq_of_dist_eq_zero hd2.symm
            have := (Finset.mem_Icc.mp hj).2
            omega
        have hk_attach : t (k - 1) ∈ insert x ((Finset.Icc 0 i0).image t) ∪
            (Finset.Icc i1 (k - 1)).image t :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k - 1, Finset.mem_Icc.mpr ⟨hik', le_rfl⟩, rfl⟩)
        have hk_adj : G.Adj (t k) (t (k - 1)) := by
          rw [ht_adj k (k - 1) hk_le hk']
          unfold Nat.dist
          omega
        have hk_uniq : ∀ s ∈ insert x ((Finset.Icc 0 i0).image t) ∪
            (Finset.Icc i1 (k - 1)).image t, G.Adj (t k) s → s = t (k - 1) := by
          intro s hs hxs
          rcases Finset.mem_union.mp hs with hL | hR
          · rcases Finset.mem_insert.mp hL with hxe | hse
            · rw [hxe] at hxs
              exfalso
              have hkI : k ∈ I := (hI_mem k).mpr ⟨hk_le, hxs.symm⟩
              have hle := hi1def.symm ▸ Finset.le_max' I k hkI
              omega
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hse
              have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
              rw [ht_adj k j hk_le hjle] at hxs
              unfold Nat.dist at hxs
              have := (Finset.mem_Icc.mp hj).2
              omega
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hR
            have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
            rw [ht_adj k j hk_le hjle] at hxs
            have hjk : j ≤ k := by have := (Finset.mem_Icc.mp hj).2; omega
            rw [Nat.dist_eq_sub_of_le_right hjk] at hxs
            have : k - 1 = j := by omega
            rw [this]
        exact isTree_insert_leaf G hprev hk_not hk_attach hk_adj hk_uniq
    set S_str : Finset α :=
      insert x ((Finset.Icc 0 i0).image t) ∪ (Finset.Icc i1 (2 * r - 3)).image t with hS_str
    have hT_str : (G.induce (↑S_str : Set α)).IsTree :=
      hright_chain (2 * r - 3 - i1) (2 * r - 3) rfl hi1_le le_rfl
    -- Insert `q'.getVert 1` and `q'.getVert 2`
    have hq'1 : q'.getVert 1 = q.getVert (m - 2) := by
      rw [hq'_get 1 (by rw [hq'_len, hx_z]; omega), show m - 1 - 1 = m - 2 by omega]
    have hq'2 : q'.getVert 2 = q.getVert (m - 3) := by
      rw [hq'_get 2 (by rw [hq'_len, hx_z]; omega), show m - 1 - 2 = m - 3 by omega]
    have hq1_not : q'.getVert 1 ∉ S_str := by
      rw [hS_str, hq'1, Finset.mem_union, Finset.mem_insert, not_or, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h
        have := hq_path.getVert_injOn (by omega : m - 2 ≤ q.length) (by omega : m - 1 ≤ q.length) h
        omega
      · intro h
        obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
        have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
        exact hq_notmem (m - 2) (by omega) (hjt ▸ ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩))
      · intro h
        obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
        have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
        exact hq_notmem (m - 2) (by omega) (hjt ▸ ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩))
    have hq1_adj : G.Adj (q'.getVert 1) x := by
      rw [hq'1]
      have h := q.adj_getVert_succ (i := m - 2) (by omega : m - 2 < q.length)
      rwa [show m - 2 + 1 = m - 1 by omega] at h
    have hq1_uniq : ∀ s ∈ S_str, G.Adj (q'.getVert 1) s → s = x := by
      intro s hs hadj
      rw [hq'1] at hadj
      rw [hS_str] at hs
      rcases Finset.mem_union.mp hs with hL | hR
      · rcases Finset.mem_insert.mp hL with hxe | hse
        · exact hxe
        · obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp hse
          have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
          exact (hk_no (m - 2) (by omega) (t j) ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩) (hjt ▸ hadj)).elim
      · obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp hR
        have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
        exact (hk_no (m - 2) (by omega) (t j) ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩) (hjt ▸ hadj)).elim
    have hT_str1 : (G.induce (↑(insert (q'.getVert 1) S_str) : Set α)).IsTree :=
      isTree_insert_leaf G hT_str hq1_not
        (by rw [hS_str]; exact Finset.mem_union_left _ (Finset.mem_insert_self x _)) hq1_adj hq1_uniq
    have hq2_not : q'.getVert 2 ∉ insert (q'.getVert 1) S_str := by
      rw [Finset.mem_insert, hS_str, Finset.mem_union, Finset.mem_insert, not_or, not_or, not_or]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · intro h
        rw [hq'2, hq'1] at h
        have := hq_path.getVert_injOn (by omega : m - 3 ≤ q.length) (by omega : m - 2 ≤ q.length) h
        omega
      · intro h
        rw [hq'2] at h
        have := hq_path.getVert_injOn (by omega : m - 3 ≤ q.length) (by omega : m - 1 ≤ q.length) h
        omega
      · intro h
        obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
        have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
        rw [hq'2] at hjt
        exact hq_notmem (m - 3) (by omega) (hjt ▸ ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩))
      · intro h
        obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
        have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
        rw [hq'2] at hjt
        exact hq_notmem (m - 3) (by omega) (hjt ▸ ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩))
    have hq2_adj : G.Adj (q'.getVert 2) (q'.getVert 1) := by
      rw [hq'2, hq'1]
      have h := q.adj_getVert_succ (i := m - 3) (by omega : m - 3 < q.length)
      rwa [show m - 3 + 1 = m - 2 by omega] at h
    have hq2_uniq : ∀ s ∈ insert (q'.getVert 1) S_str, G.Adj (q'.getVert 2) s → s = q'.getVert 1 := by
      intro s hs hadj
      rcases Finset.mem_insert.mp hs with h1e | hsS
      · exact h1e
      · rw [hq'2] at hadj
        rw [hS_str] at hsS
        rcases Finset.mem_union.mp hsS with hL | hR
        · rcases Finset.mem_insert.mp hL with hxe | hse
          · rw [hxe, hx] at hadj
            have hd := dist_getVert_eq_of_length_eq_dist hq_len (by omega : m - 3 ≤ q.length) (by omega : m - 1 ≤ q.length)
            have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
            rw [hd] at h1
            unfold Nat.dist at h1
            omega
          · obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp hse
            have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
            exact (hk_no (m - 3) (by omega) (t j) ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩) (hjt ▸ hadj)).elim
        · obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp hR
          have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
          exact (hk_no (m - 3) (by omega) (t j) ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩) (hjt ▸ hadj)).elim
    have hT_final := isTree_insert_leaf G hT_str1 hq2_not (Finset.mem_insert_self _ _) hq2_adj hq2_uniq
    have hcard_L : ((Finset.Icc 0 i0).image t).card = i0 + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb heq
        have hale : a ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp ha).2; omega
        have hble : b ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hb).2; omega
        have hd2 : G.dist (t a) (t b) = Nat.dist a b := ht_dist a b hale hble
        rw [heq, SimpleGraph.dist_self] at hd2
        exact Nat.eq_of_dist_eq_zero hd2.symm
    have hcard_R : ((Finset.Icc i1 (2 * r - 3)).image t).card = 2 * r - 2 - i1 := by
      rw [Finset.card_image_of_injOn]
      · have hc' : (Finset.Icc i1 (2 * r - 3)).card = 2 * r - 2 - i1 := by
          rw [show (Finset.Icc i1 (2 * r - 3)).card = (2 * r - 3) + 1 - i1 by simp]
          omega
        exact hc'
      · intro a ha b hb heq
        have hale : a ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp ha).2; omega
        have hble : b ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hb).2; omega
        have hd2 : G.dist (t a) (t b) = Nat.dist a b := ht_dist a b hale hble
        rw [heq, SimpleGraph.dist_self] at hd2
        exact Nat.eq_of_dist_eq_zero hd2.symm
    have hdisj_LR : Disjoint (insert x ((Finset.Icc 0 i0).image t))
        ((Finset.Icc i1 (2 * r - 3)).image t) := by
      rw [Finset.disjoint_left]
      intro y hyL hyR
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyR
      have hble : b ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hb).2; omega
      have hb_ge : i1 ≤ b := (Finset.mem_Icc.mp hb).1
      rcases Finset.mem_insert.mp hyL with hxe | hyL'
      · exact hx_notmem (hxe ▸ ((ht_mem_iff (t b)).mpr ⟨b, hble, rfl⟩))
      · obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp hyL'
        have hale : a ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp ha).2; omega
        have ha_le : a ≤ i0 := (Finset.mem_Icc.mp ha).2
        have hd2 : G.dist (t a) (t b) = Nat.dist a b := ht_dist a b hale hble
        rw [hat, SimpleGraph.dist_self] at hd2
        have hab : a = b := Nat.eq_of_dist_eq_zero hd2.symm
        omega
    have hcard_S : S_str.card = 2 * r - 2 := by
      rw [hS_str, Finset.card_union_of_disjoint hdisj_LR,
        Finset.card_insert_of_notMem hx_not_left, hcard_L, hcard_R]
      omega
    have hcard_final : (insert (q'.getVert 2) (insert (q'.getVert 1) S_str)).card = 2 * r := by
      rw [Finset.card_insert_of_notMem hq2_not, Finset.card_insert_of_notMem hq1_not, hcard_S]
      omega
    have hle := le_largestInducedTreeSize_aux G hT_final
    rw [hcard_final] at hle
    omega
  -- Helper to construct `S1Config` in the single residual case
  have mkS1 : i1 = i0 + 1 → m = i1 + 1 → 1 ≤ i0 → i0 ≤ r - 2 →
      Nonempty (S1Config G r u v) := by
    intro hi1_eq hm_eq hk1 hkr
    set k : ℕ := i0
    have hq_len_k : q.length = k + 2 := by rw [hq_lenm, hm_eq, hi1_eq]
    have hx_eq_k : x = q.getVert (k + 1) := by rw [hx, hm_eq, hi1_eq]; rfl
    have hseg_R : (G.induce (↑((Finset.Icc (k + 1) (2 * r - 3)).image t) : Set α)).IsTree :=
      hseg (k + 1) (2 * r - 3) (by omega) le_rfl
    have hx_not_R : x ∉ (Finset.Icc (k + 1) (2 * r - 3)).image t := by
      intro h
      obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
      have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
      exact hx_notmem (hjt ▸ ((ht_mem_iff (t j)).mpr ⟨j, hjle, rfl⟩))
    have hi1_mem_R : t (k + 1) ∈ (Finset.Icc (k + 1) (2 * r - 3)).image t :=
      Finset.mem_image.mpr ⟨k + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    have hx_R : G.Adj x (t (k + 1)) := by
      have := ((hI_mem i1).mp hi1).2
      rwa [hi1_eq] at this
    have huniq_R : ∀ s ∈ (Finset.Icc (k + 1) (2 * r - 3)).image t, G.Adj x s → s = t (k + 1) := by
      intro s hs hxs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have hjI : j ∈ I := (hI_mem j).mpr ⟨by have := (Finset.mem_Icc.mp hj).2; omega, hxs⟩
      have h1 : j ≤ i1 := hi1def.symm ▸ Finset.le_max' I j hjI
      have h2 : k + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [show j = k + 1 by omega]
    have hT_R : (G.induce (↑(insert x ((Finset.Icc (k + 1) (2 * r - 3)).image t)) : Set α)).IsTree :=
      isTree_insert_leaf G hseg_R hx_not_R hi1_mem_R hx_R huniq_R
    have hR_sub : ((Finset.Icc (k + 1) (2 * r - 3)).image t) ⊆ T0 := by
      intro s hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      exact (ht_mem_iff (t j)).mpr ⟨j, by have := (Finset.mem_Icc.mp hj).2; omega, rfl⟩
    have hq'_notmem : ∀ i, 1 ≤ i → i ≤ q'.length →
        q'.getVert i ∉ insert x ((Finset.Icc (k + 1) (2 * r - 3)).image t) := by
      intro i hi1' hil
      rw [hq'_get i hil, Finset.mem_insert]
      rintro (hx' | hseg')
      · have := hq_path.getVert_injOn (by omega : m - 1 - i ≤ q.length) (by omega : m - 1 ≤ q.length) hx'
        omega
      · exact hq_notmem (m - 1 - i) (by omega) (hR_sub hseg')
    have hq'_no1 : ∀ s ∈ insert x ((Finset.Icc (k + 1) (2 * r - 3)).image t),
        G.Adj (q'.getVert 1) s → s = x := by
      intro s hs hadj
      have h1 : q'.getVert 1 = q.getVert (m - 2) := by
        rw [hq'_get 1 (by rw [hq'_len, hx_z]; omega), show m - 1 - 1 = m - 2 by omega]
      rw [h1] at hadj
      rcases Finset.mem_insert.mp hs with hx' | hseg'
      · exact hx'
      · exact (hk_no (m - 2) (by omega) s (hR_sub hseg') hadj).elim
    have hq'_no : ∀ i, 2 ≤ i → i ≤ q'.length →
        ∀ s ∈ insert x ((Finset.Icc (k + 1) (2 * r - 3)).image t), ¬ G.Adj (q'.getVert i) s := by
      intro i hi2 hil s hs hadj
      rw [hq'_get i hil] at hadj
      rcases Finset.mem_insert.mp hs with hx' | hseg'
      · rw [hx'] at hadj
        have hd := dist_getVert_eq_of_length_eq_dist hq_len (by omega : m - 1 - i ≤ q.length)
          (by omega : m - 1 ≤ q.length)
        have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        rw [hd] at h1
        unfold Nat.dist at h1
        omega
      · exact hk_no (m - 1 - i) (by omega) s (hR_sub hseg') hadj
    have hP_raw := isTree_insert_shortest_path_aux (G := G) hT_R (Finset.mem_insert_self x _)
      hq'_len hq'_notmem hq'_no1 hq'_no q'.length le_rfl
    -- Rewrite `((insert x R) ∪ q'_tail)` as `(Icc (k+1) (2r-3)).image t ∪ insert x ((range (k+1)).image q.getVert)`
    have hq'_set_eq : (Finset.range q'.length).image (fun i => q'.getVert (i + 1)) =
        (Finset.range (k + 1)).image q.getVert := by
      ext y
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hil : i + 1 ≤ q'.length := by omega
        rw [hq'_get (i + 1) hil]
        exact ⟨m - 1 - (i + 1), by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨m - 2 - j, by rw [hq'_len, hx_z]; omega, ?_⟩
        rw [hq'_get (m - 2 - j + 1) (by rw [hq'_len, hx_z]; omega)]
        congr 1
        omega
    set P : Finset α := (Finset.Icc (k + 1) (2 * r - 3)).image t ∪
      insert x ((Finset.range (k + 1)).image q.getVert) with hP_def
    have hP_eq_raw : P = insert x ((Finset.Icc (k + 1) (2 * r - 3)).image t) ∪
        (Finset.range q'.length).image (fun i => q'.getVert (i + 1)) := by
      rw [hP_def, hq'_set_eq, Finset.union_insert, Finset.insert_union]
    have hP_tree : (G.induce (↑P : Set α)).IsTree := by
      rw [hP_eq_raw, Finset.coe_union]
      exact hP_raw
    have hcard_R' : ((Finset.Icc (k + 1) (2 * r - 3)).image t).card = 2 * r - 3 - k := by
      rw [Finset.card_image_of_injOn]
      · have hc' : (Finset.Icc (k + 1) (2 * r - 3)).card = 2 * r - 3 - k := by
          rw [show (Finset.Icc (k + 1) (2 * r - 3)).card = (2 * r - 3) + 1 - (k + 1) by simp]
          omega
        exact hc'
      · intro a ha b hb heq
        have hale : a ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp ha).2; omega
        have hble : b ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hb).2; omega
        have hd2 : G.dist (t a) (t b) = Nat.dist a b := ht_dist a b hale hble
        rw [heq, SimpleGraph.dist_self] at hd2
        exact Nat.eq_of_dist_eq_zero hd2.symm
    have hcard_q' : ((Finset.range q'.length).image (fun i => q'.getVert (i + 1))).card
        = k + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp [hq'_len, hx_z, hm_eq, hi1_eq]
      · intro a ha b hb heq
        have ha' : a < q'.length := by simpa using ha
        have hb' : b < q'.length := by simpa using hb
        change q'.getVert (a + 1) = q'.getVert (b + 1) at heq
        rw [hq'_get (a + 1) (by omega), hq'_get (b + 1) (by omega)] at heq
        have := hq_path.getVert_injOn (by omega : m - 1 - (a + 1) ≤ q.length)
          (by omega : m - 1 - (b + 1) ≤ q.length) heq
        omega
    have hdisj_P : Disjoint (insert x ((Finset.Icc (k + 1) (2 * r - 3)).image t))
        ((Finset.range q'.length).image (fun i => q'.getVert (i + 1))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_image] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      rw [Finset.mem_range] at hi
      exact hq'_notmem (i + 1) (by omega) (by omega) ha
    have hP_card : P.card = 2 * r - 1 := by
      rw [hP_eq_raw, Finset.card_union_of_disjoint hdisj_P, hcard_q',
        Finset.card_insert_of_notMem hx_not_R, hcard_R']
      omega
    have htk_not_P : t k ∉ P := by
      rw [hP_def, Finset.mem_union, Finset.mem_insert, not_or, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp h
        have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
        have hd2 : G.dist (t k) (t j) = Nat.dist k j := ht_dist k j (by omega) hjle
        rw [← hjt, SimpleGraph.dist_self] at hd2
        have := Nat.eq_of_dist_eq_zero hd2.symm
        have := (Finset.mem_Icc.mp hj).1
        omega
      · intro h
        exact hx_notmem (h ▸ ((ht_mem_iff (t k)).mpr ⟨k, by omega, rfl⟩))
      · intro h
        obtain ⟨a, ha, hqa⟩ := Finset.mem_image.mp h
        rw [Finset.mem_range] at ha
        exact hq_notmem a (by omega) (hqa ▸ ((ht_mem_iff (t k)).mpr ⟨k, by omega, rfl⟩))
    have htk_adj_x : G.Adj (t k) x := ((hI_mem i0).mp hi0).2.symm
    have htk_adj_succ : G.Adj (t k) (t (k + 1)) := by
      rw [ht_adj k (k + 1) (by omega) (by omega)]
      unfold Nat.dist
      omega
    have htk_nbrs : ∀ y ∈ P, G.Adj (t k) y → y = x ∨ y = t (k + 1) := by
      intro y hy hadj
      rw [hP_def, Finset.mem_union, Finset.mem_insert] at hy
      rcases hy with hR | hxe | hQ
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hR
        have hjle : j ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hj).2; omega
        rw [ht_adj k j (by omega) hjle] at hadj
        have hkj : k ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
        unfold Nat.dist at hadj
        right
        congr 1
        omega
      · exact Or.inl hxe
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hQ
        rw [Finset.mem_range] at ha
        exact (hk_no a (by omega) (t k) ((ht_mem_iff (t k)).mpr ⟨k, by omega, rfl⟩) hadj.symm).elim
    have hk_no_T0 : ∀ a ≤ k, ∀ j ≤ 2 * r - 3, ¬ G.Adj (q.getVert a) (t j) := by
      intro a ha j hj hadj
      exact hk_no a (by omega) (t j) ((ht_mem_iff (t j)).mpr ⟨j, hj, rfl⟩) hadj
    have hQ_no_P : ∀ j ≤ k - 1, ∀ y ∈ P, ¬ G.Adj (t j) y := by
      intro j hj y hy hadj
      rw [hP_def, Finset.mem_union, Finset.mem_insert] at hy
      rcases hy with hR | hxe | hQ
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hR
        have hlle : l ≤ 2 * r - 3 := by have := (Finset.mem_Icc.mp hl).2; omega
        rw [ht_adj j l (by omega) hlle] at hadj
        have hl1 : k + 1 ≤ l := (Finset.mem_Icc.mp hl).1
        unfold Nat.dist at hadj
        omega
      · rw [hxe] at hadj
        have hjI : j ∈ I := (hI_mem j).mpr ⟨by omega, hadj.symm⟩
        have := hi0def.symm ▸ Finset.min'_le I j hjI
        omega
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hQ
        rw [Finset.mem_range] at ha
        exact hk_no a (by omega) (t j) ((ht_mem_iff (t j)).mpr ⟨j, by omega, rfl⟩) hadj.symm
    have hx_R_nbrs : ∀ j, k + 1 ≤ j → j ≤ 2 * r - 3 → G.Adj x (t j) → j = k + 1 := by
      intro j hj1 hj2 hadj
      have htj : t j ∈ (Finset.Icc (k + 1) (2 * r - 3)).image t :=
        Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj2⟩, rfl⟩
      have heq := huniq_R (t j) htj hadj
      have hd2 := ht_dist j (k + 1) hj2 (by omega)
      rw [heq, SimpleGraph.dist_self] at hd2
      exact Nat.eq_of_dist_eq_zero hd2.symm
    exact ⟨⟨t, t_zero, t_one, ht_dist, k, hk1, hkr, z, tstar, q, hq_path, hq_len, hq_len_k, hq_dist,
      x, hx_eq_k, hx_R, hx_R_nbrs, P, hP_def, hP_tree, hP_card, htk_not_P, htk_adj_x, htk_adj_succ,
      htk_nbrs, hk_no_T0, hQ_no_P⟩⟩
  -- Dispatch on `m`
  have hx_at : ∀ s ∈ I, G.Adj x (t s) := fun s hs => ((hI_mem s).mp hs).2
  have huniq_left : ∀ s ∈ Finset.Icc 0 i0, G.Adj x (t s) → s = i0 := by
    intro s hs hxs
    have hsI : s ∈ I := (hI_mem s).mpr ⟨by have := (Finset.mem_Icc.mp hs).2; omega, hxs⟩
    have h1 := hi0def.symm ▸ Finset.min'_le I s hsI
    have h2 := (Finset.mem_Icc.mp hs).2
    omega
  have huniq_right : ∀ s ∈ Finset.Icc i1 (2 * r - 3), G.Adj x (t s) → s = i1 := by
    intro s hs hxs
    have hsI : s ∈ I := (hI_mem s).mpr ⟨by have := (Finset.mem_Icc.mp hs).2; omega, hxs⟩
    have h1 := hi1def.symm ▸ Finset.le_max' I s hsI
    have h2 := (Finset.mem_Icc.mp hs).1
    omega
  by_cases hA : r + 1 ≤ m
  · by_cases hL : 2 * r - 1 ≤ i0 + m
    · exact (buildSide 0 i0 i0 (Nat.zero_le _) hi0_le
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) (hx_at i0 hi0) huniq_left (by omega)).elim
    · exact (buildSide i1 (2 * r - 3) i1 hi1_le (le_refl _)
        (Finset.mem_Icc.mpr ⟨le_rfl, hi1_le⟩) (hx_at i1 hi1) huniq_right (by omega)).elim
  · by_cases hm_eq_r : m = r
    · by_cases hL : 2 * r - 1 ≤ i0 + m
      · exact (buildSide 0 i0 i0 (Nat.zero_le _) hi0_le
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) (hx_at i0 hi0) huniq_left (by omega)).elim
      · by_cases hR : i1 + 2 ≤ m
        · exact (buildSide i1 (2 * r - 3) i1 hi1_le (le_refl _)
            (Finset.mem_Icc.mpr ⟨le_rfl, hi1_le⟩) (hx_at i1 hi1) huniq_right (by omega)).elim
        · by_cases hgap : i1 = i0 + 2
          · exact (buildStraddle hgap (by omega)).elim
          · exact mkS1 (by omega) (by omega) hi0_ge1 (by omega)
    · by_cases hm_eq_rm1 : m = r - 1
      · have hnotc : ∀ s ∈ I, s ≠ c := by
          intro s hs hsc
          have hfar := hI_far s hs
          rw [hsc] at hfar
          have h0 : Nat.dist c c = 0 := by unfold Nat.dist; omega
          rw [h0] at hfar
          omega
        by_cases hL : 2 * r - 1 ≤ i0 + m
        · exact (buildSide 0 i0 i0 (Nat.zero_le _) hi0_le
            (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) (hx_at i0 hi0) huniq_left (by omega)).elim
        · by_cases hR : i1 + 2 ≤ m
          · exact (buildSide i1 (2 * r - 3) i1 hi1_le (le_refl _)
              (Finset.mem_Icc.mpr ⟨le_rfl, hi1_le⟩) (hx_at i1 hi1) huniq_right (by omega)).elim
          · have hi0ne : i0 ≠ c := hnotc i0 hi0
            have hi1ne : i1 ≠ c := hnotc i1 hi1
            by_cases hgap : i1 = i0 + 2
            · exact (buildStraddle hgap (by omega)).elim
            · exact mkS1 (by omega) (by omega) hi0_ge1 (by omega)
      · -- Case D: `m ≤ r - 2`
        have hfar_cut : ∀ s ∈ I, s ≤ m - 1 ∨ 2 * r - 1 - m ≤ s := by
          intro s hs
          have hfar := hI_far s hs
          unfold Nat.dist at hfar
          omega
        by_cases hsmall : ∀ s ∈ I, s ≤ m - 1
        · by_cases hR : i1 + 2 ≤ m
          · exact (buildSide i1 (2 * r - 3) i1 hi1_le (le_refl _)
              (Finset.mem_Icc.mpr ⟨le_rfl, hi1_le⟩) (hx_at i1 hi1) huniq_right (by omega)).elim
          · have hm_eq : m = i1 + 1 := by
              have := hsmall i1 hi1
              omega
            by_cases hgap : i1 = i0 + 2
            · exact (buildStraddle hgap (by omega)).elim
            · exact mkS1 (by omega) hm_eq hi0_ge1 (by omega)
        · have hnone_left : ∀ s ∈ I, 2 * r - 1 - m ≤ s := by
            intro s hs
            by_cases hsle : s ≤ m - 1
            · exfalso
              push Not at hsmall
              obtain ⟨s', hs'I, hs'large⟩ := hsmall
              have hs'big : 2 * r - 1 - m ≤ s' :=
                (hfar_cut s' hs'I).resolve_left (by omega)
              have hminle : i0 ≤ s := hi0def.symm ▸ Finset.min'_le I s hs
              have hmaxge : s' ≤ i1 := hi1def.symm ▸ Finset.le_max' I s' hs'I
              omega
            · exact (hfar_cut s hs).resolve_left hsle
          have hbig : 2 * r - 1 - m ≤ i0 := hnone_left i0 hi0
          exact (buildSide 0 i0 i0 (Nat.zero_le _) hi0_le
            (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩) (hx_at i0 hi0) huniq_left (by omega)).elim

end ProofGen.Conjecture84
