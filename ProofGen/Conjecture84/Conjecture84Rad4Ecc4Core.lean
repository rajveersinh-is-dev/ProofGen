module

public import ProofGen.Conjecture84.Conjecture84CoreHelpers
public import ProofGen.Conjecture84.Conjecture84Rad4
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Tactic

/-!
# WOWII Conjecture 84, `rad = 4, δ = 1, ecc(v) = 4` — Core Infrastructure

Provides:
1. `eight_le_of_induced_tree_fin8`: transfers `H.IsTree` from a concrete `H : SimpleGraph (Fin 8)`
   to an injective `f : Fin 8 → α` preserving adjacency, yielding `8 ≤ largestInducedTreeSize G`.
2. `T0Setup`: extracts the base 6-vertex induced path `u - v - a1 - a2 - a3 - w` and its exact
   distances from `rad(G) = 4`, `ecc(v) = 4`, and leaf `u` with unique neighbour `v`.
3. `eight_le_of_P7_and_far`: Lemma M + Lemma Seg from `findings/rad4_ecc4_complete_proof.md`
   §2 (proved in `Conjecture84Rad4Ecc4LemmaM`).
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

/-! ## Transferring `IsTree` from `Fin 8` -/

/-- Build a `SimpleGraph (Fin 8)` from a symmetric irreflexive boolean relation. -/
def fin8Graph (r : Fin 8 → Fin 8 → Bool)
    (hsym : ∀ i j, r i j = r j i) (hirr : ∀ i, r i i = false) : SimpleGraph (Fin 8) where
  Adj i j := r i j = true
  symm := ⟨fun _ _ h => by rw [← hsym]; exact h⟩
  loopless := ⟨fun i h => by rw [hirr] at h; exact Bool.false_ne_true h⟩

instance (r : Fin 8 → Fin 8 → Bool) (hsym : ∀ i j, r i j = r j i)
    (hirr : ∀ i, r i i = false) : DecidableRel (fin8Graph r hsym hirr).Adj :=
  fun i j => inferInstanceAs (Decidable (r i j = true))

/-- Transfer `H.IsTree` from `H : SimpleGraph (Fin 8)` to an induced subgraph of `G` on `Finset.univ.image f`. -/
lemma eight_le_of_induced_tree_fin8 (G : SimpleGraph α)
    (H : SimpleGraph (Fin 8)) (hH : H.IsTree)
    (f : Fin 8 → α) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ H.Adj i j) :
    8 ≤ largestInducedTreeSize G := by
  classical
  set S : Finset α := Finset.univ.image f with hSdef
  have hcard : S.card = 8 := by
    rw [hSdef, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hmem : ∀ i : Fin 8, f i ∈ (S : Set α) := fun i =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
  let iso : H ≃g G.induce (S : Set α) :=
    { toFun := fun i => ⟨f i, hmem i⟩
      invFun := fun x => Classical.choose (Finset.mem_image.mp (Finset.mem_coe.mp x.2))
      left_inv := fun i => by
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp (hmem i)))
        exact hf hspec.2
      right_inv := fun x => by
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp x.2))
        exact Subtype.ext hspec.2
      map_rel_iff' := fun {i j} => by
        change G.Adj (f i) (f j) ↔ H.Adj i j
        exact hadj i j }
  have hT : (G.induce (S : Set α)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    have hH_conn_card := SimpleGraph.isTree_iff_connected_and_card.mp hH
    refine ⟨?_, ?_⟩
    · exact iso.connected_iff.mp hH_conn_card.1
    · have he : Nat.card (G.induce (S : Set α)).edgeSet = Nat.card H.edgeSet := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_congr iso.mapEdgeSet.symm
      have hv : Nat.card ↥(S : Set α) = Nat.card (Fin 8) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_congr iso.toEquiv.symm
      rw [he, hv]
      exact hH_conn_card.2
  have hle := le_largestInducedTreeSize G hT
  omega

/-! ## Parent-array trees on `Fin 8` -/

/-- A graph on `Fin 8` where each non-root vertex `i.succ` (`i : Fin 7`) has a unique parent
`p i` with `(p i).val ≤ i.val`. Every such graph is a tree! -/
def fin8Tree (p : Fin 7 → Fin 8) (hp : ∀ i : Fin 7, (p i).val ≤ i.val) : SimpleGraph (Fin 8) where
  Adj x y := (∃ i : Fin 7, x = i.succ ∧ y = p i) ∨ (∃ i : Fin 7, y = i.succ ∧ x = p i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨i, rfl, hpi⟩ | ⟨i, rfl, hpi⟩
    · have := hp i; have : i.succ.val = i.val + 1 := rfl; omega
    · have := hp i; have : i.succ.val = i.val + 1 := rfl; omega⟩

lemma fin8Tree_adj_iff (p : Fin 7 → Fin 8) (hp : ∀ i : Fin 7, (p i).val ≤ i.val) (x y : Fin 8) :
    (fin8Tree p hp).Adj x y ↔
      (∃ i : Fin 7, x = i.succ ∧ y = p i) ∨ (∃ i : Fin 7, y = i.succ ∧ x = p i) :=
  Iff.rfl

private lemma fin8Tree_reachable_zero (p : Fin 7 → Fin 8) (hp : ∀ i : Fin 7, (p i).val ≤ i.val) :
    ∀ n : ℕ, ∀ x : Fin 8, x.val ≤ n → (fin8Tree p hp).Reachable x 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x = 0 := Fin.ext (Nat.eq_zero_of_le_zero hx)
    subst hx0; exact SimpleGraph.Reachable.refl 0
  | succ n ih =>
    intro x hx
    by_cases hx0 : x.val = 0
    · have : x = 0 := Fin.ext hx0; subst this; exact SimpleGraph.Reachable.refl 0
    · obtain ⟨i, hi⟩ : ∃ i : Fin 7, x = i.succ :=
        ⟨⟨x.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have hadj : (fin8Tree p hp).Adj x (p i) := Or.inl ⟨i, hi, rfl⟩
      have hpi : (p i).val ≤ n := by
        have := hp i
        have hxv : x.val = i.val + 1 := by rw [hi]; rfl
        omega
      exact hadj.reachable.trans (ih (p i) hpi)

lemma fin8Tree_isTree (p : Fin 7 → Fin 8) (hp : ∀ i : Fin 7, (p i).val ≤ i.val) :
    (fin8Tree p hp).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun x y => (fin8Tree_reachable_zero p hp 7 x (by omega)).trans
      (fin8Tree_reachable_zero p hp 7 y (by omega)).symm⟩, ?_⟩
  have hcardV : Nat.card (Fin 8) = 8 := by simp
  rw [hcardV]
  -- Map `i : Fin 7` to the edge `s(i.succ, p i)` in `(fin8Tree p hp).edgeSet`.
  let f : Fin 7 → (fin8Tree p hp).edgeSet :=
    fun i => ⟨s(i.succ, p i), by rw [SimpleGraph.mem_edgeSet]; exact Or.inl ⟨i, rfl, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hsym : s(i.succ, p i) = s(j.succ, p j) := congrArg Subtype.val hij
      rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by have := congrArg Fin.val h1; simpa using this)
      · exfalso
        have hi := hp i; have hj := hp j
        have h1v := congrArg Fin.val h1
        have h2v := congrArg Fin.val h2
        have his : i.succ.val = i.val + 1 := rfl
        have hjs : j.succ.val = j.val + 1 := rfl
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
        · exact ⟨i, rfl⟩
        · exact ⟨i, Subtype.ext (Sym2.eq_swap)⟩
  have hcardE : Nat.card (fin8Tree p hp).edgeSet = 7 := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hf_bij, Fintype.card_fin]
  rw [hcardE]

lemma eight_le_of_fin8Tree (G : SimpleGraph α) (p : Fin 7 → Fin 8)
    (hp : ∀ i : Fin 7, (p i).val ≤ i.val)
    (f : Fin 8 → α) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ (fin8Tree p hp).Adj i j) :
    8 ≤ largestInducedTreeSize G :=
  eight_le_of_induced_tree_fin8 G (fin8Tree p hp) (fin8Tree_isTree p hp) f hf hadj

/-! ## Distance helpers on shortest walks -/

lemma dist_adj_le_one (G : SimpleGraph α) {x y : α} (h : G.Adj x y) : G.dist x y ≤ 1 :=
  SimpleGraph.dist_le (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)

lemma dist_diff_le_one (G : SimpleGraph α) (hconn : G.Connected) (c x y : α) (h : G.Adj x y) :
    G.dist c x ≤ G.dist c y + 1 ∧ G.dist c y ≤ G.dist c x + 1 := by
  have h1 := hconn.dist_triangle (u := c) (v := y) (w := x)
  have h2 := hconn.dist_triangle (u := c) (v := x) (w := y)
  have hd1 := dist_adj_le_one G h.symm
  have hd2 := dist_adj_le_one G h
  omega

lemma dist_getVert_add_le (G : SimpleGraph α) (hconn : G.Connected) {a b : α} (p : G.Walk a b) :
    ∀ d i : ℕ, i + d ≤ p.length → G.dist (p.getVert i) (p.getVert (i + d)) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro i _; simp
  | succ d ih =>
    intro i hi
    have hi1 : i + d < p.length := by omega
    have hadj : G.Adj (p.getVert (i + d)) (p.getVert (i + d + 1)) :=
      SimpleGraph.Walk.adj_getVert_succ p hi1
    have hle := ih i (by omega)
    have htri := hconn.dist_triangle (u := p.getVert i)
      (v := p.getVert (i + d)) (w := p.getVert (i + d + 1))
    have hd := dist_adj_le_one G hadj
    rw [← Nat.add_assoc]
    omega

lemma dist_getVert_of_shortest (G : SimpleGraph α) (hconn : G.Connected) {a b : α} {p : G.Walk a b}
    (hlen : p.length = G.dist a b) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 : G.dist a (p.getVert i) ≤ i := by
    have := dist_getVert_add_le G hconn p i 0 (by omega)
    simpa using this
  have h2 : G.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    have := dist_getVert_add_le G hconn p (j - i) i (by omega)
    simpa [Nat.add_sub_of_le hi] using this
  have h3 : G.dist (p.getVert j) b ≤ p.length - j := by
    have := dist_getVert_add_le G hconn p (p.length - j) j (by omega)
    simpa [Nat.add_sub_of_le hj, p.getVert_length] using this
  have htri1 := hconn.dist_triangle (u := a) (v := p.getVert i) (w := b)
  have htri2 := hconn.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := b)
  omega

/-! ## Base configuration `T₀ = {u, v, a1, a2, a3, w}` and 4-arms -/

/-- The base 6-vertex induced path `u - v - a1 - a2 - a3 - w` from `rad(G) = 4`,
`ecc(v) = 4`, and leaf `u` with unique neighbour `v`. -/
structure T0Setup (G : SimpleGraph α) (u v : α) where
  a1 : α
  a2 : α
  a3 : α
  w : α
  hv1 : G.Adj v a1
  h12 : G.Adj a1 a2
  h23 : G.Adj a2 a3
  h3w : G.Adj a3 w
  dv1 : G.dist v a1 = 1
  dv2 : G.dist v a2 = 2
  dv3 : G.dist v a3 = 3
  dvw : G.dist v w = 4
  d13 : G.dist a1 a3 = 2
  d1w : G.dist a1 w = 3
  d2w : G.dist a2 w = 2
  d21 : G.dist a2 a1 = 1
  d23 : G.dist a2 a3 = 1
  d2v : G.dist a2 v = 2
  d2u : G.dist a2 u = 3

/-- Every vertex in a graph of radius 4 has another vertex at distance ≥ 4, hence has
a shortest 4-arm `c - q1 - q2 - q3 - q4` with `G.dist c qi = i`. -/
structure Arm4 (G : SimpleGraph α) (c : α) where
  q1 : α
  q2 : α
  q3 : α
  q4 : α
  hq01 : G.Adj c q1
  hq12 : G.Adj q1 q2
  hq23 : G.Adj q2 q3
  hq34 : G.Adj q3 q4
  d01 : G.dist c q1 = 1
  d02 : G.dist c q2 = 2
  d03 : G.dist c q3 = 3
  d04 : G.dist c q4 = 4
  d13 : G.dist q1 q3 = 2
  d14 : G.dist q1 q4 = 3
  d24 : G.dist q2 q4 = 2

lemma obtain_arm4_of_rad4 (G : SimpleGraph α) [Nonempty α] (hconn : G.Connected)
    (hrad : (radius G).toNat = 4) (c : α) : Nonempty (Arm4 G c) := by
  have hle_ecc : (radius G) ≤ eccentricity G c := Finset.inf_le (Finset.mem_univ c)
  have hecc_ne : eccentricity G c ≠ ⊤ := eccentricity_ne_top G hconn c
  have hrad_ne : radius G ≠ ⊤ := radius_ne_top G hconn
  have h4_le_ecc : 4 ≤ (eccentricity G c).toNat := by
    have hmono : (radius G).toNat ≤ (eccentricity G c).toNat :=
      ENat.toNat_le_of_le_natCast (by rw [ENat.natCast_toNat hecc_ne]; exact hle_ecc)
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun w => G.edist c w)
  have hecc_eq : eccentricity G c = G.edist c z := hz
  have h4_le_dist : 4 ≤ G.dist c z := by
    have hcoe : (G.dist c z : ℕ∞) = G.edist c z := (hconn c z).coe_dist_eq_edist
    have htoNat : (eccentricity G c).toNat = G.dist c z := by
      rw [hecc_eq, ← hcoe, ENat.toNat_natCast]
    omega
  obtain ⟨q, _, hq_len⟩ := hconn.exists_path_of_dist c z
  have hq4 : 4 ≤ q.length := by rw [hq_len]; exact h4_le_dist
  refine ⟨⟨q.getVert 1, q.getVert 2, q.getVert 3, q.getVert 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using SimpleGraph.Walk.adj_getVert_succ q (by omega : 0 < q.length)
  · exact SimpleGraph.Walk.adj_getVert_succ q (by omega : 1 < q.length)
  · exact SimpleGraph.Walk.adj_getVert_succ q (by omega : 2 < q.length)
  · exact SimpleGraph.Walk.adj_getVert_succ q (by omega : 3 < q.length)
  · simpa using dist_getVert_of_shortest G hconn hq_len (i := 0) (j := 1) (by omega) (by omega)
  · simpa using dist_getVert_of_shortest G hconn hq_len (i := 0) (j := 2) (by omega) (by omega)
  · simpa using dist_getVert_of_shortest G hconn hq_len (i := 0) (j := 3) (by omega) (by omega)
  · simpa using dist_getVert_of_shortest G hconn hq_len (i := 0) (j := 4) (by omega) (by omega)
  · exact dist_getVert_of_shortest G hconn hq_len (i := 1) (j := 3) (by omega) (by omega)
  · exact dist_getVert_of_shortest G hconn hq_len (i := 1) (j := 4) (by omega) (by omega)
  · exact dist_getVert_of_shortest G hconn hq_len (i := 2) (j := 4) (by omega) (by omega)

lemma obtain_T0Setup (G : SimpleGraph α) [Nonempty α] (hconn : G.Connected) {u v : α}
    (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    (hecc : (eccentricity G v).toNat = 4) : Nonempty (T0Setup G u v) := by
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun x => G.edist v x)
  have hecc_eq : eccentricity G v = G.edist v w := hw
  have hvw : G.dist v w = 4 := by
    have hcoe : (G.dist v w : ℕ∞) = G.edist v w := (hconn v w).coe_dist_eq_edist
    rw [hecc_eq, ← hcoe, ENat.toNat_natCast] at hecc
    exact hecc
  obtain ⟨p, _, hp_len⟩ := hconn.exists_path_of_dist v w
  have hp4 : p.length = 4 := by rw [hp_len, hvw]
  have dv1 : G.dist v (p.getVert 1) = 1 := by
    simpa using dist_getVert_of_shortest G hconn hp_len (i := 0) (j := 1) (by omega) (by omega)
  have dv2 : G.dist v (p.getVert 2) = 2 := by
    simpa using dist_getVert_of_shortest G hconn hp_len (i := 0) (j := 2) (by omega) (by omega)
  have dv3 : G.dist v (p.getVert 3) = 3 := by
    simpa using dist_getVert_of_shortest G hconn hp_len (i := 0) (j := 3) (by omega) (by omega)
  have dvw' : G.dist v (p.getVert 4) = 4 := by
    simpa using dist_getVert_of_shortest G hconn hp_len (i := 0) (j := 4) (by omega) (by omega)
  have hp_end : p.getVert 4 = w := by rw [← hp4, p.getVert_length]
  have d2u : G.dist (p.getVert 2) u = 3 := by
    have hle : G.dist (p.getVert 2) u ≤ 3 := by
      have htri := hconn.dist_triangle (u := p.getVert 2) (v := v) (w := u)
      have h2v : G.dist (p.getVert 2) v = 2 := by rw [SimpleGraph.dist_comm]; exact dv2
      have hvu : G.dist v u ≤ 1 := dist_adj_le_one G huv.symm
      omega
    have hge : 3 ≤ G.dist (p.getVert 2) u := by
      by_contra hlt
      have hqu : G.dist u (p.getVert 2) ≤ 2 := by rw [SimpleGraph.dist_comm]; omega
      have hne : u ≠ p.getVert 2 := by
        intro heq
        have hvu : G.dist v u ≤ 1 := dist_adj_le_one G huv.symm
        rw [← heq] at dv2
        omega
      obtain ⟨q, _, hq_len⟩ := hconn.exists_path_of_dist u (p.getVert 2)
      cases q with
      | nil => exact absurd rfl hne
      | @cons _ x _ hux q' =>
        have hxv : x = v := huniq x hux
        have hle_v : G.dist v (p.getVert 2) ≤ q'.length := by
          have h := SimpleGraph.dist_le q'
          rwa [show G.dist x (p.getVert 2) = G.dist v (p.getVert 2) by rw [hxv]] at h
        have : (SimpleGraph.Walk.cons hux q').length = q'.length + 1 := rfl
        omega
    omega
  refine ⟨⟨p.getVert 1, p.getVert 2, p.getVert 3, w, ?_, ?_, ?_, ?_, dv1, dv2, dv3, hvw, ?_, ?_, ?_, ?_, ?_, ?_, d2u⟩⟩
  · simpa using SimpleGraph.Walk.adj_getVert_succ p (by omega : 0 < p.length)
  · exact SimpleGraph.Walk.adj_getVert_succ p (by omega : 1 < p.length)
  · exact SimpleGraph.Walk.adj_getVert_succ p (by omega : 2 < p.length)
  · have h := SimpleGraph.Walk.adj_getVert_succ p (by omega : 3 < p.length)
    rwa [hp_end] at h
  · exact dist_getVert_of_shortest G hconn hp_len (i := 1) (j := 3) (by omega) (by omega)
  · have h := dist_getVert_of_shortest G hconn hp_len (i := 1) (j := 4) (by omega) (by omega)
    rwa [hp_end] at h
  · have h := dist_getVert_of_shortest G hconn hp_len (i := 2) (j := 4) (by omega) (by omega)
    rwa [hp_end] at h
  · rw [SimpleGraph.dist_comm]; exact dist_getVert_of_shortest G hconn hp_len (i := 1) (j := 2) (by omega) (by omega)
  · exact dist_getVert_of_shortest G hconn hp_len (i := 2) (j := 3) (by omega) (by omega)
  · rw [SimpleGraph.dist_comm]; exact dv2

end ProofGen.Conjecture84
