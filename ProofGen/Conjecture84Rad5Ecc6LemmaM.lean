module

public import ProofGen.Conjecture84Cases
public import Mathlib.Tactic

/-!
# WOWII Conjecture 84, `rad = 5`, `δ = 1`, `ecc(v) = 6` — Lemma-Seg bridge

This file proves the `r = 5` Lemma-Seg bridge `ten_le_of_seg_pairs9`: given an induced
path `P = x₀ x₁ … x₈` on 9 vertices, a path `y` on `L + 2` vertices (`L : Fin 4`) that is
disjoint from `P` and has no edge from its positive-index vertices into `P`, and a valid
neighbour mask for `y 0` on `P` (`isValidN9`), there is an induced tree on at least
10 vertices, i.e. `10 ≤ largestInducedTreeSize G`.

The supporting machinery is:
- `ten_le_of_induced_tree_fin10`: transfers `H.IsTree` from a concrete
  `H : SimpleGraph (Fin 10)` along an injective adjacency-preserving map;
- `fin10Tree`/`fin10Tree_isTree`: the family of trees on `Fin 10` used by the check;
- `IsInducedP9`: an induced path on 9 vertices, with `IsInducedP9.dist_le` and
  `IsInducedP9.isTree`;
- a finite `decide` check (`seg_tree_decide_all9`): for every `Fin 512` neighbour mask
  and every `L : Fin 4`, the candidate analysis finds a valid 10-vertex tree.

The four-configuration Lemma M disjunction is not proved here; this file only covers
the Lemma-Seg bridge.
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

/-! ## Transferring `IsTree` from `Fin 10` -/

lemma ten_le_of_induced_tree_fin10 (G : SimpleGraph α)
    (H : SimpleGraph (Fin 10)) (hH : H.IsTree)
    (f : Fin 10 → α) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin 10, G.Adj (f i) (f j) ↔ H.Adj i j) :
    10 ≤ largestInducedTreeSize G := by
  classical
  set S : Finset α := Finset.univ.image f with hSdef
  have hcard : S.card = 10 := by
    rw [hSdef, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hmem : ∀ i : Fin 10, f i ∈ (S : Set α) := fun i =>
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
    refine ⟨iso.connected_iff.mp hH_conn_card.1, ?_⟩
    have he : Nat.card (G.induce (S : Set α)).edgeSet = Nat.card H.edgeSet := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr iso.mapEdgeSet.symm
    have hv : Nat.card ↥(S : Set α) = Nat.card (Fin 10) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr iso.toEquiv.symm
    rw [he, hv]
    exact hH_conn_card.2
  have hle := le_largestInducedTreeSize G hT
  omega

def fin10Tree (p : Fin 9 → Fin 10) (hp : ∀ i : Fin 9, (p i).val ≤ i.val) : SimpleGraph (Fin 10) where
  Adj x y := (∃ i : Fin 9, x = i.succ ∧ y = p i) ∨ (∃ i : Fin 9, y = i.succ ∧ x = p i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨i, rfl, hpi⟩ | ⟨i, rfl, hpi⟩
    · have := hp i; have : i.succ.val = i.val + 1 := rfl; omega
    · have := hp i; have : i.succ.val = i.val + 1 := rfl; omega⟩

lemma fin10Tree_adj_iff (p : Fin 9 → Fin 10) (hp : ∀ i : Fin 9, (p i).val ≤ i.val) (x y : Fin 10) :
    (fin10Tree p hp).Adj x y ↔
      (∃ i : Fin 9, x = i.succ ∧ y = p i) ∨ (∃ i : Fin 9, y = i.succ ∧ x = p i) :=
  Iff.rfl

private lemma fin10Tree_reachable_zero (p : Fin 9 → Fin 10) (hp : ∀ i : Fin 9, (p i).val ≤ i.val) :
    ∀ n : ℕ, ∀ x : Fin 10, x.val ≤ n → (fin10Tree p hp).Reachable x 0 := by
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
    · obtain ⟨i, hi⟩ : ∃ i : Fin 9, x = i.succ :=
        ⟨⟨x.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have hadj : (fin10Tree p hp).Adj x (p i) := Or.inl ⟨i, hi, rfl⟩
      have hpi : (p i).val ≤ n := by
        have := hp i
        have hxv : x.val = i.val + 1 := by rw [hi]; rfl
        omega
      exact hadj.reachable.trans (ih (p i) hpi)

lemma fin10Tree_isTree (p : Fin 9 → Fin 10) (hp : ∀ i : Fin 9, (p i).val ≤ i.val) :
    (fin10Tree p hp).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun x y => (fin10Tree_reachable_zero p hp 9 x (by omega)).trans
      (fin10Tree_reachable_zero p hp 9 y (by omega)).symm⟩, ?_⟩
  have hcardV : Nat.card (Fin 10) = 10 := by simp
  rw [hcardV]
  let f : Fin 9 → (fin10Tree p hp).edgeSet :=
    fun i => ⟨s(i.succ, p i), by rw [SimpleGraph.mem_edgeSet]; exact Or.inl ⟨i, rfl, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have h := congrArg Subtype.val hij
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by have := congrArg Fin.val h1; simpa using this)
      · exfalso
        have hpi := hp i; have hpj := hp j
        have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
        have hi : i.succ.val = i.val + 1 := rfl
        have hj : j.succ.val = j.val + 1 := rfl
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet, fin10Tree_adj_iff] at he
        rcases he with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
        · exact ⟨i, rfl⟩
        · exact ⟨i, Subtype.ext (Sym2.eq_swap)⟩
  have hcardE : Nat.card (fin10Tree p hp).edgeSet = 9 := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hf_bij, Fintype.card_fin]
  rw [hcardE]

lemma ten_le_of_fin10Tree (G : SimpleGraph α)
    (p : Fin 9 → Fin 10) (hp : ∀ i : Fin 9, (p i).val ≤ i.val)
    (f : Fin 10 → α) (hf : Function.Injective f)
    (hadj : ∀ x y : Fin 10, G.Adj (f x) (f y) ↔ (fin10Tree p hp).Adj x y) :
    10 ≤ largestInducedTreeSize G :=
  ten_le_of_induced_tree_fin10 G (fin10Tree p hp) (fin10Tree_isTree p hp) f hf hadj

lemma fin10_p10_contradiction (G : SimpleGraph α) (hlt : largestInducedTreeSize G < 10)
    (f : Fin 10 → α) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin 10, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    False := by
  let p : Fin 9 → Fin 10 := fun i => ⟨i.val, by omega⟩
  have hp : ∀ i : Fin 9, (p i).val ≤ i.val := fun _ => le_rfl
  have hadj2 : ∀ a b : Fin 10, G.Adj (f a) (f b) ↔ (fin10Tree p hp).Adj a b := by
    intro a b
    rw [hadj a b, fin10Tree_adj_iff]
    constructor
    · rintro (h | h)
      · right; refine ⟨⟨a.val, by omega⟩, Fin.ext (by simp; omega), Fin.ext rfl⟩
      · left; refine ⟨⟨b.val, by omega⟩, Fin.ext (by simp; omega), Fin.ext rfl⟩
    · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · right; rfl
      · left; rfl
  have h10 := ten_le_of_fin10Tree G p hp f hf hadj2
  omega

/-! ## Induced `P_9` -/

/-- An induced path on 9 vertices. -/
def IsInducedP9 (G : SimpleGraph α) (x : Fin 9 → α) : Prop :=
  Function.Injective x ∧ ∀ i j : Fin 9, G.Adj (x i) (x j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

lemma IsInducedP9.dist_le (G : SimpleGraph α) (hconn : G.Connected) {x : Fin 9 → α}
    (hx : IsInducedP9 G x) (i j : Fin 9) :
    G.dist (x i) (x j) ≤ (i.val - j.val) + (j.val - i.val) := by
  have hstep : ∀ d : ℕ, ∀ a b : Fin 9,
      (a.val - b.val) + (b.val - a.val) = d → G.dist (x a) (x b) ≤ d := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by omega)
      subst this; simp
    | succ d ih =>
      intro a b hab
      by_cases hlt : a.val < b.val
      · let a1 : Fin 9 := ⟨a.val + 1, by omega⟩
        have hadj : G.Adj (x a) (x a1) := (hx.2 a a1).mpr (Or.inl rfl)
        have hih := ih a1 b (by simp [a1]; omega)
        have htri := hconn.dist_triangle (u := x a) (v := x a1) (w := x b)
        have hd1 : G.dist (x a) (x a1) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        omega
      · have hgt : b.val < a.val := by omega
        let b1 : Fin 9 := ⟨b.val + 1, by omega⟩
        have hadj : G.Adj (x b1) (x b) := (hx.2 b1 b).mpr (Or.inr rfl)
        have hih := ih a b1 (by simp [b1]; omega)
        have htri := hconn.dist_triangle (u := x a) (v := x b1) (w := x b)
        have hd1 : G.dist (x b1) (x b) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        omega
  exact hstep _ i j rfl

lemma IsInducedP9.isTree (G : SimpleGraph α) {x : Fin 9 → α} (hx : IsInducedP9 G x) :
    (G.induce ((Finset.univ.image x : Finset α) : Set α)).IsTree := by
  classical
  let P9 : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => by omega⟩ }
  have hP9_conn : P9.Connected := by
    have h0 : ∀ n : ℕ, ∀ i : Fin 9, i.val ≤ n → P9.Reachable i 0 := by
      intro n
      induction n with
      | zero =>
        intro i hi
        have : i = 0 := Fin.ext (by omega)
        subst this; exact SimpleGraph.Reachable.refl 0
      | succ n ih =>
        intro i hi
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; exact SimpleGraph.Reachable.refl 0
        · let i' : Fin 9 := ⟨i.val - 1, by omega⟩
          have hadj : P9.Adj i i' := Or.inr (by simp [i']; omega)
          exact hadj.reachable.trans (ih i' (by simp [i']; omega))
    exact ⟨fun i j => (h0 8 i (by omega)).trans (h0 8 j (by omega)).symm⟩
  have hP9_tree : P9.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hP9_conn, ?_⟩
    have hV : Nat.card (Fin 9) = 9 := by simp
    rw [hV]
    let e : Fin 8 → P9.edgeSet := fun i => ⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by
      rw [SimpleGraph.mem_edgeSet]; exact Or.inl rfl⟩
    have he_bij : Function.Bijective e := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have h := congrArg Subtype.val hij
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (by have := congrArg Fin.val h1; simpa using this)
        · exfalso
          have h1v := congrArg Fin.val h1
          have h2v := congrArg Fin.val h2
          simp at h1v h2v; omega
      · rintro ⟨ed, hed⟩
        induction ed using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at hed
          rcases hed with h | h
          · exact ⟨⟨a.val, by omega⟩, Subtype.ext (by simp [e, Fin.ext_iff, h])⟩
          · exact ⟨⟨b.val, by omega⟩, Subtype.ext (by
              dsimp [e]; rw [Sym2.eq_swap]
              have ha : (⟨b.val + 1, by omega⟩ : Fin 9) = a := Fin.ext h
              rw [ha])⟩
    have hE : Nat.card P9.edgeSet = 8 := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective he_bij, Fintype.card_fin]
    rw [hE]
  set S : Finset α := Finset.univ.image x with hSdef
  have hmem : ∀ i : Fin 9, x i ∈ (S : Set α) := fun i =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i))
  let iso : P9 ≃g G.induce (S : Set α) :=
    { toFun := fun i => ⟨x i, hmem i⟩
      invFun := fun y => Classical.choose (Finset.mem_image.mp (Finset.mem_coe.mp y.2))
      left_inv := fun i => by
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp (hmem i)))
        exact hx.1 hspec.2
      right_inv := fun y => by
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp y.2))
        exact Subtype.ext hspec.2
      map_rel_iff' := fun {i j} => by
        change G.Adj (x i) (x j) ↔ P9.Adj i j
        exact hx.2 i j }
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hP9cc := SimpleGraph.isTree_iff_connected_and_card.mp hP9_tree
  refine ⟨iso.connected_iff.mp hP9cc.1, ?_⟩
  have he : Nat.card (G.induce (S : Set α)).edgeSet = Nat.card P9.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_congr iso.mapEdgeSet.symm
  have hv : Nat.card ↥(S : Set α) = Nat.card (Fin 9) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_congr iso.symm
  rw [he, hv]
  exact hP9cc.2

/-! ## Finite `decide` check for `r = 5` Lemma Seg -/

def bit9 (m : Fin 512) (i : Fin 9) : Bool :=
  (m.val >>> i.val) % 2 == 1

def compLeft9Aux (sub : Fin 512) : ℕ → Fin 9 → Fin 9
  | 0, i => i
  | n + 1, i =>
    if h : 0 < i.val then
      let p : Fin 9 := ⟨i.val - 1, by omega⟩
      if bit9 sub p then compLeft9Aux sub n p else i
    else i

def compLeft9 (sub : Fin 512) (i : Fin 9) : Fin 9 := compLeft9Aux sub 8 i

def count9 (m : Fin 512) : ℕ :=
  (List.finRange 9).countP (fun i => bit9 m i)

def validSub9 (mask sub : Fin 512) (L : Fin 4) : Bool :=
  (count9 sub == 8 - L.val) &&
  (List.finRange 9).all (fun i =>
    !bit9 sub i ||
    ((List.finRange 9).countP (fun j => bit9 sub j && bit9 mask j && compLeft9 sub j == compLeft9 sub i) == 1))

def mkMask9 (f : Fin 9 → Bool) : Fin 512 :=
  ⟨((List.finRange 9).map (fun i => if f i then 2 ^ i.val else 0)).sum, by
    have : ∀ l : List (Fin 9), (l.map (fun i => if f i then 2 ^ i.val else 0)).sum ≤
        (l.map (fun i => 2 ^ i.val)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        by_cases h : f a = true
        · simp only [h, ↓reduceIte]; exact Nat.add_le_add_left ih _
        · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact le_trans ih (Nat.le_add_left _ _)
    have hsum : ((List.finRange 9).map (fun i : Fin 9 => 2 ^ i.val)).sum = 511 := by decide
    have := this (List.finRange 9)
    omega⟩

def trimToSize9 (mask sub : Fin 512) (target : ℕ) : Fin 512 :=
  (List.finRange 9).foldl (fun acc i =>
    let isEnd := (i.val == 0 || !bit9 acc ⟨i.val - 1, by omega⟩) ||
                 (i.val == 8 || !bit9 acc ⟨min (i.val + 1) 8, by omega⟩)
    if count9 acc > target && bit9 acc i && !bit9 mask i && isEnd then
      ⟨acc.val - 2 ^ i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) acc.isLt⟩
    else acc) sub

def segCandidates9 (mask : Fin 512) : List (Fin 512) :=
  let ns := (List.finRange 9).filter (fun i => bit9 mask i)
  let segMask (parity : ℕ) : Fin 512 :=
    mkMask9 (fun x =>
      ((List.range ns.length).filter (fun r => r % 2 == parity)).any (fun r =>
        let lo := if r == 0 then 0 else (ns.getD (r - 1) 0).val + 1
        let hi := if r + 1 == ns.length then 8 else (ns.getD (r + 1) 8).val - 1
        lo ≤ x.val && x.val ≤ hi))
  let twoMask : Fin 512 :=
    if ns.length == 2 then
      let i2 := (ns.getD 1 8).val
      mkMask9 (fun x => x.val + 2 ≤ i2 || i2 ≤ x.val)
    else 0
  [segMask 0, segMask 1, twoMask, 455, 427]

def findSub9 (mask : Fin 512) (L : Fin 4) : Option (Fin 512) :=
  ((segCandidates9 mask).map (fun s => trimToSize9 mask (trimToSize9 mask (trimToSize9 mask s (8 - L.val)) (8 - L.val)) (8 - L.val))).find?
    (fun sub => validSub9 mask sub L)

def isValidN9 (mask : Fin 512) (L : Fin 4) : Bool :=
  (2 ≤ count9 mask) &&
  (List.finRange 9).any (fun i => bit9 mask i && (i.val < 4)) &&
  (List.finRange 9).any (fun i => bit9 mask i && (4 < i.val)) &&
  (L.val != 0 || (List.finRange 9).all (fun i => !bit9 mask i || (i.val == 0 || i.val == 1 || i.val == 7 || i.val == 8))) &&
  (L.val != 1 || (List.finRange 9).all (fun i => !bit9 mask i || (i.val ≤ 2 || 6 ≤ i.val))) &&
  (L.val != 2 || !bit9 mask 4) &&
  !(L.val == 0 && (List.finRange 9).all (fun i => bit9 mask i == (i.val == 0 || i.val == 1 || i.val == 7 || i.val == 8))) &&
  !(L.val == 1 && (List.finRange 9).all (fun i => bit9 mask i == (i.val == 1 || i.val == 2 || i.val == 6 || i.val == 7))) &&
  !(L.val == 1 && (List.finRange 9).all (fun i => bit9 mask i == (i.val == 0 || i.val == 1 || i.val == 2 || i.val == 6 || i.val == 7 || i.val == 8))) &&
  !(L.val == 2 && (List.finRange 9).all (fun i => bit9 mask i == (i.val != 4)))

def adj14 (mask : Fin 512) (L : Fin 4) (a b : Fin 14) : Bool :=
  if a == b then false
  else if ha : a.val < 9 then
    if hb : b.val < 9 then a.val + 1 == b.val || b.val + 1 == a.val
    else if b.val == 9 then bit9 mask ⟨a.val, ha⟩
    else false
  else if hb : b.val < 9 then
    if a.val == 9 then bit9 mask ⟨b.val, hb⟩
    else false
  else
    a.val ≤ 10 + L.val && b.val ≤ 10 + L.val && (a.val + 1 == b.val || b.val + 1 == a.val)

def buildTreeList9 (mask sub : Fin 512) (L : Fin 4) : List (Fin 14 × Fin 10) :=
  let init : List (Fin 14 × Fin 10) :=
    (9, 0) :: (List.finRange (L.val + 1)).map (fun k => (⟨10 + k.val, by omega⟩, ⟨k.val, by omega⟩))
  let step0 := (List.finRange 9).foldl (fun acc i =>
    if bit9 sub i && bit9 mask i then acc ++ [(⟨i.val, by omega⟩, 0)] else acc) init
  let stepN (acc : List (Fin 14 × Fin 10)) : List (Fin 14 × Fin 10) :=
    (List.finRange 9).foldl (fun cur i =>
      if bit9 sub i && !(cur.any (fun p => p.1.val == i.val)) then
        match (List.finRange cur.length).find? (fun pos =>
          let v := (cur.get pos).1
          v.val < 9 && (v.val + 1 == i.val || i.val + 1 == v.val)) with
        | some pos => cur ++ [(⟨i.val, by omega⟩, ⟨min pos.val 9, by omega⟩)]
        | none => cur
      else cur) acc
  Nat.iterate stepN 8 step0

def validTreePairs9 (mask : Fin 512) (L : Fin 4) (pairs : List (Fin 14 × Fin 10)) : Bool :=
  (pairs.length == 10) &&
  (List.finRange 9).all (fun k => ((pairs.getD (k.val + 1) (0, 0)).2).val ≤ k.val) &&
  (List.finRange 10).all (fun i => (List.finRange 10).all (fun j =>
    (i == j) || ((pairs.getD i.val (0, 0)).1 != (pairs.getD j.val (0, 0)).1))) &&
  (List.finRange 10).all (fun i =>
    let v := ((pairs.getD i.val (0, 0)).1).val
    v ≤ 9 || v ≤ 10 + L.val) &&
  (List.finRange 10).all (fun i => (List.finRange 10).all (fun j =>
    let vi := (pairs.getD i.val (0, 0)).1
    let vj := (pairs.getD j.val (0, 0)).1
    let treeAdj := (List.finRange 9).any (fun k =>
      (i == k.succ && j == (pairs.getD (k.val + 1) (0, 0)).2) ||
      (j == k.succ && i == (pairs.getD (k.val + 1) (0, 0)).2))
    adj14 mask L vi vj == treeAdj))

def findTreePairs9 (mask : Fin 512) (L : Fin 4) : Option (List (Fin 14 × Fin 10)) :=
  (findSub9 mask L).map (fun sub => buildTreeList9 mask sub L)

def segCheckL (L : Fin 4) (mask : Fin 512) : Bool :=
  !isValidN9 mask L ||
  match findTreePairs9 mask L with
  | some pairs => validTreePairs9 mask L pairs
  | none => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
lemma seg_tree_decide_L0 : (List.finRange 512).all (segCheckL 0) = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
lemma seg_tree_decide_L1 : (List.finRange 512).all (segCheckL 1) = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
lemma seg_tree_decide_L2 : (List.finRange 512).all (segCheckL 2) = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
lemma seg_tree_decide_L3a :
    (List.finRange 256).all (fun m => segCheckL 3 ⟨m.val, by omega⟩) = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
lemma seg_tree_decide_L3b :
    (List.finRange 256).all (fun m => segCheckL 3 ⟨256 + m.val, by omega⟩) = true := by decide

lemma seg_tree_decide_L3 : (List.finRange 512).all (segCheckL 3) = true := by
  rw [List.all_eq_true]
  intro mask _
  by_cases h : mask.val < 256
  · have := List.all_eq_true.mp seg_tree_decide_L3a ⟨mask.val, h⟩ (List.mem_finRange _)
    simpa using this
  · have := List.all_eq_true.mp seg_tree_decide_L3b ⟨mask.val - 256, by omega⟩ (List.mem_finRange _)
    have heq : (⟨256 + (mask.val - 256), by omega⟩ : Fin 512) = mask := Fin.ext (by simp; omega)
    simpa [heq] using this

lemma seg_tree_decide_all9 (mask : Fin 512) (L : Fin 4) :
    segCheckL L mask = true := by
  fin_cases L
  · exact List.all_eq_true.mp seg_tree_decide_L0 mask (List.mem_finRange mask)
  · exact List.all_eq_true.mp seg_tree_decide_L1 mask (List.mem_finRange mask)
  · exact List.all_eq_true.mp seg_tree_decide_L2 mask (List.mem_finRange mask)
  · exact List.all_eq_true.mp seg_tree_decide_L3 mask (List.mem_finRange mask)

private lemma bit9_mkMask9 (f : Fin 9 → Bool) (i : Fin 9) :
    bit9 (mkMask9 f) i = f i := by
  have hdec : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool, ∀ j : Fin 9,
      bit9 (mkMask9 ![b0, b1, b2, b3, b4, b5, b6, b7, b8]) j =
        ![b0, b1, b2, b3, b4, b5, b6, b7, b8] j := by
    decide
  have hf : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8] := by
    ext j; fin_cases j <;> rfl
  rw [hf]
  exact hdec (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) i

lemma ten_le_of_seg_pairs9 (G : SimpleGraph α) [DecidableRel G.Adj] {x : Fin 9 → α} (hx : IsInducedP9 G x)
    (L : Fin 4) (y : Fin (L.val + 2) → α)
    (hy_inj : Function.Injective y)
    (hy_adj : ∀ a b : Fin (L.val + 2), G.Adj (y a) (y b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val)
    (hy_disj : ∀ a : Fin (L.val + 2), y a ∉ Set.range x)
    (hy_no_cross : ∀ a : Fin (L.val + 2), 0 < a.val → ∀ i : Fin 9, ¬ G.Adj (y a) (x i))
    (hvalid : isValidN9 (mkMask9 (fun i => decide (G.Adj (y 0) (x i)))) L = true) :
    10 ≤ largestInducedTreeSize G := by
  set mask := mkMask9 (fun i => decide (G.Adj (y 0) (x i)))
  have h2 := seg_tree_decide_all9 mask L
  dsimp [segCheckL] at h2
  rw [hvalid] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  cases hfind : findTreePairs9 mask L with
  | none => simp [hfind] at h2
  | some pairs =>
    rw [hfind] at h2
    simp only [validTreePairs9, Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 with ⟨⟨⟨⟨hlen, hp_le⟩, hinj⟩, hbound⟩, hadj_eq⟩
    let p : Fin 9 → Fin 10 := fun k => (pairs.getD (k.val + 1) (0, 0)).2
    have hp : ∀ k : Fin 9, (p k).val ≤ k.val := by
      intro k
      have hk := List.all_eq_true.mp hp_le k (List.mem_finRange k)
      simpa [p] using hk
    let map14 : Fin 14 → α := fun v =>
      if hv : v.val < 9 then x ⟨v.val, hv⟩
      else if hv2 : v.val - 9 < L.val + 2 then y ⟨v.val - 9, hv2⟩
      else y 0
    let f : Fin 10 → α := fun i => map14 (pairs.getD i.val (0, 0)).1
    have hbound_i : ∀ i : Fin 10, ((pairs.getD i.val (0, 0)).1).val < 9 + (L.val + 2) := by
      intro i
      have hb := List.all_eq_true.mp hbound i (List.mem_finRange i)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
      omega
    have hmap_lt : ∀ v : Fin 14, (hv : v.val < 9) → map14 v = x ⟨v.val, hv⟩ := fun v hv => by
      dsimp [map14]; simp [hv]
    have hmap_ge : ∀ v : Fin 14, ¬ v.val < 9 → (hv2 : v.val - 9 < L.val + 2) →
        map14 v = y ⟨v.val - 9, hv2⟩ := fun v h1 h2 => by
      dsimp [map14]; simp [h1, h2]
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hinj_ij := List.all_eq_true.mp (List.all_eq_true.mp hinj i (List.mem_finRange i))
        j (List.mem_finRange j)
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hinj_ij
      have hne_pair : (pairs.getD i.val (0, 0)).1 ≠ (pairs.getD j.val (0, 0)).1 :=
        hinj_ij.resolve_left hne
      set vi := (pairs.getD i.val (0, 0)).1
      set vj := (pairs.getD j.val (0, 0)).1
      have hbi := hbound_i i; have hbj := hbound_i j
      dsimp [f] at hij
      by_cases hi9 : vi.val < 9 <;> by_cases hj9 : vj.val < 9
      · rw [hmap_lt vi hi9, hmap_lt vj hj9] at hij
        exact hne_pair (Fin.ext (by have := congrArg Fin.val (hx.1 hij); simpa using this))
      · have hj2 : vj.val - 9 < L.val + 2 := by omega
        rw [hmap_lt vi hi9, hmap_ge vj hj9 hj2] at hij
        exact hy_disj ⟨vj.val - 9, hj2⟩ ⟨⟨vi.val, hi9⟩, hij⟩
      · have hi2 : vi.val - 9 < L.val + 2 := by omega
        rw [hmap_ge vi hi9 hi2, hmap_lt vj hj9] at hij
        exact hy_disj ⟨vi.val - 9, hi2⟩ ⟨⟨vj.val, hj9⟩, hij.symm⟩
      · have hi2 : vi.val - 9 < L.val + 2 := by omega
        have hj2 : vj.val - 9 < L.val + 2 := by omega
        rw [hmap_ge vi hi9 hi2, hmap_ge vj hj9 hj2] at hij
        have := congrArg Fin.val (hy_inj hij); simp at this
        exact hne_pair (Fin.ext (by omega))
    refine ten_le_of_fin10Tree G p hp f hf_inj ?_
    intro i j
    have hadj_ij := List.all_eq_true.mp (List.all_eq_true.mp hadj_eq i (List.mem_finRange i))
      j (List.mem_finRange j)
    set vi := (pairs.getD i.val (0, 0)).1
    set vj := (pairs.getD j.val (0, 0)).1
    have hbi := hbound_i i; have hbj := hbound_i j
    have hadj_map : G.Adj (f i) (f j) ↔ adj14 mask L vi vj = true := by
      dsimp [f]
      by_cases hi9 : vi.val < 9 <;> by_cases hj9 : vj.val < 9
      · rw [hmap_lt vi hi9, hmap_lt vj hj9, hx.2]
        dsimp [adj14]
        by_cases heq : vi == vj
        · have hveq : vi.val = vj.val := congrArg Fin.val (beq_iff_eq.mp heq)
          simp [heq]; omega
        · simp [heq, hi9, hj9]
      · have hj2 : vj.val - 9 < L.val + 2 := by omega
        rw [hmap_lt vi hi9, hmap_ge vj hj9 hj2]
        dsimp [adj14]
        have hne : (vi == vj) = false := beq_false_of_ne (fun h => by
          have : vi.val = vj.val := congrArg Fin.val h; omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hi9, ↓reduceDIte, hj9]
        by_cases hj9' : vj.val = 9
        · have hj0 : (⟨vj.val - 9, hj2⟩ : Fin (L.val + 2)) = 0 := Fin.ext (by simp [hj9'])
          rw [hj0, SimpleGraph.adj_comm, hj9']
          dsimp [mask]; rw [bit9_mkMask9]; simp
        · have hpos : 0 < (⟨vj.val - 9, hj2⟩ : Fin (L.val + 2)).val := by simp; omega
          have hj9ne : (vj.val == 9) = false := beq_false_of_ne hj9'
          simp only [hj9ne, Bool.false_eq_true, ↓reduceIte, iff_false]
          intro hadj_yx
          exact hy_no_cross _ hpos ⟨vi.val, hi9⟩ hadj_yx.symm
      · have hi2 : vi.val - 9 < L.val + 2 := by omega
        rw [hmap_ge vi hi9 hi2, hmap_lt vj hj9]
        dsimp [adj14]
        have hne : (vi == vj) = false := beq_false_of_ne (fun h => by
          have : vi.val = vj.val := congrArg Fin.val h; omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hi9, ↓reduceDIte, hj9]
        by_cases hi9' : vi.val = 9
        · have hi0 : (⟨vi.val - 9, hi2⟩ : Fin (L.val + 2)) = 0 := Fin.ext (by simp [hi9'])
          rw [hi0, hi9']
          dsimp [mask]; rw [bit9_mkMask9]; simp
        · have hpos : 0 < (⟨vi.val - 9, hi2⟩ : Fin (L.val + 2)).val := by simp; omega
          have hi9ne : (vi.val == 9) = false := beq_false_of_ne hi9'
          simp only [hi9ne, Bool.false_eq_true, ↓reduceIte, iff_false]
          exact hy_no_cross _ hpos ⟨vj.val, hj9⟩
      · have hi2 : vi.val - 9 < L.val + 2 := by omega
        have hj2 : vj.val - 9 < L.val + 2 := by omega
        rw [hmap_ge vi hi9 hi2, hmap_ge vj hj9 hj2, hy_adj]
        dsimp [adj14]
        by_cases heq : vi == vj
        · have hveq : vi.val = vj.val := congrArg Fin.val (beq_iff_eq.mp heq)
          simp [heq]; omega
        · simp [heq, hi9, hj9, (show vi.val ≤ 10 + L.val by omega),
            (show vj.val ≤ 10 + L.val by omega)]
          omega
    have hadj_b : adj14 mask L vi vj = (List.finRange 9).any (fun k =>
        i == k.succ && j == (pairs.getD (k.val + 1) (0, 0)).2 ||
        j == k.succ && i == (pairs.getD (k.val + 1) (0, 0)).2) := beq_iff_eq.mp hadj_ij
    rw [hadj_map, hadj_b]
    rw [fin10Tree_adj_iff]
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨k, _, hk⟩
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨k, rfl, rfl⟩
      · right; exact ⟨k, rfl, rfl⟩
    · rintro (⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩)
      · exact ⟨k, List.mem_finRange k, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨k, List.mem_finRange k, Or.inr ⟨rfl, rfl⟩⟩

end ProofGen.Conjecture84
