module

public import ProofGen.Conjecture84.Conjecture84Rad4Ecc4Core
public import Mathlib.Tactic

/-!
# WOWII Conjecture 84, `rad = 4, δ = 1, ecc(v) = 4` — Middle-of-$P_7$ Lemma (Lemma M + Seg)

Formalizes §2 of `findings/rad4_ecc4_complete_proof.md`:
Given an induced path `P = x₀ x₁ … x₆` on 7 vertices and a vertex `s` with `G.dist (x 3) s = 4`,
assuming `largestInducedTreeSize G < 8`, one of the four explicit configurations
`(J1)`, `(E1)`, `(E2)`, `(E3)` must hold.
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

/-- An induced path on 7 vertices. -/
def IsInducedP7 (G : SimpleGraph α) (x : Fin 7 → α) : Prop :=
  Function.Injective x ∧ ∀ i j : Fin 7, G.Adj (x i) (x j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

lemma IsInducedP7.dist_le (G : SimpleGraph α) (hconn : G.Connected) {x : Fin 7 → α}
    (hx : IsInducedP7 G x) (i j : Fin 7) :
    G.dist (x i) (x j) ≤ (i.val - j.val) + (j.val - i.val) := by
  have hstep : ∀ d : ℕ, ∀ a b : Fin 7,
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
      · let a1 : Fin 7 := ⟨a.val + 1, by omega⟩
        have hadj : G.Adj (x a) (x a1) := (hx.2 a a1).mpr (Or.inl rfl)
        have hih := ih a1 b (by simp [a1]; omega)
        have htri := hconn.dist_triangle (u := x a) (v := x a1) (w := x b)
        have hd1 := dist_adj_le_one G hadj
        omega
      · have hgt : b.val < a.val := by omega
        let b1 : Fin 7 := ⟨b.val + 1, by omega⟩
        have hadj : G.Adj (x b1) (x b) := (hx.2 b1 b).mpr (Or.inr rfl)
        have hih := ih a b1 (by simp [b1]; omega)
        have htri := hconn.dist_triangle (u := x a) (v := x b1) (w := x b)
        have hd1 := dist_adj_le_one G hadj
        omega
  exact hstep _ i j rfl

lemma IsInducedP7.isTree (G : SimpleGraph α) {x : Fin 7 → α} (hx : IsInducedP7 G x) :
    (G.induce ((Finset.univ.image x : Finset α) : Set α)).IsTree := by
  classical
  -- Build a `SimpleGraph (Fin 7)` path and show isomorphism, or use `fin8Tree`-style proof:
  -- Actually `x` gives an isomorphism from `P7` (parent array `![0,1,2,3,4,5]`)!
  let P7 : SimpleGraph (Fin 7) :=
    { Adj := fun i j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => by omega⟩ }
  have hP7_conn : P7.Connected := by
    have h0 : ∀ n : ℕ, ∀ i : Fin 7, i.val ≤ n → P7.Reachable i 0 := by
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
        · let i' : Fin 7 := ⟨i.val - 1, by omega⟩
          have hadj : P7.Adj i i' := Or.inr (by simp [i']; omega)
          exact hadj.reachable.trans (ih i' (by simp [i']; omega))
    exact ⟨fun i j => (h0 6 i (by omega)).trans (h0 6 j (by omega)).symm⟩
  have hP7_tree : P7.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hP7_conn, ?_⟩
    have hV : Nat.card (Fin 7) = 7 := by simp
    rw [hV]
    let e : Fin 6 → P7.edgeSet := fun i => ⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by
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
              have ha : (⟨b.val + 1, by omega⟩ : Fin 7) = a := Fin.ext h
              have hb : (⟨b.val, by omega⟩ : Fin 7) = b := Fin.ext rfl
              rw [ha])⟩
    have hE : Nat.card P7.edgeSet = 6 := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective he_bij, Fintype.card_fin]
    rw [hE]
  set S : Finset α := Finset.univ.image x with hSdef
  have hmem : ∀ i : Fin 7, x i ∈ (S : Set α) := fun i =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i))
  let iso : P7 ≃g G.induce (S : Set α) :=
    { toFun := fun i => ⟨x i, hmem i⟩
      invFun := fun y => Classical.choose (Finset.mem_image.mp (Finset.mem_coe.mp y.2))
      left_inv := fun i => by
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp (hmem i)))
        exact hx.1 hspec.2
      right_inv := fun y => by
        have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp y.2))
        exact Subtype.ext hspec.2
      map_rel_iff' := fun {i j} => by
        change G.Adj (x i) (x j) ↔ P7.Adj i j
        exact hx.2 i j }
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hP7cc := SimpleGraph.isTree_iff_connected_and_card.mp hP7_tree
  refine ⟨iso.connected_iff.mp hP7cc.1, ?_⟩
  have he : Nat.card (G.induce (S : Set α)).edgeSet = Nat.card P7.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_congr iso.mapEdgeSet.symm
  have hv : Nat.card ↥(S : Set α) = Nat.card (Fin 7) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_congr iso.symm
  rw [he, hv]
  exact hP7cc.2

/-! ## Finite `decide` check for Lemma Seg -/

def bit7 (m : Fin 128) (i : Fin 7) : Bool :=
  (m.val >>> i.val) % 2 == 1

def compLeftAux (sub : Fin 128) : ℕ → Fin 7 → Fin 7
  | 0, i => i
  | n + 1, i =>
    if h : 0 < i.val then
      let p : Fin 7 := ⟨i.val - 1, by omega⟩
      if bit7 sub p then compLeftAux sub n p else i
    else i

def compLeft (sub : Fin 128) (i : Fin 7) : Fin 7 := compLeftAux sub 6 i

def count7 (m : Fin 128) : ℕ :=
  (List.finRange 7).countP (fun i => bit7 m i)

def validSub (mask sub : Fin 128) (L : Fin 3) : Bool :=
  (count7 sub == 6 - L.val) &&
  (List.finRange 7).all (fun i =>
    !bit7 sub i ||
    ((List.finRange 7).countP (fun j => bit7 sub j && bit7 mask j && compLeft sub j == compLeft sub i) == 1))

def mkMask (f : Fin 7 → Bool) : Fin 128 :=
  ⟨((List.finRange 7).map (fun i => if f i then 2 ^ i.val else 0)).sum, by
    have : ∀ l : List (Fin 7), (l.map (fun i => if f i then 2 ^ i.val else 0)).sum ≤
        (l.map (fun i => 2 ^ i.val)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        by_cases h : f a = true
        · simp only [h, ↓reduceIte]; exact Nat.add_le_add_left ih _
        · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact le_trans ih (Nat.le_add_left _ _)
    have hsum : ((List.finRange 7).map (fun i : Fin 7 => 2 ^ i.val)).sum = 127 := by decide
    have := this (List.finRange 7)
    omega⟩

def trimToSize (mask sub : Fin 128) (target : ℕ) : Fin 128 :=
  (List.finRange 7).foldl (fun acc i =>
    let isEnd := (i.val == 0 || !bit7 acc ⟨i.val - 1, by omega⟩) ||
                 (i.val == 6 || !bit7 acc ⟨min (i.val + 1) 6, by omega⟩)
    if count7 acc > target && bit7 acc i && !bit7 mask i && isEnd then
      ⟨acc.val - 2 ^ i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) acc.isLt⟩
    else acc) sub

def segCandidates (mask : Fin 128) : List (Fin 128) :=
  let ns := (List.finRange 7).filter (fun i => bit7 mask i)
  let segMask (parity : ℕ) : Fin 128 :=
    mkMask (fun x =>
      ((List.range ns.length).filter (fun r => r % 2 == parity)).any (fun r =>
        let lo := if r == 0 then 0 else (ns.getD (r - 1) 0).val + 1
        let hi := if r + 1 == ns.length then 6 else (ns.getD (r + 1) 6).val - 1
        lo ≤ x.val && x.val ≤ hi))
  let twoMask : Fin 128 :=
    if ns.length == 2 then
      let i2 := (ns.getD 1 6).val
      mkMask (fun x => x.val + 2 ≤ i2 || i2 ≤ x.val)
    else 0
  [segMask 0, segMask 1, twoMask]

def findSub (mask : Fin 128) (L : Fin 3) : Option (Fin 128) :=
  ((segCandidates mask).map (fun s => trimToSize mask (trimToSize mask s (6 - L.val)) (6 - L.val))).find?
    (fun sub => validSub mask sub L)

def isValidN (mask : Fin 128) (L : Fin 3) : Bool :=
  (2 ≤ count7 mask) &&
  (List.finRange 7).any (fun i => bit7 mask i && (i.val < 3)) &&
  (List.finRange 7).any (fun i => bit7 mask i && (3 < i.val)) &&
  (L.val != 0 || (List.finRange 7).all (fun i => !bit7 mask i || (i.val == 0 || i.val == 1 || i.val == 5 || i.val == 6))) &&
  (L.val != 1 || !bit7 mask 3) &&
  !(L.val == 0 && (List.finRange 7).all (fun i => bit7 mask i == (i.val == 0 || i.val == 1 || i.val == 5 || i.val == 6))) &&
  !(L.val == 1 && (List.finRange 7).all (fun i => bit7 mask i == (i.val == 1 || i.val == 2 || i.val == 4 || i.val == 5))) &&
  !(L.val == 1 && (List.finRange 7).all (fun i => bit7 mask i == (i.val != 3)))

set_option maxRecDepth 4096 in
lemma seg_decide_all :
    (List.finRange 128).all (fun mask =>
      (List.finRange 3).all (fun L => !isValidN mask L || (findSub mask L).isSome)) = true := by
  decide

theorem seg_decide : ∀ mask : Fin 128, ∀ L : Fin 3,
    isValidN mask L = true → (findSub mask L).isSome = true := by
  intro mask L h
  have hall := List.all_eq_true.mp seg_decide_all mask (List.mem_finRange mask)
  have hall2 := List.all_eq_true.mp hall L (List.mem_finRange L)
  simp [h] at hall2
  exact hall2

/-! ## Building the `fin8Tree` from `findSub` -/

def adj11 (mask : Fin 128) (L : Fin 3) (a b : Fin 11) : Bool :=
  if a == b then false
  else if ha : a.val < 7 then
    if hb : b.val < 7 then a.val + 1 == b.val || b.val + 1 == a.val
    else if b.val == 7 then bit7 mask ⟨a.val, ha⟩
    else false
  else if hb : b.val < 7 then
    if a.val == 7 then bit7 mask ⟨b.val, hb⟩
    else false
  else
    a.val ≤ 8 + L.val && b.val ≤ 8 + L.val && (a.val + 1 == b.val || b.val + 1 == a.val)

def buildTreeList (mask sub : Fin 128) (L : Fin 3) : List (Fin 11 × Fin 8) :=
  let init : List (Fin 11 × Fin 8) :=
    (7, 0) :: (List.finRange (L.val + 1)).map (fun k => (⟨8 + k.val, by omega⟩, ⟨k.val, by omega⟩))
  let step0 := (List.finRange 7).foldl (fun acc i =>
    if bit7 sub i && bit7 mask i then acc ++ [(⟨i.val, by omega⟩, 0)] else acc) init
  let stepN (acc : List (Fin 11 × Fin 8)) : List (Fin 11 × Fin 8) :=
    (List.finRange 7).foldl (fun cur i =>
      if bit7 sub i && !(cur.any (fun p => p.1.val == i.val)) then
        match (List.finRange cur.length).find? (fun pos =>
          let v := (cur.get pos).1
          v.val < 7 && (v.val + 1 == i.val || i.val + 1 == v.val)) with
        | some pos => cur ++ [(⟨i.val, by omega⟩, ⟨min pos.val 7, by omega⟩)]
        | none => cur
      else cur) acc
  Nat.iterate stepN 6 step0

def validTreePairs (mask : Fin 128) (L : Fin 3) (pairs : List (Fin 11 × Fin 8)) : Bool :=
  (pairs.length == 8) &&
  (List.finRange 7).all (fun k => ((pairs.getD (k.val + 1) (0, 0)).2).val ≤ k.val) &&
  (List.finRange 8).all (fun i => (List.finRange 8).all (fun j =>
    (i == j) || ((pairs.getD i.val (0, 0)).1 != (pairs.getD j.val (0, 0)).1))) &&
  (List.finRange 8).all (fun i =>
    let v := ((pairs.getD i.val (0, 0)).1).val
    v ≤ 7 || v ≤ 8 + L.val) &&
  (List.finRange 8).all (fun i => (List.finRange 8).all (fun j =>
    let vi := (pairs.getD i.val (0, 0)).1
    let vj := (pairs.getD j.val (0, 0)).1
    let treeAdj := (List.finRange 7).any (fun k =>
      (i == k.succ && j == (pairs.getD (k.val + 1) (0, 0)).2) ||
      (j == k.succ && i == (pairs.getD (k.val + 1) (0, 0)).2))
    adj11 mask L vi vj == treeAdj))

def findTreePairs (mask : Fin 128) (L : Fin 3) : Option (List (Fin 11 × Fin 8)) :=
  (findSub mask L).map (fun sub => buildTreeList mask sub L)

set_option maxRecDepth 8192 in
lemma seg_tree_decide_all :
    (List.finRange 128).all (fun mask =>
      (List.finRange 3).all (fun L =>
        !isValidN mask L ||
        match findTreePairs mask L with
        | some pairs => validTreePairs mask L pairs
        | none => false)) = true := by
  decide

/-! ## Bridge from `seg_tree_decide_all` to `8 ≤ largestInducedTreeSize G` -/

private lemma bit7_mkMask (f : Fin 7 → Bool) (i : Fin 7) :
    bit7 (mkMask f) i = f i := by
  -- Prove by `fin_cases i` or general bit lemma? Actually `f` is arbitrary, so prove by `decide`? No, `f` is a function!
  -- Wait: `mkMask f` is `∑_{j : Fin 7} (if f j then 2^j else 0)`.
  -- Since `Fin 7 → Bool` has only 128 functions? No, let's prove `bit7_mkMask` by `Nat.testBit` / `decide`?
  -- Even simpler: prove `∀ b0 b1 b2 b3 b4 b5 b6 : Bool, ∀ i : Fin 7, bit7 (mkMask ![b0,b1,b2,b3,b4,b5,b6]) i = ![b0,b1,b2,b3,b4,b5,b6] i` by `decide`!!
  have hdec : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, ∀ j : Fin 7,
      bit7 (mkMask ![b0, b1, b2, b3, b4, b5, b6]) j = ![b0, b1, b2, b3, b4, b5, b6] j := by
    decide
  have hf : f = ![f 0, f 1, f 2, f 3, f 4, f 5, f 6] := by
    ext j; fin_cases j <;> rfl
  rw [hf]
  exact hdec (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) i

lemma eight_le_of_seg_pairs (G : SimpleGraph α) [DecidableRel G.Adj] {x : Fin 7 → α} (hx : IsInducedP7 G x)
    (L : Fin 3) (y : Fin (L.val + 2) → α)
    (hy_inj : Function.Injective y)
    (hy_adj : ∀ a b : Fin (L.val + 2), G.Adj (y a) (y b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val)
    (hy_disj : ∀ a : Fin (L.val + 2), y a ∉ Set.range x)
    (hy_no_cross : ∀ a : Fin (L.val + 2), 0 < a.val → ∀ i : Fin 7, ¬ G.Adj (y a) (x i))
    (hvalid : isValidN (mkMask (fun i => decide (G.Adj (y 0) (x i)))) L = true) :
    8 ≤ largestInducedTreeSize G := by
  set mask := mkMask (fun i => decide (G.Adj (y 0) (x i)))
  have h1 := List.all_eq_true.mp seg_tree_decide_all mask (List.mem_finRange mask)
  have h2 := List.all_eq_true.mp h1 L (List.mem_finRange L)
  rw [hvalid] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  cases hfind : findTreePairs mask L with
  | none => simp [hfind] at h2
  | some pairs =>
    rw [hfind] at h2
    simp only [validTreePairs, Bool.and_eq_true, beq_iff_eq] at h2
    rcases h2 with ⟨⟨⟨⟨hlen, hp_le⟩, hinj⟩, hbound⟩, hadj_eq⟩
    let p : Fin 7 → Fin 8 := fun k => (pairs.getD (k.val + 1) (0, 0)).2
    have hp : ∀ k : Fin 7, (p k).val ≤ k.val := by
      intro k
      have hk := List.all_eq_true.mp hp_le k (List.mem_finRange k)
      simpa [p] using hk
    let map11 : Fin 11 → α := fun v =>
      if hv : v.val < 7 then x ⟨v.val, hv⟩
      else if hv2 : v.val - 7 < L.val + 2 then y ⟨v.val - 7, hv2⟩
      else y 0
    let f : Fin 8 → α := fun i => map11 (pairs.getD i.val (0, 0)).1
    have hbound_i : ∀ i : Fin 8, ((pairs.getD i.val (0, 0)).1).val < 7 + (L.val + 2) := by
      intro i
      have hb := List.all_eq_true.mp hbound i (List.mem_finRange i)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
      omega
    have hmap_lt : ∀ v : Fin 11, (hv : v.val < 7) → map11 v = x ⟨v.val, hv⟩ := fun v hv => by
      dsimp [map11]; simp [hv]
    have hmap_ge : ∀ v : Fin 11, ¬ v.val < 7 → (hv2 : v.val - 7 < L.val + 2) →
        map11 v = y ⟨v.val - 7, hv2⟩ := fun v h1 h2 => by
      dsimp [map11]; simp [h1, h2]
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
      by_cases hi7 : vi.val < 7 <;> by_cases hj7 : vj.val < 7
      · rw [hmap_lt vi hi7, hmap_lt vj hj7] at hij
        exact hne_pair (Fin.ext (by have := congrArg Fin.val (hx.1 hij); simpa using this))
      · have hj2 : vj.val - 7 < L.val + 2 := by omega
        rw [hmap_lt vi hi7, hmap_ge vj hj7 hj2] at hij
        exact hy_disj ⟨vj.val - 7, hj2⟩ ⟨⟨vi.val, hi7⟩, hij⟩
      · have hi2 : vi.val - 7 < L.val + 2 := by omega
        rw [hmap_ge vi hi7 hi2, hmap_lt vj hj7] at hij
        exact hy_disj ⟨vi.val - 7, hi2⟩ ⟨⟨vj.val, hj7⟩, hij.symm⟩
      · have hi2 : vi.val - 7 < L.val + 2 := by omega
        have hj2 : vj.val - 7 < L.val + 2 := by omega
        rw [hmap_ge vi hi7 hi2, hmap_ge vj hj7 hj2] at hij
        have := congrArg Fin.val (hy_inj hij); simp at this
        exact hne_pair (Fin.ext (by omega))
    refine eight_le_of_fin8Tree G p hp f hf_inj ?_
    intro i j
    have hadj_ij := List.all_eq_true.mp (List.all_eq_true.mp hadj_eq i (List.mem_finRange i))
      j (List.mem_finRange j)
    simp only [beq_iff_eq] at hadj_ij
    set vi := (pairs.getD i.val (0, 0)).1
    set vj := (pairs.getD j.val (0, 0)).1
    have hbi := hbound_i i; have hbj := hbound_i j
    have htree_iff : (fin8Tree p hp).Adj i j ↔
        ((List.finRange 7).any (fun k =>
          (i == k.succ && j == (pairs.getD (k.val + 1) (0, 0)).2) ||
          (j == k.succ && i == (pairs.getD (k.val + 1) (0, 0)).2))) = true := by
      rw [fin8Tree_adj_iff]
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq]
      constructor
      · rintro (⟨k, h1, h2⟩ | ⟨k, h1, h2⟩)
        · exact ⟨k, Or.inl ⟨h1, h2⟩⟩
        · exact ⟨k, Or.inr ⟨h1, h2⟩⟩
      · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact Or.inl ⟨k, h1, h2⟩
        · exact Or.inr ⟨k, h1, h2⟩
    rw [htree_iff, ← hadj_ij]
    change G.Adj (map11 vi) (map11 vj) ↔ adj11 mask L vi vj = true
    by_cases hij_eq : vi = vj
    · rw [hij_eq, adj11]
      simp [G.loopless]
    · dsimp [adj11]
      have hne_bool : (vi == vj) = false := beq_false_of_ne hij_eq
      rw [hne_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hi7 : vi.val < 7 <;> by_cases hj7 : vj.val < 7
      · simp only [hi7, hj7, ↓reduceDIte, ↓reduceIte, hmap_lt vi hi7, hmap_lt vj hj7, hx.2,
          Bool.or_eq_true, beq_iff_eq]
      · have hj2 : vj.val - 7 < L.val + 2 := by omega
        simp only [hi7, hj7, ↓reduceDIte, ↓reduceIte, hmap_lt vi hi7, hmap_ge vj hj7 hj2]
        by_cases hj7_7 : vj.val = 7
        · have h0 : (⟨vj.val - 7, hj2⟩ : Fin (L.val + 2)) = 0 := Fin.ext (by simp [hj7_7])
          simp only [hj7_7, beq_self_eq_true, ↓reduceIte, h0]
          dsimp [mask]
          rw [SimpleGraph.adj_comm, bit7_mkMask]
          simp [decide_eq_true_eq]
        · have hpos : 0 < (⟨vj.val - 7, hj2⟩ : Fin (L.val + 2)).val := by simp; omega
          have hne7 : (vj.val == 7) = false := beq_false_of_ne hj7_7
          rw [hne7]
          simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
          exact fun h => hy_no_cross _ hpos ⟨vi.val, hi7⟩ h.symm
      · have hi2 : vi.val - 7 < L.val + 2 := by omega
        simp only [hi7, hj7, ↓reduceDIte, ↓reduceIte, hmap_ge vi hi7 hi2, hmap_lt vj hj7]
        by_cases hi7_7 : vi.val = 7
        · have h0 : (⟨vi.val - 7, hi2⟩ : Fin (L.val + 2)) = 0 := Fin.ext (by simp [hi7_7])
          simp only [hi7_7, beq_self_eq_true, ↓reduceIte, h0]
          dsimp [mask]
          rw [bit7_mkMask]
          simp [decide_eq_true_eq]
        · have hpos : 0 < (⟨vi.val - 7, hi2⟩ : Fin (L.val + 2)).val := by simp; omega
          have hne7 : (vi.val == 7) = false := beq_false_of_ne hi7_7
          rw [hne7]
          simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
          exact hy_no_cross _ hpos ⟨vj.val, hj7⟩
      · have hi2 : vi.val - 7 < L.val + 2 := by omega
        have hj2 : vj.val - 7 < L.val + 2 := by omega
        simp only [hi7, hj7, ↓reduceDIte, ↓reduceIte, hmap_ge vi hi7 hi2, hmap_ge vj hj7 hj2, hy_adj]
        have hi_le : vi.val ≤ 8 + L.val := by omega
        have hj_le : vj.val ≤ 8 + L.val := by omega
        simp [hi_le, hj_le]
        omega

/-! ## Main Middle-of-$P_7$ Theorem (Lemma M + Lemma Seg) -/

/-- Disjunction of the four surviving configurations in Lemma M + Seg. -/
def LemmaMResult (G : SimpleGraph α) (x : Fin 7 → α) (s : α) : Prop :=
  (∀ i : Fin 7, G.Adj s (x i) ↔ i = 0 ∨ i = 6) ∨
  (∃ t : α, t ∉ Set.range x ∧ G.Adj s t ∧ 3 ≤ G.dist (x 3) t ∧
    (∀ i : Fin 7, ¬ G.Adj s (x i)) ∧
    (∀ i : Fin 7, G.Adj t (x i) ↔ i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 6)) ∨
  (∃ q t : α, q ∉ Set.range x ∧ t ∉ Set.range x ∧ q ≠ s ∧ ¬ G.Adj s t ∧
    G.Adj s q ∧ G.Adj q t ∧ 3 ≤ G.dist (x 3) q ∧ 2 ≤ G.dist (x 3) t ∧
    (∀ i : Fin 7, ¬ G.Adj s (x i)) ∧ (∀ i : Fin 7, ¬ G.Adj q (x i)) ∧
    (∀ i : Fin 7, G.Adj t (x i) ↔ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5)) ∨
  (∃ q t : α, q ∉ Set.range x ∧ t ∉ Set.range x ∧ q ≠ s ∧ ¬ G.Adj s t ∧
    G.Adj s q ∧ G.Adj q t ∧ 3 ≤ G.dist (x 3) q ∧ 2 ≤ G.dist (x 3) t ∧
    (∀ i : Fin 7, ¬ G.Adj s (x i)) ∧ (∀ i : Fin 7, ¬ G.Adj q (x i)) ∧
    (∀ i : Fin 7, G.Adj t (x i) ↔ i ≠ 3))

private lemma fin8_p8_contradiction (G : SimpleGraph α) (hlt : largestInducedTreeSize G < 8)
    (f : Fin 8 → α) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    False := by
  let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
  have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
  have h8 : 8 ≤ largestInducedTreeSize G := by
    have hdec : ∀ i j : Fin 8, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔
        ((∃ k : Fin 7, (i = k.succ ∧ j = p k) ∨ (j = k.succ ∧ i = p k))) := by decide
    refine eight_le_of_fin8Tree G p hp f hf ?_
    intro i j
    rw [hadj i j, fin8Tree_adj_iff, hdec i j]
    exact exists_or
  omega

theorem eight_le_of_P7_and_far (G : SimpleGraph α) [DecidableRel G.Adj] (hconn : G.Connected)
    {x : Fin 7 → α} (hx : IsInducedP7 G x) {s : α} (hs : G.dist (x 3) s = 4)
    (hlt : largestInducedTreeSize G < 8) :
    LemmaMResult G x s := by
  have hs_not_mem : s ∉ Set.range x := by
    rintro ⟨i, hi⟩
    have hd := hx.dist_le G hconn 3 i
    rw [hi, hs] at hd
    omega
  set S : Finset α := Finset.univ.image x with hSdef
  have hS_tree : (G.induce (S : Set α)).IsTree := hx.isTree G
  have hS_card : S.card = 7 := by
    rw [hSdef, Finset.card_image_of_injective _ hx.1, Finset.card_fin]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset (Fin 7)).Nonempty)
    (fun i => G.dist s (x i))
  set j := G.dist s (x i₀)
  have hj_min : ∀ i : Fin 7, j ≤ G.dist s (x i) := fun i => by
    have := Finset.inf'_le (fun k : Fin 7 => G.dist s (x k)) (Finset.mem_univ i)
    rw [hi₀] at this; exact this
  have hj_le : j ≤ 4 := by
    have := hj_min 3
    rw [SimpleGraph.dist_comm, hs] at this
    exact this
  have hj_ge : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    obtain ⟨q0, _, hq0⟩ := hconn.exists_path_of_dist s (x i₀)
    have hq0' : q0.length = 0 := hq0.trans hj0
    cases q0 with
    | nil => exact hs_not_mem ⟨i₀, rfl⟩
    | cons _ _ => simp at hq0'
  by_cases hj1 : j = 1
  · -- Case j = 1: `s` has ≥ 2 neighbours in `S`, all in `{x 0, x 6}`, so `(J1)` holds.
    have hadj_only : ∀ i : Fin 7, G.Adj s (x i) → i = 0 ∨ i = 6 := by
      intro i hadj
      have htri := hconn.dist_triangle (u := x 3) (v := x i) (w := s)
      have hd1 := dist_adj_le_one G hadj.symm
      have hd2 := hx.dist_le G hconn 3 i
      have : i.val = 0 ∨ i.val = 6 := by omega
      rcases this with h | h <;> [left; right] <;> exact Fin.ext h
    have hs_not_S : s ∉ S := by simpa [hSdef] using hs_not_mem
    have hno1 := no_one_neighbor_of_lt G hS_tree hS_card hlt hs_not_S
    have hex0 : G.Adj s (x i₀) := by
      rw [← SimpleGraph.dist_eq_one_iff_adj]; exact hj1
    have hne : ∃ i₁ : Fin 7, i₁ ≠ i₀ ∧ G.Adj s (x i₁) := by
      by_contra hnone
      push Not at hnone
      apply hno1
      refine ⟨x i₀, ⟨by rw [hSdef]; exact Finset.mem_image_of_mem x (Finset.mem_univ i₀), hex0⟩, ?_⟩
      rintro w ⟨hwS, hsw⟩
      rw [hSdef, Finset.mem_image] at hwS
      rcases hwS with ⟨i₁, _, rfl⟩
      by_cases h10 : i₁ = i₀
      · rw [h10]
      · exact absurd hsw (hnone i₁ h10)
    rcases hne with ⟨i₁, hne10, hex1⟩
    have h06_0 := hadj_only i₀ hex0
    have h06_1 := hadj_only i₁ hex1
    left
    intro i
    rcases h06_0 with h0_0 | h0_6 <;> rcases h06_1 with h1_0 | h1_6
    · rw [h0_0, h1_0] at hne10; exact absurd rfl hne10
    · rw [h0_0] at hex0; rw [h1_6] at hex1
      exact ⟨hadj_only i, fun h => by rcases h with rfl | rfl <;> assumption⟩
    · rw [h0_6] at hex0; rw [h1_0] at hex1
      exact ⟨hadj_only i, fun h => by rcases h with rfl | rfl <;> assumption⟩
    · rw [h0_6, h1_6] at hne10; exact absurd rfl hne10
  · -- Case j ≥ 2 (`j ∈ {2, 3, 4}`)
    have hj2 : 2 ≤ j := by omega
    obtain ⟨q, _, hq_len⟩ := hconn.exists_path_of_dist s (x i₀)
    have hq_j : q.length = j := hq_len
    let L : Fin 3 := ⟨j - 2, by omega⟩
    have hLj : L.val + 2 = j := by simp [L]; omega
    let y : Fin (L.val + 2) → α := fun a => q.getVert (j - 1 - a.val)
    have hy_dist_s : ∀ a : Fin (L.val + 2), G.dist s (y a) = j - 1 - a.val := fun a => by
      simpa [y] using dist_getVert_of_shortest G hconn hq_len (i := 0) (j := j - 1 - a.val)
        (by omega) (by rw [hq_j]; omega)
    have hy_inj : Function.Injective y := by
      intro a b hab
      have hda := hy_dist_s a; have hdb := hy_dist_s b
      rw [hab] at hda
      exact Fin.ext (by omega)
    have hy_adj : ∀ a b : Fin (L.val + 2), G.Adj (y a) (y b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
      intro a b
      constructor
      · intro hadj
        have htri1 := hconn.dist_triangle (u := s) (v := y a) (w := y b)
        have htri2 := hconn.dist_triangle (u := s) (v := y b) (w := y a)
        have hd1 := dist_adj_le_one G hadj
        have hd2 := dist_adj_le_one G hadj.symm
        have hda := hy_dist_s a; have hdb := hy_dist_s b
        have hne : a ≠ b := fun h => G.loopless.irrefl _ (h ▸ hadj)
        have : a.val ≠ b.val := fun h => hne (Fin.ext h)
        omega
      · rintro (h | h)
        · have hlt_q : j - 1 - b.val < q.length := by rw [hq_j]; omega
          have hadj := SimpleGraph.Walk.adj_getVert_succ q hlt_q
          have hidx : j - 1 - a.val = j - 1 - b.val + 1 := by omega
          change G.Adj (q.getVert (j - 1 - a.val)) (q.getVert (j - 1 - b.val))
          rw [hidx]; exact hadj.symm
        · have hlt_q : j - 1 - a.val < q.length := by rw [hq_j]; omega
          have hadj := SimpleGraph.Walk.adj_getVert_succ q hlt_q
          have hidx : j - 1 - b.val = j - 1 - a.val + 1 := by omega
          change G.Adj (q.getVert (j - 1 - a.val)) (q.getVert (j - 1 - b.val))
          rw [hidx]; exact hadj
    have hy_disj : ∀ a : Fin (L.val + 2), y a ∉ Set.range x := by
      rintro a ⟨i, hi⟩
      have hda := hy_dist_s a
      have hmin := hj_min i
      rw [hi] at hmin
      omega
    have hy_no_cross : ∀ a : Fin (L.val + 2), 0 < a.val → ∀ i : Fin 7, ¬ G.Adj (y a) (x i) := by
      intro a ha i hadj
      have htri := hconn.dist_triangle (u := s) (v := y a) (w := x i)
      have hd1 := dist_adj_le_one G hadj
      have hda := hy_dist_s a
      have hmin := hj_min i
      omega
    set t := y 0
    have ht_adj_i0 : G.Adj t (x i₀) := by
      have hlt_q : j - 1 < q.length := by rw [hq_j]; omega
      have hadj := SimpleGraph.Walk.adj_getVert_succ q hlt_q
      have h1 : q.getVert (j - 1) = t := rfl
      have h2 : q.getVert (j - 1 + 1) = x i₀ := by
        have : j - 1 + 1 = q.length := by omega
        rw [this, q.getVert_length]
      rwa [h1, h2] at hadj
    have ht_not_S : t ∉ S := by simpa [hSdef] using hy_disj 0
    have hno1 := no_one_neighbor_of_lt G hS_tree hS_card hlt ht_not_S
    set N : Finset (Fin 7) := Finset.univ.filter (fun i => G.Adj t (x i))
    have hN_nonempty : N.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ht_adj_i0⟩⟩
    have hN_card2 : 2 ≤ N.card := by
      by_contra hlt2
      have hcard1 : N.card = 1 := by
        have := Finset.Nonempty.card_pos hN_nonempty; omega
      obtain ⟨i1, hi1⟩ := Finset.card_eq_one.mp hcard1
      apply hno1
      refine ⟨x i1, ⟨by rw [hSdef]; exact Finset.mem_image_of_mem x (Finset.mem_univ i1), ?_⟩, ?_⟩
      · have : i1 ∈ N := by rw [hi1]; exact Finset.mem_singleton_self i1
        exact (Finset.mem_filter.mp this).2
      · rintro w ⟨hwS, htw⟩
        rw [hSdef, Finset.mem_image] at hwS
        rcases hwS with ⟨i2, _, rfl⟩
        have hi2N : i2 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i2, htw⟩
        rw [hi1, Finset.mem_singleton] at hi2N
        rw [hi2N]
    let hmin : Fin 7 := N.min' hN_nonempty
    let hmax : Fin 7 := N.max' hN_nonempty
    have hhmin_mem : G.Adj t (x hmin) := (Finset.mem_filter.mp (N.min'_mem hN_nonempty)).2
    have hhmax_mem : G.Adj t (x hmax) := (Finset.mem_filter.mp (N.max'_mem hN_nonempty)).2
    have hhmin_le : ∀ i : Fin 7, G.Adj t (x i) → hmin.val ≤ i.val := fun i hi =>
      N.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hhmax_ge : ∀ i : Fin 7, G.Adj t (x i) → i.val ≤ hmax.val := fun i hi =>
      N.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    -- Extremal extensions: `j ≤ hmax.val` and `hmin.val + j ≤ 6`
    have hj_le_hmax : j ≤ hmax.val := by
      by_contra hlt_max
      have h8_le : j + (7 - hmax.val) ≥ 8 := by omega
      -- Path of 8 vertices: `y (L+1), ..., y 0, x hmax, ..., x (hmax + (7 - j))`
      let f : Fin 8 → α := fun k =>
        if hk : k.val < j then y ⟨j - 1 - k.val, by omega⟩
        else x ⟨hmax.val + (k.val - j), by omega⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        by_cases ha : a.val < j <;> by_cases hb : b.val < j
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          have := congrArg Fin.val (hy_inj hab); simp at this; exact Fin.ext (by omega)
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          exact absurd ⟨_, hab.symm⟩ (hy_disj _)
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          exact absurd ⟨_, hab⟩ (hy_disj _)
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          have := congrArg Fin.val (hx.1 hab); simp at this; exact Fin.ext (by omega)
      refine fin8_p8_contradiction G hlt f hf_inj ?_
      intro a b
      by_cases ha : a.val < j <;> by_cases hb : b.val < j
      · simp only [f, ha, hb, ↓reduceDIte, hy_adj]
        omega
      · simp only [f, ha, hb, ↓reduceDIte]
        by_cases ha_last : a.val = j - 1
        · have ha0 : (⟨j - 1 - a.val, by omega⟩ : Fin (L.val + 2)) = 0 := Fin.ext (by simp [ha_last])
          rw [ha0]
          constructor
          · intro hadj
            have hle := hhmax_ge _ hadj
            simp at hle; omega
          · rintro (h | h)
            · have hb_eq : b.val = j := by omega
              have hxb : (⟨hmax.val + (b.val - j), by omega⟩ : Fin 7) = hmax :=
                Fin.ext (by simp [hb_eq])
              rw [hxb]; exact hhmax_mem
            · omega
        · have hapos : 0 < (⟨j - 1 - a.val, by omega⟩ : Fin (L.val + 2)).val := by simp; omega
          constructor
          · intro hadj; exact absurd hadj (hy_no_cross _ hapos _)
          · rintro (h | h) <;> omega
      · simp only [f, ha, hb, ↓reduceDIte]
        by_cases hb_last : b.val = j - 1
        · have hb0 : (⟨j - 1 - b.val, by omega⟩ : Fin (L.val + 2)) = 0 := Fin.ext (by simp [hb_last])
          rw [hb0]
          constructor
          · intro hadj
            have hle := hhmax_ge _ hadj.symm
            simp at hle; omega
          · rintro (h | h)
            · omega
            · have ha_eq : a.val = j := by omega
              have hxa : (⟨hmax.val + (a.val - j), by omega⟩ : Fin 7) = hmax :=
                Fin.ext (by simp [ha_eq])
              rw [hxa]; exact hhmax_mem.symm
        · have hbpos : 0 < (⟨j - 1 - b.val, by omega⟩ : Fin (L.val + 2)).val := by simp; omega
          constructor
          · intro hadj; exact absurd hadj.symm (hy_no_cross _ hbpos _)
          · rintro (h | h) <;> omega
      · simp only [f, ha, hb, ↓reduceDIte, hx.2]
        omega
    have hhmin_add_le : hmin.val + j ≤ 6 := by
      by_contra hlt_min
      -- Path of 8 vertices: `y (L+1), ..., y 0, x hmin, x (hmin - 1), ..., x (hmin - (7 - j))`
      let f : Fin 8 → α := fun k =>
        if hk : k.val < j then y ⟨j - 1 - k.val, by omega⟩
        else x ⟨hmin.val - (k.val - j), by omega⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        by_cases ha : a.val < j <;> by_cases hb : b.val < j
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          have := congrArg Fin.val (hy_inj hab); simp at this; exact Fin.ext (by omega)
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          exact absurd ⟨_, hab.symm⟩ (hy_disj _)
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          exact absurd ⟨_, hab⟩ (hy_disj _)
        · simp only [f, ha, hb, ↓reduceDIte] at hab
          have := congrArg Fin.val (hx.1 hab); simp at this; exact Fin.ext (by omega)
      refine fin8_p8_contradiction G hlt f hf_inj ?_
      intro a b
      by_cases ha : a.val < j <;> by_cases hb : b.val < j
      · simp only [f, ha, hb, ↓reduceDIte, hy_adj]
        omega
      · simp only [f, ha, hb, ↓reduceDIte]
        by_cases ha_last : a.val = j - 1
        · have ha0 : (⟨j - 1 - a.val, by omega⟩ : Fin (L.val + 2)) = 0 := Fin.ext (by simp [ha_last])
          rw [ha0]
          constructor
          · intro hadj
            have hle := hhmin_le _ hadj
            simp at hle; omega
          · rintro (h | h)
            · have hb_eq : b.val = j := by omega
              have hxb : (⟨hmin.val - (b.val - j), by omega⟩ : Fin 7) = hmin :=
                Fin.ext (by simp [hb_eq])
              rw [hxb]; exact hhmin_mem
            · omega
        · have hapos : 0 < (⟨j - 1 - a.val, by omega⟩ : Fin (L.val + 2)).val := by simp; omega
          constructor
          · intro hadj; exact absurd hadj (hy_no_cross _ hapos _)
          · rintro (h | h) <;> omega
      · simp only [f, ha, hb, ↓reduceDIte]
        by_cases hb_last : b.val = j - 1
        · have hb0 : (⟨j - 1 - b.val, by omega⟩ : Fin (L.val + 2)) = 0 := Fin.ext (by simp [hb_last])
          rw [hb0]
          constructor
          · intro hadj
            have hle := hhmin_le _ hadj.symm
            simp at hle; omega
          · rintro (h | h)
            · omega
            · have ha_eq : a.val = j := by omega
              have hxa : (⟨hmin.val - (a.val - j), by omega⟩ : Fin 7) = hmin :=
                Fin.ext (by simp [ha_eq])
              rw [hxa]; exact hhmin_mem.symm
        · have hbpos : 0 < (⟨j - 1 - b.val, by omega⟩ : Fin (L.val + 2)).val := by simp; omega
          constructor
          · intro hadj; exact absurd hadj.symm (hy_no_cross _ hbpos _)
          · rintro (h | h) <;> omega
      · simp only [f, ha, hb, ↓reduceDIte, hx.2]
        omega
    have hhmin_lt3 : hmin.val < 3 := by
      by_contra hge3
      have htri1 := hconn.dist_triangle (u := x 3) (v := x hmin) (w := s)
      have htri2 := hconn.dist_triangle (u := x hmin) (v := t) (w := s)
      have hd_px := hx.dist_le G hconn 3 hmin
      have hd_xt := dist_adj_le_one G hhmin_mem.symm
      have hd_ts : G.dist t s ≤ j - 1 := by
        rw [SimpleGraph.dist_comm]; exact (hy_dist_s 0).le
      omega
    have hhmax_gt3 : 3 < hmax.val := by
      by_contra hle3
      have htri1 := hconn.dist_triangle (u := x 3) (v := x hmax) (w := s)
      have htri2 := hconn.dist_triangle (u := x hmax) (v := t) (w := s)
      have hd_px := hx.dist_le G hconn 3 hmax
      have hd_xt := dist_adj_le_one G hhmax_mem.symm
      have hd_ts : G.dist t s ≤ j - 1 := by
        rw [SimpleGraph.dist_comm]; exact (hy_dist_s 0).le
      omega
    -- Now check `isValidN mask L`; if true, `eight_le_of_seg_pairs` contradicts `hlt`.
    set mask := mkMask (fun i => decide (G.Adj t (x i)))
    have hbit : ∀ i : Fin 7, bit7 mask i = decide (G.Adj t (x i)) := fun i => bit7_mkMask _ i
    by_cases hvalid : isValidN mask L = true
    · exact absurd (eight_le_of_seg_pairs G hx L y hy_inj hy_adj hy_disj hy_no_cross hvalid) (by omega)
    · -- `isValidN mask L = false`, yet the 5 structural conditions hold, so one of E1, E2, E3 holds!
      have hcnt : 2 ≤ count7 mask := by
        have hcnt_eq : count7 mask = N.card := by
          simp only [count7, N, List.countP_eq_length_filter]
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
          congr 1; ext i; simp [hbit i]
        omega
      have hany1 : ((List.finRange 7).any (fun i => bit7 mask i && (i.val < 3))) = true := by
        rw [List.any_eq_true]
        refine ⟨hmin, List.mem_finRange hmin, ?_⟩
        simp [hbit, hhmin_mem, hhmin_lt3]
      have hany2 : ((List.finRange 7).any (fun i => bit7 mask i && (3 < i.val))) = true := by
        rw [List.any_eq_true]
        refine ⟨hmax, List.mem_finRange hmax, ?_⟩
        simp [hbit, hhmax_mem, hhmax_gt3]
      have hL0 : L.val = 0 → ∀ i : Fin 7, G.Adj t (x i) →
          i.val = 0 ∨ i.val = 1 ∨ i.val = 5 ∨ i.val = 6 := by
        intro hL i hti
        have hst : G.Adj s t := by
          have hj_eq : j = 2 := by omega
          have hlt_q : 0 < q.length := by rw [hq_j]; omega
          have hadj := SimpleGraph.Walk.adj_getVert_succ q hlt_q
          have h0 : q.getVert 0 = s := q.getVert_zero
          have h1 : q.getVert 1 = t := by
            have h1' : j - 1 - 0 = 1 := by omega
            change q.getVert 1 = q.getVert (j - 1 - 0); rw [h1']
          rwa [h0, h1] at hadj
        have htri1 := hconn.dist_triangle (u := x 3) (v := t) (w := s)
        have htri2 := hconn.dist_triangle (u := x 3) (v := x i) (w := t)
        have hd1 := dist_adj_le_one G hst.symm
        have hd2 := dist_adj_le_one G hti.symm
        have hd3 := hx.dist_le G hconn 3 i
        omega
      have hL1 : L.val = 1 → ¬ G.Adj t (x 3) := by
        intro hL ht3
        have hds := hy_dist_s 0
        have hts : G.dist t s ≤ 2 := by rw [SimpleGraph.dist_comm]; dsimp [t]; omega
        have htri1 := hconn.dist_triangle (u := x 3) (v := t) (w := s)
        have hd1 := dist_adj_le_one G ht3.symm
        omega
      have hcond4 : (L.val != 0 || (List.finRange 7).all (fun i =>
          !bit7 mask i || (i.val == 0 || i.val == 1 || i.val == 5 || i.val == 6))) = true := by
        by_cases h0 : L.val = 0
        · simp only [h0, bne_self_eq_false, Bool.false_or, List.all_eq_true, List.mem_finRange,
            true_and, Bool.or_eq_true, Bool.not_eq_true', hbit, decide_eq_false_iff_not,
            decide_eq_true_eq, beq_iff_eq]
          intro i _
          by_cases hti : G.Adj t (x i)
          · right; simpa [or_assoc] using hL0 h0 i hti
          · left; exact hti
        · simp [h0]
      have hcond5 : (L.val != 1 || !bit7 mask 3) = true := by
        by_cases h1 : L.val = 1
        · simp [h1, hbit, hL1 h1]
        · simp [h1]
      dsimp [isValidN] at hvalid
      have hcnt_b : decide (2 ≤ count7 mask) = true := decide_eq_true hcnt
      rw [hcnt_b, hany1, hany2, hcond4, hcond5] at hvalid
      simp only [Bool.true_and, Bool.and_eq_false_imp, Bool.not_eq_false'] at hvalid
      -- Split on the 3 exception clauses
      by_cases hE1 : (L.val == 0 && (List.finRange 7).all (fun i => bit7 mask i == (i.val == 0 || i.val == 1 || i.val == 5 || i.val == 6))) = true
      · right; left
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_and,
          hbit, Bool.or_eq_true] at hE1
        have hst : G.Adj s t := by
          have hlt_q : 0 < q.length := by rw [hq_j]; omega
          have hadj := SimpleGraph.Walk.adj_getVert_succ q hlt_q
          have h0 : q.getVert 0 = s := q.getVert_zero
          have h1 : q.getVert 1 = t := by
            have hL0' : L.val = 0 := hE1.1
            have h1' : j - 1 - 0 = 1 := by omega
            change q.getVert 1 = q.getVert (j - 1 - 0); rw [h1']
          rwa [h0, h1] at hadj
        have ht3 : 3 ≤ G.dist (x 3) t := by
          have htri := hconn.dist_triangle (u := x 3) (v := t) (w := s)
          have hd := dist_adj_le_one G hst.symm
          omega
        have hs_no_x : ∀ i : Fin 7, ¬ G.Adj s (x i) := fun i => by
          have hs_y : y ⟨L.val + 1, by omega⟩ = s := by
            dsimp [y]; have : j - 1 - (L.val + 1) = 0 := by omega
            rw [this]; exact q.getVert_zero
          rw [← hs_y]
          exact hy_no_cross ⟨L.val + 1, by omega⟩ (by simp) i
        refine ⟨t, hy_disj 0, hst, ht3, hs_no_x, fun i => ?_⟩
        have hi := hE1.2 i trivial
        fin_cases i <;> simp at hi ⊢ <;> exact hi
      · by_cases hE2 : (L.val == 1 && (List.finRange 7).all (fun i => bit7 mask i == (i.val == 1 || i.val == 2 || i.val == 4 || i.val == 5))) = true
        · right; right; left
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_and,
            hbit, Bool.or_eq_true] at hE2
          have hL_eq : L.val = 1 := hE2.1
          let qv := y ⟨1, by omega⟩
          have hsq : G.Adj s qv := by
            have hlt_q : 0 < q.length := by rw [hq_j]; omega
            have hadj := SimpleGraph.Walk.adj_getVert_succ q hlt_q
            have h0 : q.getVert 0 = s := q.getVert_zero
            have h1 : q.getVert 1 = qv := by
              have h1' : j - 1 - 1 = 1 := by omega
              change q.getVert 1 = q.getVert (j - 1 - 1); rw [h1']
            rwa [h0, h1] at hadj
          have hqt : G.Adj qv t := (hy_adj ⟨1, by omega⟩ 0).mpr (Or.inr rfl)
          have hdst : G.dist s t = 2 := by
            have h := hy_dist_s 0
            change G.dist s t = j - 1 - 0 at h
            omega
          have hst_ne : ¬ G.Adj s t := by
            intro hst
            have htri := dist_adj_le_one G hst
            omega
          have hqs_ne : qv ≠ s := by
            intro h
            have hds := hy_dist_s ⟨1, by omega⟩
            change G.dist s qv = j - 1 - 1 at hds
            rw [h, SimpleGraph.dist_self] at hds
            omega
          have hq3 : 3 ≤ G.dist (x 3) qv := by
            have htri := hconn.dist_triangle (u := x 3) (v := qv) (w := s)
            have hd := dist_adj_le_one G hsq.symm
            omega
          have ht3 : 2 ≤ G.dist (x 3) t := by
            have htri := hconn.dist_triangle (u := x 3) (v := t) (w := s)
            rw [SimpleGraph.dist_comm] at hdst
            omega
          have hs_no_x : ∀ i : Fin 7, ¬ G.Adj s (x i) := fun i => by
            have hs_y : y ⟨L.val + 1, by omega⟩ = s := by
              dsimp [y]; have : j - 1 - (L.val + 1) = 0 := by omega
              rw [this]; exact q.getVert_zero
            rw [← hs_y]
            exact hy_no_cross ⟨L.val + 1, by omega⟩ (by simp) i
          refine ⟨qv, t, hy_disj ⟨1, by omega⟩, hy_disj 0, hqs_ne, hst_ne, hsq, hqt, hq3, ht3,
            hs_no_x, fun i => hy_no_cross ⟨1, by omega⟩ (by simp) i, fun i => ?_⟩
          have hi := hE2.2 i trivial
          fin_cases i <;> simp at hi ⊢ <;> exact hi
        · right; right; right
          have hE3 : (L.val == 1 && (List.finRange 7).all (fun i => bit7 mask i == (i.val != 3))) = true := by
            by_contra hnot
            simp only [hE1, hE2, Bool.not_false, Bool.and_true] at hvalid
            exact hvalid (by simp [hnot])
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_and,
            hbit] at hE3
          have hL_eq : L.val = 1 := hE3.1
          let qv := y ⟨1, by omega⟩
          have hsq : G.Adj s qv := by
            have hlt_q : 0 < q.length := by rw [hq_j]; omega
            have hadj := SimpleGraph.Walk.adj_getVert_succ q hlt_q
            have h0 : q.getVert 0 = s := q.getVert_zero
            have h1 : q.getVert 1 = qv := by
              have h1' : j - 1 - 1 = 1 := by omega
              change q.getVert 1 = q.getVert (j - 1 - 1); rw [h1']
            rwa [h0, h1] at hadj
          have hqt : G.Adj qv t := (hy_adj ⟨1, by omega⟩ 0).mpr (Or.inr rfl)
          have hdst : G.dist s t = 2 := by
            have h := hy_dist_s 0
            change G.dist s t = j - 1 - 0 at h
            omega
          have hst_ne : ¬ G.Adj s t := by
            intro hst
            have htri := dist_adj_le_one G hst
            omega
          have hqs_ne : qv ≠ s := by
            intro h
            have hds := hy_dist_s ⟨1, by omega⟩
            change G.dist s qv = j - 1 - 1 at hds
            rw [h, SimpleGraph.dist_self] at hds
            omega
          have hq3 : 3 ≤ G.dist (x 3) qv := by
            have htri := hconn.dist_triangle (u := x 3) (v := qv) (w := s)
            have hd := dist_adj_le_one G hsq.symm
            omega
          have ht3 : 2 ≤ G.dist (x 3) t := by
            have htri := hconn.dist_triangle (u := x 3) (v := t) (w := s)
            rw [SimpleGraph.dist_comm] at hdst
            omega
          have hs_no_x : ∀ i : Fin 7, ¬ G.Adj s (x i) := fun i => by
            have hs_y : y ⟨L.val + 1, by omega⟩ = s := by
              dsimp [y]; have : j - 1 - (L.val + 1) = 0 := by omega
              rw [this]; exact q.getVert_zero
            rw [← hs_y]
            exact hy_no_cross ⟨L.val + 1, by omega⟩ (by simp) i
          refine ⟨qv, t, hy_disj ⟨1, by omega⟩, hy_disj 0, hqs_ne, hst_ne, hsq, hqt, hq3, ht3,
            hs_no_x, fun i => hy_no_cross ⟨1, by omega⟩ (by simp) i, fun i => ?_⟩
          have hi := hE3.2 i trivial
          fin_cases i <;> simp at hi ⊢ <;> exact hi

end ProofGen.Conjecture84
