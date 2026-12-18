module

public import ProofGen.Conjecture84.Conjecture84Rad4Ecc4LemmaM
public import Mathlib.Tactic

/-!
# WOWII Conjecture 84, `rad = 4, δ = 1, ecc(v) = 4` — Branch at `a₂`, the "bad `z`" subcase

Auxiliary part of §6 of `findings/rad4_ecc4_complete_proof.md`: the first vertex `z` of
the 4-arm `a₂ - z - z₂ - z₃ - z₄` has extra adjacencies to `v` and/or `a₁` (the `E23`
configurations).  Under these hypotheses this file proves `8 ≤ largestInducedTreeSize G`
(`eight_le_of_bad_z`), plus the `Fin 8`-transfer and `Fin.snoc` injectivity helpers it
needs.

This is not the general branch: `Conjecture84Rad4Ecc4CaseBranch.lean` proves the full
arm-4 branch `eight_le_of_arm4_branch` (`z ∉ {a₁, a₃}`) and dispatches its bad-`z`
subcases to `eight_le_of_bad_z` from this file.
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

lemma inj_snoc {n : ℕ} {f : Fin n → α} (hf : Function.Injective f) {x : α}
    (hx : x ∉ Set.range f) : Function.Injective (Fin.snoc f x) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd ⟨j, hij.symm⟩ hx
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
      exact absurd ⟨i, hij⟩ hx
    | cast j =>
      simp only [Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (hf hij)

lemma eight_le_of_fin8Tree_lt (G : SimpleGraph α) (p : Fin 7 → Fin 8)
    (hp : ∀ i : Fin 7, (p i).val ≤ i.val)
    (f : Fin 8 → α) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin 8, i.val < j.val → (G.Adj (f i) (f j) ↔ (fin8Tree p hp).Adj i j)) :
    8 ≤ largestInducedTreeSize G := by
  refine eight_le_of_fin8Tree G p hp f hf ?_
  intro i j
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact hadj i j h
  · have : i = j := Fin.ext h
    subst this
    simp [G.loopless.irrefl, (fin8Tree p hp).loopless.irrefl]
  · rw [SimpleGraph.adj_comm, (fin8Tree p hp).adj_comm]
    exact hadj j i h

lemma not_adj_symm {G : SimpleGraph α} {a b : α} (h : ¬ G.Adj a b) : ¬ G.Adj b a :=
  fun h' => h h'.symm

set_option maxHeartbeats 2000000 in
private lemma eight_le_of_bad_z_E23 (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : α} (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    (T0 : T0Setup G u v) (z z2 z3 z4 s q t : α)
    (h10 : Function.Injective ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4])
    (hPz : IsInducedP7 G ![T0.w, T0.a3, T0.a2, z, z2, z3, z4])
    (hno_v_a2 : ¬ G.Adj v T0.a2) (hno_v_a3 : ¬ G.Adj v T0.a3) (hno_v_w : ¬ G.Adj v T0.w)
    (hno_v_z3 : ¬ G.Adj v z3) (hno_v_z4 : ¬ G.Adj v z4)
    (hno_a1_a3 : ¬ G.Adj T0.a1 T0.a3) (hno_a1_w : ¬ G.Adj T0.a1 T0.w)
    (hno_a1_z3 : ¬ G.Adj T0.a1 z3) (hno_a1_z4 : ¬ G.Adj T0.a1 z4)
    (hbad : (G.Adj T0.a1 z ∧ ¬ G.Adj v z ∧ ¬ G.Adj v z2 ∧ ¬ G.Adj T0.a1 z2) ∨
            (G.Adj v z ∧ G.Adj v z2 ∧ G.Adj T0.a1 z2 ∧ ¬ G.Adj T0.a1 z) ∨
            (G.Adj v z ∧ G.Adj v z2 ∧ G.Adj T0.a1 z ∧ G.Adj T0.a1 z2))
    (hdz_a1 : G.dist z T0.a1 ≤ 2) (hdz_v : G.dist z v ≤ 2)
    (hdz_a1_eq1 : G.Adj T0.a1 z → G.dist z T0.a1 = 1)
    (hdz_v_eq1 : G.Adj v z → G.dist z v = 1)
    (hs_not_core : s ∉ Set.range ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4])
    (hq_not : q ∉ Set.range ![T0.w, T0.a3, T0.a2, z, z2, z3, z4])
    (ht_not : t ∉ Set.range ![T0.w, T0.a3, T0.a2, z, z2, z3, z4])
    (hqs_ne : q ≠ s) (hst_ne : ¬ G.Adj s t) (hsq : G.Adj s q) (hqt : G.Adj q t)
    (hdq : 3 ≤ G.dist z q) (hdt : 2 ≤ G.dist z t)
    (hs_no_x : ∀ i : Fin 7, ¬ G.Adj s (![T0.w, T0.a3, T0.a2, z, z2, z3, z4] i))
    (hqN : ∀ i : Fin 7, ¬ G.Adj q (![T0.w, T0.a3, T0.a2, z, z2, z3, z4] i))
    (hta2 : G.Adj t T0.a2) (htz3 : G.Adj t z3)
    (htype : (¬ G.Adj t T0.w ∧ ¬ G.Adj t z4) ∨ (G.Adj t T0.w ∧ G.Adj t z4))
    (hno_s_v : ¬ G.Adj s v) (hno_s_a1 : ¬ G.Adj s T0.a1) (hno_s_u : ¬ G.Adj s u) :
    8 ≤ largestInducedTreeSize G := by
  have h11 : Function.Injective (Fin.snoc ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] s) :=
    inj_snoc h10 hs_not_core
  have hq_ne_v : q ≠ v := fun h => by rw [h] at hdq; omega
  have hq_ne_u : q ≠ u := fun h => hno_s_u (h ▸ hsq)
  have hq_ne_a1 : q ≠ T0.a1 := fun h => by rw [h] at hdq; omega
  have hq_not_core11 : q ∉ Set.range (Fin.snoc ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] s) := by
    rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => simp at hi; exact hqs_ne hi.symm
    | cast i =>
      simp only [Fin.snoc_castSucc] at hi
      fin_cases i <;> simp at hi
      · exact hq_ne_u hi.symm
      · exact hq_ne_v hi.symm
      · exact hq_ne_a1 hi.symm
      · exact hq_not ⟨2, hi⟩
      · exact hq_not ⟨1, hi⟩
      · exact hq_not ⟨0, hi⟩
      · exact hq_not ⟨3, hi⟩
      · exact hq_not ⟨4, hi⟩
      · exact hq_not ⟨5, hi⟩
      · exact hq_not ⟨6, hi⟩
  have h12 := inj_snoc h11 hq_not_core11
  have ht_ne_v : t ≠ v := fun h => hno_v_a2 (h ▸ hta2)
  have ht_ne_u : t ≠ u := fun h => by
    have h' : T0.a2 = v := huniq T0.a2 (h.symm ▸ hta2)
    exact absurd (h10 (show ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] 3 =
        ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] 1 from h')) (by decide)
  have hs_ne_v : s ≠ v := fun h => hs_not_core ⟨1, h.symm⟩
  have ht_ne_a1 : t ≠ T0.a1 := fun h => hno_a1_z3 (h ▸ htz3)
  have ht_ne_s : t ≠ s := fun h => hs_no_x 5 (h ▸ htz3)
  have ht_ne_q : t ≠ q := fun h => G.loopless.irrefl q (h ▸ hqt).symm
  have ht_not_core12 : t ∉ Set.range (Fin.snoc (Fin.snoc ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] s) q) := by
    rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => simp at hi; exact ht_ne_q hi.symm
    | cast i =>
      simp only [Fin.snoc_castSucc] at hi
      induction i using Fin.lastCases with
      | last => simp at hi; exact ht_ne_s hi.symm
      | cast i =>
        simp only [Fin.snoc_castSucc] at hi
        fin_cases i <;> simp at hi
        · exact ht_ne_u hi.symm
        · exact ht_ne_v hi.symm
        · exact ht_ne_a1 hi.symm
        · exact ht_not ⟨2, hi⟩
        · exact ht_not ⟨1, hi⟩
        · exact ht_not ⟨0, hi⟩
        · exact ht_not ⟨3, hi⟩
        · exact ht_not ⟨4, hi⟩
        · exact ht_not ⟨5, hi⟩
        · exact ht_not ⟨6, hi⟩
  have h13 := inj_snoc h12 ht_not_core12
  let V11 : Fin 11 → α := Fin.snoc ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] s
  let V12 : Fin 12 → α := Fin.snoc V11 q
  let Vsnoc : Fin 13 → α := Fin.snoc V12 t
  let V : Fin 13 → α := ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4, s, q, t]
  have hV_eq : ∀ i : Fin 13, V i = Vsnoc i := by
    intro i; fin_cases i <;> rfl
  have h13 : Function.Injective V := by
    intro i j hij
    rw [hV_eq i, hV_eq j] at hij
    exact h13 hij
  -- Helper for `u`-non-adjacency:
  have hno_u : ∀ x, x ≠ v → ¬ G.Adj u x := fun x hx h => hx (huniq x h)
  have hne_core : ∀ a b : Fin 10, a ≠ b →
      (![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] a) ≠
      (![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] b) := fun a b hab h => hab (h10 h)
  have hno_u_a1 : ¬ G.Adj u T0.a1 := hno_u _ (by have := hne_core 1 2 (by decide); exact this.symm)
  have hno_u_a2 : ¬ G.Adj u T0.a2 := hno_u _ (by have := hne_core 1 3 (by decide); exact this.symm)
  have hno_u_a3 : ¬ G.Adj u T0.a3 := hno_u _ (by have := hne_core 1 4 (by decide); exact this.symm)
  have hno_u_w : ¬ G.Adj u T0.w := hno_u _ (by have := hne_core 1 5 (by decide); exact this.symm)
  have hno_u_z3 : ¬ G.Adj u z3 := hno_u _ (by have := hne_core 1 8 (by decide); exact this.symm)
  have hno_u_z4 : ¬ G.Adj u z4 := hno_u _ (by have := hne_core 1 9 (by decide); exact this.symm)
  have hno_u_q : ¬ G.Adj u q := hno_u _ hq_ne_v
  have hno_u_s : ¬ G.Adj u s := hno_u _ hs_ne_v
  have hno_u_t : ¬ G.Adj u t := hno_u _ ht_ne_v
  have hPz_adj := hPz.2
  have hv1 := T0.hv1; have h12 := T0.h12; have h23 := T0.h23; have h3w := T0.h3w
  have hno_a2_w : ¬ G.Adj T0.a2 T0.w := by have := (hPz_adj 0 2).not.mpr (by decide); simpa [SimpleGraph.adj_comm] using this
  have hno_a2_z3 : ¬ G.Adj T0.a2 z3 := by have := (hPz_adj 2 5).not.mpr (by decide); simpa using this
  have hno_a2_z4 : ¬ G.Adj T0.a2 z4 := by have := (hPz_adj 2 6).not.mpr (by decide); simpa using this
  have hno_w_z4 : ¬ G.Adj T0.w z4 := by have := (hPz_adj 0 6).not.mpr (by decide); simpa using this
  have hz3_z4 : G.Adj z3 z4 := (hPz_adj 5 6).mpr (Or.inl rfl)
  have hq_w_no : ¬ G.Adj T0.w q := not_adj_symm (hqN 0)
  have hq_a3_no : ¬ G.Adj T0.a3 q := not_adj_symm (hqN 1)
  have hq_a2_no : ¬ G.Adj T0.a2 q := not_adj_symm (hqN 2)
  have hq_z3_no : ¬ G.Adj z3 q := not_adj_symm (hqN 5)
  have hq_z4_no : ¬ G.Adj z4 q := not_adj_symm (hqN 6)
  have hs_w_no : ¬ G.Adj T0.w s := not_adj_symm (hs_no_x 0)
  have hs_a3_no : ¬ G.Adj T0.a3 s := not_adj_symm (hs_no_x 1)
  have hs_a2_no : ¬ G.Adj T0.a2 s := not_adj_symm (hs_no_x 2)
  have hs_z3_no : ¬ G.Adj z3 s := not_adj_symm (hs_no_x 5)
  have hs_z4_no : ¬ G.Adj z4 s := not_adj_symm (hs_no_x 6)
  by_cases hqv : G.Adj q v
  · have hbad1 : G.Adj T0.a1 z ∧ ¬ G.Adj v z ∧ ¬ G.Adj v z2 ∧ ¬ G.Adj T0.a1 z2 := by
      rcases hbad with h | h | h
      · exact h
      · exfalso; have h1 := hdz_v_eq1 h.1
        have htri := hconn.dist_triangle (u := z) (v := v) (w := q)
        have hd := dist_adj_le_one G hqv.symm; omega
      · exfalso; have h1 := hdz_v_eq1 h.1
        have htri := hconn.dist_triangle (u := z) (v := v) (w := q)
        have hd := dist_adj_le_one G hqv.symm; omega
    have hnqa1 : ¬ G.Adj q T0.a1 := by
      intro hqa1; have h1 := hdz_a1_eq1 hbad1.1
      have htri := hconn.dist_triangle (u := z) (v := T0.a1) (w := q)
      have hd := dist_adj_le_one G hqa1.symm; omega
    let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 1, 6]
    have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
    let idx : Fin 8 → Fin 13 := ![0, 1, 2, 3, 4, 5, 11, 10]
    have hf : Function.Injective ![u, v, T0.a1, T0.a2, T0.a3, T0.w, q, s] := by
      have h := h13.comp (by decide : Function.Injective idx)
      convert h using 1; ext k; fin_cases k <;> rfl
    refine eight_le_of_fin8Tree_lt G p hp ![u, v, T0.a1, T0.a2, T0.a3, T0.w, q, s] hf ?_
    intro i j hij
    have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔
        ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
         (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 1 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
        ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
         (b = 3 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 1 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
      intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
    rw [htree]
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
      simp [huv, hv1, h12, h23, h3w, hqv.symm, hsq.symm,
        hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_q, hno_u_s,
        hno_v_a2, hno_v_a3, hno_v_w, not_adj_symm hno_s_v,
        hno_a1_a3, hno_a1_w, not_adj_symm hnqa1, not_adj_symm hno_s_a1,
        hno_a2_w, hq_a2_no, hs_a2_no, hq_a3_no, hs_a3_no, hq_w_no, hs_w_no]
  · by_cases hqa1 : G.Adj q T0.a1
    · have hbad2 : G.Adj v z ∧ G.Adj v z2 ∧ G.Adj T0.a1 z2 ∧ ¬ G.Adj T0.a1 z := by
        rcases hbad with h | h | h
        · exfalso; have h1 := hdz_a1_eq1 h.1
          have htri := hconn.dist_triangle (u := z) (v := T0.a1) (w := q)
          have hd := dist_adj_le_one G hqa1.symm; omega
        · exact h
        · exfalso; have h1 := hdz_a1_eq1 h.2.2.1
          have htri := hconn.dist_triangle (u := z) (v := T0.a1) (w := q)
          have hd := dist_adj_le_one G hqa1.symm; omega
      let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 2, 6]
      have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
      let idx : Fin 8 → Fin 13 := ![0, 1, 2, 3, 4, 5, 11, 10]
      have hf : Function.Injective ![u, v, T0.a1, T0.a2, T0.a3, T0.w, q, s] := by
        have h := h13.comp (by decide : Function.Injective idx)
        convert h using 1; ext k; fin_cases k <;> rfl
      refine eight_le_of_fin8Tree_lt G p hp ![u, v, T0.a1, T0.a2, T0.a3, T0.w, q, s] hf ?_
      intro i j hij
      have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔
          ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
           (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
          ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
           (b = 3 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 2 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
        intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
      rw [htree]
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
        simp [huv, hv1, h12, h23, h3w, hqa1.symm, hsq.symm,
          hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_q, hno_u_s,
          hno_v_a2, hno_v_a3, hno_v_w, not_adj_symm hqv, not_adj_symm hno_s_v,
          hno_a1_a3, hno_a1_w, not_adj_symm hno_s_a1,
          hno_a2_w, hq_a2_no, hs_a2_no, hq_a3_no, hs_a3_no, hq_w_no, hs_w_no]
    · by_cases htv : G.Adj t v
      · rcases htype with ⟨hntw, hntz4⟩ | ⟨htw, htz4⟩
        · let p : Fin 7 → Fin 8 := ![0, 1, 2, 2, 4, 2, 6]
          have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
          let idx : Fin 8 → Fin 13 := ![0, 1, 12, 3, 8, 9, 11, 10]
          have hf : Function.Injective ![u, v, t, T0.a2, z3, z4, q, s] := by
            have h := h13.comp (by decide : Function.Injective idx)
            convert h using 1; ext k; fin_cases k <;> rfl
          refine eight_le_of_fin8Tree_lt G p hp ![u, v, t, T0.a2, z3, z4, q, s] hf ?_
          intro i j hij
          have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔
              ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
               (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
              ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
               (b = 2 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 2 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
            intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
          rw [htree]
          fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
            simp [huv, htv.symm, hta2, htz3, hz3_z4, hqt.symm, hsq.symm,
              hno_u_t, hno_u_a2, hno_u_z3, hno_u_z4, hno_u_q, hno_u_s,
              hno_v_a2, hno_v_z3, hno_v_z4, not_adj_symm hqv, not_adj_symm hno_s_v,
              hntz4, not_adj_symm hst_ne, hno_a2_z3, hno_a2_z4, hq_a2_no, hs_a2_no,
              hq_z3_no, hs_z3_no, hq_z4_no, hs_z4_no]
        · let p : Fin 7 → Fin 8 := ![0, 1, 2, 2, 2, 2, 6]
          have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
          let idx : Fin 8 → Fin 13 := ![0, 1, 12, 3, 5, 9, 11, 10]
          have hf : Function.Injective ![u, v, t, T0.a2, T0.w, z4, q, s] := by
            have h := h13.comp (by decide : Function.Injective idx)
            convert h using 1; ext k; fin_cases k <;> rfl
          refine eight_le_of_fin8Tree_lt G p hp ![u, v, t, T0.a2, T0.w, z4, q, s] hf ?_
          intro i j hij
          have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔
              ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
               (a = 2 ∧ b = 4) ∨ (a = 2 ∧ b = 5) ∨ (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
              ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
               (b = 2 ∧ a = 4) ∨ (b = 2 ∧ a = 5) ∨ (b = 2 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
            intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
          rw [htree]
          fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
            simp [huv, htv.symm, hta2, htw, htz4, hqt.symm, hsq.symm,
              hno_u_t, hno_u_a2, hno_u_w, hno_u_z4, hno_u_q, hno_u_s,
              hno_v_a2, hno_v_w, hno_v_z4, not_adj_symm hqv, not_adj_symm hno_s_v,
              not_adj_symm hst_ne, hno_a2_w, hno_a2_z4, hq_a2_no, hs_a2_no,
              hno_w_z4, hq_w_no, hs_w_no, hq_z4_no, hs_z4_no]
      · by_cases hta1 : G.Adj t T0.a1
        · rcases htype with ⟨hntw, hntz4⟩ | ⟨htw, htz4⟩
          · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 3, 6]
            have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
            let idx : Fin 8 → Fin 13 := ![0, 1, 2, 12, 8, 9, 11, 10]
            have hf : Function.Injective ![u, v, T0.a1, t, z3, z4, q, s] := by
              have h := h13.comp (by decide : Function.Injective idx)
              convert h using 1; ext k; fin_cases k <;> rfl
            refine eight_le_of_fin8Tree_lt G p hp ![u, v, T0.a1, t, z3, z4, q, s] hf ?_
            intro i j hij
            have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔
                ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
                 (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
                ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
                 (b = 3 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 3 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
              intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
            rw [htree]
            fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
              simp [huv, hv1, hta1.symm, htz3, hz3_z4, hqt.symm, hsq.symm,
                hno_u_a1, hno_u_t, hno_u_z3, hno_u_z4, hno_u_q, hno_u_s,
                not_adj_symm htv, hno_v_z3, hno_v_z4, not_adj_symm hqv, not_adj_symm hno_s_v,
                hno_a1_z3, hno_a1_z4, not_adj_symm hqa1, not_adj_symm hno_s_a1,
                hntz4, not_adj_symm hst_ne, hq_z3_no, hs_z3_no, hq_z4_no, hs_z4_no]
          · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 3, 3, 6]
            have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
            let idx : Fin 8 → Fin 13 := ![0, 1, 2, 12, 5, 9, 11, 10]
            have hf : Function.Injective ![u, v, T0.a1, t, T0.w, z4, q, s] := by
              have h := h13.comp (by decide : Function.Injective idx)
              convert h using 1; ext k; fin_cases k <;> rfl
            refine eight_le_of_fin8Tree_lt G p hp ![u, v, T0.a1, t, T0.w, z4, q, s] hf ?_
            intro i j hij
            have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔
                ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
                 (a = 3 ∧ b = 4) ∨ (a = 3 ∧ b = 5) ∨ (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
                ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
                 (b = 3 ∧ a = 4) ∨ (b = 3 ∧ a = 5) ∨ (b = 3 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
              intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
            rw [htree]
            fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
              simp [huv, hv1, hta1.symm, htw, htz4, hqt.symm, hsq.symm,
                hno_u_a1, hno_u_t, hno_u_w, hno_u_z4, hno_u_q, hno_u_s,
                not_adj_symm htv, hno_v_w, hno_v_z4, not_adj_symm hqv, not_adj_symm hno_s_v,
                hno_a1_w, hno_a1_z4, not_adj_symm hqa1, not_adj_symm hno_s_a1,
                not_adj_symm hst_ne, hno_w_z4, hq_w_no, hs_w_no, hq_z4_no, hs_z4_no]
        · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 4, 6]
          have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
          let idx : Fin 8 → Fin 13 := ![0, 1, 2, 3, 12, 8, 11, 10]
          have hf : Function.Injective ![u, v, T0.a1, T0.a2, t, z3, q, s] := by
            have h := h13.comp (by decide : Function.Injective idx)
            convert h using 1; ext k; fin_cases k <;> rfl
          refine eight_le_of_fin8Tree_lt G p hp ![u, v, T0.a1, T0.a2, t, z3, q, s] hf ?_
          intro i j hij
          have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔
              ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
               (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
              ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
               (b = 3 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 4 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
            intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
          rw [htree]
          fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
            simp [huv, hv1, h12, hta2.symm, htz3, hqt.symm, hsq.symm,
              hno_u_a1, hno_u_a2, hno_u_t, hno_u_z3, hno_u_q, hno_u_s,
              hno_v_a2, not_adj_symm htv, hno_v_z3, not_adj_symm hqv, not_adj_symm hno_s_v,
              not_adj_symm hta1, hno_a1_z3, not_adj_symm hqa1, not_adj_symm hno_s_a1,
              hno_a2_z3, hq_a2_no, hs_a2_no, not_adj_symm hst_ne, hq_z3_no, hs_z3_no]

set_option maxHeartbeats 2000000 in
/-- Full `Bad1`, `Bad2`, `Bad3` handler (§6.2). -/
lemma eight_le_of_bad_z (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : α} (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    (hrad : (radius G).toNat = 4) (T0 : T0Setup G u v)
    (z z2 z3 z4 : α)
    (h10 : Function.Injective ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4])
    (hPz : IsInducedP7 G ![T0.w, T0.a3, T0.a2, z, z2, z3, z4])
    (hno_v_a2 : ¬ G.Adj v T0.a2) (hno_v_a3 : ¬ G.Adj v T0.a3) (hno_v_w : ¬ G.Adj v T0.w)
    (hno_v_z3 : ¬ G.Adj v z3) (hno_v_z4 : ¬ G.Adj v z4)
    (hno_a1_a3 : ¬ G.Adj T0.a1 T0.a3) (hno_a1_w : ¬ G.Adj T0.a1 T0.w)
    (hno_a1_z3 : ¬ G.Adj T0.a1 z3) (hno_a1_z4 : ¬ G.Adj T0.a1 z4)
    (hbad : (G.Adj T0.a1 z ∧ ¬ G.Adj v z ∧ ¬ G.Adj v z2 ∧ ¬ G.Adj T0.a1 z2) ∨
            (G.Adj v z ∧ G.Adj v z2 ∧ G.Adj T0.a1 z2 ∧ ¬ G.Adj T0.a1 z) ∨
            (G.Adj v z ∧ G.Adj v z2 ∧ G.Adj T0.a1 z ∧ G.Adj T0.a1 z2))
    (hdz_a1 : G.dist z T0.a1 ≤ 2) (hdz_v : G.dist z v ≤ 2)
    (hdz_a1_eq1 : G.Adj T0.a1 z → G.dist z T0.a1 = 1)
    (hdz_v_eq1 : G.Adj v z → G.dist z v = 1) :
    8 ≤ largestInducedTreeSize G := by
  by_contra hlt
  push Not at hlt
  obtain ⟨Q⟩ := obtain_arm4_of_rad4 G hconn hrad z
  set s := Q.q4
  have hs : G.dist (![T0.w, T0.a3, T0.a2, z, z2, z3, z4] 3) s = 4 := Q.d04
  have hM := eight_le_of_P7_and_far G hconn hPz hs hlt
  have hne_core : ∀ a b : Fin 10, a ≠ b →
      (![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] a) ≠
      (![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] b) := fun a b hab h => hab (h10 h)
  have hno_s_a1 : ¬ G.Adj s T0.a1 := by
    intro hadj
    have htri := hconn.dist_triangle (u := z) (v := T0.a1) (w := s)
    have hd := dist_adj_le_one G hadj.symm
    have h4 : G.dist z s = 4 := Q.d04
    omega
  have hno_s_v : ¬ G.Adj s v := by
    intro hadj
    have htri := hconn.dist_triangle (u := z) (v := v) (w := s)
    have hd := dist_adj_le_one G hadj.symm
    have h4 : G.dist z s = 4 := Q.d04
    omega
  have hs_ne_v : s ≠ v := fun h => by have h4 : G.dist z s = 4 := Q.d04; rw [h] at h4; omega
  have hs_ne_u : s ≠ u := fun h => by
    have htri := hconn.dist_triangle (u := z) (v := v) (w := u)
    have hvu := dist_adj_le_one G huv.symm
    have h4 : G.dist z s = 4 := Q.d04
    rw [h] at h4; omega
  have hs_ne_a1 : s ≠ T0.a1 := fun h => by have h4 : G.dist z s = 4 := Q.d04; rw [h] at h4; omega
  have hno_s_u : ¬ G.Adj s u := fun h => hs_ne_v (huniq s h.symm)
  have hs_not_Pz : s ∉ Set.range ![T0.w, T0.a3, T0.a2, z, z2, z3, z4] := by
    rintro ⟨i, hi⟩
    have hd := hPz.dist_le G hconn 3 i
    rw [hi] at hd
    change G.dist (![T0.w, T0.a3, T0.a2, z, z2, z3, z4] 3) s = 4 at hs
    omega
  have hs_not_core : s ∉ Set.range ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] := by
    rintro ⟨i, hi⟩
    fin_cases i <;> simp at hi
    · exact hs_ne_u hi.symm
    · exact hs_ne_v hi.symm
    · exact hs_ne_a1 hi.symm
    · exact hs_not_Pz ⟨2, hi⟩
    · exact hs_not_Pz ⟨1, hi⟩
    · exact hs_not_Pz ⟨0, hi⟩
    · exact hs_not_Pz ⟨3, hi⟩
    · exact hs_not_Pz ⟨4, hi⟩
    · exact hs_not_Pz ⟨5, hi⟩
    · exact hs_not_Pz ⟨6, hi⟩
  have h11 := inj_snoc h10 hs_not_core
  let V11 : Fin 11 → α := Fin.snoc ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] s
  have hno_u : ∀ x, x ≠ v → ¬ G.Adj u x := fun x hx h => hx (huniq x h)
  have hno_u_a1 : ¬ G.Adj u T0.a1 := hno_u _ (by have := hne_core 1 2 (by decide); exact this.symm)
  have hno_u_a2 : ¬ G.Adj u T0.a2 := hno_u _ (by have := hne_core 1 3 (by decide); exact this.symm)
  have hno_u_a3 : ¬ G.Adj u T0.a3 := hno_u _ (by have := hne_core 1 4 (by decide); exact this.symm)
  have hno_u_w : ¬ G.Adj u T0.w := hno_u _ (by have := hne_core 1 5 (by decide); exact this.symm)
  have hno_u_z3 : ¬ G.Adj u z3 := hno_u _ (by have := hne_core 1 8 (by decide); exact this.symm)
  have hno_u_z4 : ¬ G.Adj u z4 := hno_u _ (by have := hne_core 1 9 (by decide); exact this.symm)
  have hno_u_s : ¬ G.Adj u s := hno_u _ hs_ne_v
  have hPz_adj := hPz.2
  have hv1 := T0.hv1; have h12 := T0.h12; have h23 := T0.h23; have h3w := T0.h3w
  have hno_a2_w : ¬ G.Adj T0.a2 T0.w := by have := (hPz_adj 0 2).not.mpr (by decide); simpa [SimpleGraph.adj_comm] using this
  have hno_a2_z2 : ¬ G.Adj T0.a2 z2 := by have := (hPz_adj 2 4).not.mpr (by decide); simpa using this
  have hno_a2_z3 : ¬ G.Adj T0.a2 z3 := by have := (hPz_adj 2 5).not.mpr (by decide); simpa using this
  have hno_a2_z4 : ¬ G.Adj T0.a2 z4 := by have := (hPz_adj 2 6).not.mpr (by decide); simpa using this
  have hno_a3_z3 : ¬ G.Adj T0.a3 z3 := by have := (hPz_adj 1 5).not.mpr (by decide); simpa using this
  have hno_a3_z4 : ¬ G.Adj T0.a3 z4 := by have := (hPz_adj 1 6).not.mpr (by decide); simpa using this
  have hno_w_z2 : ¬ G.Adj T0.w z2 := by have := (hPz_adj 0 4).not.mpr (by decide); simpa using this
  have hno_w_z3 : ¬ G.Adj T0.w z3 := by have := (hPz_adj 0 5).not.mpr (by decide); simpa using this
  have hno_w_z4 : ¬ G.Adj T0.w z4 := by have := (hPz_adj 0 6).not.mpr (by decide); simpa using this
  have hz2_z3 : G.Adj z2 z3 := (hPz_adj 4 5).mpr (Or.inl rfl)
  rcases hM with hJ1 | ⟨t, ht_not, hst, hdt, hs_no_x, htN⟩ |
    ⟨q, t, hq_not, ht_not, hqs_ne, hst_ne, hsq, hqt, hdq, hdt, hs_no_x, hqN, htN⟩ |
    ⟨q, t, hq_not, ht_not, hqs_ne, hst_ne, hsq, hqt, hdq, hdt, hs_no_x, hqN, htN⟩
  · -- (J1): `![u, v, a1, a2, a3, w, s, z4]`
    have hsw : G.Adj s T0.w := (hJ1 0).mpr (Or.inl rfl)
    have hsz4 : G.Adj s z4 := (hJ1 6).mpr (Or.inr rfl)
    have hnsa3 : ¬ G.Adj T0.a3 s := not_adj_symm (by have := (hJ1 1).not.mpr (by decide); simpa using this)
    have hnsa2 : ¬ G.Adj T0.a2 s := not_adj_symm (by have := (hJ1 2).not.mpr (by decide); simpa using this)
    let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
    have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
    let idx : Fin 8 → Fin 11 := ![0, 1, 2, 3, 4, 5, 10, 9]
    have hf : Function.Injective ![u, v, T0.a1, T0.a2, T0.a3, T0.w, s, z4] := by
      have h := h11.comp (by decide : Function.Injective idx)
      convert h using 1; ext k; fin_cases k <;> rfl
    have h8 : 8 ≤ largestInducedTreeSize G := by
      refine eight_le_of_fin8Tree_lt G p hp ![u, v, T0.a1, T0.a2, T0.a3, T0.w, s, z4] hf ?_
      intro i j hij
      have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
        intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
      rw [htree]
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
        simp [huv, hv1, h12, h23, h3w, hsw.symm, hsz4,
          hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_s, hno_u_z4,
          hno_v_a2, hno_v_a3, hno_v_w, not_adj_symm hno_s_v, hno_v_z4,
          hno_a1_a3, hno_a1_w, not_adj_symm hno_s_a1, hno_a1_z4,
          hno_a2_w, hnsa2, hno_a2_z4, hnsa3, hno_a3_z4, hno_w_z4]
    omega
  · -- (E1)
    have htw : G.Adj t T0.w := (htN 0).mpr (Or.inl rfl)
    have hta3 : G.Adj t T0.a3 := (htN 1).mpr (Or.inr (Or.inl rfl))
    have htz3 : G.Adj t z3 := (htN 5).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hnta2 : ¬ G.Adj t T0.a2 := by have := (htN 2).not.mpr (by decide); simpa using this
    have hntz2 : ¬ G.Adj t z2 := by have := (htN 4).not.mpr (by decide); simpa using this
    have ht_ne_v : t ≠ v := fun h => hno_v_a3 (h ▸ hta3)
    have ht_ne_u : t ≠ u := fun h => by
      have h' : T0.a3 = v := huniq T0.a3 (h.symm ▸ hta3)
      exact absurd (h10 (show ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] 4 =
          ![u, v, T0.a1, T0.a2, T0.a3, T0.w, z, z2, z3, z4] 1 from h')) (by decide)
    have ht_ne_a1 : t ≠ T0.a1 := fun h => hno_a1_z3 (h ▸ htz3)
    have ht_ne_s : t ≠ s := fun h => hs_no_x 5 (h ▸ htz3)
    have ht_not_core11 : t ∉ Set.range V11 := by
      rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => simp [V11] at hi; exact ht_ne_s hi.symm
      | cast i =>
        simp only [V11, Fin.snoc_castSucc] at hi
        fin_cases i <;> simp at hi
        · exact ht_ne_u hi.symm
        · exact ht_ne_v hi.symm
        · exact ht_ne_a1 hi.symm
        · exact ht_not ⟨2, hi⟩
        · exact ht_not ⟨1, hi⟩
        · exact ht_not ⟨0, hi⟩
        · exact ht_not ⟨3, hi⟩
        · exact ht_not ⟨4, hi⟩
        · exact ht_not ⟨5, hi⟩
        · exact ht_not ⟨6, hi⟩
    have h12_inj := inj_snoc h11 ht_not_core11
    let V12 : Fin 12 → α := Fin.snoc V11 t
    have hno_u_t : ¬ G.Adj u t := hno_u _ ht_ne_v
    have hs_w_no : ¬ G.Adj T0.w s := not_adj_symm (hs_no_x 0)
    have hs_a3_no : ¬ G.Adj T0.a3 s := not_adj_symm (hs_no_x 1)
    have hs_a2_no : ¬ G.Adj T0.a2 s := not_adj_symm (hs_no_x 2)
    have hs_z2_no : ¬ G.Adj z2 s := not_adj_symm (hs_no_x 4)
    have hs_z3_no : ¬ G.Adj z3 s := not_adj_symm (hs_no_x 5)
    by_cases htv : G.Adj t v
    · have hbad1 : G.Adj T0.a1 z ∧ ¬ G.Adj v z ∧ ¬ G.Adj v z2 ∧ ¬ G.Adj T0.a1 z2 := by
        rcases hbad with h | h | h
        · exact h
        · exfalso; have h1 := hdz_v_eq1 h.1
          have htri := hconn.dist_triangle (u := z) (v := v) (w := t)
          have hd := dist_adj_le_one G htv.symm
          dsimp at hdt; omega
        · exfalso; have h1 := hdz_v_eq1 h.1
          have htri := hconn.dist_triangle (u := z) (v := v) (w := t)
          have hd := dist_adj_le_one G htv.symm
          dsimp at hdt; omega
      have hnta1 : ¬ G.Adj t T0.a1 := by
        intro hta1; have h1 := hdz_a1_eq1 hbad1.1
        have htri := hconn.dist_triangle (u := z) (v := T0.a1) (w := t)
        have hd := dist_adj_le_one G hta1.symm
        dsimp at hdt; omega
      let p : Fin 7 → Fin 8 := ![0, 1, 2, 0, 0, 5, 0]
      have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
      let idx : Fin 8 → Fin 12 := ![11, 1, 2, 3, 5, 8, 7, 10]
      have hf : Function.Injective ![t, v, T0.a1, T0.a2, T0.w, z3, z2, s] := by
        have h := h12_inj.comp (by decide : Function.Injective idx)
        convert h using 1; ext k; fin_cases k <;> rfl
      have h8 : 8 ≤ largestInducedTreeSize G := by
        refine eight_le_of_fin8Tree_lt G p hp ![t, v, T0.a1, T0.a2, T0.w, z3, z2, s] hf ?_
        intro i j hij
        have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔
            ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
             (a = 0 ∧ b = 4) ∨ (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 0 ∧ b = 7)) ∨
            ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
             (b = 0 ∧ a = 4) ∨ (b = 0 ∧ a = 5) ∨ (b = 5 ∧ a = 6) ∨ (b = 0 ∧ a = 7)) := by
          intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
        rw [htree]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
          simp [htv, htw, htz3, hst.symm, hv1, h12, hz2_z3.symm,
            hnta1, hnta2, hntz2, hno_v_a2, hno_v_w, hno_v_z3, hbad1.2.2.1, not_adj_symm hno_s_v,
            hno_a1_w, hno_a1_z3, hbad1.2.2.2, not_adj_symm hno_s_a1,
            hno_a2_w, hno_a2_z3, hno_a2_z2, hs_a2_no, hno_w_z3, hno_w_z2, hs_w_no, hs_z3_no, hs_z2_no]
      omega
    · by_cases hta1 : G.Adj t T0.a1
      · have hbad2 : G.Adj v z ∧ G.Adj v z2 ∧ G.Adj T0.a1 z2 ∧ ¬ G.Adj T0.a1 z := by
          rcases hbad with h | h | h
          · exfalso; have h1 := hdz_a1_eq1 h.1
            have htri := hconn.dist_triangle (u := z) (v := T0.a1) (w := t)
            have hd := dist_adj_le_one G hta1.symm; dsimp at hdt; omega
          · exact h
          · exfalso; have h1 := hdz_a1_eq1 h.2.2.1
            have htri := hconn.dist_triangle (u := z) (v := T0.a1) (w := t)
            have hd := dist_adj_le_one G hta1.symm; dsimp at hdt; omega
        let p : Fin 7 → Fin 8 := ![0, 1, 2, 2, 4, 4, 4]
        have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
        let idx : Fin 8 → Fin 12 := ![0, 1, 2, 3, 11, 5, 8, 10]
        have hf : Function.Injective ![u, v, T0.a1, T0.a2, t, T0.w, z3, s] := by
          have h := h12_inj.comp (by decide : Function.Injective idx)
          convert h using 1; ext k; fin_cases k <;> rfl
        have h8 : 8 ≤ largestInducedTreeSize G := by
          refine eight_le_of_fin8Tree_lt G p hp ![u, v, T0.a1, T0.a2, t, T0.w, z3, s] hf ?_
          intro i j hij
          have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔
              ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
               (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 4 ∧ b = 6) ∨ (a = 4 ∧ b = 7)) ∨
              ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
               (b = 2 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 4 ∧ a = 6) ∨ (b = 4 ∧ a = 7)) := by
            intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
          rw [htree]
          fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
            simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
            simp [huv, hv1, h12, hta1.symm, htw, htz3, hst.symm,
              hno_u_a1, hno_u_a2, hno_u_t, hno_u_w, hno_u_z3, hno_u_s,
              hno_v_a2, not_adj_symm htv, hno_v_w, hno_v_z3, not_adj_symm hno_s_v,
              hno_a1_w, hno_a1_z3, not_adj_symm hno_s_a1,
              not_adj_symm hnta2, hno_a2_w, hno_a2_z3, hs_a2_no, hno_w_z3, hs_w_no, hs_z3_no]
        omega
      · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 5]
        have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
        let idx : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 11, 8, 10]
        have hf : Function.Injective ![u, v, T0.a1, T0.a2, T0.a3, t, z3, s] := by
          have h := h12_inj.comp (by decide : Function.Injective idx)
          convert h using 1; ext k; fin_cases k <;> rfl
        have h8 : 8 ≤ largestInducedTreeSize G := by
          refine eight_le_of_fin8Tree_lt G p hp ![u, v, T0.a1, T0.a2, T0.a3, t, z3, s] hf ?_
          intro i j hij
          have htree : ∀ a b : Fin 8, (fin8Tree p hp).Adj a b ↔
              ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
               (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 5 ∧ b = 7)) ∨
              ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
               (b = 3 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 5 ∧ a = 6) ∨ (b = 5 ∧ a = 7)) := by
            intro a b; fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide
          rw [htree]
          fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
            simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
            simp [huv, hv1, h12, h23, hta3.symm, htz3, hst.symm,
              hno_u_a1, hno_u_a2, hno_u_a3, hno_u_t, hno_u_z3, hno_u_s,
              hno_v_a2, hno_v_a3, not_adj_symm htv, hno_v_z3, not_adj_symm hno_s_v,
              hno_a1_a3, not_adj_symm hta1, hno_a1_z3, not_adj_symm hno_s_a1,
              not_adj_symm hnta2, hno_a2_z3, hs_a2_no, hno_a3_z3, hs_a3_no, hs_z3_no]
        omega
  · -- (E2)
    have hta2 : G.Adj t T0.a2 := (htN 2).mpr (Or.inr (Or.inl rfl))
    have htz3 : G.Adj t z3 := (htN 5).mpr (Or.inr (Or.inr (Or.inr rfl)))
    have hntw : ¬ G.Adj t T0.w := by have := (htN 0).not.mpr (by decide); simpa using this
    have hntz4 : ¬ G.Adj t z4 := by have := (htN 6).not.mpr (by decide); simpa using this
    have h8 := eight_le_of_bad_z_E23 G hconn huv huniq T0 z z2 z3 z4 s q t h10 hPz
      hno_v_a2 hno_v_a3 hno_v_w hno_v_z3 hno_v_z4 hno_a1_a3 hno_a1_w hno_a1_z3 hno_a1_z4
      hbad hdz_a1 hdz_v hdz_a1_eq1 hdz_v_eq1 hs_not_core hq_not ht_not hqs_ne hst_ne hsq hqt
      (by dsimp at hdq; exact hdq) (by dsimp at hdt; exact hdt) hs_no_x hqN hta2 htz3
      (Or.inl ⟨hntw, hntz4⟩) hno_s_v hno_s_a1 hno_s_u
    omega
  · -- (E3)
    have hta2 : G.Adj t T0.a2 := (htN 2).mpr (by decide)
    have htz3 : G.Adj t z3 := (htN 5).mpr (by decide)
    have htw : G.Adj t T0.w := (htN 0).mpr (by decide)
    have htz4 : G.Adj t z4 := (htN 6).mpr (by decide)
    have h8 := eight_le_of_bad_z_E23 G hconn huv huniq T0 z z2 z3 z4 s q t h10 hPz
      hno_v_a2 hno_v_a3 hno_v_w hno_v_z3 hno_v_z4 hno_a1_a3 hno_a1_w hno_a1_z3 hno_a1_z4
      hbad hdz_a1 hdz_v hdz_a1_eq1 hdz_v_eq1 hs_not_core hq_not ht_not hqs_ne hst_ne hsq hqt
      (by dsimp at hdq; exact hdq) (by dsimp at hdt; exact hdt) hs_no_x hqN hta2 htz3
      (Or.inr ⟨htw, htz4⟩) hno_s_v hno_s_a1 hno_s_u
    omega


end ProofGen.Conjecture84
