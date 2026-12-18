module

public import ProofGen.Conjecture84.Conjecture84Rad4Ecc4LemmaM
public import Mathlib.Tactic

/-!
# WOWII Conjecture 84, `rad = 4, δ = 1, ecc(v) = 4` — Arm through `a₁` (`q₁ = a₁`)

Formalizes §5 of `findings/rad4_ecc4_complete_proof.md`:
With the base induced path `u - v - a₁ - a₂ - a₃ - w` and a 4-arm `a₂ - a₁ - b - c - d`,
we prove `8 ≤ largestInducedTreeSize G`.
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

private lemma inj_snoc {n : ℕ} {f : Fin n → α} (hf : Function.Injective f) {x : α}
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

private lemma eight_le_of_fin8Tree_lt (G : SimpleGraph α) (p : Fin 7 → Fin 8)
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

private lemma fin8_p_path_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 5, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) : (fin8Tree ![0, 1, 2, 3, 4, 5, 6] hp).Adj i j ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rw [fin8Tree_adj_iff]; fin_cases i <;> fin_cases j <;> decide

private lemma fin8_p_e1_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 5, 5] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) : (fin8Tree ![0, 1, 2, 3, 4, 5, 5] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
       (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨ (i = 5 ∧ j = 7) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 4) ∨
       (j = 4 ∧ i = 5) ∨ (j = 5 ∧ i = 6) ∨ (j = 5 ∧ i = 7)) := by
  rw [fin8Tree_adj_iff]; fin_cases i <;> fin_cases j <;> decide

private lemma fin8_p_e2v_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 2, 2, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) : (fin8Tree ![0, 1, 2, 3, 2, 2, 6] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
       (i = 2 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 7) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 4) ∨
       (j = 2 ∧ i = 5) ∨ (j = 2 ∧ i = 6) ∨ (j = 6 ∧ i = 7)) := by
  rw [fin8Tree_adj_iff]; fin_cases i <;> fin_cases j <;> decide

private lemma fin8_p_e2nv_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 4, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) : (fin8Tree ![0, 1, 2, 3, 4, 4, 6] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
       (i = 4 ∧ j = 5) ∨ (i = 4 ∧ j = 6) ∨ (i = 6 ∧ j = 7) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 4) ∨
       (j = 4 ∧ i = 5) ∨ (j = 4 ∧ i = 6) ∨ (j = 6 ∧ i = 7)) := by
  rw [fin8Tree_adj_iff]; fin_cases i <;> fin_cases j <;> decide

private lemma fin8_p_e3v_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 2, 2, 2, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) : (fin8Tree ![0, 1, 2, 2, 2, 2, 6] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨
       (i = 2 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 7) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 2 ∧ i = 4) ∨
       (j = 2 ∧ i = 5) ∨ (j = 2 ∧ i = 6) ∨ (j = 6 ∧ i = 7)) := by
  rw [fin8Tree_adj_iff]; fin_cases i <;> fin_cases j <;> decide

private lemma fin8_p_bv_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 1, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) : (fin8Tree ![0, 1, 2, 3, 4, 1, 6] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
       (i = 4 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 7) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 4) ∨
       (j = 4 ∧ i = 5) ∨ (j = 1 ∧ i = 6) ∨ (j = 6 ∧ i = 7)) := by
  rw [fin8Tree_adj_iff]; fin_cases i <;> fin_cases j <;> decide

private lemma fin8_p_a3b_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 3, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) : (fin8Tree ![0, 1, 2, 3, 4, 3, 6] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
       (i = 4 ∧ j = 5) ∨ (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 7) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 4) ∨
       (j = 4 ∧ i = 5) ∨ (j = 3 ∧ i = 6) ∨ (j = 6 ∧ i = 7)) := by
  rw [fin8Tree_adj_iff]; fin_cases i <;> fin_cases j <;> decide

private lemma fin8_p_nvb_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 2, 5, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) : (fin8Tree ![0, 1, 2, 3, 2, 5, 6] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
       (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 7) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 4) ∨
       (j = 2 ∧ i = 5) ∨ (j = 5 ∧ i = 6) ∨ (j = 6 ∧ i = 7)) := by
  rw [fin8Tree_adj_iff]; fin_cases i <;> fin_cases j <;> decide

private lemma not_adj_symm {G : SimpleGraph α} {a b : α} (h : ¬ G.Adj a b) : ¬ G.Adj b a :=
  fun h' => h h'.symm

set_option maxHeartbeats 1500000 in
private lemma eight_le_of_bad_a1 (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : α} (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    (hrad : (radius G).toNat = 4) (T0 : T0Setup G u v) (b c d : α)
    (h9 : Function.Injective ![u, v, T0.a1, T0.a2, T0.a3, T0.w, b, c, d])
    (h1b : G.Adj T0.a1 b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hno_vc : ¬ G.Adj v c) (hno_wc : ¬ G.Adj T0.w c)
    (hno_a3b : ¬ G.Adj T0.a3 b) (hno_wb : ¬ G.Adj T0.w b)
    (hno_v_a2 : ¬ G.Adj v T0.a2) (hno_v_a3 : ¬ G.Adj v T0.a3) (hno_v_w : ¬ G.Adj v T0.w)
    (hno_v_d : ¬ G.Adj v d)
    (hno_a1_a3 : ¬ G.Adj T0.a1 T0.a3) (hno_a1_w : ¬ G.Adj T0.a1 T0.w)
    (hno_a1_c : ¬ G.Adj T0.a1 c) (hno_a1_d : ¬ G.Adj T0.a1 d)
    (hno_a2_w : ¬ G.Adj T0.a2 T0.w) (hno_a2_b : ¬ G.Adj T0.a2 b)
    (hno_a2_c : ¬ G.Adj T0.a2 c) (hno_a2_d : ¬ G.Adj T0.a2 d)
    (hno_a3_c : ¬ G.Adj T0.a3 c) (hno_a3_d : ¬ G.Adj T0.a3 d)
    (hno_w_d : ¬ G.Adj T0.w d) (hno_b_d : ¬ G.Adj b d) :
    8 ≤ largestInducedTreeSize G := by
  obtain ⟨a1, a2, a3, w, hv1, h12, h23, h3w, dv1, dv2, dv3, dvw, d13, d1w, d2w, d21, d23, d2v, d2u⟩ := T0
  dsimp only at *
  have hno_u : ∀ x, x ≠ v → ¬ G.Adj u x := fun x hx hux => hx (huniq x hux)
  have hu_ne_v : u ≠ v := fun h => h9.ne (by decide : (0 : Fin 9) ≠ 1) h
  have hno_u_a1 : ¬ G.Adj u a1 := hno_u a1 (fun h => h9.ne (by decide : (1 : Fin 9) ≠ 2) h.symm)
  have hno_u_a2 : ¬ G.Adj u a2 := hno_u a2 (fun h => h9.ne (by decide : (1 : Fin 9) ≠ 3) h.symm)
  have hno_u_a3 : ¬ G.Adj u a3 := hno_u a3 (fun h => h9.ne (by decide : (1 : Fin 9) ≠ 4) h.symm)
  have hno_u_w : ¬ G.Adj u w := hno_u w (fun h => h9.ne (by decide : (1 : Fin 9) ≠ 5) h.symm)
  have hno_u_b : ¬ G.Adj u b := hno_u b (fun h => h9.ne (by decide : (1 : Fin 9) ≠ 6) h.symm)
  have hno_u_c : ¬ G.Adj u c := hno_u c (fun h => h9.ne (by decide : (1 : Fin 9) ≠ 7) h.symm)
  have hno_u_d : ¬ G.Adj u d := hno_u d (fun h => h9.ne (by decide : (1 : Fin 9) ≠ 8) h.symm)
  let PA : Fin 7 → α := ![w, a3, a2, a1, b, c, d]
  have hPA_eq : PA = ![u, v, a1, a2, a3, w, b, c, d] ∘ (![5, 4, 3, 2, 6, 7, 8] : Fin 7 → Fin 9) := by
    ext i; fin_cases i <;> rfl
  have hPA_inj : Function.Injective PA := hPA_eq ▸ h9.comp (by decide)
  have hPA : IsInducedP7 G PA := by
    refine ⟨hPA_inj, ?_⟩
    intro i j
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        simp only [PA, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
        simp [h3w.symm, h23.symm, h12.symm, h1b, hbc, hcd,
              not_adj_symm hno_a2_w, not_adj_symm hno_a1_w, hno_wb, hno_wc, hno_w_d,
              not_adj_symm hno_a1_a3, hno_a3b, hno_a3_c, hno_a3_d,
              hno_a2_b, hno_a2_c, hno_a2_d, hno_a1_c, hno_a1_d, hno_b_d]
    · have : i = j := Fin.ext hij; subst this; simp [G.loopless.irrefl]
    · rw [SimpleGraph.adj_comm]
      fin_cases j <;> fin_cases i <;> (try exact absurd hij (by decide)) <;>
        simp only [PA, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
        simp [h3w.symm, h23.symm, h12.symm, h1b, hbc, hcd,
              not_adj_symm hno_a2_w, not_adj_symm hno_a1_w, hno_wb, hno_wc, hno_w_d,
              not_adj_symm hno_a1_a3, hno_a3b, hno_a3_c, hno_a3_d,
              hno_a2_b, hno_a2_c, hno_a2_d, hno_a1_c, hno_a1_d, hno_b_d]
  obtain ⟨Q'⟩ := obtain_arm4_of_rad4 G hconn hrad a1
  let s := Q'.q4
  have hs4 : G.dist (PA 3) s = 4 := Q'.d04
  have ha1_u : G.dist a1 u ≤ 2 := by
    have h := hconn.dist_triangle (u := a1) (v := v) (w := u)
    have h1 := dist_adj_le_one G hv1.symm
    have h2 := dist_adj_le_one G huv.symm
    omega
  have ha1_b : G.dist a1 b ≤ 1 := dist_adj_le_one G h1b
  have ha1_c : G.dist a1 c ≤ 2 := by
    have h := hconn.dist_triangle (u := a1) (v := b) (w := c)
    have h2 := dist_adj_le_one G hbc
    omega
  have ha1_d : G.dist a1 d ≤ 3 := by
    have h := hconn.dist_triangle (u := a1) (v := c) (w := d)
    have h3 := dist_adj_le_one G hcd
    omega
  have ha1_v : G.dist a1 v = 1 := by rw [SimpleGraph.dist_comm]; exact dv1
  have ha1_a2 : G.dist a1 a2 = 1 := by rw [SimpleGraph.dist_comm]; exact d21
  have hs_not_core : s ∉ Set.range ![u, v, a1, a2, a3, w, b, c, d] := by
    rintro ⟨i, hi⟩
    have hs4' : G.dist a1 s = 4 := hs4
    rw [← hi] at hs4'
    fin_cases i <;> simp [SimpleGraph.dist_self] at hs4' <;> omega
  have h10 : Function.Injective (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) :=
    inj_snoc h9 hs_not_core
  have hno_s_v : ¬ G.Adj s v := fun h => by
    have ht := hconn.dist_triangle (u := a1) (v := v) (w := s)
    have h2 := dist_adj_le_one G h.symm
    have hs4' : G.dist a1 s = 4 := hs4
    omega
  have hno_s_u : ¬ G.Adj s u := fun h => by
    have ht := hconn.dist_triangle (u := a1) (v := u) (w := s)
    have h2 := dist_adj_le_one G h.symm
    have hs4' : G.dist a1 s = 4 := hs4
    omega
  by_contra! hlt
  have hres := eight_le_of_P7_and_far G hconn hPA hs4 hlt
  have hPA3 : (![w, a3, a2, a1, b, c, d] : Fin 7 → α) 3 = a1 := rfl
  dsimp only [PA] at hres
  unfold LemmaMResult at hres
  rw [hPA3] at hres
  rcases hres with hJ1 | ⟨t, ht_not, hst, hdt3, hs_no, htN⟩ | ⟨q, t, hq_not, ht_not, hqs_ne, hnst, hsq, hqt, hdq3, hdt2, hs_no, hq_no, htN⟩ | ⟨q, t, hq_not, ht_not, hqs_ne, hnst, hsq, hqt, hdq3, hdt2, hs_no, hq_no, htN⟩
  · -- (J1): s adj w, d
    have hsw : G.Adj s w := (hJ1 0).mpr (by decide)
    have hsd : G.Adj s d := (hJ1 6).mpr (by decide)
    have hno_sa3 : ¬ G.Adj s a3 := fun h => by have := (hJ1 1).mp h; simp at this
    have hno_sa2 : ¬ G.Adj s a2 := fun h => by have := (hJ1 2).mp h; simp at this
    have hno_sa1 : ¬ G.Adj s a1 := fun h => by have := (hJ1 3).mp h; simp at this
    have h8 : 8 ≤ largestInducedTreeSize G := by
      have hf : Function.Injective ![u, v, a1, a2, a3, w, s, d] := by
        have h := h10.comp (by decide : Function.Injective (![0, 1, 2, 3, 4, 5, 9, 8] : Fin 8 → Fin 10))
        convert h using 1; ext k; fin_cases k <;> rfl
      refine eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 4, 5, 6] (by decide)
        ![u, v, a1, a2, a3, w, s, d] hf ?_
      intro i j hij
      rw [fin8_p_path_adj]
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        simp [huv, hv1, h12, h23, h3w, hsw.symm, hsd,
              hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, not_adj_symm hno_s_u, hno_u_d,
              hno_v_a2, hno_v_a3, hno_v_w, not_adj_symm hno_s_v, hno_v_d,
              hno_a1_a3, hno_a1_w, not_adj_symm hno_sa1, hno_a1_d,
              hno_a2_w, not_adj_symm hno_sa2, hno_a2_d,
              not_adj_symm hno_sa3, hno_a3_d, hno_w_d]
    omega
  · -- (E1): t adj w, a3, c, d; s adj t
    have htw : G.Adj t w := (htN 0).mpr (by decide)
    have hta3 : G.Adj t a3 := (htN 1).mpr (by decide)
    have htc : G.Adj t c := (htN 5).mpr (by decide)
    have hno_ta2 : ¬ G.Adj t a2 := fun h => by have := (htN 2).mp h; simp at this
    have hno_ta1 : ¬ G.Adj t a1 := fun h => by have := (htN 3).mp h; simp at this
    have hno_sa3 : ¬ G.Adj s a3 := hs_no 1
    have hno_sa2 : ¬ G.Adj s a2 := hs_no 2
    have hno_sa1 : ¬ G.Adj s a1 := hs_no 3
    have hno_sc : ¬ G.Adj s c := hs_no 5
    have hno_tv : ¬ G.Adj t v := fun h => by
      have ht := hconn.dist_triangle (u := a1) (v := v) (w := t)
      have h2 := dist_adj_le_one G h.symm
      have hdt3' : 3 ≤ G.dist a1 t := hdt3
      omega
    have ht_ne_v : t ≠ v := fun h => by rw [h] at hdt3; omega
    have hno_tu : ¬ G.Adj t u := fun h => ht_ne_v (huniq t h.symm)
    have ht_not_core : t ∉ Set.range ![u, v, a1, a2, a3, w, b, c, d] := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · exact hno_u_w (hi ▸ htw)
      · exact ht_ne_v hi.symm
      · exact ht_not ⟨3, hi⟩
      · exact ht_not ⟨2, hi⟩
      · exact ht_not ⟨1, hi⟩
      · exact ht_not ⟨0, hi⟩
      · exact ht_not ⟨4, hi⟩
      · exact ht_not ⟨5, hi⟩
      · exact ht_not ⟨6, hi⟩
    have hts_ne : t ≠ s := fun h => G.loopless.irrefl s (h ▸ hst)
    have ht_not_s : t ∉ Set.range (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) := by
      rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last] at hi; exact hts_ne hi.symm
      | cast i => simp only [Fin.snoc_castSucc] at hi; exact ht_not_core ⟨i, hi⟩
    have h11 : Function.Injective (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) t) :=
      inj_snoc h10 ht_not_s
    have h8 : 8 ≤ largestInducedTreeSize G := by
      have hf : Function.Injective ![u, v, a1, a2, a3, t, c, s] := by
        have h := h11.comp (by decide : Function.Injective (![0, 1, 2, 3, 4, 10, 7, 9] : Fin 8 → Fin 11))
        convert h using 1; ext k; fin_cases k <;> rfl
      refine eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 4, 5, 5] (by decide)
        ![u, v, a1, a2, a3, t, c, s] hf ?_
      intro i j hij
      rw [fin8_p_e1_adj]
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        simp [huv, hv1, h12, h23, hta3.symm, htc, hst.symm,
              hno_u_a1, hno_u_a2, hno_u_a3, not_adj_symm hno_tu, hno_u_c, not_adj_symm hno_s_u,
              hno_v_a2, hno_v_a3, not_adj_symm hno_tv, hno_vc, not_adj_symm hno_s_v,
              hno_a1_a3, not_adj_symm hno_ta1, hno_a1_c, not_adj_symm hno_sa1,
              not_adj_symm hno_ta2, hno_a2_c, not_adj_symm hno_sa2,
              hno_a3_c, not_adj_symm hno_sa3,
              not_adj_symm hno_sc]
    omega
  · -- (E2): t adj a3, a2, b, c; ¬ t adj w, d
    have hta3 : G.Adj t a3 := (htN 1).mpr (by decide)
    have hta2 : G.Adj t a2 := (htN 2).mpr (by decide)
    have htc : G.Adj t c := (htN 5).mpr (by decide)
    have hno_tw : ¬ G.Adj t w := fun h => by have := (htN 0).mp h; simp at this
    have hno_ta1 : ¬ G.Adj t a1 := fun h => by have := (htN 3).mp h; simp at this
    have hno_sa3 : ¬ G.Adj s a3 := hs_no 1
    have hno_sa2 : ¬ G.Adj s a2 := hs_no 2
    have hno_sa1 : ¬ G.Adj s a1 := hs_no 3
    have hno_sc : ¬ G.Adj s c := hs_no 5
    have hno_sw : ¬ G.Adj s w := hs_no 0
    have hno_qa3 : ¬ G.Adj q a3 := hq_no 1
    have hno_qa2 : ¬ G.Adj q a2 := hq_no 2
    have hno_qa1 : ¬ G.Adj q a1 := hq_no 3
    have hno_qc : ¬ G.Adj q c := hq_no 5
    have hno_qw : ¬ G.Adj q w := hq_no 0
    have hno_qv : ¬ G.Adj q v := fun h => by
      have ht := hconn.dist_triangle (u := a1) (v := v) (w := q)
      have h2 := dist_adj_le_one G h.symm
      have hdq3' : 3 ≤ G.dist a1 q := hdq3
      omega
    have hq_ne_v : q ≠ v := fun h => by rw [h] at hdq3; omega
    have hno_qu : ¬ G.Adj q u := fun h => hq_ne_v (huniq q h.symm)
    have ht_ne_v : t ≠ v := fun h => by rw [h] at hdt2; omega
    have hno_tu : ¬ G.Adj t u := fun h => ht_ne_v (huniq t h.symm)
    have hq_not_core : q ∉ Set.range ![u, v, a1, a2, a3, w, b, c, d] := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · exact hno_s_u (hi ▸ hsq)
      · exact hq_ne_v hi.symm
      · exact hq_not ⟨3, hi⟩
      · exact hq_not ⟨2, hi⟩
      · exact hq_not ⟨1, hi⟩
      · exact hq_not ⟨0, hi⟩
      · exact hq_not ⟨4, hi⟩
      · exact hq_not ⟨5, hi⟩
      · exact hq_not ⟨6, hi⟩
    have ht_not_core : t ∉ Set.range ![u, v, a1, a2, a3, w, b, c, d] := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · exact hno_u_a2 (hi ▸ hta2)
      · exact ht_ne_v hi.symm
      · exact ht_not ⟨3, hi⟩
      · exact ht_not ⟨2, hi⟩
      · exact ht_not ⟨1, hi⟩
      · exact ht_not ⟨0, hi⟩
      · exact ht_not ⟨4, hi⟩
      · exact ht_not ⟨5, hi⟩
      · exact ht_not ⟨6, hi⟩
    have hq_not_s : q ∉ Set.range (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) := by
      rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last] at hi; exact hqs_ne hi.symm
      | cast i => simp only [Fin.snoc_castSucc] at hi; exact hq_not_core ⟨i, hi⟩
    have h11 : Function.Injective (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) q) :=
      inj_snoc h10 hq_not_s
    have ht_ne_s : t ≠ s := fun h => hno_sa2 (h ▸ hta2)
    have ht_ne_q : t ≠ q := fun h => G.loopless.irrefl q (h ▸ hqt)
    have ht_not_sq : t ∉ Set.range (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) q) := by
      rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last] at hi; exact ht_ne_q hi.symm
      | cast i =>
        simp only [Fin.snoc_castSucc] at hi
        induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last] at hi; exact ht_ne_s hi.symm
        | cast i => simp only [Fin.snoc_castSucc] at hi; exact ht_not_core ⟨i, hi⟩
    have h12_inj : Function.Injective (Fin.snoc (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) q) t) :=
      inj_snoc h11 ht_not_sq
    by_cases htv : G.Adj t v
    · have h8 : 8 ≤ largestInducedTreeSize G := by
        have hf : Function.Injective ![u, v, t, a3, w, c, q, s] := by
          have h := h12_inj.comp (by decide : Function.Injective (![0, 1, 11, 4, 5, 7, 10, 9] : Fin 8 → Fin 12))
          convert h using 1; ext k; fin_cases k <;> rfl
        refine eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 2, 2, 6] (by decide)
          ![u, v, t, a3, w, c, q, s] hf ?_
        intro i j hij
        rw [fin8_p_e2v_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp [huv, htv.symm, hta3, h3w, htc, hqt.symm, hsq.symm,
                not_adj_symm hno_tu, hno_u_a3, hno_u_w, hno_u_c, not_adj_symm hno_qu, not_adj_symm hno_s_u,
                hno_v_a3, hno_v_w, hno_vc, not_adj_symm hno_qv, not_adj_symm hno_s_v,
                hno_tw, not_adj_symm hnst,
                hno_a3_c, not_adj_symm hno_qa3, not_adj_symm hno_sa3,
                hno_wc, not_adj_symm hno_qw, not_adj_symm hno_sw,
                not_adj_symm hno_qc, not_adj_symm hno_sc]
      omega
    · have h8 : 8 ≤ largestInducedTreeSize G := by
        have hf : Function.Injective ![u, v, a1, a2, t, c, q, s] := by
          have h := h12_inj.comp (by decide : Function.Injective (![0, 1, 2, 3, 11, 7, 10, 9] : Fin 8 → Fin 12))
          convert h using 1; ext k; fin_cases k <;> rfl
        refine eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 4, 4, 6] (by decide)
          ![u, v, a1, a2, t, c, q, s] hf ?_
        intro i j hij
        rw [fin8_p_e2nv_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp [huv, hv1, h12, hta2.symm, htc, hqt.symm, hsq.symm,
                hno_u_a1, hno_u_a2, not_adj_symm hno_tu, hno_u_c, not_adj_symm hno_qu, not_adj_symm hno_s_u,
                hno_v_a2, not_adj_symm htv, hno_vc, not_adj_symm hno_qv, not_adj_symm hno_s_v,
                not_adj_symm hno_ta1, hno_a1_c, not_adj_symm hno_qa1, not_adj_symm hno_sa1,
                hno_a2_c, not_adj_symm hno_qa2, not_adj_symm hno_sa2,
                not_adj_symm hnst,
                not_adj_symm hno_qc, not_adj_symm hno_sc]
      omega
  · -- (E3): t adj w, a3, a2, b, c, d; ¬ t adj a1
    have htw : G.Adj t w := (htN 0).mpr (by decide)
    have hta2 : G.Adj t a2 := (htN 2).mpr (by decide)
    have htc : G.Adj t c := (htN 5).mpr (by decide)
    have htd : G.Adj t d := (htN 6).mpr (by decide)
    have hno_ta1 : ¬ G.Adj t a1 := fun h => by have := (htN 3).mp h; simp at this
    have hno_sa2 : ¬ G.Adj s a2 := hs_no 2
    have hno_sa1 : ¬ G.Adj s a1 := hs_no 3
    have hno_sc : ¬ G.Adj s c := hs_no 5
    have hno_sd : ¬ G.Adj s d := hs_no 6
    have hno_sw : ¬ G.Adj s w := hs_no 0
    have hno_qa2 : ¬ G.Adj q a2 := hq_no 2
    have hno_qa1 : ¬ G.Adj q a1 := hq_no 3
    have hno_qc : ¬ G.Adj q c := hq_no 5
    have hno_qd : ¬ G.Adj q d := hq_no 6
    have hno_qw : ¬ G.Adj q w := hq_no 0
    have hno_qv : ¬ G.Adj q v := fun h => by
      have ht := hconn.dist_triangle (u := a1) (v := v) (w := q)
      have h2 := dist_adj_le_one G h.symm
      have hdq3' : 3 ≤ G.dist a1 q := hdq3
      omega
    have hq_ne_v : q ≠ v := fun h => by rw [h] at hdq3; omega
    have hno_qu : ¬ G.Adj q u := fun h => hq_ne_v (huniq q h.symm)
    have ht_ne_v : t ≠ v := fun h => by rw [h] at hdt2; omega
    have hno_tu : ¬ G.Adj t u := fun h => ht_ne_v (huniq t h.symm)
    have hq_not_core : q ∉ Set.range ![u, v, a1, a2, a3, w, b, c, d] := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · exact hno_s_u (hi ▸ hsq)
      · exact hq_ne_v hi.symm
      · exact hq_not ⟨3, hi⟩
      · exact hq_not ⟨2, hi⟩
      · exact hq_not ⟨1, hi⟩
      · exact hq_not ⟨0, hi⟩
      · exact hq_not ⟨4, hi⟩
      · exact hq_not ⟨5, hi⟩
      · exact hq_not ⟨6, hi⟩
    have ht_not_core : t ∉ Set.range ![u, v, a1, a2, a3, w, b, c, d] := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · exact hno_u_a2 (hi ▸ hta2)
      · exact ht_ne_v hi.symm
      · exact ht_not ⟨3, hi⟩
      · exact ht_not ⟨2, hi⟩
      · exact ht_not ⟨1, hi⟩
      · exact ht_not ⟨0, hi⟩
      · exact ht_not ⟨4, hi⟩
      · exact ht_not ⟨5, hi⟩
      · exact ht_not ⟨6, hi⟩
    have hq_not_s : q ∉ Set.range (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) := by
      rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last] at hi; exact hqs_ne hi.symm
      | cast i => simp only [Fin.snoc_castSucc] at hi; exact hq_not_core ⟨i, hi⟩
    have h11 : Function.Injective (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) q) :=
      inj_snoc h10 hq_not_s
    have ht_ne_s : t ≠ s := fun h => hno_sa2 (h ▸ hta2)
    have ht_ne_q : t ≠ q := fun h => G.loopless.irrefl q (h ▸ hqt)
    have ht_not_sq : t ∉ Set.range (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) q) := by
      rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last] at hi; exact ht_ne_q hi.symm
      | cast i =>
        simp only [Fin.snoc_castSucc] at hi
        induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last] at hi; exact ht_ne_s hi.symm
        | cast i => simp only [Fin.snoc_castSucc] at hi; exact ht_not_core ⟨i, hi⟩
    have h12_inj : Function.Injective (Fin.snoc (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w, b, c, d] s) q) t) :=
      inj_snoc h11 ht_not_sq
    by_cases htv : G.Adj t v
    · have h8 : 8 ≤ largestInducedTreeSize G := by
        have hf : Function.Injective ![u, v, t, a2, w, d, q, s] := by
          have h := h12_inj.comp (by decide : Function.Injective (![0, 1, 11, 3, 5, 8, 10, 9] : Fin 8 → Fin 12))
          convert h using 1; ext k; fin_cases k <;> rfl
        refine eight_le_of_fin8Tree_lt G ![0, 1, 2, 2, 2, 2, 6] (by decide)
          ![u, v, t, a2, w, d, q, s] hf ?_
        intro i j hij
        rw [fin8_p_e3v_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp [huv, htv.symm, hta2, htw, htd, hqt.symm, hsq.symm,
                hno_u_a2, hno_u_w, hno_u_d, not_adj_symm hno_tu, not_adj_symm hno_qu, not_adj_symm hno_s_u,
                hno_v_a2, hno_v_w, hno_v_d, not_adj_symm hno_qv, not_adj_symm hno_s_v,
                not_adj_symm hnst,
                hno_a2_w, hno_a2_d, not_adj_symm hno_qa2, not_adj_symm hno_sa2,
                hno_w_d, not_adj_symm hno_qw, not_adj_symm hno_sw,
                not_adj_symm hno_qd, not_adj_symm hno_sd]
      omega
    · have h8 : 8 ≤ largestInducedTreeSize G := by
        have hf : Function.Injective ![u, v, a1, a2, t, c, q, s] := by
          have h := h12_inj.comp (by decide : Function.Injective (![0, 1, 2, 3, 11, 7, 10, 9] : Fin 8 → Fin 12))
          convert h using 1; ext k; fin_cases k <;> rfl
        refine eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 4, 4, 6] (by decide)
          ![u, v, a1, a2, t, c, q, s] hf ?_
        intro i j hij
        rw [fin8_p_e2nv_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp [huv, hv1, h12, hta2.symm, htc, hqt.symm, hsq.symm,
                hno_u_a1, hno_u_a2, not_adj_symm hno_tu, hno_u_c, not_adj_symm hno_qu, not_adj_symm hno_s_u,
                hno_v_a2, not_adj_symm htv, hno_vc, not_adj_symm hno_qv, not_adj_symm hno_s_v,
                not_adj_symm hno_ta1, hno_a1_c, not_adj_symm hno_qa1, not_adj_symm hno_sa1,
                hno_a2_c, not_adj_symm hno_qa2, not_adj_symm hno_sa2,
                not_adj_symm hnst,
                not_adj_symm hno_qc, not_adj_symm hno_sc]
      omega

set_option maxHeartbeats 1500000 in
private lemma eight_le_of_arm4_a1_aux (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : α} (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    (hrad : (radius G).toNat = 4) (T0 : T0Setup G u v)
    (a1 a2 a3 w b c d : α)
    (ha1 : a1 = T0.a1) (ha2 : a2 = T0.a2) (ha3 : a3 = T0.a3) (hw : w = T0.w)
    (hv1 : G.Adj v a1) (h12 : G.Adj a1 a2) (h23 : G.Adj a2 a3) (h3w : G.Adj a3 w)
    (dv1 : G.dist v a1 = 1) (dv2 : G.dist v a2 = 2) (dv3 : G.dist v a3 = 3) (dvw : G.dist v w = 4)
    (d13 : G.dist a1 a3 = 2) (d1w : G.dist a1 w = 3) (d2w : G.dist a2 w = 2)
    (d21 : G.dist a2 a1 = 1) (d23 : G.dist a2 a3 = 1) (d2v : G.dist a2 v = 2) (d2u : G.dist a2 u = 3)
    (h1b : G.Adj a1 b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (d2b : G.dist a2 b = 2) (d2c : G.dist a2 c = 3) (d2d : G.dist a2 d = 4)
    (d1c : G.dist a1 c = 2) (d1d : G.dist a1 d = 3) (dbd : G.dist b d = 2) :
    8 ≤ largestInducedTreeSize G := by
  -- Base non-adjacencies in T0
  have hno_v_a2 : ¬ G.Adj v a2 := fun h => by have := dist_adj_le_one G h; omega
  have hno_v_a3 : ¬ G.Adj v a3 := fun h => by have := dist_adj_le_one G h; omega
  have hno_v_w : ¬ G.Adj v w := fun h => by have := dist_adj_le_one G h; omega
  have hno_a1_a3 : ¬ G.Adj a1 a3 := fun h => by have := dist_adj_le_one G h; omega
  have hno_a1_w : ¬ G.Adj a1 w := fun h => by have := dist_adj_le_one G h; omega
  have hno_a2_w : ¬ G.Adj a2 w := fun h => by have := dist_adj_le_one G h; omega
  -- Arm non-adjacencies & distance-forced non-adjacencies
  have hno_a2_b : ¬ G.Adj a2 b := fun h => by have := dist_adj_le_one G h; omega
  have hno_a2_c : ¬ G.Adj a2 c := fun h => by have := dist_adj_le_one G h; omega
  have hno_a2_d : ¬ G.Adj a2 d := fun h => by have := dist_adj_le_one G h; omega
  have hno_a1_c : ¬ G.Adj a1 c := fun h => by have := dist_adj_le_one G h; omega
  have hno_a1_d : ¬ G.Adj a1 d := fun h => by have := dist_adj_le_one G h; omega
  have hno_b_d : ¬ G.Adj b d := fun h => by have := dist_adj_le_one G h; omega
  have hno_a3_c : ¬ G.Adj a3 c := fun h => by
    have ht := hconn.dist_triangle (u := a2) (v := a3) (w := c)
    have h2 := dist_adj_le_one G h
    omega
  have hno_a3_d : ¬ G.Adj a3 d := fun h => by
    have ht := hconn.dist_triangle (u := a2) (v := a3) (w := d)
    have h2 := dist_adj_le_one G h
    omega
  have hno_w_d : ¬ G.Adj w d := fun h => by
    have ht := hconn.dist_triangle (u := a2) (v := w) (w := d)
    have h2 := dist_adj_le_one G h
    omega
  have hno_v_d : ¬ G.Adj v d := fun h => by
    have ht := hconn.dist_triangle (u := a2) (v := v) (w := d)
    have h2 := dist_adj_le_one G h
    omega
  -- Distinctness of T0
  have h6 : Function.Injective ![u, v, a1, a2, a3, w] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals first
      | rfl
      | (exfalso; have := huniq _ (hij ▸ hv1); exact absurd this (fun h => by rw [h] at dv1; simp [SimpleGraph.dist_self] at dv1))
      | (exfalso; have := huniq _ (hij ▸ huv); exact absurd this (fun h => by rw [h] at dv1; simp [SimpleGraph.dist_self] at dv1))
      | (exfalso; have hd := congrArg (G.dist a2) hij; (try simp only [SimpleGraph.dist_self] at hd); omega)
      | (exfalso; have hd := congrArg (G.dist v) hij; (try simp only [SimpleGraph.dist_self] at hd); omega)
  have hc_ne_u : c ≠ u := by
    intro h
    have hbu : G.Adj u b := h ▸ hbc.symm
    have hbv : b = v := huniq b hbu
    have hdu : G.Adj u d := h ▸ hcd
    have hdv : d = v := huniq d hdu
    have hd := congrArg (G.dist a2) hdv
    omega
  have hc_not : c ∉ Set.range ![u, v, a1, a2, a3, w] := by
    rintro ⟨i, hi⟩
    fin_cases i <;> simp at hi
    · exact hc_ne_u hi.symm
    all_goals (have hd := congrArg (G.dist a2) hi; (try simp only [SimpleGraph.dist_self] at hd); omega)
  have h7c : Function.Injective (Fin.snoc ![u, v, a1, a2, a3, w] c) := inj_snoc h6 hc_not
  have hd_not : d ∉ Set.range (Fin.snoc ![u, v, a1, a2, a3, w] c) := by
    rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last] at hi; have hd := congrArg (G.dist a2) hi; omega
    | cast i =>
      simp only [Fin.snoc_castSucc] at hi
      fin_cases i <;> simp at hi <;>
        (have hd := congrArg (G.dist a2) hi; (try simp only [SimpleGraph.dist_self] at hd); omega)
  have h8cd : Function.Injective (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w] c) d) :=
    inj_snoc h7c hd_not
  have hno_u : ∀ x, x ≠ v → ¬ G.Adj u x := fun x hx hux => hx (huniq x hux)
  have hno_u_a1 : ¬ G.Adj u a1 := hno_u a1 (fun h => h6.ne (by decide : (1 : Fin 6) ≠ 2) h.symm)
  have hno_u_a2 : ¬ G.Adj u a2 := hno_u a2 (fun h => h6.ne (by decide : (1 : Fin 6) ≠ 3) h.symm)
  have hno_u_a3 : ¬ G.Adj u a3 := hno_u a3 (fun h => h6.ne (by decide : (1 : Fin 6) ≠ 4) h.symm)
  have hno_u_w : ¬ G.Adj u w := hno_u w (fun h => h6.ne (by decide : (1 : Fin 6) ≠ 5) h.symm)
  have hno_u_c : ¬ G.Adj u c := hno_u c (fun h => h7c.ne (by decide : (1 : Fin 7) ≠ 6) h.symm)
  have hno_u_d : ¬ G.Adj u d := hno_u d (fun h => h8cd.ne (by decide : (1 : Fin 8) ≠ 7) h.symm)
  -- Degenerate b ∈ {v, w}
  by_cases hbv : b = v
  · have hvc : G.Adj v c := hbv ▸ hbc
    have hno_wc : ¬ G.Adj w c := fun h => by
      have ht1 := hconn.dist_triangle (u := v) (v := c) (w := w)
      have h1 := dist_adj_le_one G hvc
      have h2 := dist_adj_le_one G h.symm
      omega
    have hf : Function.Injective ![u, v, a1, a2, a3, w, c, d] := by
      have h := h8cd.comp (by decide : Function.Injective (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin 8))
      convert h using 1; ext k; fin_cases k <;> rfl
    exact eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 4, 1, 6] (by decide)
      ![u, v, a1, a2, a3, w, c, d] hf (fun i j hij => by
        rw [fin8_p_bv_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp [huv, hv1, h12, h23, h3w, hvc, hcd,
                hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_c, hno_u_d,
                hno_v_a2, hno_v_a3, hno_v_w, hno_v_d,
                hno_a1_a3, hno_a1_w, hno_a1_c, hno_a1_d,
                hno_a2_w, hno_a2_c, hno_a2_d,
                hno_a3_c, hno_a3_d,
                hno_wc, hno_w_d])
  by_cases hbw : b = w
  · have hwc : G.Adj w c := hbw ▸ hbc
    have hno_vc : ¬ G.Adj v c := fun h => by
      have ht1 := hconn.dist_triangle (u := v) (v := c) (w := w)
      have h1 := dist_adj_le_one G h
      have h2 := dist_adj_le_one G hwc.symm
      omega
    have hf : Function.Injective ![u, v, a1, a2, a3, w, c, d] := by
      have h := h8cd.comp (by decide : Function.Injective (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin 8))
      convert h using 1; ext k; fin_cases k <;> rfl
    exact eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 4, 5, 6] (by decide)
      ![u, v, a1, a2, a3, w, c, d] hf (fun i j hij => by
        rw [fin8_p_path_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp [huv, hv1, h12, h23, h3w, hwc, hcd,
                hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_c, hno_u_d,
                hno_v_a2, hno_v_a3, hno_v_w, hno_vc, hno_v_d,
                hno_a1_a3, hno_a1_w, hno_a1_c, hno_a1_d,
                hno_a2_w, hno_a2_c, hno_a2_d,
                hno_a3_c, hno_a3_d,
                hno_w_d])
  -- Non-degenerate b ∉ T0 ∪ {c, d}
  have hb_not : b ∉ Set.range (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w] c) d) := by
    rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last] at hi; have hd := congrArg (G.dist a2) hi; omega
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_castSucc, Fin.snoc_last] at hi; have hd := congrArg (G.dist a2) hi; omega
      | cast i =>
        simp only [Fin.snoc_castSucc] at hi
        fin_cases i <;> simp at hi
        · have ha1v : a1 = v := huniq a1 (hi ▸ h1b.symm); rw [ha1v, SimpleGraph.dist_self] at dv1; omega
        · exact hbv hi.symm
        · have hd := congrArg (G.dist a2) hi; omega
        · have hd := congrArg (G.dist a2) hi; simp only [SimpleGraph.dist_self] at hd; omega
        · have hd := congrArg (G.dist a2) hi; omega
        · exact hbw hi.symm
  have h9_inj : Function.Injective ![u, v, a1, a2, a3, w, b, c, d] := by
    have hsnoc := inj_snoc h8cd hb_not
    have heq : ![u, v, a1, a2, a3, w, b, c, d] =
        (Fin.snoc (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w] c) d) b) ∘ (![0, 1, 2, 3, 4, 5, 8, 6, 7] : Fin 9 → Fin 9) := by
      ext i; fin_cases i <;> rfl
    rw [heq]
    exact hsnoc.comp (by decide)
  have hno_u_b : ¬ G.Adj u b := hno_u b hbv
  -- Forbidden edges
  have hno_wb : ¬ G.Adj w b := fun h => by
    have ht := hconn.dist_triangle (u := a1) (v := b) (w := w)
    have h1 := dist_adj_le_one G h1b
    have h2 := dist_adj_le_one G h.symm
    omega
  -- Priority 1: v - c
  by_cases hvc : G.Adj v c
  · have hno_wc : ¬ G.Adj w c := fun h => by
      have ht := hconn.dist_triangle (u := v) (v := c) (w := w)
      have h1 := dist_adj_le_one G hvc
      have h2 := dist_adj_le_one G h.symm
      omega
    have hf : Function.Injective ![u, v, a1, a2, a3, w, c, d] := by
      have h := h9_inj.comp (by decide : Function.Injective (![0, 1, 2, 3, 4, 5, 7, 8] : Fin 8 → Fin 9))
      convert h using 1; ext k; fin_cases k <;> rfl
    exact eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 4, 1, 6] (by decide)
      ![u, v, a1, a2, a3, w, c, d] hf (fun i j hij => by
        rw [fin8_p_bv_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp [huv, hv1, h12, h23, h3w, hvc, hcd,
                hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_c, hno_u_d,
                hno_v_a2, hno_v_a3, hno_v_w, hno_v_d,
                hno_a1_a3, hno_a1_w, hno_a1_c, hno_a1_d,
                hno_a2_w, hno_a2_c, hno_a2_d,
                hno_a3_c, hno_a3_d,
                hno_wc, hno_w_d])
  -- Priority 2: w - c
  by_cases hwc : G.Adj w c
  · have hf : Function.Injective ![u, v, a1, a2, a3, w, c, d] := by
      have h := h9_inj.comp (by decide : Function.Injective (![0, 1, 2, 3, 4, 5, 7, 8] : Fin 8 → Fin 9))
      convert h using 1; ext k; fin_cases k <;> rfl
    exact eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 4, 5, 6] (by decide)
      ![u, v, a1, a2, a3, w, c, d] hf (fun i j hij => by
        rw [fin8_p_path_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp [huv, hv1, h12, h23, h3w, hwc, hcd,
                hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_c, hno_u_d,
                hno_v_a2, hno_v_a3, hno_v_w, hvc, hno_v_d,
                hno_a1_a3, hno_a1_w, hno_a1_c, hno_a1_d,
                hno_a2_w, hno_a2_c, hno_a2_d,
                hno_a3_c, hno_a3_d,
                hno_w_d])
  -- Priority 3: a3 - b
  by_cases ha3b : G.Adj a3 b
  · have hno_vb : ¬ G.Adj v b := fun h => by
      have ht := hconn.dist_triangle (u := v) (v := b) (w := a3)
      have h1 := dist_adj_le_one G h
      have h2 := dist_adj_le_one G ha3b.symm
      omega
    have hf : Function.Injective ![u, v, a1, b, a3, w, c, d] := by
      have h := h9_inj.comp (by decide : Function.Injective (![0, 1, 2, 6, 4, 5, 7, 8] : Fin 8 → Fin 9))
      convert h using 1; ext k; fin_cases k <;> rfl
    exact eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 4, 3, 6] (by decide)
      ![u, v, a1, b, a3, w, c, d] hf (fun i j hij => by
        rw [fin8_p_a3b_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp [huv, hv1, h1b, ha3b.symm, h3w, hbc, hcd,
                hno_u_a1, hno_u_b, hno_u_a3, hno_u_w, hno_u_c, hno_u_d,
                hno_vb, hno_v_a3, hno_v_w, hvc, hno_v_d,
                hno_a1_a3, hno_a1_w, hno_a1_c, hno_a1_d,
                not_adj_symm hno_wb, hno_b_d,
                hno_a3_c, hno_a3_d,
                hwc, hno_w_d])
  -- Priority 4: ¬ v - b
  by_cases hvb : G.Adj v b
  · -- Remaining Bad-A1
    rcases ha1 with rfl; rcases ha2 with rfl; rcases ha3 with rfl; rcases hw with rfl
    exact eight_le_of_bad_a1 G hconn huv huniq hrad T0 b c d
      h9_inj h1b hbc hcd hvc hwc ha3b hno_wb
      hno_v_a2 hno_v_a3 hno_v_w hno_v_d
      hno_a1_a3 hno_a1_w hno_a1_c hno_a1_d
      hno_a2_w hno_a2_b hno_a2_c hno_a2_d
      hno_a3_c hno_a3_d hno_w_d hno_b_d
  · have hf : Function.Injective ![u, v, a1, a2, a3, b, c, d] := by
      have h := h9_inj.comp (by decide : Function.Injective (![0, 1, 2, 3, 4, 6, 7, 8] : Fin 8 → Fin 9))
      convert h using 1; ext k; fin_cases k <;> rfl
    exact eight_le_of_fin8Tree_lt G ![0, 1, 2, 3, 2, 5, 6] (by decide)
      ![u, v, a1, a2, a3, b, c, d] hf (fun i j hij => by
        rw [fin8_p_nvb_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp [huv, hv1, h12, h23, h1b, hbc, hcd,
                hno_u_a1, hno_u_a2, hno_u_a3, hno_u_b, hno_u_c, hno_u_d,
                hno_v_a2, hno_v_a3, hvb, hvc, hno_v_d,
                hno_a1_a3, hno_a1_c, hno_a1_d,
                hno_a2_b, hno_a2_c, hno_a2_d,
                ha3b, hno_a3_c, hno_a3_d,
                hno_b_d])

theorem eight_le_of_arm4_a1 (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : α} (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    (hrad : (radius G).toNat = 4) (T0 : T0Setup G u v) (Q : Arm4 G T0.a2) (hq1 : Q.q1 = T0.a1) :
    8 ≤ largestInducedTreeSize G :=
  eight_le_of_arm4_a1_aux G hconn huv huniq hrad T0 T0.a1 T0.a2 T0.a3 T0.w Q.q2 Q.q3 Q.q4
    rfl rfl rfl rfl
    T0.hv1 T0.h12 T0.h23 T0.h3w
    T0.dv1 T0.dv2 T0.dv3 T0.dvw T0.d13 T0.d1w T0.d2w T0.d21 T0.d23 T0.d2v T0.d2u
    (hq1 ▸ Q.hq12) Q.hq23 Q.hq34
    Q.d02 Q.d03 Q.d04 (hq1 ▸ Q.d13) (hq1 ▸ Q.d14) Q.d24

end ProofGen.Conjecture84
