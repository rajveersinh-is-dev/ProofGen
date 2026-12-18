module

public import ProofGen.Conjecture84.Conjecture84Rad4Ecc4CaseBranchBad
public import Mathlib.Tactic

/-!
# WOWII Conjecture 84, `rad = 4, δ = 1, ecc(v) = 4` — Branch at `a₂` (`q₁ ∉ {a₁, a₃}`)

Formalizes §6 of `findings/rad4_ecc4_complete_proof.md`:
With the base induced path `u - v - a₁ - a₂ - a₃ - w` and a 4-arm `a₂ - z - z₂ - z₃ - z₄`
where `z ∉ {a₁, a₃}`, we prove `8 ≤ largestInducedTreeSize G`.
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

private lemma fin8_cb_path_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 5, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (a b : Fin 8) : (fin8Tree ![0, 1, 2, 3, 4, 5, 6] hp).Adj a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide

private lemma fin8_cb_16_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 1, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (a b : Fin 8) : (fin8Tree ![0, 1, 2, 3, 4, 1, 6] hp).Adj a b ↔
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
       (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 1 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
      ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
       (b = 3 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 1 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
  fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide

private lemma fin8_cb_256_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 2, 5, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (a b : Fin 8) : (fin8Tree ![0, 1, 2, 3, 2, 5, 6] hp).Adj a b ↔
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
       (a = 3 ∧ b = 4) ∨ (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
      ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
       (b = 3 ∧ a = 4) ∨ (b = 2 ∧ a = 5) ∨ (b = 5 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
  fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide

private lemma fin8_cb_156_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 1, 5, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (a b : Fin 8) : (fin8Tree ![0, 1, 2, 3, 1, 5, 6] hp).Adj a b ↔
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
       (a = 3 ∧ b = 4) ∨ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
      ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
       (b = 3 ∧ a = 4) ∨ (b = 1 ∧ a = 5) ∨ (b = 5 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
  fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide

private lemma fin8_cb_36_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 3, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (a b : Fin 8) : (fin8Tree ![0, 1, 2, 3, 4, 3, 6] hp).Adj a b ↔
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
       (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
      ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
       (b = 3 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 3 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
  fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide

private lemma fin8_cb_26_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 2, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (a b : Fin 8) : (fin8Tree ![0, 1, 2, 3, 4, 2, 6] hp).Adj a b ↔
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
       (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 7)) ∨
      ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
       (b = 3 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 2 ∧ a = 6) ∨ (b = 6 ∧ a = 7)) := by
  fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide

private lemma fin8_cb_53_adj (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 5, 3] : Fin 7 → Fin 8) i).val ≤ i.val)
    (a b : Fin 8) : (fin8Tree ![0, 1, 2, 3, 4, 5, 3] hp).Adj a b ↔
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
       (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 3 ∧ b = 7)) ∨
      ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨
       (b = 3 ∧ a = 4) ∨ (b = 4 ∧ a = 5) ∨ (b = 5 ∧ a = 6) ∨ (b = 3 ∧ a = 7)) := by
  fin_cases a <;> fin_cases b <;> rw [fin8Tree_adj_iff] <;> decide


set_option maxHeartbeats 4000000 in
/-- Case `q₁ ∉ {a₁, a₃}` (§6, the §7.4 branch): `8 ≤ largestInducedTreeSize G`. -/
theorem eight_le_of_arm4_branch (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : α} (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    (hrad : (radius G).toNat = 4) (T0_in : T0Setup G u v) (Q_in : Arm4 G T0_in.a2)
    (hne1 : Q_in.q1 ≠ T0_in.a1) (hne3 : Q_in.q1 ≠ T0_in.a3) :
    8 ≤ largestInducedTreeSize G := by
  obtain ⟨a1, a2, a3, w, hv1, h12, h23, h3w, dv1, dv2, dv3, dvw, d13, d1w, d2w, d21, d23, d2v, d2u⟩ := T0_in
  obtain ⟨z, z2, z3, z4, hq01, hq12, hq23, hq34, d01, d02, d03, d04, d13q, d14q, d24q⟩ := Q_in
  dsimp only at hne1 hne3 hq01 d01 d02 d03 d04
  let T0 : T0Setup G u v :=
    ⟨a1, a2, a3, w, hv1, h12, h23, h3w, dv1, dv2, dv3, dvw, d13, d1w, d2w, d21, d23, d2v, d2u⟩
  let Q : Arm4 G a2 :=
    ⟨z, z2, z3, z4, hq01, hq12, hq23, hq34, d01, d02, d03, d04, d13q, d14q, d24q⟩
  have hno_symm : ∀ {x y : α}, ¬ G.Adj x y → ¬ G.Adj y x := fun h h' => h h'.symm
  have hno_u : ∀ x, x ≠ v → ¬ G.Adj u x := fun x hx h => hx (huniq x h)
  -- `T₀` distinctness and non-edges:
  have hv_w : v ≠ w := fun h => by have hd := dvw; rw [h, SimpleGraph.dist_self] at hd; omega
  have ha1_a3 : a1 ≠ a3 := fun h => by have hd := d13; rw [h, SimpleGraph.dist_self] at hd; omega
  have hno_v_a2 : ¬ G.Adj v a2 := fun h => by have h1 := dist_adj_le_one G h; omega
  have hno_v_a3 : ¬ G.Adj v a3 := fun h => by have h1 := dist_adj_le_one G h; omega
  have hno_v_w : ¬ G.Adj v w := fun h => by have h1 := dist_adj_le_one G h; omega
  have hno_a1_a3 : ¬ G.Adj a1 a3 := fun h => by have h1 := dist_adj_le_one G h; omega
  have hno_a1_w : ¬ G.Adj a1 w := fun h => by have h1 := dist_adj_le_one G h; omega
  have hno_a2_w : ¬ G.Adj a2 w := fun h => by have h1 := dist_adj_le_one G h; omega
  -- `z3 ≠ u`, `z4 ∉ T₀`, `z3 ∉ T₀`:
  have hz3_ne_u : z3 ≠ u := fun h => by
    have hz2_v : z2 = v := huniq z2 (h ▸ hq23.symm)
    have hz4_v : z4 = v := huniq z4 (h ▸ hq34)
    have hd := d24q; rw [hz2_v, hz4_v, SimpleGraph.dist_self] at hd; omega
  have hz4_not_T0 : z4 ≠ u ∧ z4 ≠ v ∧ z4 ≠ a1 ∧ z4 ≠ a2 ∧ z4 ≠ a3 ∧ z4 ≠ w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · have hd := d2u; rw [← h, d04] at hd; omega
    · have hd := d2v; rw [← h, d04] at hd; omega
    · have hd := d21; rw [← h, d04] at hd; omega
    · have hd := d04; rw [h, SimpleGraph.dist_self] at hd; omega
    · have hd := d23; rw [← h, d04] at hd; omega
    · have hd := d2w; rw [← h, d04] at hd; omega
  have hz3_not_T0 : z3 ≠ u ∧ z3 ≠ v ∧ z3 ≠ a1 ∧ z3 ≠ a2 ∧ z3 ≠ a3 ∧ z3 ≠ w := by
    refine ⟨hz3_ne_u, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · have hd := d2v; rw [← h, d03] at hd; omega
    · have hd := d21; rw [← h, d03] at hd; omega
    · have hd := d03; rw [h, SimpleGraph.dist_self] at hd; omega
    · have hd := d23; rw [← h, d03] at hd; omega
    · have hd := d2w; rw [← h, d03] at hd; omega
  have hz3_ne_z4 : z3 ≠ z4 := hq34.ne
  -- 8 distinct vertices `{u, v, a1, a2, a3, w, z3, z4}`:
  have h6_T0 : Function.Injective ![u, v, a1, a2, a3, w] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals first
      | rfl
      | exact absurd hij hv_w
      | exact absurd hij.symm hv_w
      | exact absurd hij ha1_a3
      | exact absurd hij.symm ha1_a3
      | (exfalso; have hd := congrArg (G.dist a2) hij; (try simp only [SimpleGraph.dist_self] at hd); omega)
  have hz3_not6 : z3 ∉ Set.range ![u, v, a1, a2, a3, w] := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp at hi
    · exact hz3_not_T0.1 hi.symm
    · exact hz3_not_T0.2.1 hi.symm
    · exact hz3_not_T0.2.2.1 hi.symm
    · exact hz3_not_T0.2.2.2.1 hi.symm
    · exact hz3_not_T0.2.2.2.2.1 hi.symm
    · exact hz3_not_T0.2.2.2.2.2 hi.symm
  have h7_T0z3 := inj_snoc h6_T0 hz3_not6
  have hz4_not7 : z4 ∉ Set.range (Fin.snoc ![u, v, a1, a2, a3, w] z3) := by
    rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => simp at hi; exact hz3_ne_z4 hi
    | cast i =>
      simp only [Fin.snoc_castSucc] at hi
      fin_cases i <;> simp at hi
      · exact hz4_not_T0.1 hi.symm
      · exact hz4_not_T0.2.1 hi.symm
      · exact hz4_not_T0.2.2.1 hi.symm
      · exact hz4_not_T0.2.2.2.1 hi.symm
      · exact hz4_not_T0.2.2.2.2.1 hi.symm
      · exact hz4_not_T0.2.2.2.2.2 hi.symm
  have h8_T0z34 : Function.Injective ![u, v, a1, a2, a3, w, z3, z4] := by
    have h := inj_snoc h7_T0z3 hz4_not7
    convert h using 1; ext k; fin_cases k <;> rfl
  -- (Diff) non-edges for `z3, z4` to `T0`:
  have hno_z3_a1 : ¬ G.Adj a1 z3 := fun h => by
    have ht := hconn.dist_triangle (u := a2) (v := a1) (w := z3)
    have hd := dist_adj_le_one G h; omega
  have hno_z3_a2 : ¬ G.Adj a2 z3 := fun h => by
    have hd := dist_adj_le_one G h; omega
  have hno_z3_a3 : ¬ G.Adj a3 z3 := fun h => by
    have ht := hconn.dist_triangle (u := a2) (v := a3) (w := z3)
    have hd := dist_adj_le_one G h; omega
  have hno_z4_v : ¬ G.Adj v z4 := fun h => by
    have ht := hconn.dist_triangle (u := a2) (v := v) (w := z4)
    have hd := dist_adj_le_one G h; omega
  have hno_z4_a1 : ¬ G.Adj a1 z4 := fun h => by
    have ht := hconn.dist_triangle (u := a2) (v := a1) (w := z4)
    have hd := dist_adj_le_one G h; omega
  have hno_z4_a2 : ¬ G.Adj a2 z4 := fun h => by
    have hd := dist_adj_le_one G h; omega
  have hno_z4_a3 : ¬ G.Adj a3 z4 := fun h => by
    have ht := hconn.dist_triangle (u := a2) (v := a3) (w := z4)
    have hd := dist_adj_le_one G h; omega
  have hno_z4_w : ¬ G.Adj w z4 := fun h => by
    have ht := hconn.dist_triangle (u := a2) (v := w) (w := z4)
    have hd := dist_adj_le_one G h; omega
  have hno_u_a1 : ¬ G.Adj u a1 := hno_u _ (fun h => by have hd := d2v; rw [← h] at hd; omega) <;> (try (intro h_; have := h_.symm; contradiction))
  have hno_u_a2 : ¬ G.Adj u a2 := hno_u _ (fun h => by have hd := d2v; rw [h, SimpleGraph.dist_self] at hd; omega)
  have hno_u_a3 : ¬ G.Adj u a3 := hno_u _ (fun h => by have hd := d2v; rw [← h] at hd; omega)
  have hno_u_w : ¬ G.Adj u w := hno_u _ hv_w.symm
  have hno_u_z3 : ¬ G.Adj u z3 := hno_u _ hz3_not_T0.2.1
  have hno_u_z4 : ¬ G.Adj u z4 := hno_u _ hz4_not_T0.2.1
  -- Degenerate `z2 = v` or `z2 = w` (§6.1):
  by_cases hz2v : z2 = v
  · have hv_z3 : G.Adj v z3 := hz2v ▸ hq23
    have hw_z3 : ¬ G.Adj w z3 := fun h => by
      have := hconn.dist_triangle (u := v) (v := z3) (w := w)
      have := dist_adj_le_one G hv_z3; have := dist_adj_le_one G h.symm; have := T0.dvw; omega
    let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 1, 6]
    have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
    refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, a3, w, z3, z4] h8_T0z34 ?_
    intro i j hij
    rw [fin8_cb_16_adj]
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
      simp [huv, hv1, h12, h23, h3w, hv_z3, hq34,
        hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_z3, hno_u_z4,
        hno_v_a2, hno_v_a3, hno_v_w, hno_z4_v,
        hno_a1_a3, hno_a1_w, hno_z3_a1, hno_z4_a1,
        hno_a2_w, hno_z3_a2, hno_z4_a2, hno_z3_a3, hno_z4_a3, hw_z3, hno_z4_w] <;> (try (intro h_; have := h_.symm; contradiction))
  · by_cases hz2w : z2 = w
    · have hw_z3 : G.Adj w z3 := hz2w ▸ hq23
      have hv_z3 : ¬ G.Adj v z3 := fun h => by
        have := hconn.dist_triangle (u := v) (v := z3) (w := w)
        have := dist_adj_le_one G h; have := dist_adj_le_one G hw_z3.symm; have := T0.dvw; omega
      let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
      have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
      refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, a3, w, z3, z4] h8_T0z34 ?_
      intro i j hij
      rw [fin8_cb_path_adj]
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
        simp [huv, hv1, h12, h23, h3w, hw_z3, hq34,
          hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_z3, hno_u_z4,
          hno_v_a2, hno_v_a3, hno_v_w, hv_z3, hno_z4_v,
          hno_a1_a3, hno_a1_w, hno_z3_a1, hno_z4_a1,
          hno_a2_w, hno_z3_a2, hno_z4_a2, hno_z3_a3, hno_z4_a3, hno_z4_w] <;> (try (intro h_; have := h_.symm; contradiction))
    · -- Non-degenerate `z2 ∉ T0`: all 10 vertices `V10` are distinct!
      have hz_not_T0 : z ≠ u ∧ z ≠ v ∧ z ≠ a1 ∧ z ≠ a2 ∧ z ≠ a3 ∧ z ≠ w := by
        refine ⟨?_, ?_, hne1, ?_, hne3, ?_⟩ <;> intro h
        · have hd := d2u; rw [← h, d01] at hd; omega
        · have hd := d2v; rw [← h, d01] at hd; omega
        · have hd := d01; rw [h, SimpleGraph.dist_self] at hd; omega
        · have hd := d2w; rw [← h, d01] at hd; omega
      have hz2_not_T0 : z2 ≠ u ∧ z2 ≠ v ∧ z2 ≠ a1 ∧ z2 ≠ a2 ∧ z2 ≠ a3 ∧ z2 ≠ w := by
        refine ⟨?_, hz2v, ?_, ?_, ?_, hz2w⟩ <;> intro h
        · have hd := d2u; rw [← h, d02] at hd; omega
        · have hd := d21; rw [← h, d02] at hd; omega
        · have hd := d02; rw [h, SimpleGraph.dist_self] at hd; omega
        · have hd := d23; rw [← h, d02] at hd; omega
      have hz_z2 : z ≠ z2 := hq12.ne
      have hz_z3 : z ≠ z3 := fun h => by have hd := d13q; rw [h, SimpleGraph.dist_self] at hd; omega
      have hz_z4 : z ≠ z4 := fun h => by have hd := d14q; rw [h, SimpleGraph.dist_self] at hd; omega
      have hz2_z3 : z2 ≠ z3 := hq23.ne
      have hz2_z4 : z2 ≠ z4 := fun h => by have hd := d24q; rw [h, SimpleGraph.dist_self] at hd; omega
      have hz_not8 : z ∉ Set.range ![u, v, a1, a2, a3, w, z3, z4] := by
        rintro ⟨i, hi⟩; fin_cases i <;> simp at hi
        · exact hz_not_T0.1 hi.symm
        · exact hz_not_T0.2.1 hi.symm
        · exact hz_not_T0.2.2.1 hi.symm
        · exact hz_not_T0.2.2.2.1 hi.symm
        · exact hz_not_T0.2.2.2.2.1 hi.symm
        · exact hz_not_T0.2.2.2.2.2 hi.symm
        · exact hz_z3 hi.symm
        · exact hz_z4 hi.symm
      have h9 := inj_snoc h8_T0z34 hz_not8
      have hz2_not9 : z2 ∉ Set.range (Fin.snoc ![u, v, a1, a2, a3, w, z3, z4] z) := by
        rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => simp at hi; exact hz_z2 hi
        | cast i =>
          simp only [Fin.snoc_castSucc] at hi
          fin_cases i <;> simp at hi
          · exact hz2_not_T0.1 hi.symm
          · exact hz2_not_T0.2.1 hi.symm
          · exact hz2_not_T0.2.2.1 hi.symm
          · exact hz2_not_T0.2.2.2.1 hi.symm
          · exact hz2_not_T0.2.2.2.2.1 hi.symm
          · exact hz2_not_T0.2.2.2.2.2 hi.symm
          · exact hz2_z3 hi.symm
          · exact hz2_z4 hi.symm
      have h10_snoc := inj_snoc h9 hz2_not9
      have h10 : Function.Injective ![u, v, a1, a2, a3, w, z, z2, z3, z4] := by
        have hperm : Function.Injective
            (Fin.snoc (Fin.snoc ![u, v, a1, a2, a3, w, z3, z4] z) z2 ∘
              (![0, 1, 2, 3, 4, 5, 8, 9, 6, 7] : Fin 10 → Fin 10)) :=
          h10_snoc.comp (by decide)
        convert hperm using 1; ext k; fin_cases k <;> rfl
      -- Arm non-edges:
      have hno_a2_z2 : ¬ G.Adj a2 z2 := fun h => by have := dist_adj_le_one G h; have := d02; omega
      have hno_z_z3 : ¬ G.Adj z z3 := fun h => by have := dist_adj_le_one G h; have := d13q; omega
      have hno_z_z4 : ¬ G.Adj z z4 := fun h => by have := dist_adj_le_one G h; have := d14q; omega
      have hno_z2_z4 : ¬ G.Adj z2 z4 := fun h => by have := dist_adj_le_one G h; have := d24q; omega
      have hno_u_z : ¬ G.Adj u z := hno_u _ hz_not_T0.2.1
      have hno_u_z2 : ¬ G.Adj u z2 := hno_u _ hz2v
      -- Forbidden combinations (6.1):
      have forb_1_6 : ¬ (G.Adj v z ∧ G.Adj a3 z) := by
        rintro ⟨h1, h6⟩
        have t1 := hconn.dist_triangle (u := v) (v := z) (w := w)
        have t2 := hconn.dist_triangle (u := z) (v := a3) (w := w)
        have d1 := dist_adj_le_one G h1; have d2 := dist_adj_le_one G h6.symm
        have d3 := dist_adj_le_one G h3w; have := T0.dvw; omega
      have forb_2_7 : ¬ (G.Adj v z2 ∧ G.Adj a3 z2) := by
        rintro ⟨h2, h7⟩
        have t1 := hconn.dist_triangle (u := v) (v := z2) (w := w)
        have t2 := hconn.dist_triangle (u := z2) (v := a3) (w := w)
        have d1 := dist_adj_le_one G h2; have d2 := dist_adj_le_one G h7.symm
        have d3 := dist_adj_le_one G h3w; have := T0.dvw; omega
      have forb_1_8 : ¬ (G.Adj v z ∧ G.Adj w z) := by
        rintro ⟨h1, h8⟩
        have t1 := hconn.dist_triangle (u := v) (v := z) (w := w)
        have d1 := dist_adj_le_one G h1; have d2 := dist_adj_le_one G h8.symm
        have := T0.dvw; omega
      have forb_2_9 : ¬ (G.Adj v z2 ∧ G.Adj w z2) := by
        rintro ⟨h2, h9⟩
        have t1 := hconn.dist_triangle (u := v) (v := z2) (w := w)
        have d1 := dist_adj_le_one G h2; have d2 := dist_adj_le_one G h9.symm
        have := T0.dvw; omega
      have forb_3_10 : ¬ (G.Adj v z3 ∧ G.Adj w z3) := by
        rintro ⟨h3, h10'⟩
        have t1 := hconn.dist_triangle (u := v) (v := z3) (w := w)
        have d1 := dist_adj_le_one G h3; have d2 := dist_adj_le_one G h10'.symm
        have := T0.dvw; omega
      have forb_4_8 : ¬ (G.Adj a1 z ∧ G.Adj w z) := by
        rintro ⟨h4, h8⟩
        have t1 := hconn.dist_triangle (u := v) (v := a1) (w := w)
        have t2 := hconn.dist_triangle (u := a1) (v := z) (w := w)
        have d0 := dist_adj_le_one G hv1; have d1 := dist_adj_le_one G h4
        have d2 := dist_adj_le_one G h8.symm; have := T0.dvw; omega
      have forb_5_9 : ¬ (G.Adj a1 z2 ∧ G.Adj w z2) := by
        rintro ⟨h5, h9⟩
        have t1 := hconn.dist_triangle (u := v) (v := a1) (w := w)
        have t2 := hconn.dist_triangle (u := a1) (v := z2) (w := w)
        have d0 := dist_adj_le_one G hv1; have d1 := dist_adj_le_one G h5
        have d2 := dist_adj_le_one G h9.symm; have := T0.dvw; omega
      have forb_1_9 : ¬ (G.Adj v z ∧ G.Adj w z2) := by
        rintro ⟨h1, h9⟩
        have t1 := hconn.dist_triangle (u := v) (v := z) (w := w)
        have t2 := hconn.dist_triangle (u := z) (v := z2) (w := w)
        have d1 := dist_adj_le_one G h1; have d2 := dist_adj_le_one G hq12
        have d3 := dist_adj_le_one G h9.symm; have := T0.dvw; omega
      have forb_2_8 : ¬ (G.Adj v z2 ∧ G.Adj w z) := by
        rintro ⟨h2, h8⟩
        have t1 := hconn.dist_triangle (u := v) (v := z2) (w := w)
        have t2 := hconn.dist_triangle (u := z2) (v := z) (w := w)
        have d1 := dist_adj_le_one G h2; have d2 := dist_adj_le_one G hq12.symm
        have d3 := dist_adj_le_one G h8.symm; have := T0.dvw; omega
      have forb_2_10 : ¬ (G.Adj v z2 ∧ G.Adj w z3) := by
        rintro ⟨h2, h10'⟩
        have t1 := hconn.dist_triangle (u := v) (v := z2) (w := w)
        have t2 := hconn.dist_triangle (u := z2) (v := z3) (w := w)
        have d1 := dist_adj_le_one G h2; have d2 := dist_adj_le_one G hq23
        have d3 := dist_adj_le_one G h10'.symm; have := T0.dvw; omega
      -- Case split on `e3 = G.Adj v z3`:
      by_cases he3 : G.Adj v z3
      · have hne10 : ¬ G.Adj w z3 := fun h => forb_3_10 ⟨he3, h⟩
        let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 1, 6]
        have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
        refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, a3, w, z3, z4] h8_T0z34 ?_
        intro i j hij
        rw [fin8_cb_16_adj]
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
          simp [huv, hv1, h12, h23, h3w, he3, hq34,
            hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_z3, hno_u_z4,
            hno_v_a2, hno_v_a3, hno_v_w, hno_z4_v,
            hno_a1_a3, hno_a1_w, hno_z3_a1, hno_z4_a1,
            hno_a2_w, hno_z3_a2, hno_z4_a2, hno_z3_a3, hno_z4_a3, hne10, hno_z4_w] <;> (try (intro h_; have := h_.symm; contradiction))
      · -- Now `¬ G.Adj v z3` (`e3 = 0`).
        by_cases he2 : G.Adj v z2
        · have hne7 : ¬ G.Adj a3 z2 := fun h => forb_2_7 ⟨he2, h⟩
          have hne8 : ¬ G.Adj w z := fun h => forb_2_8 ⟨he2, h⟩
          have hne9 : ¬ G.Adj w z2 := fun h => forb_2_9 ⟨he2, h⟩
          have hne10 : ¬ G.Adj w z3 := fun h => forb_2_10 ⟨he2, h⟩
          by_cases he5 : G.Adj a1 z2
          · by_cases he1 : G.Adj v z
            · -- Bad2 (`¬ e4`) or Bad3 (`e4`):
              have hne6 : ¬ G.Adj a3 z := fun h => forb_1_6 ⟨he1, h⟩
              have hPz : IsInducedP7 G ![w, a3, a2, z, z2, z3, z4] := by
                refine ⟨fun i j hij => ?_, fun i j => ?_⟩
                · have hsub : ![w, a3, a2, z, z2, z3, z4] = fun k => ![u, v, a1, a2, a3, w, z, z2, z3, z4] (![5, 4, 3, 6, 7, 8, 9] k) := by
                    ext k; fin_cases k <;> rfl
                  rw [hsub] at hij
                  have := h10 hij
                  fin_cases i <;> fin_cases j <;> simp at this ⊢
                · fin_cases i <;> fin_cases j <;>
                    simp [h3w, h3w.symm, h23, h23.symm, hq01, hq01.symm,
                      hq12, hq12.symm, hq23, hq23.symm, hq34, hq34.symm,
                      hno_a2_w, hno_symm hno_a2_w, hne8, hno_symm hne8, hne9, hno_symm hne9, hne10, hno_symm hne10,
                      hno_z3_a2, hno_symm hno_z3_a2, hno_z4_w, hno_symm hno_z4_w,
                      hne6, hno_symm hne6, hne7, hno_symm hne7, hno_z3_a3, hno_symm hno_z3_a3,
                      hno_z4_a3, hno_symm hno_z4_a3, hno_a2_z2, hno_symm hno_a2_z2,
                      hno_z4_a2, hno_symm hno_z4_a2, hno_z_z3, hno_symm hno_z_z3,
                      hno_z_z4, hno_symm hno_z_z4, hno_z2_z4, hno_symm hno_z2_z4,
                      G.loopless.irrefl] <;> (try (intro h_; have := h_.symm; contradiction))
              have hdz_v1 : G.dist z v ≤ 1 := dist_adj_le_one G he1.symm
              have hdz_v : G.dist z v ≤ 2 := by omega
              have hdz_a1 : G.dist z a1 ≤ 2 := by
                have h_t := hconn.dist_triangle (u := z) (v := v) (w := a1)
                have h_d := dist_adj_le_one G hv1; omega
              have hdz_a1_1 : G.Adj a1 z → G.dist z a1 = 1 := fun h => by
                have := dist_adj_le_one G h.symm
                have hne : z ≠ a1 := hne1
                have hpos : 1 ≤ G.dist z a1 := by
                  by_contra h0; have : G.dist z a1 = 0 := by omega
                  obtain ⟨q0, _, hq0⟩ := hconn.exists_path_of_dist z a1
                  have hq0' : q0.length = 0 := hq0.trans this
                  cases q0 with | nil => exact hne rfl | cons _ _ => simp at hq0'
                omega
              have hdz_v_1 : G.Adj v z → G.dist z v = 1 := fun h => by
                have := dist_adj_le_one G h.symm
                have hne : z ≠ v := hz_not_T0.2.1
                have hpos : 1 ≤ G.dist z v := by
                  by_contra h0; have : G.dist z v = 0 := by omega
                  obtain ⟨q0, _, hq0⟩ := hconn.exists_path_of_dist z v
                  have hq0' : q0.length = 0 := hq0.trans this
                  cases q0 with | nil => exact hne rfl | cons _ _ => simp at hq0'
                omega
              by_cases he4 : G.Adj a1 z
              · exact eight_le_of_bad_z G hconn huv huniq hrad T0 z z2 z3 z4 h10 hPz
                  hno_v_a2 hno_v_a3 hno_v_w he3 hno_z4_v hno_a1_a3 hno_a1_w hno_z3_a1 hno_z4_a1
                  (Or.inr (Or.inr ⟨he1, he2, he4, he5⟩)) hdz_a1 hdz_v hdz_a1_1 hdz_v_1
              · exact eight_le_of_bad_z G hconn huv huniq hrad T0 z z2 z3 z4 h10 hPz
                  hno_v_a2 hno_v_a3 hno_v_w he3 hno_z4_v hno_a1_a3 hno_a1_w hno_z3_a1 hno_z4_a1
                  (Or.inr (Or.inl ⟨he1, he2, he5, he4⟩)) hdz_a1 hdz_v hdz_a1_1 hdz_v_1
            · -- `he2 = 1, he5 = 1, he1 = 0`: split on `he6 = G.Adj a3 z`
              by_cases he6 : G.Adj a3 z
              · -- `![u, v, z2, z3, z4, z, a3, w]` with `![0, 1, 2, 3, 2, 5, 6]`
                let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 2, 5, 6]
                have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                let idx : Fin 8 → Fin 10 := ![0, 1, 7, 8, 9, 6, 4, 5]
                have hf : Function.Injective ![u, v, z2, z3, z4, z, a3, w] := by
                  have h := h10.comp (by decide : Function.Injective idx)
                  convert h using 1; ext k; fin_cases k <;> rfl
                refine eight_le_of_fin8Tree_lt G p hp ![u, v, z2, z3, z4, z, a3, w] hf ?_
                intro i j hij
                rw [fin8_cb_256_adj]
                fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                  simp [huv, he2, hq23, hq34, hq12.symm, he6.symm, h3w,
                    hno_u_z2, hno_u_z3, hno_u_z4, hno_u_z, hno_u_a3, hno_u_w,
                    he3, hno_z4_v, he1, hno_v_a3, hno_v_w,
                    hno_z2_z4, hno_symm hne7, hne9,
                    hno_symm hno_z_z3, hno_z3_a3, hno_symm hne10,
                    hno_symm hno_z_z4, hno_z4_a3, hno_z4_w, hno_symm hne8] <;> (try (intro h_; have := h_.symm; contradiction))
              · -- `![u, v, z2, z3, z4, z, a2, a3]` with `![0, 1, 2, 3, 2, 5, 6]`
                let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 2, 5, 6]
                have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                let idx : Fin 8 → Fin 10 := ![0, 1, 7, 8, 9, 6, 3, 4]
                have hf : Function.Injective ![u, v, z2, z3, z4, z, a2, a3] := by
                  have h := h10.comp (by decide : Function.Injective idx)
                  convert h using 1; ext k; fin_cases k <;> rfl
                refine eight_le_of_fin8Tree_lt G p hp ![u, v, z2, z3, z4, z, a2, a3] hf ?_
                intro i j hij
                rw [fin8_cb_256_adj]
                fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                  simp [huv, he2, hq23, hq34, hq12.symm, hq01.symm, h23,
                    hno_u_z2, hno_u_z3, hno_u_z4, hno_u_z, hno_u_a2, hno_u_a3,
                    he3, hno_z4_v, he1, hno_v_a2, hno_v_a3,
                    hno_z2_z4, hno_symm hno_a2_z2, hno_symm hne7,
                    hno_symm hno_z_z3, hno_z3_a2, hno_z3_a3,
                    hno_symm hno_z_z4, hno_z4_a2, hno_z4_a3, hno_symm he6] <;> (try (intro h_; have := h_.symm; contradiction))
          · -- `he2 = 1, he5 = 0`: `![u, v, z2, z3, z4, a1, a2, a3]` with `![0, 1, 2, 3, 1, 5, 6]`
            let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 1, 5, 6]
            have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
            let idx : Fin 8 → Fin 10 := ![0, 1, 7, 8, 9, 2, 3, 4]
            have hf : Function.Injective ![u, v, z2, z3, z4, a1, a2, a3] := by
              have h := h10.comp (by decide : Function.Injective idx)
              convert h using 1; ext k; fin_cases k <;> rfl
            refine eight_le_of_fin8Tree_lt G p hp ![u, v, z2, z3, z4, a1, a2, a3] hf ?_
            intro i j hij
            rw [fin8_cb_156_adj]
            fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
              simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
              simp [huv, he2, hq23, hq34, hv1, h12, h23,
                hno_u_z2, hno_u_z3, hno_u_z4, hno_u_a1, hno_u_a2, hno_u_a3,
                he3, hno_z4_v, hno_v_a2, hno_v_a3,
                hno_z2_z4, hno_symm he5, hno_symm hno_a2_z2, hno_symm hne7,
                hno_z3_a1, hno_z3_a2, hno_z3_a3,
                hno_z4_a1, hno_z4_a2, hno_z4_a3, hno_a1_a3] <;> (try (intro h_; have := h_.symm; contradiction))
        · -- `he3 = 0, he2 = 0`:
          by_cases he5 : G.Adj a1 z2
          · have hne9 : ¬ G.Adj w z2 := fun h => forb_5_9 ⟨he5, h⟩
            by_cases he10 : G.Adj w z3
            · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
              have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
              refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, a3, w, z3, z4] h8_T0z34 ?_
              intro i j hij
              rw [fin8_cb_path_adj]
              fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                simp [huv, hv1, h12, h23, h3w, he10, hq34,
                  hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_z3, hno_u_z4,
                  hno_v_a2, hno_v_a3, hno_v_w, he3, hno_z4_v,
                  hno_a1_a3, hno_a1_w, hno_z3_a1, hno_z4_a1,
                  hno_a2_w, hno_z3_a2, hno_z4_a2, hno_z3_a3, hno_z4_a3, hno_z4_w] <;> (try (intro h_; have := h_.symm; contradiction))
            · by_cases he7 : G.Adj a3 z2
              · -- `![u, v, a1, z2, z3, z4, a3, w]` with `![0, 1, 2, 3, 4, 3, 6]`
                let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 3, 6]
                have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                let idx : Fin 8 → Fin 10 := ![0, 1, 2, 7, 8, 9, 4, 5]
                have hf : Function.Injective ![u, v, a1, z2, z3, z4, a3, w] := by
                  have h := h10.comp (by decide : Function.Injective idx)
                  convert h using 1; ext k; fin_cases k <;> rfl
                refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, z2, z3, z4, a3, w] hf ?_
                intro i j hij
                rw [fin8_cb_36_adj]
                fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                  simp [huv, hv1, he5, hq23, hq34, he7.symm, h3w,
                    hno_u_a1, hno_u_z2, hno_u_z3, hno_u_z4, hno_u_a3, hno_u_w,
                    he2, he3, hno_z4_v, hno_v_a3, hno_v_w,
                    hno_z3_a1, hno_z4_a1, hno_a1_a3, hno_a1_w,
                    hno_z2_z4, hne9, hno_z3_a3, he10, hno_z4_a3, hno_z4_w] <;> (try (intro h_; have := h_.symm; contradiction))
              · -- `![u, v, a1, a2, a3, z2, z3, z4]`? No, `T0 \ {w} ∪ {z2, z3, z4}`: `![u, v, a1, a2, a3, z2, z3, z4]` with `![0, 1, 2, 3, 2, 5, 6]`
                let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 2, 5, 6]
                have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                let idx : Fin 8 → Fin 10 := ![0, 1, 2, 3, 4, 7, 8, 9]
                have hf : Function.Injective ![u, v, a1, a2, a3, z2, z3, z4] := by
                  have h := h10.comp (by decide : Function.Injective idx)
                  convert h using 1; ext k; fin_cases k <;> rfl
                refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, a3, z2, z3, z4] hf ?_
                intro i j hij
                rw [fin8_cb_256_adj]
                fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                  simp [huv, hv1, h12, h23, he5, hq23, hq34,
                    hno_u_a1, hno_u_a2, hno_u_a3, hno_u_z2, hno_u_z3, hno_u_z4,
                    hno_v_a2, hno_v_a3, he2, he3, hno_z4_v,
                    hno_a1_a3, hno_z3_a1, hno_z4_a1,
                    hno_a2_z2, hno_z3_a2, hno_z4_a2, he7, hno_z3_a3, hno_z4_a3, hno_z2_z4] <;> (try (intro h_; have := h_.symm; contradiction))
          · -- `he3 = 0, he2 = 0, he5 = 0`:
            by_cases he1 : G.Adj v z
            · have hne6 : ¬ G.Adj a3 z := fun h => forb_1_6 ⟨he1, h⟩
              have hne8 : ¬ G.Adj w z := fun h => forb_1_8 ⟨he1, h⟩
              have hne9 : ¬ G.Adj w z2 := fun h => forb_1_9 ⟨he1, h⟩
              by_cases he10 : G.Adj w z3
              · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
                have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, a3, w, z3, z4] h8_T0z34 ?_
                intro i j hij
                rw [fin8_cb_path_adj]
                fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                  simp [huv, hv1, h12, h23, h3w, he10, hq34,
                    hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_z3, hno_u_z4,
                    hno_v_a2, hno_v_a3, hno_v_w, he3, hno_z4_v,
                    hno_a1_a3, hno_a1_w, hno_z3_a1, hno_z4_a1,
                    hno_a2_w, hno_z3_a2, hno_z4_a2, hno_z3_a3, hno_z4_a3, hno_z4_w] <;> (try (intro h_; have := h_.symm; contradiction))
              · by_cases he7 : G.Adj a3 z2
                · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
                  have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                  let idx : Fin 8 → Fin 10 := ![0, 1, 2, 3, 4, 7, 8, 9]
                  have hf : Function.Injective ![u, v, a1, a2, a3, z2, z3, z4] := by
                    have h := h10.comp (by decide : Function.Injective idx)
                    convert h using 1; ext k; fin_cases k <;> rfl
                  refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, a3, z2, z3, z4] hf ?_
                  intro i j hij
                  rw [fin8_cb_path_adj]
                  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                    simp [huv, hv1, h12, h23, he7, hq23, hq34,
                      hno_u_a1, hno_u_a2, hno_u_a3, hno_u_z2, hno_u_z3, hno_u_z4,
                      hno_v_a2, hno_v_a3, he2, he3, hno_z4_v,
                      hno_a1_a3, he5, hno_z3_a1, hno_z4_a1,
                      hno_a2_z2, hno_z3_a2, hno_z4_a2, hno_z3_a3, hno_z4_a3, hno_z2_z4] <;> (try (intro h_; have := h_.symm; contradiction))
                · -- `![u, v, z, z2, z3, z4, a2, a3]` with `![0, 1, 2, 3, 4, 2, 6]`
                  let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 2, 6]
                  have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                  let idx : Fin 8 → Fin 10 := ![0, 1, 6, 7, 8, 9, 3, 4]
                  have hf : Function.Injective ![u, v, z, z2, z3, z4, a2, a3] := by
                    have h := h10.comp (by decide : Function.Injective idx)
                    convert h using 1; ext k; fin_cases k <;> rfl
                  refine eight_le_of_fin8Tree_lt G p hp ![u, v, z, z2, z3, z4, a2, a3] hf ?_
                  intro i j hij
                  rw [fin8_cb_26_adj]
                  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                    simp [huv, he1, hq12, hq23, hq34, hq01.symm, h23,
                      hno_u_z, hno_u_z2, hno_u_z3, hno_u_z4, hno_u_a2, hno_u_a3,
                      he2, he3, hno_z4_v, hno_v_a2, hno_v_a3,
                      hno_z_z3, hno_z_z4, hno_symm hne6,
                      hno_z2_z4, hno_symm hno_a2_z2, hno_symm he7,
                      hno_z3_a2, hno_z3_a3, hno_z4_a2, hno_z4_a3] <;> (try (intro h_; have := h_.symm; contradiction))
            · -- `he3 = 0, he2 = 0, he5 = 0, he1 = 0`:
              by_cases he4 : G.Adj a1 z
              · have hne8 : ¬ G.Adj w z := fun h => forb_4_8 ⟨he4, h⟩
                by_cases he10 : G.Adj w z3
                · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
                  have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                  refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, a3, w, z3, z4] h8_T0z34 ?_
                  intro i j hij
                  rw [fin8_cb_path_adj]
                  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                    simp [huv, hv1, h12, h23, h3w, he10, hq34,
                      hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_z3, hno_u_z4,
                      hno_v_a2, hno_v_a3, hno_v_w, he3, hno_z4_v,
                      hno_a1_a3, hno_a1_w, hno_z3_a1, hno_z4_a1,
                      hno_a2_w, hno_z3_a2, hno_z4_a2, hno_z3_a3, hno_z4_a3, hno_z4_w] <;> (try (intro h_; have := h_.symm; contradiction))
                · by_cases he7 : G.Adj a3 z2
                  · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
                    have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                    let idx : Fin 8 → Fin 10 := ![0, 1, 2, 3, 4, 7, 8, 9]
                    have hf : Function.Injective ![u, v, a1, a2, a3, z2, z3, z4] := by
                      have h := h10.comp (by decide : Function.Injective idx)
                      convert h using 1; ext k; fin_cases k <;> rfl
                    refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, a3, z2, z3, z4] hf ?_
                    intro i j hij
                    rw [fin8_cb_path_adj]
                    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                      simp [huv, hv1, h12, h23, he7, hq23, hq34,
                        hno_u_a1, hno_u_a2, hno_u_a3, hno_u_z2, hno_u_z3, hno_u_z4,
                        hno_v_a2, hno_v_a3, he2, he3, hno_z4_v,
                        hno_a1_a3, he5, hno_z3_a1, hno_z4_a1,
                        hno_a2_z2, hno_z3_a2, hno_z4_a2, hno_z3_a3, hno_z4_a3, hno_z2_z4] <;> (try (intro h_; have := h_.symm; contradiction))
                  · by_cases he9 : G.Adj w z2
                    · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
                      have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                      let idx : Fin 8 → Fin 10 := ![0, 1, 2, 3, 4, 5, 7, 8]
                      have hf : Function.Injective ![u, v, a1, a2, a3, w, z2, z3] := by
                        have h := h10.comp (by decide : Function.Injective idx)
                        convert h using 1; ext k; fin_cases k <;> rfl
                      refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, a3, w, z2, z3] hf ?_
                      intro i j hij
                      rw [fin8_cb_path_adj]
                      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                        simp [huv, hv1, h12, h23, h3w, he9, hq23,
                          hno_u_a1, hno_u_a2, hno_u_a3, hno_u_w, hno_u_z2, hno_u_z3,
                          hno_v_a2, hno_v_a3, hno_v_w, he2, he3,
                          hno_a1_a3, hno_a1_w, he5, hno_z3_a1,
                          hno_a2_w, hno_a2_z2, hno_z3_a2, he7, hno_z3_a3, he10] <;> (try (intro h_; have := h_.symm; contradiction))
                    · by_cases he6 : G.Adj a3 z
                      · let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 3]
                        have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                        let idx : Fin 8 → Fin 10 := ![0, 1, 2, 6, 7, 8, 9, 4]
                        have hf : Function.Injective ![u, v, a1, z, z2, z3, z4, a3] := by
                          have h := h10.comp (by decide : Function.Injective idx)
                          convert h using 1; ext k; fin_cases k <;> rfl
                        refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, z, z2, z3, z4, a3] hf ?_
                        intro i j hij
                        rw [fin8_cb_53_adj]
                        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                          simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                          simp [huv, hv1, he4, hq12, hq23, hq34, he6.symm,
                            hno_u_a1, hno_u_z, hno_u_z2, hno_u_z3, hno_u_z4, hno_u_a3,
                            he1, he2, he3, hno_z4_v, hno_v_a3,
                            he5, hno_z3_a1, hno_z4_a1, hno_a1_a3,
                            hno_z_z3, hno_z_z4, hno_z2_z4, hno_symm he7, hno_z3_a3, hno_z4_a3] <;> (try (intro h_; have := h_.symm; contradiction))
                      · -- Bad1 (`he4` only):
                        have hPz : IsInducedP7 G ![w, a3, a2, z, z2, z3, z4] := by
                          refine ⟨fun i j hij => ?_, fun i j => ?_⟩
                          · have hsub : ![w, a3, a2, z, z2, z3, z4] = fun k => ![u, v, a1, a2, a3, w, z, z2, z3, z4] (![5, 4, 3, 6, 7, 8, 9] k) := by
                              ext k; fin_cases k <;> rfl
                            rw [hsub] at hij
                            have := h10 hij
                            fin_cases i <;> fin_cases j <;> simp at this ⊢
                          · fin_cases i <;> fin_cases j <;>
                              simp [h3w, h3w.symm, h23, h23.symm, hq01, hq01.symm,
                                hq12, hq12.symm, hq23, hq23.symm, hq34, hq34.symm,
                                hno_a2_w, hno_symm hno_a2_w, hne8, hno_symm hne8, he9, hno_symm he9, he10, hno_symm he10,
                                hno_z3_a2, hno_symm hno_z3_a2, hno_z4_w, hno_symm hno_z4_w,
                                he6, hno_symm he6, he7, hno_symm he7, hno_z3_a3, hno_symm hno_z3_a3,
                                hno_z4_a3, hno_symm hno_z4_a3, hno_a2_z2, hno_symm hno_a2_z2,
                                hno_z4_a2, hno_symm hno_z4_a2, hno_z_z3, hno_symm hno_z_z3,
                                hno_z_z4, hno_symm hno_z_z4, hno_z2_z4, hno_symm hno_z2_z4,
                                G.loopless.irrefl] <;> (try (intro h_; have := h_.symm; contradiction))
                        have hdz_a1_1le : G.dist z a1 ≤ 1 := dist_adj_le_one G he4.symm
                        have hdz_a1 : G.dist z a1 ≤ 2 := by omega
                        have hdz_v : G.dist z v ≤ 2 := by
                          have h_t := hconn.dist_triangle (u := z) (v := a1) (w := v)
                          have h_d := dist_adj_le_one G hv1.symm; omega
                        have hdz_a1_1 : G.Adj a1 z → G.dist z a1 = 1 := fun h => by
                          have := dist_adj_le_one G h.symm
                          have hne : z ≠ a1 := hne1
                          have hpos : 1 ≤ G.dist z a1 := by
                            by_contra h0; have : G.dist z a1 = 0 := by omega
                            obtain ⟨q0, _, hq0⟩ := hconn.exists_path_of_dist z a1
                            have hq0' : q0.length = 0 := hq0.trans this
                            cases q0 with | nil => exact hne rfl | cons _ _ => simp at hq0'
                          omega
                        have hdz_v_1 : G.Adj v z → G.dist z v = 1 := fun h => by
                          have := dist_adj_le_one G h.symm
                          have hne : z ≠ v := hz_not_T0.2.1
                          have hpos : 1 ≤ G.dist z v := by
                            by_contra h0; have : G.dist z v = 0 := by omega
                            obtain ⟨q0, _, hq0⟩ := hconn.exists_path_of_dist z v
                            have hq0' : q0.length = 0 := hq0.trans this
                            cases q0 with | nil => exact hne rfl | cons _ _ => simp at hq0'
                          omega
                        exact eight_le_of_bad_z G hconn huv huniq hrad T0 z z2 z3 z4 h10 hPz
                          hno_v_a2 hno_v_a3 hno_v_w he3 hno_z4_v hno_a1_a3 hno_a1_w hno_z3_a1 hno_z4_a1
                          (Or.inl ⟨he4, he1, he2, he5⟩) hdz_a1 hdz_v hdz_a1_1 hdz_v_1
              · -- `R` itself (`he1 = he2 = he3 = he4 = he5 = 0`):
                let p : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6]
                have hp : ∀ i : Fin 7, (p i).val ≤ i.val := by decide
                let idx : Fin 8 → Fin 10 := ![0, 1, 2, 3, 6, 7, 8, 9]
                have hf : Function.Injective ![u, v, a1, a2, z, z2, z3, z4] := by
                  have h := h10.comp (by decide : Function.Injective idx)
                  convert h using 1; ext k; fin_cases k <;> rfl
                refine eight_le_of_fin8Tree_lt G p hp ![u, v, a1, a2, z, z2, z3, z4] hf ?_
                intro i j hij
                rw [fin8_cb_path_adj]
                fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
                  simp [huv, hv1, h12, hq01, hq12, hq23, hq34,
                    hno_u_a1, hno_u_a2, hno_u_z, hno_u_z2, hno_u_z3, hno_u_z4,
                    hno_v_a2, he1, he2, he3, hno_z4_v,
                    he4, he5, hno_z3_a1, hno_z4_a1,
                    hno_a2_z2, hno_z3_a2, hno_z4_a2, hno_z_z3, hno_z_z4, hno_z2_z4] <;> (try (intro h_; have := h_.symm; contradiction))

end ProofGen.Conjecture84
