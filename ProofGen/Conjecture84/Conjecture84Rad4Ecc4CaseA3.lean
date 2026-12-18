module

public import ProofGen.Conjecture84.Conjecture84Rad4Ecc4Core
public import Mathlib.Tactic

/-!
# WOWII Conjecture 84, `rad = 4, δ = 1, ecc(v) = 4` — Case `q₁ = a₃` (Case A3)

Formalizes §4 of `findings/rad4_ecc4_complete_proof.md`: with the base induced path
`u - v - a₁ - a₂ - a₃ - w` and a 4-arm `a₂ - a₃ - b - c - d` from `a₂`, an induced tree
on 8 vertices exists.  Every witness is transferred to `G` via `eight_le_of_fin8Tree`.

Priority order (§4): if `v - c` is an edge use `T₀ ∪ {c,d}` via `v`; else if `w - c`
is an edge use the same set via `w`; else if `a₁ - b` is an edge use
`{u,v,a₁,a₃,w,b,c,d}`; otherwise the induced path `u-v-a₁-a₂-a₃-b-c-d`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.style.header false
set_option maxHeartbeats 4000000

@[expose] public section

namespace ProofGen.Conjecture84

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Adjacency in the path parent array `![0,1,2,3,4,5,6]` on `Fin 8`. -/
lemma fin8Tree_path_adj_iff
    (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 5, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) :
    (fin8Tree ![0, 1, 2, 3, 4, 5, 6] hp).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  fin_cases i <;> fin_cases j <;> rw [fin8Tree_adj_iff] <;> decide

/-- Adjacency in the branch parent array `![0,1,2,3,4,1,6]` on `Fin 8`:
the path `0-1-2-3-4-5`, the extra edge `1-6`, and the edge `6-7`. -/
lemma fin8Tree_branch16_adj_iff
    (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 1, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) :
    (fin8Tree ![0, 1, 2, 3, 4, 1, 6] hp).Adj i j ↔
      (((i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
        ¬((i.val = 5 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 5))) ∨
        (i.val = 1 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 1)) := by
  fin_cases i <;> fin_cases j <;> rw [fin8Tree_adj_iff] <;> decide

/-- Adjacency in the branch parent array `![0,1,2,3,4,3,6]` on `Fin 8`:
the path `0-1-2-3-4-5`, the extra edge `3-6`, and the edge `6-7`. -/
lemma fin8Tree_branch36_adj_iff
    (hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 3, 6] : Fin 7 → Fin 8) i).val ≤ i.val)
    (i j : Fin 8) :
    (fin8Tree ![0, 1, 2, 3, 4, 3, 6] hp).Adj i j ↔
      (((i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
        ¬((i.val = 5 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 5))) ∨
        (i.val = 3 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 3)) := by
  fin_cases i <;> fin_cases j <;> rw [fin8Tree_adj_iff] <;> decide

/-- Case `q₁ = a₃` (§4): the arm from `a₂` begins `a₂ - a₃ - b - c - d`, and
`8 ≤ largestInducedTreeSize G`. -/
theorem eight_le_of_arm4_a3 (G : SimpleGraph α) [Nonempty α] (hconn : G.Connected)
    {u v : α} (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    (T0 : T0Setup G u v) (Q : Arm4 G T0.a2) (hq1 : Q.q1 = T0.a3) :
    8 ≤ largestInducedTreeSize G := by
  obtain ⟨a1, a2, a3, w, hv1, h12, h23, h3w, dv1, dv2, dv3, dvw, hd13, hd1w, hd2w,
    hd21, hd23, hd2v, hd2u⟩ := T0
  obtain ⟨q1, q2, q3, q4, hq01, hq12, hq23, hq34, hqd01, hqd02, hqd03, hqd04,
    hqd13, hqd14, hqd24⟩ := Q
  dsimp only at hq1 hq01 hqd01 hqd02 hqd03 hqd04
  rw [hq1] at hq01 hq12 hqd01 hqd13 hqd14
  -- Distances from `a₂` (§1, (1.1), and the arm distances).
  have da2_a2 : G.dist a2 a2 = 0 := by simp
  have da2_a1 : G.dist a2 a1 = 1 := hd21
  have da2_a3 : G.dist a2 a3 = 1 := hd23
  have da2_v : G.dist a2 v = 2 := hd2v
  have da2_w : G.dist a2 w = 2 := hd2w
  have da2_u : G.dist a2 u = 3 := hd2u
  have da2_q2 : G.dist a2 q2 = 2 := hqd02
  have da2_q3 : G.dist a2 q3 = 3 := hqd03
  have da2_q4 : G.dist a2 q4 = 4 := hqd04
  -- Distinctness from the `a₂`-distance table, plus the collisions in `T₀` and `u ≠ q3`.
  have ne_of_da2 : ∀ {x y : α}, G.dist a2 x ≠ G.dist a2 y → x ≠ y := by
    intro x y hne heq
    exact hne (by rw [heq])
  have hne_vw : v ≠ w := by
    intro h
    subst h
    rw [SimpleGraph.dist_self] at dvw
    omega
  have hne_a1a3 : a1 ≠ a3 := by
    intro h
    subst h
    rw [SimpleGraph.dist_self] at hd13
    omega
  have hne_q3u : q3 ≠ u := by
    intro h
    have h1 : G.Adj q2 u := by rw [← h]; exact hq23
    have hq2v : q2 = v := huniq q2 h1.symm
    have h2 : G.Adj u q4 := by rw [← h]; exact hq34
    have hq4v : q4 = v := huniq q4 h2
    have h4 := hqd04
    rw [hq4v] at h4
    omega
  have hne_uv : u ≠ v := ne_of_da2 (by rw [da2_u, da2_v]; norm_num)
  have hne_ua1 : u ≠ a1 := ne_of_da2 (by rw [da2_u, da2_a1]; norm_num)
  have hne_ua2 : u ≠ a2 := ne_of_da2 (by rw [da2_u, da2_a2]; norm_num)
  have hne_ua3 : u ≠ a3 := ne_of_da2 (by rw [da2_u, da2_a3]; norm_num)
  have hne_uw : u ≠ w := ne_of_da2 (by rw [da2_u, da2_w]; norm_num)
  have hne_va1 : v ≠ a1 := ne_of_da2 (by rw [da2_v, da2_a1]; norm_num)
  have hne_va2 : v ≠ a2 := ne_of_da2 (by rw [da2_v, da2_a2]; norm_num)
  have hne_va3 : v ≠ a3 := ne_of_da2 (by rw [da2_v, da2_a3]; norm_num)
  have hne_a1a2 : a1 ≠ a2 := ne_of_da2 (by rw [da2_a1, da2_a2]; norm_num)
  have hne_a1w : a1 ≠ w := ne_of_da2 (by rw [da2_a1, da2_w]; norm_num)
  have hne_a2a3 : a2 ≠ a3 := ne_of_da2 (by rw [da2_a2, da2_a3]; norm_num)
  have hne_a2w : a2 ≠ w := ne_of_da2 (by rw [da2_a2, da2_w]; norm_num)
  have hne_a3w : a3 ≠ w := ne_of_da2 (by rw [da2_a3, da2_w]; norm_num)
  have hne_q3v : q3 ≠ v := ne_of_da2 (by rw [da2_q3, da2_v]; norm_num)
  have hne_q3a1 : q3 ≠ a1 := ne_of_da2 (by rw [da2_q3, da2_a1]; norm_num)
  have hne_q3a2 : q3 ≠ a2 := ne_of_da2 (by rw [da2_q3, da2_a2]; norm_num)
  have hne_q3a3 : q3 ≠ a3 := ne_of_da2 (by rw [da2_q3, da2_a3]; norm_num)
  have hne_q3w : q3 ≠ w := ne_of_da2 (by rw [da2_q3, da2_w]; norm_num)
  have hne_q3q2 : q3 ≠ q2 := ne_of_da2 (by rw [da2_q3, da2_q2]; norm_num)
  have hne_q3q4 : q3 ≠ q4 := ne_of_da2 (by rw [da2_q3, da2_q4]; norm_num)
  have hne_q4u : q4 ≠ u := ne_of_da2 (by rw [da2_q4, da2_u]; norm_num)
  have hne_q4v : q4 ≠ v := ne_of_da2 (by rw [da2_q4, da2_v]; norm_num)
  have hne_q4a1 : q4 ≠ a1 := ne_of_da2 (by rw [da2_q4, da2_a1]; norm_num)
  have hne_q4a2 : q4 ≠ a2 := ne_of_da2 (by rw [da2_q4, da2_a2]; norm_num)
  have hne_q4a3 : q4 ≠ a3 := ne_of_da2 (by rw [da2_q4, da2_a3]; norm_num)
  have hne_q4w : q4 ≠ w := ne_of_da2 (by rw [da2_q4, da2_w]; norm_num)
  have hne_q4q2 : q4 ≠ q2 := ne_of_da2 (by rw [da2_q4, da2_q2]; norm_num)
  have hne_q2u : q2 ≠ u := ne_of_da2 (by rw [da2_q2, da2_u]; norm_num)
  have hne_q2a1 : q2 ≠ a1 := ne_of_da2 (by rw [da2_q2, da2_a1]; norm_num)
  have hne_q2a2 : q2 ≠ a2 := ne_of_da2 (by rw [da2_q2, da2_a2]; norm_num)
  have hne_q2a3 : q2 ≠ a3 := ne_of_da2 (by rw [da2_q2, da2_a3]; norm_num)
  have hne_q2q3 : q2 ≠ q3 := ne_of_da2 (by rw [da2_q2, da2_q3]; norm_num)
  have hne_q2q4 : q2 ≠ q4 := ne_of_da2 (by rw [da2_q2, da2_q4]; norm_num)
  -- Non-edge helpers: distance at least 2, (Diff) from `a₂`, and the leaf `u`.
  have not_adj_of_dist_ge_two : ∀ {x y : α}, 2 ≤ G.dist x y → ¬ G.Adj x y := by
    intro x y hge hadj
    have hle := dist_adj_le_one G hadj
    omega
  have not_adj_of_da2 : ∀ {x y : α} {m n : ℕ}, G.dist a2 x = m → G.dist a2 y = n →
      (n + 1 < m ∨ m + 1 < n) → ¬ G.Adj x y := by
    intro x y m n hx hy hdiff hadj
    have h := dist_diff_le_one G hconn a2 x y hadj
    omega
  have not_adj_u_of_ne : ∀ {x : α}, x ≠ v → ¬ G.Adj u x := by
    intro x hx hadj
    exact hx (huniq x hadj)
  -- Non-edges of `T₀` (§1: `G[T₀]` is the path `u-v-a₁-a₂-a₃-w`).
  have n_u_a1 : ¬ G.Adj u a1 := not_adj_u_of_ne hne_va1.symm
  have n_u_a2 : ¬ G.Adj u a2 := not_adj_u_of_ne hne_va2.symm
  have n_u_a3 : ¬ G.Adj u a3 := not_adj_u_of_ne hne_va3.symm
  have n_u_w : ¬ G.Adj u w := not_adj_u_of_ne hne_vw.symm
  have n_v_a2 : ¬ G.Adj v a2 := not_adj_of_dist_ge_two (by omega)
  have n_v_a3 : ¬ G.Adj v a3 := not_adj_of_dist_ge_two (by omega)
  have n_v_w : ¬ G.Adj v w := not_adj_of_dist_ge_two (by omega)
  have n_a1_a3 : ¬ G.Adj a1 a3 := not_adj_of_dist_ge_two (by omega)
  have n_a1_w : ¬ G.Adj a1 w := not_adj_of_dist_ge_two (by omega)
  have n_a2_w : ¬ G.Adj a2 w := not_adj_of_dist_ge_two (by omega)
  -- Non-edges involving the arm vertices `q2, q3, q4` that hold outright.
  have n_u_q3 : ¬ G.Adj u q3 := not_adj_u_of_ne hne_q3v
  have n_u_q4 : ¬ G.Adj u q4 := not_adj_u_of_ne hne_q4v
  have n_v_q4 : ¬ G.Adj v q4 := not_adj_of_da2 da2_v da2_q4 (by omega)
  have n_a1_q3 : ¬ G.Adj a1 q3 := not_adj_of_da2 da2_a1 da2_q3 (by omega)
  have n_a1_q4 : ¬ G.Adj a1 q4 := not_adj_of_da2 da2_a1 da2_q4 (by omega)
  have n_a2_q2 : ¬ G.Adj a2 q2 := not_adj_of_dist_ge_two (by omega)
  have n_a2_q3 : ¬ G.Adj a2 q3 := not_adj_of_dist_ge_two (by omega)
  have n_a2_q4 : ¬ G.Adj a2 q4 := not_adj_of_dist_ge_two (by omega)
  have n_a3_q3 : ¬ G.Adj a3 q3 := not_adj_of_dist_ge_two (by omega)
  have n_a3_q4 : ¬ G.Adj a3 q4 := not_adj_of_dist_ge_two (by omega)
  have n_w_q4 : ¬ G.Adj w q4 := not_adj_of_da2 da2_w da2_q4 (by omega)
  have n_q2_q4 : ¬ G.Adj q2 q4 := not_adj_of_dist_ge_two (by omega)
  -- `v - q2` is outright forbidden: `v-q2-a₃-w` has length `3 < 4 = d(v,w)` (§4).
  have n_v_q2 : ¬ G.Adj v q2 := by
    intro hadj
    have h1 := hconn.dist_triangle (u := v) (v := q2) (w := a3)
    have h2 := hconn.dist_triangle (u := v) (v := a3) (w := w)
    have e1 := dist_adj_le_one G hadj
    have e2 := dist_adj_le_one G hq12.symm
    have e3 := dist_adj_le_one G h3w
    omega
  -- Priority 1 (§4): `v - q3` is an edge, so `w - q3` is absent (`v-q3-w` length 2).
  by_cases hvq3 : G.Adj v q3
  · have n_w_q3 : ¬ G.Adj w q3 := by
      intro hadj
      have h1 := hconn.dist_triangle (u := v) (v := q3) (w := w)
      have e1 := dist_adj_le_one G hvq3
      have e2 := dist_adj_le_one G hadj.symm
      omega
    have hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 1, 6] : Fin 7 → Fin 8) i).val ≤ i.val := by
      intro i
      fin_cases i <;> decide
    have hf : Function.Injective (![u, v, a1, a2, a3, w, q3, q4] : Fin 8 → α) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [eq_comm, hne_uv, hne_ua1, hne_ua2, hne_ua3, hne_uw, hne_va1, hne_va2,
          hne_va3, hne_vw, hne_a1a2, hne_a1a3, hne_a1w, hne_a2a3, hne_a2w, hne_a3w,
          hne_q3u, hne_q3v, hne_q3a1, hne_q3a2, hne_q3a3, hne_q3w, hne_q3q2, hne_q3q4,
          hne_q4u, hne_q4v, hne_q4a1, hne_q4a2, hne_q4a3, hne_q4w, hne_q4q2, hne_q2u,
          hne_q2a1, hne_q2a2, hne_q2a3, hne_q2q3, hne_q2q4] at hij ⊢ <;> first | exact absurd hij.symm hne_q3u | exact absurd (congrArg (G.dist a2) hij) (by simp [da2_a2, da2_a1, da2_a3, da2_v, da2_w, da2_u, da2_q2, da2_q3, da2_q4])
    have hadj : ∀ i j : Fin 8, G.Adj (![u, v, a1, a2, a3, w, q3, q4] i)
        (![u, v, a1, a2, a3, w, q3, q4] j) ↔
        (fin8Tree ![0, 1, 2, 3, 4, 1, 6] hp).Adj i j := by
      intro i j
      rw [fin8Tree_branch16_adj_iff hp i j]
      fin_cases i <;> fin_cases j <;>
        simp [SimpleGraph.adj_comm, huv, huv.symm, hv1, hv1.symm, h12, h12.symm,
          h23, h23.symm, h3w, h3w.symm, hq12, hq12.symm, hq23, hq23.symm, hq34,
          hq34.symm, hvq3, hvq3.symm, n_u_a1, n_u_a2, n_u_a3, n_u_w, n_v_a2, n_v_a3,
          n_v_w, n_a1_a3, n_a1_w, n_a2_w, n_u_q3, n_u_q4, n_v_q2, n_v_q4, n_a1_q3,
          n_a1_q4, n_a2_q2, n_a2_q3, n_a2_q4, n_a3_q3, n_a3_q4, n_w_q4, n_q2_q4,
          n_w_q3]
    exact eight_le_of_fin8Tree G _ hp _ hf hadj
  · by_cases hwq3 : G.Adj w q3
    · -- Priority 2 (§4): `w - q3` is an edge and `v - q3` is absent.
      have hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 5, 6] : Fin 7 → Fin 8) i).val ≤ i.val := by
        intro i
        fin_cases i <;> decide
      have hf : Function.Injective (![u, v, a1, a2, a3, w, q3, q4] : Fin 8 → α) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp [eq_comm, hne_uv, hne_ua1, hne_ua2, hne_ua3, hne_uw, hne_va1, hne_va2,
            hne_va3, hne_vw, hne_a1a2, hne_a1a3, hne_a1w, hne_a2a3, hne_a2w, hne_a3w,
            hne_q3u, hne_q3v, hne_q3a1, hne_q3a2, hne_q3a3, hne_q3w, hne_q3q2, hne_q3q4,
            hne_q4u, hne_q4v, hne_q4a1, hne_q4a2, hne_q4a3, hne_q4w, hne_q4q2, hne_q2u,
            hne_q2a1, hne_q2a2, hne_q2a3, hne_q2q3, hne_q2q4] at hij ⊢ <;> first | exact absurd hij.symm hne_q3u | exact absurd (congrArg (G.dist a2) hij) (by simp [da2_a2, da2_a1, da2_a3, da2_v, da2_w, da2_u, da2_q2, da2_q3, da2_q4])
      have hadj : ∀ i j : Fin 8, G.Adj (![u, v, a1, a2, a3, w, q3, q4] i)
          (![u, v, a1, a2, a3, w, q3, q4] j) ↔
          (fin8Tree ![0, 1, 2, 3, 4, 5, 6] hp).Adj i j := by
        intro i j
        rw [fin8Tree_path_adj_iff hp i j]
        fin_cases i <;> fin_cases j <;>
          simp [SimpleGraph.adj_comm, huv, huv.symm, hv1, hv1.symm, h12, h12.symm,
            h23, h23.symm, h3w, h3w.symm, hq12, hq12.symm, hq23, hq23.symm, hq34,
            hq34.symm, hwq3, hwq3.symm, n_u_a1, n_u_a2, n_u_a3, n_u_w, n_v_a2, n_v_a3,
            n_v_w, n_a1_a3, n_a1_w, n_a2_w, n_u_q3, n_u_q4, n_v_q2, n_v_q4, n_a1_q3,
            n_a1_q4, n_a2_q2, n_a2_q3, n_a2_q4, n_a3_q3, n_a3_q4, n_w_q4, n_q2_q4,
            hvq3]
      exact eight_le_of_fin8Tree G _ hp _ hf hadj
    · by_cases ha1q2 : G.Adj a1 q2
      · -- Priority 3 (§4): `a₁ - q2` is an edge; then `w - q2` is absent
        -- (`a₁-q2-w` has length `2 < 3 = d(a₁,w)`).
        have n_w_q2 : ¬ G.Adj w q2 := by
          intro hadj
          have h1 := hconn.dist_triangle (u := a1) (v := q2) (w := w)
          have e1 := dist_adj_le_one G ha1q2
          have e2 := dist_adj_le_one G hadj.symm
          omega
        have hne_q2v : q2 ≠ v := by
          intro h
          have h2 : G.Adj v q3 := by rw [← h]; exact hq23
          exact hvq3 h2
        have hne_q2w : q2 ≠ w := by
          intro h
          have h2 : G.Adj w q3 := by rw [← h]; exact hq23
          exact hwq3 h2
        have n_u_q2 : ¬ G.Adj u q2 := not_adj_u_of_ne hne_q2v
        have hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 3, 6] : Fin 7 → Fin 8) i).val ≤ i.val := by
          intro i
          fin_cases i <;> decide
        have hf : Function.Injective (![u, v, a1, q2, q3, q4, a3, w] : Fin 8 → α) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;>
            simp [eq_comm, hne_uv, hne_ua1, hne_ua2, hne_ua3, hne_uw, hne_va1, hne_va2,
              hne_va3, hne_vw, hne_a1a2, hne_a1a3, hne_a1w, hne_a2a3, hne_a2w, hne_a3w,
              hne_q3u, hne_q3v, hne_q3a1, hne_q3a2, hne_q3a3, hne_q3w, hne_q3q2, hne_q3q4,
              hne_q4u, hne_q4v, hne_q4a1, hne_q4a2, hne_q4a3, hne_q4w, hne_q4q2, hne_q2u,
              hne_q2a1, hne_q2a2, hne_q2a3, hne_q2q3, hne_q2q4, hne_q2v, hne_q2w] at hij ⊢ <;> first | exact absurd hij.symm hne_q3u | exact absurd hij.symm hne_q2v | exact absurd hij.symm hne_q2w | exact absurd (congrArg (G.dist a2) hij) (by simp [da2_a2, da2_a1, da2_a3, da2_v, da2_w, da2_u, da2_q2, da2_q3, da2_q4])
        have hadj : ∀ i j : Fin 8, G.Adj (![u, v, a1, q2, q3, q4, a3, w] i)
            (![u, v, a1, q2, q3, q4, a3, w] j) ↔
            (fin8Tree ![0, 1, 2, 3, 4, 3, 6] hp).Adj i j := by
          intro i j
          rw [fin8Tree_branch36_adj_iff hp i j]
          fin_cases i <;> fin_cases j <;>
            simp [SimpleGraph.adj_comm, huv, huv.symm, hv1, hv1.symm, h12, h12.symm,
              h23, h23.symm, h3w, h3w.symm, hq12, hq12.symm, hq23, hq23.symm, hq34,
              hq34.symm, ha1q2, ha1q2.symm, n_u_a1, n_u_a2, n_u_a3, n_u_w, n_v_a2,
              n_v_a3, n_v_w, n_a1_a3, n_a1_w, n_a2_w, n_u_q3, n_u_q4, n_v_q2, n_v_q4,
              n_a1_q3, n_a1_q4, n_a2_q2, n_a2_q3, n_a2_q4, n_a3_q3, n_a3_q4, n_w_q4,
              n_q2_q4, hvq3, hwq3, n_w_q2, n_u_q2]
        exact eight_le_of_fin8Tree G _ hp _ hf hadj
      · -- Priority 4 (§4): otherwise `u-v-a₁-a₂-a₃-q2-q3-q4` is an induced path.
        have hne_q2v : q2 ≠ v := by
          intro h
          have h2 : G.Adj v q3 := by rw [← h]; exact hq23
          exact hvq3 h2
        have n_u_q2 : ¬ G.Adj u q2 := not_adj_u_of_ne hne_q2v
        have hp : ∀ i : Fin 7, ((![0, 1, 2, 3, 4, 5, 6] : Fin 7 → Fin 8) i).val ≤ i.val := by
          intro i
          fin_cases i <;> decide
        have hf : Function.Injective (![u, v, a1, a2, a3, q2, q3, q4] : Fin 8 → α) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;>
            simp [eq_comm, hne_uv, hne_ua1, hne_ua2, hne_ua3, hne_uw, hne_va1, hne_va2,
              hne_va3, hne_vw, hne_a1a2, hne_a1a3, hne_a1w, hne_a2a3, hne_a2w, hne_a3w,
              hne_q3u, hne_q3v, hne_q3a1, hne_q3a2, hne_q3a3, hne_q3w, hne_q3q2, hne_q3q4,
              hne_q4u, hne_q4v, hne_q4a1, hne_q4a2, hne_q4a3, hne_q4w, hne_q4q2, hne_q2u,
              hne_q2a1, hne_q2a2, hne_q2a3, hne_q2q3, hne_q2q4, hne_q2v] at hij ⊢ <;> first | exact absurd hij.symm hne_q3u | exact absurd hij.symm hne_q2v | exact absurd (congrArg (G.dist a2) hij) (by simp [da2_a2, da2_a1, da2_a3, da2_v, da2_w, da2_u, da2_q2, da2_q3, da2_q4])
        have hadj : ∀ i j : Fin 8, G.Adj (![u, v, a1, a2, a3, q2, q3, q4] i)
            (![u, v, a1, a2, a3, q2, q3, q4] j) ↔
            (fin8Tree ![0, 1, 2, 3, 4, 5, 6] hp).Adj i j := by
          intro i j
          rw [fin8Tree_path_adj_iff hp i j]
          fin_cases i <;> fin_cases j <;>
            simp [SimpleGraph.adj_comm, huv, huv.symm, hv1, hv1.symm, h12, h12.symm,
              h23, h23.symm, h3w, h3w.symm, hq12, hq12.symm, hq23, hq23.symm, hq34,
              hq34.symm, n_u_a1, n_u_a2, n_u_a3, n_u_w, n_v_a2, n_v_a3, n_v_w, n_a1_a3,
              n_a1_w, n_a2_w, n_u_q3, n_u_q4, n_v_q2, n_v_q4, n_a1_q3, n_a1_q4, n_a2_q2,
              n_a2_q3, n_a2_q4, n_a3_q3, n_a3_q4, n_w_q4, n_q2_q4, hvq3, ha1q2, n_u_q2]
        exact eight_le_of_fin8Tree G _ hp _ hf hadj

end ProofGen.Conjecture84
