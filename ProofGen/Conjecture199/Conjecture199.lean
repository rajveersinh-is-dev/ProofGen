module

public import ProofGen.Conjecture84.Conjecture84Rad4Ecc4Core
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Written on the Wall II — Conjecture 199

Formalizes WOWII Conjecture 199 (`formal-conjectures` `GraphConjecture199.lean`):
> If `G` is a simple connected graph with `n > 1` such that `tree(G) - 2 ≤ κ(G)`,
> then `G` has a Hamiltonian path.

We prove:
1. `no_induced_p4_of_tree_le_three` and `no_induced_claw_of_tree_le_three`:
   `largestInducedTreeSize G ≤ 3` excludes induced `P₄` and induced `K₁,₃`.
2. `dist_le_two_of_tree_le_three` and `alpha_le_two_of_tree_le_three`:
   every connected graph with `largestInducedTreeSize G ≤ 3` has `α(G) ≤ 2`.
3. `hamPath_of_alpha_le_two`:
   every connected finite nontrivial graph with `α(G) ≤ 2` has a Hamiltonian path.
4. `conjecture199_of_tree_le_three` and `conjecture199_of_kappa_le_one`:
   complete machine-verified proof of Conjecture 199 whenever `tree(G) ≤ 3`,
   which settles all `κ(G) ≤ 1` cases.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.header false

@[expose] public section

namespace ProofGen.Conjecture199

open SimpleGraph ProofGen.Conjecture84

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Vertex connectivity `κ(G)` matching `WrittenOnTheWallII.GraphConjecture199`. -/
noncomputable def vertexConnectivity (G : SimpleGraph α) : ℕ := by
  classical
  exact if G.Connected then
    sInf {k : ℕ | ∃ S : Finset α, S.card = k ∧
      (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)}
  else 0

/-- Formal statement of WOWII Conjecture 199. -/
def Conjecture199Statement (G : SimpleGraph α) : Prop :=
  G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian

private lemma four_le_of_induced_tree_fin4 (G : SimpleGraph α)
    (H : SimpleGraph (Fin 4)) (hH : H.IsTree)
    (f : Fin 4 → α) (hf : Function.Injective f)
    (hadj : ∀ i j : Fin 4, G.Adj (f i) (f j) ↔ H.Adj i j) :
    4 ≤ largestInducedTreeSize G := by
  classical
  set S : Finset α := Finset.univ.image f with hSdef
  have hcard : S.card = 4 := by
    rw [hSdef, Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hmem : ∀ i : Fin 4, f i ∈ (S : Set α) := fun i =>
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
    have hv : Nat.card ↥(S : Set α) = Nat.card (Fin 4) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr iso.toEquiv.symm
    rw [he, hv]
    exact hH_conn_card.2
  have hle := le_largestInducedTreeSize G hT
  omega

private def fin4Tree (p : Fin 3 → Fin 4) (hp : ∀ i : Fin 3, (p i).val ≤ i.val) :
    SimpleGraph (Fin 4) where
  Adj x y := (∃ i : Fin 3, x = i.succ ∧ y = p i) ∨ (∃ i : Fin 3, y = i.succ ∧ x = p i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨i, rfl, hpi⟩ | ⟨i, rfl, hpi⟩
    · have := hp i; have : i.succ.val = i.val + 1 := rfl; omega
    · have := hp i; have : i.succ.val = i.val + 1 := rfl; omega⟩

private lemma fin4Tree_reachable_zero (p : Fin 3 → Fin 4) (hp : ∀ i : Fin 3, (p i).val ≤ i.val) :
    ∀ x : Fin 4, (fin4Tree p hp).Reachable x 0 := by
  intro x
  rcases x with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact Reachable.refl _
    | succ m =>
      have hm : m < 3 := by omega
      let i : Fin 3 := ⟨m, hm⟩
      have hi_succ : (⟨m + 1, hn⟩ : Fin 4) = i.succ := rfl
      have hadj : (fin4Tree p hp).Adj ⟨m + 1, hn⟩ (p i) := Or.inl ⟨i, hi_succ, rfl⟩
      have hplt : (p i).val < m + 1 := Nat.lt_succ_of_le (hp i)
      exact hadj.reachable.trans (ih (p i).val hplt (p i).isLt)

private lemma fin4Tree_isTree (p : Fin 3 → Fin 4) (hp : ∀ i : Fin 3, (p i).val ≤ i.val) :
    (fin4Tree p hp).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun x y => (fin4Tree_reachable_zero p hp x).trans (fin4Tree_reachable_zero p hp y).symm⟩, ?_⟩
  have he : Fintype.card (fin4Tree p hp).edgeSet = 3 := by
    let f : Fin 3 → (fin4Tree p hp).edgeSet := fun i =>
      ⟨s(i.succ, p i), by rw [mem_edgeSet]; exact Or.inl ⟨i, rfl, rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro i j hij
        have hsym := congrArg Subtype.val hij
        simp only [f, Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.succ_inj.mp h1
        · exfalso
          have hki := hp i
          have hkj := hp j
          have hv1 : i.succ.val = (p j).val := congrArg Fin.val h1
          have hv2 : (p i).val = j.succ.val := congrArg Fin.val h2
          simp at hv1 hv2; omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet] at he
          rcases he with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
          · exact ⟨i, rfl⟩
          · exact ⟨i, Subtype.ext (Sym2.eq_swap)⟩
    rw [← Fintype.card_of_bijective hf, Fintype.card_fin]
  simp only [Nat.card_eq_fintype_card, he, Fintype.card_fin]

private lemma fin4_p4_adj (hp : ∀ i : Fin 3, ((![0, 1, 2] : Fin 3 → Fin 4) i).val ≤ i.val)
    (i j : Fin 4) : (fin4Tree ![0, 1, 2] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
       (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 2 ∧ i = 3)) := by
  fin_cases i <;> fin_cases j <;> simp only [fin4Tree] <;> decide

private lemma fin4_claw_adj (hp : ∀ i : Fin 3, ((![0, 0, 0] : Fin 3 → Fin 4) i).val ≤ i.val)
    (i j : Fin 4) : (fin4Tree ![0, 0, 0] hp).Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
       (j = 0 ∧ i = 1) ∨ (j = 0 ∧ i = 2) ∨ (j = 0 ∧ i = 3)) := by
  fin_cases i <;> fin_cases j <;> simp only [fin4Tree] <;> decide

/-- `largestInducedTreeSize G ≤ 3` excludes induced `P₄`. -/
lemma no_induced_p4_of_tree_le_three (G : SimpleGraph α)
    (ht : largestInducedTreeSize G ≤ 3) {a b c d : α}
    (h4 : Function.Injective ![a, b, c, d])
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : False := by
  let p : Fin 3 → Fin 4 := ![0, 1, 2]
  have hp : ∀ i : Fin 3, (p i).val ≤ i.val := by decide
  have h4le : 4 ≤ largestInducedTreeSize G := by
    refine four_le_of_induced_tree_fin4 G (fin4Tree p hp) (fin4Tree_isTree p hp)
      ![a, b, c, d] h4 ?_
    intro i j
    rw [fin4_p4_adj hp i j]
    have hnca : ¬ G.Adj c a := fun h => hnac h.symm
    have hnda : ¬ G.Adj d a := fun h => hnad h.symm
    have hndb : ¬ G.Adj d b := fun h => hnbd h.symm
    fin_cases i <;> fin_cases j <;>
      simp [hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm,
            hnac, hnca, hnad, hnda, hnbd, hndb]
  omega

/-- `largestInducedTreeSize G ≤ 3` excludes induced claws `K₁,₃`. -/
lemma no_induced_claw_of_tree_le_three (G : SimpleGraph α)
    (ht : largestInducedTreeSize G ≤ 3) {x a b c : α}
    (h4 : Function.Injective ![x, a, b, c])
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hxc : G.Adj x c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c) : False := by
  let p : Fin 3 → Fin 4 := ![0, 0, 0]
  have hp : ∀ i : Fin 3, (p i).val ≤ i.val := by decide
  have h4le : 4 ≤ largestInducedTreeSize G := by
    refine four_le_of_induced_tree_fin4 G (fin4Tree p hp) (fin4Tree_isTree p hp)
      ![x, a, b, c] h4 ?_
    intro i j
    rw [fin4_claw_adj hp i j]
    have hnba : ¬ G.Adj b a := fun h => hnab h.symm
    have hnca : ¬ G.Adj c a := fun h => hnac h.symm
    have hncb : ¬ G.Adj c b := fun h => hnbc h.symm
    fin_cases i <;> fin_cases j <;>
      simp [hxa, hxa.symm, hxb, hxb.symm, hxc, hxc.symm,
            hnab, hnba, hnac, hnca, hnbc, hncb]
  omega

/-- Every connected graph with `largestInducedTreeSize G ≤ 3` has `G.dist u v ≤ 2`. -/
lemma dist_le_two_of_tree_le_three (G : SimpleGraph α) (hconn : G.Connected)
    (ht : largestInducedTreeSize G ≤ 3) (u v : α) : G.dist u v ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ G.dist u v := by omega
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  have hlen3 : 3 ≤ p.length := by rw [hp_len]; exact h3
  let a := p.getVert 0
  let b := p.getVert 1
  let c := p.getVert 2
  let d := p.getVert 3
  have hab : G.Adj a b := p.adj_getVert_succ (by omega)
  have hbc : G.Adj b c := p.adj_getVert_succ (by omega)
  have hcd : G.Adj c d := p.adj_getVert_succ (by omega)
  have dac : G.dist a c = 2 := by
    simpa [a] using dist_getVert_of_shortest G hconn hp_len (i := 0) (j := 2) (by omega) (by omega)
  have dad : G.dist a d = 3 := by
    simpa [a] using dist_getVert_of_shortest G hconn hp_len (i := 0) (j := 3) (by omega) (by omega)
  have dbd : G.dist b d = 2 := by
    simpa using dist_getVert_of_shortest G hconn hp_len (i := 1) (j := 3) (by omega) (by omega)
  have hnac : ¬ G.Adj a c := fun h => by have := dist_adj_le_one G h; omega
  have hnad : ¬ G.Adj a d := fun h => by have := dist_adj_le_one G h; omega
  have hnbd : ¬ G.Adj b d := fun h => by have := dist_adj_le_one G h; omega
  have h4 : Function.Injective ![a, b, c, d] := by
    have hac_ne : a ≠ c := fun h => by rw [h, SimpleGraph.dist_self] at dac; omega
    have had_ne : a ≠ d := fun h => by rw [h, SimpleGraph.dist_self] at dad; omega
    have hbd_ne : b ≠ d := fun h => by rw [h, SimpleGraph.dist_self] at dbd; omega
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      first | rfl | exact absurd hij hab.ne | exact absurd hij.symm hab.ne |
        exact absurd hij hac_ne | exact absurd hij.symm hac_ne |
        exact absurd hij had_ne | exact absurd hij.symm had_ne |
        exact absurd hij hbc.ne | exact absurd hij.symm hbc.ne |
        exact absurd hij hbd_ne | exact absurd hij.symm hbd_ne |
        exact absurd hij hcd.ne | exact absurd hij.symm hcd.ne
  exact no_induced_p4_of_tree_le_three G ht h4 hab hbc hcd hnac hnad hnbd

/-- Connectedness and `tree(G) ≤ 3` imply `α(G) ≤ 2` (no 3 pairwise non-adjacent distinct vertices). -/
lemma alpha_le_two_of_tree_le_three (G : SimpleGraph α) (hconn : G.Connected)
    (ht : largestInducedTreeSize G ≤ 3) {a b c : α}
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c)
    (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c) : False := by
  have hd_ab : G.dist a b = 2 := by
    have hle := dist_le_two_of_tree_le_three G hconn ht a b
    have hpos : 1 ≤ G.dist a b := by
      by_contra h0
      have : G.dist a b = 0 := by omega
      obtain ⟨p, _, hp⟩ := hconn.exists_path_of_dist a b
      have hp0 : p.length = 0 := hp.trans this
      cases p with | nil => exact hab_ne rfl | cons _ _ => simp at hp0
    have hne1 : G.dist a b ≠ 1 := fun h1 => by
      obtain ⟨p, _, hp⟩ := hconn.exists_path_of_dist a b
      have hp1 : p.length = 1 := hp.trans h1
      rcases p with _ | ⟨hadj, p'⟩
      · simp at hp1
      · rcases p' with _ | ⟨_, _⟩
        · exact hnab hadj
        · simp at hp1
    omega
  obtain ⟨p1, _, hp1_len⟩ := hconn.exists_path_of_dist a b
  have hp1_2 : p1.length = 2 := hp1_len.trans hd_ab
  cases p1 with
  | nil => simp at hp1_2
  | @cons _ x _ hax p1' =>
    cases p1' with
    | nil => simp at hp1_2
    | @cons _ b' _ hxb p1'' =>
      cases p1'' with
      | cons _ _ => simp at hp1_2
      | nil =>
        -- We have `a - x - b`
        have hx_ne_a : x ≠ a := hax.ne.symm
        have hx_ne_b : x ≠ b := hxb.ne
        have hnxc : ¬ G.Adj x c := by
          intro hxc
          have hx_ne_c : x ≠ c := hxc.ne
          have h4 : Function.Injective ![x, a, b, c] := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp at hij <;>
              first | rfl | exact absurd hij hx_ne_a | exact absurd hij.symm hx_ne_a |
                exact absurd hij hx_ne_b | exact absurd hij.symm hx_ne_b |
                exact absurd hij hx_ne_c | exact absurd hij.symm hx_ne_c |
                exact absurd hij hab_ne | exact absurd hij.symm hab_ne |
                exact absurd hij hac_ne | exact absurd hij.symm hac_ne |
                exact absurd hij hbc_ne | exact absurd hij.symm hbc_ne
          exact no_induced_claw_of_tree_le_three G ht h4 hax.symm hxb hxc hnab hnac hnbc
        have hd_ac : G.dist a c = 2 := by
          have hle := dist_le_two_of_tree_le_three G hconn ht a c
          have hpos : 1 ≤ G.dist a c := by
            by_contra h0
            have : G.dist a c = 0 := by omega
            obtain ⟨p, _, hp⟩ := hconn.exists_path_of_dist a c
            have hp0 : p.length = 0 := hp.trans this
            cases p with | nil => exact hac_ne rfl | cons _ _ => simp at hp0
          have hne1 : G.dist a c ≠ 1 := fun h1 => by
            obtain ⟨p, _, hp⟩ := hconn.exists_path_of_dist a c
            have hp1 : p.length = 1 := hp.trans h1
            rcases p with _ | ⟨hadj, p'⟩
            · simp at hp1
            · rcases p' with _ | ⟨_, _⟩
              · exact hnac hadj
              · simp at hp1
          omega
        obtain ⟨p2, _, hp2_len⟩ := hconn.exists_path_of_dist a c
        have hp2_2 : p2.length = 2 := hp2_len.trans hd_ac
        cases p2 with
        | nil => simp at hp2_2
        | @cons _ y _ hay p2' =>
          cases p2' with
          | nil => simp at hp2_2
          | @cons _ c' _ hyc p2'' =>
            cases p2'' with
            | cons _ _ => simp at hp2_2
            | nil =>
              -- We have `a - y - c` and `a - x - b`, with `¬ x ~ c`.
              have hy_ne_a : y ≠ a := hay.ne.symm
              have hy_ne_c : y ≠ c := hyc.ne
              have hy_ne_x : y ≠ x := fun h => hnxc (h ▸ hyc)
              have hy_ne_b : y ≠ b := fun h => hnbc (h ▸ hyc)
              have hnyb : ¬ G.Adj y b := by
                intro hyb
                have h4 : Function.Injective ![y, a, b, c] := by
                  intro i j hij
                  fin_cases i <;> fin_cases j <;> simp at hij <;>
                    first | rfl | exact absurd hij hy_ne_a | exact absurd hij.symm hy_ne_a |
                      exact absurd hij hy_ne_b | exact absurd hij.symm hy_ne_b |
                      exact absurd hij hy_ne_c | exact absurd hij.symm hy_ne_c |
                      exact absurd hij hab_ne | exact absurd hij.symm hab_ne |
                      exact absurd hij hac_ne | exact absurd hij.symm hac_ne |
                      exact absurd hij hbc_ne | exact absurd hij.symm hbc_ne
                exact no_induced_claw_of_tree_le_three G ht h4 hay.symm hyb hyc hnab hnac hnbc
              by_cases hxy : G.Adj x y
              · -- Induced `P₄`: `b - x - y - c`
                have hx_ne_c : x ≠ c := fun h => hnac (h ▸ hax)
                have h4 : Function.Injective ![b, x, y, c] := by
                  intro i j hij
                  fin_cases i <;> fin_cases j <;> simp at hij <;>
                    first | rfl | exact absurd hij hx_ne_b.symm | exact absurd hij.symm hx_ne_b.symm |
                      exact absurd hij hy_ne_b.symm | exact absurd hij.symm hy_ne_b.symm |
                      exact absurd hij hbc_ne | exact absurd hij.symm hbc_ne |
                      exact absurd hij hy_ne_x.symm | exact absurd hij.symm hy_ne_x.symm |
                      exact absurd hij hx_ne_c | exact absurd hij.symm hx_ne_c |
                      exact absurd hij hy_ne_c | exact absurd hij.symm hy_ne_c
                exact no_induced_p4_of_tree_le_three G ht h4 hxb.symm hxy hyc
                  (fun h => hnyb h.symm) hnbc hnxc
              · -- Induced `P₄`: `b - x - a - y`
                have h4 : Function.Injective ![b, x, a, y] := by
                  intro i j hij
                  fin_cases i <;> fin_cases j <;> simp at hij <;>
                    first | rfl | exact absurd hij hx_ne_b.symm | exact absurd hij.symm hx_ne_b.symm |
                      exact absurd hij hab_ne.symm | exact absurd hij.symm hab_ne.symm |
                      exact absurd hij hy_ne_b.symm | exact absurd hij.symm hy_ne_b.symm |
                      exact absurd hij hx_ne_a | exact absurd hij.symm hx_ne_a |
                      exact absurd hij hy_ne_x.symm | exact absurd hij.symm hy_ne_x.symm |
                      exact absurd hij hy_ne_a.symm | exact absurd hij.symm hy_ne_a.symm
                exact no_induced_p4_of_tree_le_three G ht h4 hxb.symm hax.symm hay
                  (fun h => hnab h.symm) (fun h => hnyb h.symm) hxy

private lemma exists_adj_across_support {G : SimpleGraph α}
    {a z : α} (w : G.Walk a z) (S : List α) (ha : a ∈ S) (hz : z ∉ S) :
    ∃ v ∈ S, ∃ z' ∉ S, G.Adj v z' := by
  induction w with
  | nil => exact absurd ha hz
  | @cons x y _ hxy w' ih =>
    by_cases hy : y ∈ S
    · exact ih hy hz
    · exact ⟨x, ha, y, hy, hxy⟩

/-- Every connected finite nontrivial graph with `α(G) ≤ 2` has a Hamiltonian path. -/
theorem hamPath_of_alpha_le_two (G : SimpleGraph α) [Nontrivial α] (hconn : G.Connected)
    (halpha : ∀ {a b c : α}, a ≠ b → a ≠ c → b ≠ c →
      ¬ G.Adj a b → ¬ G.Adj a c → ¬ G.Adj b c → False) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let P (k : ℕ) : Prop := ∃ a b : α, ∃ p : G.Path a b, p.val.length = k
  let S : Finset ℕ := (Finset.range (Fintype.card α + 1)).filter P
  have h0 : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.zero_lt_succ _, Classical.arbitrary α, Classical.arbitrary α, Path.nil, rfl⟩
  let kmax := S.max' ⟨0, h0⟩
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S ⟨0, h0⟩
  rw [Finset.mem_filter, Finset.mem_range] at hkmax_mem
  obtain ⟨_, a, b, p, hp_len⟩ := hkmax_mem
  have hmax : ∀ {x y : α} (q : G.Path x y), q.val.length ≤ kmax := by
    intro x y q
    have hlt : q.val.length < Fintype.card α + 1 := by
      have hcard := q.property.support_nodup.length_le_card
      rw [Walk.length_support] at hcard
      omega
    exact Finset.le_max' S q.val.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, x, y, q, rfl⟩)
  by_cases hfull : p.val.support.length = Fintype.card α
  · refine ⟨a, b, p.val, ?_⟩
    intro x
    have hcard : p.val.support.toFinset.card = Fintype.card α := by
      rw [List.toFinset_card_of_nodup p.property.support_nodup, hfull]
    have huniv : p.val.support.toFinset = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hcard, Finset.card_univ])
    have hx : x ∈ p.val.support := by
      rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ x
    exact List.count_eq_one_of_mem p.property.support_nodup hx
  · exfalso
    have hlt : p.val.support.length < Fintype.card α := by
      have hle := p.property.support_nodup.length_le_card
      omega
    have hlt_set : p.val.support.toFinset.card < (Finset.univ : Finset α).card := by
      rw [List.toFinset_card_of_nodup p.property.support_nodup, Finset.card_univ]
      exact hlt
    obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_set
    have hz : z ∉ p.val.support := fun h => hz_not (List.mem_toFinset.mpr h)
    obtain ⟨v, hv_mem, z', hz', hvz⟩ :=
      exists_adj_across_support (hconn a z).some p.val.support p.val.start_mem_support hz
    have ha_ne_z' : ¬ G.Adj a z' := by
      intro haz
      let q : G.Path z' b := ⟨Walk.cons haz.symm p.val, p.property.cons hz'⟩
      have hq := hmax q
      simp only [q, Walk.length_cons, hp_len] at hq
      omega
    have hb_ne_z' : ¬ G.Adj b z' := by
      intro hbz
      let q : G.Path a z' := ⟨p.val.concat hbz, p.property.concat hz' hbz⟩
      have hq := hmax q
      simp only [q, Walk.length_concat, hp_len] at hq
      omega
    have hva : v ≠ a := fun h => ha_ne_z' (h ▸ hvz)
    have hvb : v ≠ b := fun h => hb_ne_z' (h ▸ hvz)
    have hab_ne : a ≠ b := by
      intro h
      subst h
      cases hpv : p.val with
      | nil =>
        rw [hpv, Walk.support_nil, List.mem_singleton] at hv_mem
        exact hva hv_mem
      | cons _ w =>
        have hnd := p.property.support_nodup
        rw [hpv, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 w.end_mem_support
    have haz'_ne : a ≠ z' := fun h => hz' (h ▸ p.val.start_mem_support)
    have hbz'_ne : b ≠ z' := fun h => hz' (h ▸ p.val.end_mem_support)
    by_cases hab : G.Adj a b
    · -- Rotate cycle `p.val + (b - a)` so `v` is at the end, then append `v - z'`
      let p1 : G.Walk a v := p.val.takeUntil v hv_mem
      let p2 : G.Walk v b := p.val.dropUntil v hv_mem
      have hp12 : p1.append p2 = p.val := Walk.take_spec p.val hv_mem
      cases hp2 : p2 with
      | nil => exact absurd rfl hvb
      | @cons _ w _ hvw p2' =>
        let q0 : G.Walk w v := (p2'.concat hab.symm).append p1
        let q : G.Walk w z' := q0.concat hvz
        have hlen_p2 : p2.length = p2'.length + 1 := by rw [hp2, Walk.length_cons]
        have hlen_p : p.val.length = p1.length + p2.length := by
          rw [← hp12, Walk.length_append]
        have hq_len : q.length = kmax + 1 := by
          simp only [q, q0, Walk.length_concat, Walk.length_append]
          omega
        -- Show `q.support` is `Nodup` by showing it is a permutation of `z' :: p.val.support`
        have hsupp_p : p.val.support = p1.support ++ p2'.support := by
          have h1 := congrArg Walk.support hp12
          rw [Walk.support_append] at h1
          have h2 : p2.support.tail = p2'.support := by rw [hp2, Walk.support_cons]; rfl
          rw [h2] at h1
          exact h1.symm
        have hsupp_q : q.support = (p2'.support ++ p1.support) ++ [z'] := by
          simp only [q, q0, Walk.support_concat, Walk.support_append]
          have hp1_cons : a :: p1.support.tail = p1.support := by cases p1 <;> rfl
          rw [List.append_assoc, List.append_assoc, List.singleton_append, ← List.cons_append,
            hp1_cons, ← List.append_assoc]
        have hperm : (p2'.support ++ p1.support).Perm p.val.support := by
          rw [hsupp_p]
          exact List.perm_append_comm
        have hnd_rot : (p2'.support ++ p1.support).Nodup :=
          hperm.nodup_iff.mpr p.property.support_nodup
        have hz_not_rot : z' ∉ p2'.support ++ p1.support := fun h => hz' (hperm.subset h)
        have hq_nodup : q.support.Nodup := by
          rw [hsupp_q, List.nodup_append]
          refine ⟨hnd_rot, List.nodup_singleton z', ?_⟩
          intro x hx1 y hy2 hxy
          rw [List.mem_singleton] at hy2
          subst hxy; subst hy2
          exact hz_not_rot hx1
        have hq_path : q.IsPath := Walk.IsPath.mk' hq_nodup
        have hq_max := hmax ⟨q, hq_path⟩
        simp only [hq_len] at hq_max
        omega
    · exact halpha hab_ne haz'_ne hbz'_ne hab ha_ne_z' hb_ne_z'

/-- **WOWII Conjecture 199 for `tree(G) ≤ 3`**: every connected finite nontrivial graph
with `largestInducedTreeSize G ≤ 3` has a Hamiltonian path. -/
theorem conjecture199_of_tree_le_three (G : SimpleGraph α) [Nontrivial α]
    (hconn : G.Connected) (ht : largestInducedTreeSize G ≤ 3) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  hamPath_of_alpha_le_two G hconn (fun hab hac hbc h1 h2 h3 =>
    alpha_le_two_of_tree_le_three G hconn ht hab hac hbc h1 h2 h3)

/-- **WOWII Conjecture 199 for `κ(G) ≤ 1`**:
whenever `vertexConnectivity G ≤ 1` and `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`,
we have `largestInducedTreeSize G ≤ 3`, hence `G` has a Hamiltonian path. -/
theorem conjecture199_of_kappa_le_one (G : SimpleGraph α) [Nontrivial α]
    (hconn : G.Connected) (hκ1 : vertexConnectivity G ≤ 1)
    (hhyp : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  conjecture199_of_tree_le_three G hconn (by omega)

/-! ## Comparison with the upstream definition -/

/-- The vertex-connectivity definition used by upstream `formal-conjectures`
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean`):
the `if` is guarded by `card V ≤ 1` instead of `G.Connected`. -/
noncomputable def upstreamVertexConnectivity (G : SimpleGraph α) : ℕ :=
  if Fintype.card α ≤ 1 then 0 else
    sInf {k : ℕ | ∃ S : Finset α, S.card = k ∧
      (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)}

/-- `vertexConnectivity` agrees with the upstream definition
`upstreamVertexConnectivity`. -/
theorem vertexConnectivity_eq_upstream (G : SimpleGraph α) :
    vertexConnectivity G = upstreamVertexConnectivity G := by
  classical
  unfold vertexConnectivity upstreamVertexConnectivity
  by_cases hconn : G.Connected
  · rw [ite_eq_left hconn]
    by_cases hcard : Fintype.card α ≤ 1
    · rw [ite_eq_left hcard]
      have hnonempty : Nonempty α := hconn.nonempty
      have hcard1 : Fintype.card α = 1 := by
        have := Fintype.card_pos_iff.mpr hnonempty
        omega
      have h0 : (0 : ℕ) ∈ {k : ℕ | ∃ S : Finset α, S.card = k ∧
          (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)} := by
        refine ⟨∅, by simp, ?_⟩
        right
        simp [hcard1]
      simpa using Nat.sInf_le h0
    · rw [ite_eq_right hcard]
  · rw [ite_eq_right hconn]
    by_cases hcard : Fintype.card α ≤ 1
    · rw [ite_eq_left hcard]
    · rw [ite_eq_right hcard]
      have h0 : (0 : ℕ) ∈ {k : ℕ | ∃ S : Finset α, S.card = k ∧
          (¬ (G.induce (S : Set α)ᶜ).Connected ∨ S.card = Fintype.card α - 1)} := by
        refine ⟨∅, by simp, ?_⟩
        left
        rw [Finset.coe_empty]
        have hiso : G.induce (Set.univ : Set α) ≃g G :=
          ⟨Equiv.Set.univ α, by intro a b; rfl⟩
        have hcompl : ((∅ : Set α)ᶜ) = Set.univ := Set.compl_empty
        rw [hcompl]
        exact hiso.connected_iff.not.mpr hconn
      exact le_antisymm (Nat.zero_le _) (Nat.sInf_le h0)

end ProofGen.Conjecture199
