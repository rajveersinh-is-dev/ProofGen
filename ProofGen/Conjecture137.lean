module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.FinCases

set_option linter.style.header false

/-!
# Written on the Wall II — Conjecture 137

Formalizes WOWII Conjecture 137 (`formal-conjectures` `GraphConjecture137.lean`):

> For every finite simple connected graph `G` on at least two vertices,
> `4 / pathCoverNumber(Gᶜ) ≤ path(G)`,

where `path(G)` is the number of vertices of a largest induced path of `G` and
`pathCoverNumber(Gᶜ)` is the minimum number of vertex-disjoint induced paths covering the
complement `Gᶜ`.

## Main definitions and results

* `pathNumber` and `pathCoverNumber`: the two graph invariants `path(G)` and
  `pathCoverNumber(G)`, which are not available in Mathlib.
* `three_le_index_of_spanning_compl_chain`: if the complement of `G` contains an induced
  path through all vertices (an ordering whose consecutive vertices are non-adjacent and
  whose non-consecutive vertices are adjacent in `G`), then `G` is connected only if that
  ordering has at least four vertices.
* `four_le_pathNumber_of_spanning_compl_chain`: consequently a connected `G` whose
  complement has such a spanning induced path, then `path(G) ≥ 4`.
* `conjecture137`: the conjecture itself.

## Proof sketch

Put `p = pathCoverNumber Gᶜ` and `q = path(G)`. Every vertex type is trivially covered by
singleton paths, so `p ≥ 1`; and a connected graph on at least two vertices contains an
edge, whose two endpoints form an induced path, so `q ≥ 2`.

* If `p ≥ 2`, then `4 / p ≤ 4 / 2 = 2 ≤ q`.
* If `p = 1`, then `Gᶜ` is covered by a single induced path `f 0, f 1, …, f k`. Consecutive
  vertices of this ordering are non-adjacent in `G`, and non-consecutive ones are adjacent
  in `G`. Connectivity of `G` forces `k ≥ 3` (an isolated vertex would disconnect `G`), and
  then `f 2, f 0, f 3, f 1` induce a path on four vertices in `G`, so `q ≥ 4 = 4 / p`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

namespace ProofGen.Conjecture137

open SimpleGraph

variable {α : Type*}

/-! ## Induced paths, the path number and path covers -/

/-- A labelling `f 0, f 1, …, f k` of an induced path of `G`: the vertices are pairwise
distinct, consecutive ones are adjacent, and no other pair is adjacent. -/
def IsInducedPathChain (G : SimpleGraph α) {k : ℕ} (f : Fin (k + 1) → α) : Prop :=
  Function.Injective f ∧
    (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) ∧
      (∀ i j : Fin (k + 1), G.Adj (f i) (f j) → i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- A vertex set of `G` that induces a path. -/
def IsInducedPathSet [DecidableEq α] (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∃ (k : ℕ) (f : Fin (k + 1) → α), IsInducedPathChain G f ∧ S = Finset.univ.image f

/-- The path number `path(G)`: the number of vertices of a largest induced path of `G`. -/
noncomputable def pathNumber [Fintype α] [DecidableEq α] (G : SimpleGraph α) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset α)).filter fun S => IsInducedPathSet G S).sup Finset.card

/-- A path cover of `G`: a family of pairwise disjoint nonempty vertex sets, each inducing a
path, whose union is the whole vertex set. -/
def IsPathCover [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (parts : Finset (Finset α)) : Prop :=
  (∀ P ∈ parts, P.Nonempty ∧ IsInducedPathSet G P) ∧
    parts.sup id = Finset.univ ∧
      ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q

/-! ## Elementary facts about induced paths -/

/-- A single vertex induces a path. -/
theorem isInducedPathSet_singleton [DecidableEq α] (G : SimpleGraph α) (v : α) :
    IsInducedPathSet G {v} := by
  refine ⟨0, fun _ => v, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j _
    exact Fin.ext (by omega)
  · intro i
    exact i.elim0
  · intro i j hadj
    exact absurd hadj (G.irrefl)
  · simp

/-- A vertex set inducing a path has at most `pathNumber G` vertices. -/
theorem card_le_pathNumber [Fintype α] [DecidableEq α] {G : SimpleGraph α} {S : Finset α}
    (h : IsInducedPathSet G S) :
    S.card ≤ pathNumber G := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)

/-- Consecutive indices of an induced path chain are adjacent. -/
theorem IsInducedPathChain.consecutive {G : SimpleGraph α} {k : ℕ} {f : Fin (k + 1) → α}
    (h : IsInducedPathChain G f) (i : Fin k) : G.Adj (f i.castSucc) (f i.succ) := h.2.1 i

/-- Two vertices that are adjacent in the complement are non-adjacent in the graph. -/
theorem not_adj_of_compl_adj {G : SimpleGraph α} {u v : α} (h : Gᶜ.Adj u v) : ¬ G.Adj u v :=
  ((SimpleGraph.compl_adj G u v).mp h).2

/-- In an induced path chain of `Gᶜ`, index-consecutive vertices are non-adjacent in `G`. -/
theorem not_adj_of_val_consecutive {G : SimpleGraph α} {k : ℕ} {f : Fin (k + 1) → α}
    (hcons : ∀ i : Fin k, Gᶜ.Adj (f i.castSucc) (f i.succ)) {i j : Fin (k + 1)}
    (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val) : ¬ G.Adj (f i) (f j) := by
  rcases hij with hij | hij
  · have hi : i.val < k := by have := j.isLt; omega
    have h := not_adj_of_compl_adj (G := G) (hcons ⟨i.val, hi⟩)
    rwa [show (⟨i.val, hi⟩ : Fin k).castSucc = i from Fin.ext (by simp),
      show (⟨i.val, hi⟩ : Fin k).succ = j from Fin.ext (by simp; omega)] at h
  · have hj : j.val < k := by have := i.isLt; omega
    have h := not_adj_of_compl_adj (G := G) (hcons ⟨j.val, hj⟩)
    rw [show (⟨j.val, hj⟩ : Fin k).castSucc = j from Fin.ext (by simp),
      show (⟨j.val, hj⟩ : Fin k).succ = i from Fin.ext (by simp; omega)] at h
    exact fun h' => h (G.adj_comm _ _ |>.mp h')

/-- In an induced path chain of `Gᶜ`, vertices whose indices are not consecutive are adjacent
in `G`. -/
theorem adj_of_val_not_consecutive {G : SimpleGraph α} {k : ℕ} {f : Fin (k + 1) → α}
    (hinj : Function.Injective f)
    (hid : ∀ i j : Fin (k + 1), Gᶜ.Adj (f i) (f j) → i.val + 1 = j.val ∨ j.val + 1 = i.val)
    {i j : Fin (k + 1)} (hne : i ≠ j) (hfar : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) :
    G.Adj (f i) (f j) := by
  have h1 : ¬ Gᶜ.Adj (f i) (f j) := fun hc => hfar (hid i j hc)
  have h2 : f i ≠ f j := fun he => hne (hinj he)
  by_contra hcon
  exact h1 ((SimpleGraph.compl_adj G (f i) (f j)).mpr ⟨h2, hcon⟩)

/-! ## Path covers and the path cover number -/

/-- The family of singleton vertex sets is a path cover. -/
theorem isPathCover_singletons [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    IsPathCover G (Finset.univ.image fun v => ({v} : Finset α)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
    exact ⟨Finset.singleton_nonempty v, isInducedPathSet_singleton G v⟩
  · refine Finset.eq_univ_of_forall fun v => ?_
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨{v}, ⟨v, rfl⟩, Finset.mem_singleton_self v⟩
  · intro P hP Q hQ hPQ
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hQ
    exact Finset.disjoint_singleton.mpr fun h => hPQ (by rw [h])

/-- Some cardinality is realised by a path cover. -/
theorem exists_pathCover_card [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ∃ k : ℕ, ∃ parts : Finset (Finset α), IsPathCover G parts ∧ parts.card = k :=
  ⟨_, Finset.univ.image fun v => ({v} : Finset α), isPathCover_singletons G, rfl⟩

/-- The path cover number `pathCoverNumber(G)`: the minimum number of induced paths whose
vertex sets cover all of `G` — the invariant `G.pathCoverNumber` of the conjecture. -/
noncomputable def pathCoverNumber [Fintype α] [DecidableEq α] (G : SimpleGraph α) : ℕ := by
  classical
  exact Nat.find
    (p := fun k => ∃ parts : Finset (Finset α), IsPathCover G parts ∧ parts.card = k)
    (exists_pathCover_card G)

/-- Some path cover has exactly `pathCoverNumber G` parts. -/
theorem exists_pathCover_card_eq [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ∃ parts : Finset (Finset α), IsPathCover G parts ∧ parts.card = pathCoverNumber G := by
  classical
  exact Nat.find_spec
    (p := fun k => ∃ parts : Finset (Finset α), IsPathCover G parts ∧ parts.card = k)
    (exists_pathCover_card G)

/-- Every path cover has at least one part, hence so does the minimum. -/
theorem one_le_pathCoverNumber [Fintype α] [DecidableEq α] [Nonempty α] (G : SimpleGraph α) :
    1 ≤ pathCoverNumber G := by
  classical
  obtain ⟨parts, hcov, hcard⟩ := exists_pathCover_card_eq G
  rw [← hcard]
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  rw [Finset.card_eq_zero] at h0
  rw [h0] at hcov
  have hempty : (∅ : Finset α) = Finset.univ := by simpa using hcov.2.1
  have h := Finset.univ_nonempty (α := α)
  rw [← hempty] at h
  exact Finset.not_nonempty_empty h

/-! ## A spanning induced path of the complement forces an induced `P₄` -/

/-- A walk from `v` to a different vertex starts with an edge at `v`. -/
theorem exists_adj_of_reachable {G : SimpleGraph α} {v w : α} (hvw : v ≠ w)
    (h : G.Reachable v w) : ∃ u, G.Adj v u :=
  SimpleGraph.Reachable.nonempty_neighborSet_left hvw h

/-- If `Gᶜ` has an induced path through all vertices and `G` is connected, that path has at
least four vertices. -/
theorem three_le_index_of_spanning_compl_chain [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α}
    (hG : G.Connected) {k : ℕ} {f : Fin (k + 1) → α} (hinj : Function.Injective f)
    (himg : Finset.univ.image f = Finset.univ)
    (hcons : ∀ i : Fin k, Gᶜ.Adj (f i.castSucc) (f i.succ)) : 3 ≤ k := by
  classical
  have hsurj : ∀ w, ∃ i : Fin (k + 1), f i = w := by
    intro w
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (by rw [himg]; exact Finset.mem_univ w)
    exact ⟨i, hi⟩
  have hcard : Fintype.card α = k + 1 := by
    have h := Finset.card_image_of_injective (Finset.univ : Finset (Fin (k + 1))) hinj
    rw [himg] at h
    rw [Finset.card_fin, Finset.card_univ] at h
    omega
  have hcard2 : 2 ≤ Fintype.card α := by have := Fintype.one_lt_card (α := α); omega
  by_contra hk'
  have hk : k ≤ 2 := by omega
  have hk1 : 1 ≤ k := by omega
  have hmiddle : ∀ i : Fin (k + 1), i ≠ ⟨1, by omega⟩ → i.val ≠ 1 := by
    intro i hi h
    exact hi (Fin.ext (by simp [h]))
  -- the middle vertex of the chain has no neighbour
  have hiso : ∀ w, ¬ G.Adj (f ⟨1, by omega⟩) w := by
    intro w hw
    obtain ⟨i, hi⟩ := hsurj w
    rw [← hi] at hw
    have hne : (⟨1, by omega⟩ : Fin (k + 1)) ≠ i := by
      intro he
      rw [he] at hw
      exact G.irrefl hw
    have hival : i.val = 0 ∨ i.val = 2 := by
      have := i.isLt
      have := hmiddle i hne.symm
      omega
    rcases hival with h0 | h2
    · refine not_adj_of_val_consecutive (G := G) hcons (i := ⟨1, by omega⟩) (j := i) ?_ hw
      right
      simp [h0]
    · refine not_adj_of_val_consecutive (G := G) hcons (i := ⟨1, by omega⟩) (j := i) ?_ hw
      left
      simp [h2]
  obtain ⟨w, hw⟩ := exists_ne (f ⟨1, by omega⟩)
  obtain ⟨u, hu⟩ := exists_adj_of_reachable (v := f ⟨1, by omega⟩) (w := w) hw.symm
    (hG.preconnected (f ⟨1, by omega⟩) w)
  exact hiso u hu

/-- A connected nontrivial graph whose complement has an induced path through all vertices has
an induced `P₄`: the vertices `f 2, f 0, f 3, f 1` of such a chain induce a path in `G`. -/
theorem four_le_pathNumber_of_spanning_compl_chain [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α}
    (hG : G.Connected) {k : ℕ} {f : Fin (k + 1) → α} (hinj : Function.Injective f)
    (hid : ∀ i j : Fin (k + 1), Gᶜ.Adj (f i) (f j) → i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (himg : Finset.univ.image f = Finset.univ)
    (hcons : ∀ i : Fin k, Gᶜ.Adj (f i.castSucc) (f i.succ)) : 4 ≤ pathNumber G := by
  classical
  have hk : 3 ≤ k := three_le_index_of_spanning_compl_chain hG hinj himg hcons
  have lat : ∀ (n : ℕ), n ≤ 3 → n < k + 1 := by intro n hn; omega
  set a0 : α := f ⟨0, lat 0 (by omega)⟩ with ha0
  set a1 : α := f ⟨1, lat 1 (by omega)⟩ with ha1
  set a2 : α := f ⟨2, lat 2 (by omega)⟩ with ha2
  set a3 : α := f ⟨3, lat 3 (by omega)⟩ with ha3
  have hfar : ∀ {i j : Fin (k + 1)}, i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → i ≠ j →
      G.Adj (f i) (f j) := by
    intro i j h1 h2 hne
    refine adj_of_val_not_consecutive hinj hid hne ?_
    omega
  have hclose : ∀ {i j : Fin (k + 1)}, i.val + 1 = j.val ∨ j.val + 1 = i.val →
      ¬ G.Adj (f i) (f j) := fun h => not_adj_of_val_consecutive (G := G) hcons h
  have hp20 : G.Adj a2 a0 := by
    rw [ha2, ha0]
    exact hfar (by simp) (by simp) (by simp)
  have hp03 : G.Adj a0 a3 := by
    rw [ha0, ha3]
    exact hfar (by simp) (by simp) (by simp)
  have hp31 : G.Adj a3 a1 := by
    rw [ha3, ha1]
    exact hfar (by simp) (by simp) (by simp)
  have hn23 : ¬ G.Adj a2 a3 := by
    rw [ha2, ha3]
    exact hclose (Or.inl (by simp))
  have hn21 : ¬ G.Adj a2 a1 := by
    rw [ha2, ha1]
    exact hclose (Or.inr (by simp))
  have hn01 : ¬ G.Adj a0 a1 := by
    rw [ha0, ha1]
    exact hclose (Or.inl (by simp))
  -- the labelling of the induced `P₄` in `G`
  set g : Fin 4 → α := fun i =>
    if i.val = 0 then a2 else if i.val = 1 then a0 else if i.val = 2 then a3 else a1 with hg
  have hg0 : g ⟨0, by omega⟩ = a2 := by simp [hg]
  have hg1 : g ⟨1, by omega⟩ = a0 := by simp [hg]
  have hg2 : g ⟨2, by omega⟩ = a3 := by simp [hg]
  have hg3 : g ⟨3, by omega⟩ = a1 := by simp [hg]
  have hinj' : ∀ a b : Fin (k + 1), f a = f b ↔ a = b :=
    fun a b => ⟨fun h => hinj h, fun h => by rw [h]⟩
  have hchain : IsInducedPathChain G g := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp_all
    · intro i j hadj
      fin_cases i <;> fin_cases j <;> simp_all
  have hset : IsInducedPathSet G (Finset.univ.image g) := ⟨3, g, hchain, rfl⟩
  have hcard4 : (Finset.univ.image g).card = 4 := by
    rw [Finset.card_image_of_injective _ hchain.1, Finset.card_fin]
  have := card_le_pathNumber hset
  omega

/-! ## The conjecture -/

/-- A connected nontrivial graph contains an induced path on two vertices. -/
theorem two_le_pathNumber [Fintype α] [DecidableEq α] [Nontrivial α] {G : SimpleGraph α}
    (hG : G.Connected) :
    2 ≤ pathNumber G := by
  classical
  obtain ⟨w, hw⟩ := exists_ne (Classical.arbitrary α)
  obtain ⟨u, hu⟩ := exists_adj_of_reachable (G := G) (v := Classical.arbitrary α) (w := w) hw.symm
    (hG.preconnected _ w)
  have hne : u ≠ Classical.arbitrary α := (G.ne_of_adj hu).symm
  let f : Fin 2 → α := fun i => if i.val = 0 then Classical.arbitrary α else u
  have hf0 : f ⟨0, by omega⟩ = Classical.arbitrary α := by simp [f]
  have hf1 : f ⟨1, by omega⟩ = u := by simp [f]
  have hchain : IsInducedPathChain G f := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j _
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      simp_all
    · intro i j hadj
      fin_cases i <;> fin_cases j <;> simp_all
  have hset : IsInducedPathSet G (Finset.univ.image f) := ⟨1, f, hchain, rfl⟩
  have hcard : (Finset.univ.image f).card = 2 := by
    rw [Finset.card_image_of_injective _ hchain.1, Finset.card_fin]
  have := card_le_pathNumber hset
  omega

/-- If the path cover number of `Gᶜ` is one, then `Gᶜ` contains an induced path through all
vertices, and therefore `G` has an induced path on four vertices. -/
theorem four_le_pathNumber_of_pathCoverNumber_compl_eq_one [Fintype α] [DecidableEq α]
    [Nontrivial α]
    {G : SimpleGraph α}
    (hG : G.Connected) (hp : pathCoverNumber Gᶜ = 1) : 4 ≤ pathNumber G := by
  classical
  obtain ⟨parts, hcov, hcard⟩ := exists_pathCover_card_eq Gᶜ
  rw [hp] at hcard
  obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨-, hP⟩ := hcov.1 P (Finset.mem_singleton_self P)
  have hunion : P = Finset.univ := by
    have h := hcov.2.1
    rwa [Finset.sup_singleton] at h
  rw [hunion] at hP
  obtain ⟨k, f, hchain, himg⟩ := hP
  exact four_le_pathNumber_of_spanning_compl_chain hG hchain.1 hchain.2.2 himg.symm hchain.2.1

/-- Formal statement of WOWII Conjecture 137. -/
def Conjecture137Statement : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
    G.Connected → (4 : ℝ) / (pathCoverNumber Gᶜ : ℝ) ≤ (pathNumber G : ℝ)

/-- WOWII Conjecture 137: for every finite simple connected graph `G` on at least two
vertices, `4 / pathCoverNumber(Gᶜ) ≤ path(G)`. -/
theorem conjecture137 : Conjecture137Statement := by
  intro α _ _ _ G hG
  have hp : 1 ≤ pathCoverNumber Gᶜ := one_le_pathCoverNumber Gᶜ
  have hq : 2 ≤ pathNumber G := two_le_pathNumber hG
  rcases Nat.eq_or_lt_of_le hp with hp1 | hp2
  · rw [← hp1]
    have h4 : 4 ≤ pathNumber G := four_le_pathNumber_of_pathCoverNumber_compl_eq_one hG hp1.symm
    rw [show (4 : ℝ) / ((1 : ℕ) : ℝ) = 4 by norm_num]
    exact Nat.cast_le.mpr h4
  · have hp0 : (0 : ℝ) < (pathCoverNumber Gᶜ : ℝ) := Nat.cast_pos.mpr (by omega)
    have h42 : (4 : ℝ) / (pathCoverNumber Gᶜ : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hp0]
      have hnat : 4 ≤ 2 * pathCoverNumber Gᶜ := by omega
      calc (4 : ℝ) = ((4 : ℕ) : ℝ) := (Nat.cast_ofNat (n := 4)).symm
        _ ≤ ((2 * pathCoverNumber Gᶜ : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        _ = 2 * (pathCoverNumber Gᶜ : ℝ) := Nat.cast_mul 2 _
    exact le_trans h42 (Nat.cast_le.mpr hq)

end ProofGen.Conjecture137
