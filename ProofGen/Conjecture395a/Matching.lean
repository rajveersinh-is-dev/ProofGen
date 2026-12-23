/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import ProofGen.Conjecture395a.Graph

/-!
ProofGen/Conjecture395a/Matching - matching-number bounds for WOWII 395a

`V \ A_δ` has nineteen vertices, so its induced subgraph has matching number at most nine.
`N(A₂)` is independent, so its induced subgraph has matching number zero.
-/

@[expose] public section

namespace ProofGen.WOWII395a

open SimpleGraph

set_option linter.style.longLine false

/-- A finset of ordered pairs is a set of pairwise disjoint edges of `H`: the number of its
elements is the number of edges of the matching. -/
def IsMatchingPairSet {W : Type*} (H : SimpleGraph W) (E : Finset (W × W)) : Prop :=
  (∀ p ∈ E, H.Adj p.1 p.2) ∧
    ∀ p ∈ E, ∀ q ∈ E, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- The matching number: the largest number of pairwise disjoint edges. -/
noncomputable def MatchingNumber {W : Type*} [Fintype W] (H : SimpleGraph W) : ℕ :=
  sSup {k : ℕ | ∃ E : Finset (W × W), IsMatchingPairSet H E ∧ E.card = k}

/-- Every matching in a finite graph uses at most half as many edges as vertices. -/
theorem matching_card_le_two_mul {W : Type*} [Fintype W]
    {H : SimpleGraph W} (E : Finset (W × W)) (hE : IsMatchingPairSet H E) :
    2 * E.card ≤ Fintype.card W := by
  classical
  obtain ⟨hadj, hdisj⟩ := hE
  have hpair : ∀ p ∈ E, ({p.1, p.2} : Finset W).card = 2 := by
    intro p hp
    have hne : p.1 ≠ p.2 := fun h => H.loopless.irrefl p.1 (h ▸ hadj p hp)
    simp [hne]
  have hdisj_v : ∀ p ∈ E, ∀ q ∈ E, p ≠ q →
      Disjoint ({p.1, p.2} : Finset W) ({q.1, q.2} : Finset W) := by
    intro p hp q hq hpq
    obtain ⟨h11, h12, h21, h22⟩ := hdisj p hp q hq hpq
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact h11 (hx.symm.trans hy)
    · exact h12 (hx.symm.trans hy)
    · exact h21 (hx.symm.trans hy)
    · exact h22 (hx.symm.trans hy)
  have hcu : (E.biUnion (fun p => ({p.1, p.2} : Finset W))).card = 2 * E.card := by
    rw [Finset.card_biUnion hdisj_v]
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul]
    omega
  have hsub : E.biUnion (fun p => ({p.1, p.2} : Finset W)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [hcu, Finset.card_univ] at hle
  exact hle

/-- The matching number of an induced subgraph whose vertex set has cardinal at most `2m + 1`
is at most `m`. -/
theorem matchingNumber_le_of_card_le {W : Type*} [Fintype W]
    (H : SimpleGraph W) {m : ℕ} (hcard : Fintype.card W ≤ 2 * m + 1) :
    MatchingNumber H ≤ m := by
  classical
  have hne : ({k : ℕ | ∃ E : Finset (W × W), IsMatchingPairSet H E ∧ E.card = k} :
      Set ℕ).Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp
  refine csSup_le hne ?_
  rintro k ⟨E, hE, rfl⟩
  have h2 := matching_card_le_two_mul E hE
  omega

/-- `V \ A_δ` has nineteen vertices, so its induced subgraph has matching number at most nine. -/
theorem mu1_le_nine :
    MatchingNumber (C.induce (↑(Finset.univ \ Ad) : Set (Fin 33))) ≤ 9 := by
  refine matchingNumber_le_of_card_le _ ?_
  have hcard : Fintype.card (↥(↑(Finset.univ \ Ad) : Set (Fin 33))) = 19 := by
    rw [← Set.toFinset_card]
    have hto : ((↑(Finset.univ \ Ad) : Set (Fin 33))).toFinset = Finset.univ \ Ad := by
      ext v
      simp
    rw [hto, Finset.card_sdiff_of_subset (Finset.subset_univ Ad),
      Finset.card_univ, Fintype.card_fin, Ad_card]
  omega

/-- `N(A₂)` spans no edge, so its induced subgraph has matching number zero. -/
theorem mu_na2_zero :
    MatchingNumber (C.induce (↑NA2 : Set (Fin 33))) = 0 := by
  have hne : ({k : ℕ | ∃ E : Finset ((↥(↑NA2 : Set (Fin 33))) × (↥(↑NA2 : Set (Fin 33)))),
      IsMatchingPairSet (C.induce (↑NA2 : Set (Fin 33))) E ∧ E.card = k} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp
  have hle : MatchingNumber (C.induce (↑NA2 : Set (Fin 33))) ≤ 0 := by
    refine csSup_le hne ?_
    rintro k ⟨E, hE, rfl⟩
    have hempty : E = ∅ := by
      ext p
      constructor
      · intro hp
        have hadj : C.Adj p.1.1 p.2.1 := hE.1 p hp
        exact absurd hadj (NA2_independent p.1.1 p.1.2 p.2.1 p.2.2)
      · intro hp
        simp at hp
    rw [hempty]
    simp
  omega

end ProofGen.WOWII395a
