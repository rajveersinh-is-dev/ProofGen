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

public import ProofGen.Conjecture392e.Graph
public import Mathlib.Tactic

/-!
ProofGen/Conjecture392e/Matching — `μ(C) = 9` and `μ(C[N(A₂)]) = 0`

A matching uses at most four edges inside each nine-vertex block and at most one edge at the
hub, so `μ(C) ≤ 9`; an explicit nine-edge matching gives equality.  `N(A₂)` is independent, so
its induced subgraph has matching number zero.
-/

@[expose] public section

namespace ProofGen.WOWII392e

open SimpleGraph

/-! ## The matching number of `C` -/

/-- Any edge of `C` that does not lie inside one of the two blocks is incident with the hub.
Structural proof: no vertex outside `B1 ∪ B2 ∪ {0}` has a neighbour, except `p`, whose only
neighbour is `h`. -/
theorem zero_endpoint_of_outside (p : Fin 20 × Fin 20) (hadj : C.Adj p.1 p.2)
    (h1 : ¬ (p.1 ∈ B1 ∧ p.2 ∈ B1)) (h2 : ¬ (p.1 ∈ B2 ∧ p.2 ∈ B2)) :
    p.1 = 0 ∨ p.2 = 0 := by
  obtain ⟨a, b⟩ := p
  by_contra hcon
  push_neg at hcon
  obtain ⟨hp1, hp2⟩ := hcon
  have hmem : a ∈ B1 ∪ B2 ∪ ({0, 1} : Finset (Fin 20)) := by
    rw [parts_cover]
    exact Finset.mem_univ _
  have hadjn : b ∈ nbrs a := by simpa [nbrs] using hadj
  rcases Finset.mem_union.mp hmem with hB | h01
  · rcases Finset.mem_union.mp hB with hB1 | hB2
    · by_cases h8 : a = (8 : Fin 20)
      · subst h8
        rw [nbrs_eight] at hadjn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hadjn
        rcases hadjn with h | h | h
        · exact hp2 h
        · subst h
          exact h1 ⟨by decide, by decide⟩
        · subst h
          exact h1 ⟨by decide, by decide⟩
      · exact h1 ⟨hB1, nbrs_in_B1 a hB1 h8 hadjn⟩
    · by_cases h17 : a = (17 : Fin 20)
      · subst h17
        rw [nbrs_seventeen] at hadjn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hadjn
        rcases hadjn with h | h | h
        · exact hp2 h
        · subst h
          exact h2 ⟨by decide, by decide⟩
        · subst h
          exact h2 ⟨by decide, by decide⟩
      · exact h2 ⟨hB2, nbrs_in_B2 a hB2 h17 hadjn⟩
  · rcases Finset.mem_insert.mp h01 with h | h
    · exact hp1 h
    · rw [Finset.mem_singleton] at h
      subst h
      rw [nbrs_one] at hadjn
      exact hp2 (by simpa using hadjn)

/-- The matching number of `C` is at most nine: a matching uses at most four edges inside each
block and at most one edge touching the hub. -/
theorem matching_card_le_nine (E : Finset (Fin 20 × Fin 20)) (hE : IsMatchingPairSet C E) :
    E.card ≤ 9 := by
  obtain ⟨hadj, hdisj⟩ := hE
  have hcover :
      E.filter (fun p => p.1 ∈ B1 ∧ p.2 ∈ B1) ∪ E.filter (fun p => p.1 ∈ B2 ∧ p.2 ∈ B2) ∪
        E.filter (fun p => ¬ (p.1 ∈ B1 ∧ p.2 ∈ B1) ∧ ¬ (p.1 ∈ B2 ∧ p.2 ∈ B2)) = E := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hd12 : Disjoint (E.filter (fun p => p.1 ∈ B1 ∧ p.2 ∈ B1))
      (E.filter (fun p => p.1 ∈ B2 ∧ p.2 ∈ B2)) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    exact (Finset.disjoint_left.mp parts_disjoint₁) hp1.2.1 hp2.2.1
  have hd3 : Disjoint (E.filter (fun p => p.1 ∈ B1 ∧ p.2 ∈ B1) ∪
      E.filter (fun p => p.1 ∈ B2 ∧ p.2 ∈ B2))
      (E.filter (fun p => ¬ (p.1 ∈ B1 ∧ p.2 ∈ B1) ∧ ¬ (p.1 ∈ B2 ∧ p.2 ∈ B2))) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp3
    simp only [Finset.mem_union, Finset.mem_filter] at hp hp3
    rcases hp with h | h
    · exact hp3.2.1 h.2
    · exact hp3.2.2 h.2
  have hcard : E.card = (E.filter (fun p => p.1 ∈ B1 ∧ p.2 ∈ B1)).card +
      (E.filter (fun p => p.1 ∈ B2 ∧ p.2 ∈ B2)).card +
      (E.filter (fun p => ¬ (p.1 ∈ B1 ∧ p.2 ∈ B1) ∧ ¬ (p.1 ∈ B2 ∧ p.2 ∈ B2))).card := by
    conv_lhs => rw [← hcover]
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd12]
  have hpair2 : ∀ p ∈ E, ({p.1, p.2} : Finset (Fin 20)).card = 2 := by
    intro p hp
    have hne : p.1 ≠ p.2 := fun h => C.loopless.irrefl p.1 (h ▸ hadj p hp)
    simp [hne]
  have hdisj_v : ∀ p ∈ E, ∀ q ∈ E, p ≠ q →
      Disjoint ({p.1, p.2} : Finset (Fin 20)) ({q.1, q.2} : Finset (Fin 20)) := by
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
  have key : ∀ (F : Finset (Fin 20 × Fin 20)) (Blk : Finset (Fin 20)), Blk.card = 9 →
      (∀ p ∈ F, p.1 ∈ Blk ∧ p.2 ∈ Blk) → F ⊆ E → F.card ≤ 4 := by
    intro F Blk hBcard hFB hFE
    have hdj : ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
        Disjoint ({p.1, p.2} : Finset (Fin 20)) ({q.1, q.2} : Finset (Fin 20)) :=
      fun p hp q hq hpq => hdisj_v p (hFE hp) q (hFE hq) hpq
    have hcu : (F.biUnion (fun p => ({p.1, p.2} : Finset (Fin 20)))).card = 2 * F.card := by
      rw [Finset.card_biUnion hdj]
      have hconst : ∀ p ∈ F, ({p.1, p.2} : Finset (Fin 20)).card = 2 :=
        fun p hp => hpair2 p (hFE hp)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      omega
    have hsub : F.biUnion (fun p => ({p.1, p.2} : Finset (Fin 20))) ⊆ Blk := by
      intro x hx
      obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hFB p hp).1
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact (hFB p hp).2
    have hle := Finset.card_le_card hsub
    rw [hcu, hBcard] at hle
    omega
  have hb1 : (E.filter (fun p => p.1 ∈ B1 ∧ p.2 ∈ B1)).card ≤ 4 := by
    refine key _ B1 B1_card ?_ (Finset.filter_subset _ _)
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hb2 : (E.filter (fun p => p.1 ∈ B2 ∧ p.2 ∈ B2)).card ≤ 4 := by
    refine key _ B2 B2_card ?_ (Finset.filter_subset _ _)
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hb3 : (E.filter (fun p => ¬ (p.1 ∈ B1 ∧ p.2 ∈ B1) ∧
      ¬ (p.1 ∈ B2 ∧ p.2 ∈ B2))).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    rintro p hp q hq
    have hpE : p ∈ E := Finset.filter_subset _ _ hp
    have hqE : q ∈ E := Finset.filter_subset _ _ hq
    obtain ⟨hpA, hpB⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨hqA, hqB⟩ := (Finset.mem_filter.mp hq).2
    have hpz : p.1 = 0 ∨ p.2 = 0 := zero_endpoint_of_outside p (hadj p hpE) hpA hpB
    have hqz : q.1 = 0 ∨ q.2 = 0 := zero_endpoint_of_outside q (hadj q hqE) hqA hqB
    by_contra hpq
    obtain ⟨h11, h12, h21, h22⟩ := hdisj p hpE q hqE hpq
    rcases hpz with h | h <;> rcases hqz with h' | h'
    · exact h11 (by rw [h, h'])
    · exact h12 (by rw [h, h'])
    · exact h21 (by rw [h, h'])
    · exact h22 (by rw [h, h'])
  omega

/-- The matching number of `C` is at most `9`. -/
theorem mu_le : MatchingNumber C ≤ 9 := by
  have hne : ({k : ℕ | ∃ E : Finset (Fin 20 × Fin 20), IsMatchingPairSet C E ∧ E.card = k} :
      Set ℕ).Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp
  refine csSup_le hne ?_
  rintro k ⟨E, hE, rfl⟩
  exact matching_card_le_nine E hE

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-- An explicit matching with nine edges. -/
theorem matching_nine : IsMatchingPairSet C
    ({((0 : Fin 20), 8), ((2 : Fin 20), 4), ((3 : Fin 20), 5), ((6 : Fin 20), 7), ((9 : Fin 20), 10),
      ((12 : Fin 20), 13), ((14 : Fin 20), 19), ((15 : Fin 20), 16), ((17 : Fin 20), 18)} :
      Finset (Fin 20 × Fin 20)) := by
  unfold IsMatchingPairSet
  decide

end

/-- The matching number of `C` is exactly `9`. -/
theorem mu_eq : MatchingNumber C = 9 := by
  refine le_antisymm mu_le ?_
  have hbd : BddAbove
      {k : ℕ | ∃ E : Finset (Fin 20 × Fin 20), IsMatchingPairSet C E ∧ E.card = k} := by
    refine ⟨10, ?_⟩
    rintro k ⟨E, hE, hk⟩
    rw [← hk]
    exact le_trans (matching_card_le_nine E hE) (by norm_num)
  have hmem : 9 ∈ {k : ℕ | ∃ E : Finset (Fin 20 × Fin 20), IsMatchingPairSet C E ∧ E.card = k} :=
    ⟨_, matching_nine, by decide⟩
  have := le_csSup hbd hmem
  simpa [MatchingNumber] using this

/-- `N(A₂)` spans no edge, so its induced subgraph has matching number zero. -/
theorem mu_na2_zero : MatchingNumber (C.induce (↑NA2 : Set (Fin 20))) = 0 := by
  have hne : ({k : ℕ | ∃ E : Finset (↥(↑NA2 : Set (Fin 20)) × ↥(↑NA2 : Set (Fin 20))),
      IsMatchingPairSet (C.induce (↑NA2 : Set (Fin 20))) E ∧ E.card = k} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp
  have hle : MatchingNumber (C.induce (↑NA2 : Set (Fin 20))) ≤ 0 := by
    refine csSup_le hne ?_
    rintro k ⟨E, hE, rfl⟩
    have hempty : E = ∅ := by
      ext p
      constructor
      · intro hp
        exact absurd (hE.1 p hp) (NA2_independent p.1 p.1.2 p.2 p.2.2)
      · intro hp
        exact absurd hp (by simp)
    rw [hempty]
    simp
  omega


end ProofGen.WOWII392e
