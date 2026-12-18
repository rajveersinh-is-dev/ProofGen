module

public import ProofGen.Erdos479.Phase7MonomialAndAlignment

/-!
# Erdős Problem 479: Phase 306 audit of `ExpFamAP` (audit lemmas only)

Two audit lemmas for the `ExpFamAP` alternative:

1. `not_ExpFamAP_neg_two`: `ExpFamAP (-2)` is false. `ExpFamAP` is strictly stronger
   than the goal (it implies `(solutionSet k).Infinite`), and at `k = -2` every odd
   element of `A (-2)` equals `1`, so no odd divisor witness can exist.
2. `NAPUnbounded_iff_unbounded_odd_mem_A`: `NAPUnbounded k` is exactly the statement
   that `A k` contains odd elements of unbounded size. The forward direction uses the
   alignment criterion `mem_A_of_dvd_and_orderAlign`; the backward direction takes the
   freely chosen exponent `s := Q`, for which the alignment congruences are reflexive.

These are audit lemmas only: they establish no infinitude. Erdős 479 remains OPEN.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- `ExpFamAP (-2)` is FALSE. Since `ExpFamAP` implies `ExpFamSeq` for some exponent
sequence, and `ExpFamSeq (-2) s` fails for every `s` (every odd element of `A (-2)`
equals `1`), the alternative is refuted at `k = -2`. -/
theorem not_ExpFamAP_neg_two : ¬ ExpFamAP (-2) := by
  intro h
  obtain ⟨s, hs⟩ := ExpFamAP_implies_ExpFamSeq h
  exact not_ExpFamSeq_neg_two s hs

/-- `NAPUnbounded k` holds exactly when `A k` contains odd elements of unbounded size.

Forward: a witness `⟨s, Q, hQodd, hB, hQdvd, halign⟩` yields `Q ∈ A k` by the alignment
criterion `mem_A_of_dvd_and_orderAlign`. Backward: given such a `Q ∈ A k`, take the
exponent `s := Q`; the divisibility is `Q ∈ A k` and the alignment congruences
`Q ≡ Q [MOD orderOf (2 : ZMod (p ^ e))]` are reflexive. -/
theorem NAPUnbounded_iff_unbounded_odd_mem_A {k : ℤ} :
    NAPUnbounded k ↔ ∀ B : ℕ, ∃ Q : ℕ, Odd Q ∧ B < Q ∧ Q ∈ A k := by
  constructor
  · intro h B
    obtain ⟨s, Q, hQodd, hB, hQdvd, halign⟩ := h B
    exact ⟨Q, hQodd, hB, mem_A_of_dvd_and_orderAlign hQodd hQdvd halign⟩
  · intro h B
    obtain ⟨Q, hQodd, hB, hQA⟩ := h B
    exact ⟨Q, Q, hQodd, hB, hQA.2, fun _ _ _ _ _ _ => Nat.ModEq.refl Q⟩

end ProofGen.Erdos479
