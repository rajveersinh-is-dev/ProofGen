module

public import ProofGen.Conjecture84
public import ProofGen.Conjecture84Lemmas
public import ProofGen.Conjecture84Cases
public import ProofGen.Conjecture84Rad2

/-!
# Written on the Wall II — Conjecture 84: Unified Verified Regimes

Combines our machine-verified proofs for WOWII Conjecture 84:
1. `conjecture84_minDegree_two` (`2 ≤ G.minDegree`)
2. `conjecture84_case_radius_le_one` (`(radius G).toNat ≤ 1`)
3. `conjecture84_rad2_minDeg1` (`G.minDegree = 1` and `(radius G).toNat = 2`)

Together, these establish WOWII Conjecture 84 unconditionally whenever
`2 ≤ G.minDegree ∨ (radius G).toNat ≤ 2`.
-/

@[expose] public section

namespace ProofGen.Conjecture84

open SimpleGraph

/-- Unified machine-verified theorem for WOWII Conjecture 84 across all
`δ(G) ≥ 2` and `rad(G) ≤ 2` regimes. -/
theorem conjecture84_verified_regimes
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hδ : 0 < G.minDegree)
    (hregime : 2 ≤ G.minDegree ∨ (radius G).toNat ≤ 2) :
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  rcases hregime with h2 | hrad
  · exact conjecture84_minDegree_two G hconn h2
  · by_cases hmin2 : 2 ≤ G.minDegree
    · exact conjecture84_minDegree_two G hconn hmin2
    · have hmin1 : G.minDegree = 1 := by omega
      rcases Nat.lt_or_eq_of_le hrad with hlt2 | heq2
      · have hle1 : (radius G).toNat ≤ 1 := by omega
        exact conjecture84_case_radius_le_one G hconn hδ hle1
      · exact conjecture84_rad2_minDeg1 G hconn hmin1 heq2

end ProofGen.Conjecture84
