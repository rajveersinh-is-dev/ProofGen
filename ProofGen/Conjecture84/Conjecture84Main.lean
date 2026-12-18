module

public import ProofGen.Conjecture84.Conjecture84
public import ProofGen.Conjecture84.Conjecture84Lemmas
public import ProofGen.Conjecture84.Conjecture84Cases
public import ProofGen.Conjecture84.Conjecture84Rad2
public import ProofGen.Conjecture84.Conjecture84Rad3
public import ProofGen.Conjecture84.Conjecture84Rad4
public import ProofGen.Conjecture84.Conjecture84Rad4Ecc5
public import ProofGen.Conjecture84.Conjecture84Ecc2rMinus3
public import ProofGen.Conjecture84.Conjecture84Rad4Ecc4
public import ProofGen.Conjecture84.Conjecture84CoreHelpers
public import ProofGen.Conjecture84.Conjecture84Trees
public import ProofGen.Conjecture84.Conjecture84DiamBound
public import ProofGen.Conjecture84.Conjecture84General
public import ProofGen.Conjecture84.Conjecture84CutVertex

/-!
# Written on the Wall II — Conjecture 84: Unified Verified Regimes

Combines all machine-verified proofs for WOWII Conjecture 84:
1. `conjecture84_minDegree_two` (`2 ≤ G.minDegree`)
2. `conjecture84_case_radius_le_one` (`(radius G).toNat ≤ 1`)
3. `conjecture84_rad2_minDeg1` (`G.minDegree = 1` and `(radius G).toNat = 2`)
4. `conjecture84_rad3_minDeg1` (`G.minDegree = 1` and `(radius G).toNat = 3`)
5. `conjecture84_rad4_minDeg1` (`G.minDegree = 1` and `(radius G).toNat = 4`, full `ecc(v) ≥ 6`, `= 5`, `= 4` proof)
6. `conjecture84_of_two_rad_sub_one_le_diam` (`2 * (radius G).toNat - 1 ≤ G.diam`)
7. `conjecture84_isTree` (`G.IsTree`)
8. `two_mul_rad_le_tree_of_leaf_ecc` (leaf `u` with neighbor `v` and `2 * rad - 2 ≤ ecc(v)`)
9. `conjecture84_rad_ge_four_of_ecc_eq_two_mul_rad_sub_three` (`rad ≥ 4`, `δ(G) = 1`, `ecc(v) = 2 * rad - 3`)
10. `rad_le_diam_sub_one_of_rad_ge_two` (`δ(G) = 1`, `rad ≥ 2` ⇒ `rad + 1 ≤ diam`)
-/

@[expose] public section

namespace ProofGen.Conjecture84

open SimpleGraph

set_option linter.unusedDecidableInType false in
/-- Unified machine-verified theorem for WOWII Conjecture 84 across all
verified regimes (`δ(G) ≥ 2`, `rad(G) ≤ 4`, `2 * rad(G) - 1 ≤ diam(G)`, `G.IsTree`,
and `2 * rad(G) - 3 ≤ ecc(v)`). -/
theorem conjecture84_verified_regimes
    {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hδ : 0 < G.minDegree)
    (hregime :
      2 ≤ G.minDegree ∨
      (radius G).toNat ≤ 4 ∨
      2 * (radius G).toNat - 1 ≤ G.diam ∨
      G.IsTree ∨
      (∃ u v : α, G.Adj u v ∧ (∀ w, G.Adj u w → w = v) ∧
        2 * (radius G).toNat - 3 ≤ (eccentricity G v).toNat)) :
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  rcases hregime with h2 | hrad | hdiam | htree | ⟨u, v, huv, huniq, hecc⟩
  · exact conjecture84_minDegree_two G hconn h2
  · by_cases hmin2 : 2 ≤ G.minDegree
    · exact conjecture84_minDegree_two G hconn hmin2
    · have hmin1 : G.minDegree = 1 := by omega
      rcases Nat.lt_or_eq_of_le hrad with hlt4 | heq4
      · rcases Nat.lt_or_eq_of_le (by omega : (radius G).toNat ≤ 3) with hlt3 | heq3
        · rcases Nat.lt_or_eq_of_le (by omega : (radius G).toNat ≤ 2) with hlt2 | heq2
          · exact conjecture84_case_radius_le_one G hconn hδ (by omega)
          · exact conjecture84_rad2_minDeg1 G hconn hmin1 heq2
        · exact conjecture84_rad3_minDeg1 G hconn hmin1 heq3
      · exact conjecture84_rad4_minDeg1 G hconn hmin1 heq4
  · exact conjecture84_of_two_rad_sub_one_le_diam G hconn hδ hdiam
  · exact conjecture84_isTree G htree hδ
  · by_cases hecc2 : 2 * (radius G).toNat - 2 ≤ (eccentricity G v).toNat
    · have h2rad : 2 * (radius G).toNat ≤ largestInducedTreeSize G :=
        two_mul_rad_le_tree_of_leaf_ecc G hconn huv huniq hecc2
      have hδ1 : (1 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hδ
      have hδpos : (0 : ℝ) < (G.minDegree : ℝ) := lt_of_lt_of_le zero_lt_one hδ1
      have hrad0 : (0 : ℝ) ≤ ((radius G).toNat : ℝ) := by positivity
      have h2radR : 2 * ((radius G).toNat : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
        exact_mod_cast h2rad
      have hdiv : 2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤
          2 * ((radius G).toNat : ℝ) := by
        rw [div_le_iff₀ hδpos]
        nlinarith
      exact le_trans hdiv h2radR
    · by_cases hmin2 : 2 ≤ G.minDegree
      · exact conjecture84_minDegree_two G hconn hmin2
      · have hmin1 : G.minDegree = 1 := by omega
        by_cases hrad4 : (radius G).toNat ≤ 4
        · rcases Nat.lt_or_eq_of_le hrad4 with hlt4 | heq4
          · rcases Nat.lt_or_eq_of_le (by omega : (radius G).toNat ≤ 3) with hlt3 | heq3
            · rcases Nat.lt_or_eq_of_le (by omega : (radius G).toNat ≤ 2) with hlt2 | heq2
              · exact conjecture84_case_radius_le_one G hconn hδ (by omega)
              · exact conjecture84_rad2_minDeg1 G hconn hmin1 heq2
            · exact conjecture84_rad3_minDeg1 G hconn hmin1 heq3
          · exact conjecture84_rad4_minDeg1 G hconn hmin1 heq4
        · have hecc3 : (eccentricity G v).toNat = 2 * (radius G).toNat - 3 := by omega
          have h2rad : 2 * (radius G).toNat ≤ largestInducedTreeSize G :=
            conjecture84_rad_ge_four_of_ecc_eq_two_mul_rad_sub_three
              G hconn hmin1 (by omega) rfl huv huniq hecc3
          have h2radR : 2 * ((radius G).toNat : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
            exact_mod_cast h2rad
          rw [hmin1]
          norm_num
          linarith

/-- **WOWII Conjecture 84, proved unconditionally.** For every finite simple
connected graph `G` on a nontrivial vertex type with `0 < δ(G)`,
`2 * rad(G) / δ(G) ≤ tree(G)`. This is `conjecture84_unconditional` from
`ProofGen.Conjecture84CutVertex`, which combines Gebendorfer's Cut-Vertex
Theorem (`wowii84-lean`, Apache-2.0) with the locally proved Erdős–Saks–Sós
bound. The conditional regime theorem `conjecture84_verified_regimes` remains
available as a separate, finer-grained result. -/
theorem conjecture84 : Conjecture84Statement := conjecture84_unconditional

end ProofGen.Conjecture84
