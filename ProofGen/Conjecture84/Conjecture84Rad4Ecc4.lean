module

public import ProofGen.Conjecture84.Conjecture84Rad4
public import ProofGen.Conjecture84.Conjecture84Rad4Ecc5
public import ProofGen.Conjecture84.Conjecture84Rad4Ecc4CaseA3
public import ProofGen.Conjecture84.Conjecture84Rad4Ecc4CaseA1
public import ProofGen.Conjecture84.Conjecture84Rad4Ecc4CaseBranch

/-!
# WOWII Conjecture 84: Complete Proof of `rad(G) = 4, δ(G) = 1`

Unifies all three eccentricity regimes for a leaf `u` with unique neighbor `v`
in a connected graph `G` with `rad(G) = 4` and `δ(G) = 1`:
1. `ecc(v) ≥ 6`: `conjecture84_rad4_minDeg1_of_ecc_ge_six` (`Conjecture84Rad4.lean`).
2. `ecc(v) = 5`: `conjecture84_rad4_minDeg1_of_ecc_eq_five` (`Conjecture84Rad4Ecc5.lean`).
3. `ecc(v) = 4`: `eight_le_of_rad4_ecc4`, combining:
   - `CaseA3.lean` (`q₁ = a₃`),
   - `CaseA1.lean` (`q₁ = a₁`),
   - `CaseBranch.lean` (`q₁ ∉ {a₁, a₃}`).
-/

@[expose] public section

namespace ProofGen.Conjecture84

open SimpleGraph

/-- **Main `rad = 4, δ = 1, ecc(v) = 4` theorem**:
if `G` is connected, `rad(G) = 4`, and `u` is a leaf with unique neighbor `v` of eccentricity `4`,
then `8 ≤ largestInducedTreeSize G`. -/
theorem eight_le_of_rad4_ecc4 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [Nonempty α] [DecidableRel G.Adj]
    (hconn : G.Connected) (hrad : (radius G).toNat = 4)
    {u v : α} (huv : G.Adj u v) (huniq : ∀ x, G.Adj u x → x = v)
    (hecc : (eccentricity G v).toNat = 4) :
    8 ≤ largestInducedTreeSize G := by
  obtain ⟨T0⟩ := obtain_T0Setup G hconn huv huniq hecc
  obtain ⟨Q⟩ := obtain_arm4_of_rad4 G hconn hrad T0.a2
  by_cases hq3 : Q.q1 = T0.a3
  · exact eight_le_of_arm4_a3 G hconn huv huniq T0 Q hq3
  · by_cases hq1 : Q.q1 = T0.a1
    · exact eight_le_of_arm4_a1 G hconn huv huniq hrad T0 Q hq1
    · exact eight_le_of_arm4_branch G hconn huv huniq hrad T0 Q hq1 hq3

/-- **Complete `rad(G) = 4, δ(G) = 1` theorem for WOWII Conjecture 84**:
every connected finite nontrivial graph with `minDegree = 1` and `radius = 4` satisfies
`2 * rad(G) / δ(G) ≤ tree(G)`. -/
theorem conjecture84_rad4_minDeg1 {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hconn : G.Connected) (hmin : G.minDegree = 1) (hrad : (radius G).toNat = 4) :
    2 * ((radius G).toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by
  have : Nonempty α := hconn.nonempty
  obtain ⟨u, hdeg_u⟩ := G.exists_minimal_degree_vertex
  have hu1 : G.degree u = 1 := hdeg_u.symm.trans hmin
  obtain ⟨v, huv, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hu1
  have hrad_ne_top : radius G ≠ ⊤ := radius_ne_top G hconn
  have hecc_ne_top : eccentricity G v ≠ ⊤ := eccentricity_ne_top G hconn v
  have hle_ecc : radius G ≤ eccentricity G v := Finset.inf_le (Finset.mem_univ v)
  have h4_le_ecc : 4 ≤ (eccentricity G v).toNat := by
    rw [← hrad]
    exact ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat hecc_ne_top] using hle_ecc)
  by_cases hecc6 : 6 ≤ (eccentricity G v).toNat
  · have hecc6_enat : (6 : ℕ∞) ≤ eccentricity G v := by
      rw [← ENat.natCast_toNat hecc_ne_top]
      exact Nat.cast_le.mpr hecc6
    exact conjecture84_rad4_minDeg1_of_ecc_ge_six G hconn hmin hrad huv huniq hecc6_enat
  · have h8 : 8 ≤ largestInducedTreeSize G := by
      by_cases hecc5 : (eccentricity G v).toNat = 5
      · exact conjecture84_rad4_minDeg1_of_ecc_eq_five G hconn hmin hrad huv huniq hecc5
      · have hecc4 : (eccentricity G v).toNat = 4 := by omega
        exact eight_le_of_rad4_ecc4 G hconn hrad huv huniq hecc4
    have h8R : (8 : ℝ) ≤ (largestInducedTreeSize G : ℝ) := by exact_mod_cast h8
    rw [hrad, hmin]
    norm_num
    linarith

end ProofGen.Conjecture84
