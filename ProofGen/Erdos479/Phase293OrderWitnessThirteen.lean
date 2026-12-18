module

public import ProofGen.Erdos479.Phase255SignedLinearL2
public import ProofGen.Erdos479.Phase237SignedEquid2

/-!
# Erdős Problem 479: Phase 293 — the order-witness inequality fails at `p = 13`

At `p = 13`, `k = 4`, the order-witness count is at most the hit count
`ν(13) = 1`, while `φ(ord₁₃(4)) = φ(6) = 2`.  Hence the per-prime inequality
`φ(ord_p(4)) ≤ orderWitnessCountFour p`, which underlies
`OrderWitnessSupplyFour255`, fails at the single prime `p = 13`.

This is a **single-prime** failure only.  `OrderWitnessSupplyFour255` is an
*eventual* statement (`∀ᶠ p in atTop`), so one counterexample does not refute it.
If it did hold, it would refute the tail `SignedFourTail252` (an eventual
`φ_p`-sized order-witness supply forces `mainTermFour 4 p ≥ 1` eventually,
contradicting `mainTermFour 4 p < 1`), so it cannot close the `k = 4` wall.
Erdős 479 remains **OPEN**.

The count is bounded through `orderWitnessCountFour_le_nuFour255`; the exact
values `ν(13) = 1` and `φ(ord₁₃(4)) = 2` are `nuFour_four_thirteen237` and
`totient_ordFour_thirteen237`.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- At `p = 13` the order-witness count is strictly below `φ(ord₁₃(4))`, so the
per-prime inequality behind `OrderWitnessSupplyFour255` fails there. -/
theorem not_orderWitness_thirteen :
    ¬ (Nat.totient (ordFour 13) : ℝ) ≤ (orderWitnessCountFour 13 : ℝ) := by
  -- `13` is admissible at `k = 4`: it is an odd prime.
  have hadm : 13 ∈ admissibleFourPrimes (4 : ℤ) :=
    mem_admissibleFourPrimes_four237.mpr ⟨by norm_num, by norm_num⟩
  -- Step 2.3: every order witness is a hit, so the count is at most `ν(13)`.
  have hle : orderWitnessCountFour 13 ≤ nuFour (4 : ℤ) 13 :=
    orderWitnessCountFour_le_nuFour255 hadm
  -- Exact values at `p = 13`: `ν(13) = 1` and `φ(ord₁₃(4)) = φ(6) = 2`.
  have hnu : nuFour (4 : ℤ) 13 = 1 := nuFour_four_thirteen237
  have hφ : Nat.totient (ordFour 13) = 2 := totient_ordFour_thirteen237
  -- Therefore the count is `≤ 1 < 2 = φ(ord₁₃(4))`.
  have hlt : orderWitnessCountFour 13 < Nat.totient (ordFour 13) := by
    rw [hφ]
    have h1 : orderWitnessCountFour 13 ≤ 1 := by rwa [hnu] at hle
    omega
  -- Cast the strict inequality to `ℝ` and close by linear arithmetic.
  have hltR : (orderWitnessCountFour 13 : ℝ) < (Nat.totient (ordFour 13) : ℝ) := by
    exact_mod_cast hlt
  intro hcon
  linarith

end ProofGen.Erdos479
