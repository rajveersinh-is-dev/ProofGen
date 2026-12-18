# Phase 290 — Final Report

**Module:** [`Phase290APSecMomentDiagonal.lean`](../../ProofGen/Erdos479/Phase290APSecMomentDiagonal.lean)
**Plan:** `APSecMomentHyp` scout Move 1 (principal-character diagonal).

## What was done

The diagonal (principal-character) part of the AP second moment is now bounded
unconditionally:

```lean
theorem sum_principal_sq_div_totient_le {Cψ : ℝ} {X0 : ℕ}
    (hψ : ∀ X : ℕ, X0 ≤ X →
      |psiNat173 X - (X : ℝ)| ≤ Cψ * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    {X : ℕ} (hX : 3 ≤ X) (hXX0 : X0 ≤ X) :
    (∑ q ∈ Finset.Icc 2 (levelCut172 X),
        ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2 / (q.totient : ℝ))
      ≤ 8 * (max Cψ 1) ^ 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4
        + 2 * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4

theorem sum_principal_sq_div_totient_le_unconditional :
    ∃ C > 0, ∃ X₀, ∀ X ≥ max 3 X₀,
      ∑ q ∈ Finset.Icc 2 (levelCut172 X),
        ((∑ a ∈ unitsIcc q, psiAP X q a) - (X : ℝ)) ^ 2 / (q.totient : ℝ)
        ≤ C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4
```

Supporting lemmas: `notCoprimeMass290` (`∑_{n≤X, ¬(n,q)=1} Λ(n)`),
`notCoprimeMass_nonneg290`, `notCoprimeMass_le_log290`,
`psiChi_one_eq_sum_coprime290`, `sum_psiAP_eq_psiNat_sub290`,
`sq_sub_sq_le290`, `sum_psiAP_sub_sq_le290`, the divisor/totient estimates
`sq_le_two_pow_succ290`, `two_pow_card_primeFactors_le290`,
`sq_card_primeFactors_le290`, `prod_primeFactors_le290`,
`pow_two_card_le_card_divisors290`, `le_totient_mul_card_divisors290`,
`inv_totient_le_card_divisors_div290`, and `sum_inv_totient_le290`
(`∑_{q≤Q} 1/φ(q) ≤ (1 + log Q)²`).

The unconditional form uses `psiRate_general_proved271 4` (Phase 271).

## Verification

- Single-file: `lake env lean ProofGen/Erdos479/Phase290APSecMomentDiagonal.lean` → exit 0, no warnings.
- Full gate: `lake build` → exit 0, 19316 jobs, zero errors, zero `sorry` warnings.
- Axiom audit: 27756 declarations, 0 non-standard.
- Marker scan on the file: only docstring prose.

## Remaining obligations

`APSecMomentHyp` = diagonal + primitive mass. The primitive mass is the open
`PsiMeanSqHyp166 K 2`/`BVLevelSum183` wall (best unconditional in-tree bound
is `≈ X² log X`, a `log⁵X` deficit). `APSecMomentHyp` remains unproved.
Erdős 479 remains OPEN.
