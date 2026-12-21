# Project A109905 · Wave 21 · Agent 5
## Blueprint & adversarial audit: `brun_block_ratio_le_half`, `no_zero_with_card_S_lt_twelve`

Baseline: 169 audited theorems in `ProofGen.A109905`, zero `sorry`, zero `native_decide`, std axioms only, full-repo `lake build` exit 0 (19444 jobs). Nothing below is a verification claim.

## 1. `brun_block_ratio_le_half`

```lean
noncomputable def brunSum (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1 : ℝ) / p

theorem brun_block_ratio_le_half
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hδ : brunSum P ≤ 1/4) (n : ℕ) (hn : 1 ≤ n) :
    (∏ p ∈ P, (1 - (1 : ℝ)/p)⁻¹) *
      (brunSum P ^ (2*n) / ((2*n).factorial : ℝ)) ≤ 1/2
```

Strategy, four named steps: (i) `inv_prod_one_sub_le_exp_two_sum` with `x p = 1/p ≤ 1/2` (this is the only use of `h5`) gives `∏ ≤ exp (2·W) ≤ exp (1/2)`; (ii) `brun_stirling_lower` at `2n` gives `(2n)^{2n} ≤ e^{2n}(2n)!`, hence `W^{2n}/(2n)! ≤ (e·W/(2n))^{2n}`; (iii) `e·W/(2n) ≤ e/8` and `(e/8)^{2n} ≤ (e/8)^2` using `0 ≤ e/8 ≤ 1`, `2 ≤ 2n`; (iv) the constant.

Adversarial findings:

- **(a) The constant does not close.** `brun_exp_ratio_at_quarter_lt_one` gives `< 1`, not `≤ 1/2`. A stronger lemma is required, e.g. `exp(1/2) * (e/8)^2 ≤ 1/2`, proved from `Real.exp_le` bounds (`exp(1/2) ≤ 2`, `e ≤ 3`) since `2·(3/8)^2 = 9/32 ≤ 1/2`.
- **(b) The `W ≤ 1/2` reading is FALSE.** With `P = {5, 23}`, `n = 1`: `W ≈ 0.487`, `∏ (1-2/p)⁻¹ ≈ 1.825`, `(eW/2)^2 ≈ 0.438`, product `≈ 0.80 > 1/2`. The `2` must live in the sieve product, not in the sum; `δ = 1/4` on `∑ 1/p` is load-bearing.
- **(c) `⁻¹` is total.** At `p = 1`, `(1 - 1/p)⁻¹ = 0⁻¹ = 0`, so dropping `hP` makes the goal vacuous and provable. `hP` is not decoration.
- **(d) `hn : 1 ≤ n`** is needed for `2n ≠ 0` and to avoid `0^0 = 1`.
- **(e) Missing bridge lemma**: `stirling_lower_pow_div_factorial : (s^k)/k! ≤ (e*s/k)^k` for `k ≥ 1`, `0 ≤ s`, plus `((2*n).factorial : ℝ) ≠ 0`.

## 2. `no_zero_with_card_S_lt_twelve`

```lean
theorem no_zero_with_card_S_lt_twelve (n : ℕ) (hn : 0 < n) :
    (S n).card < 12 → n ∈ surv23
```

Census (evidence, not proof): `{n > 0 : survFactor n ≤ 23}` has 72 elements, 54 for `≤ 15` plus 18 with `16 ≤ survFactor n ≤ 23`; max `n = 210`.

- **Odd prime bound.** For odd `p ∣ n`, `p - 2 ∣ survFactor n`, so `p - 2 ≤ 23 → p ≤ 25 → p ≤ 23` (25 composite). Pitfall: `p - 2 = 0` at `p = 2`, so the inequality silently admits `p = 2`; guard `p ≠ 2`.
- **p-adic limits** from `p^{v-1}(p-2) ≤ 23`: `v₂ ≤ 5` (`2⁴ = 16 ≤ 23 < 32`), `v₃ ≤ 3` (`9 ≤ 23 < 27`), `v₅ ≤ 2` (`3·5 = 15 ≤ 23 < 75`), `v₇ ≤ 1` (`5·7 = 35 > 23`), `v_p ≤ 1` for `11 ≤ p ≤ 23`. Pitfall: `v = 0` gives `v - 1 = 0`, `p⁰ = 1`; `omega` needs `1 ≤ v` or a split case. These bounds give only 23-smoothness (`n ≤ 2⁵3³5²7·11·13·17·19·23 ≈ 1.6·10¹¹`), not `n ≤ 210`; the max needs the multiplicative census.
- **Parity.** `4 ∣ n`: `card = survFactor n / 2 ≥ 24/2 = 12`; `4 ∤ n`: `survFactor n` odd, `≥ 25`, `(25-1)/2 = 12`. Conversely `survFactor ≤ 23 → card ≤ 11`, so threshold 23 is exactly the complement of 24.
- **Adversarial.** The naive pairing `survFactor n ≤ 23 → 12 ≤ card` is FALSE (`survFactor 22`, `4 ∣ n` gives 11); only the contrapositive is valid. `decide` over the 72 elements requires kernel-reducible `survFactor`; otherwise a checked certificate is needed (`native_decide` forbidden). Record `survFactor 210 = 15` explicitly so the `54 + 18` split is auditable.

## Summary
1. `brun_block_ratio_le_half` is provable with `∑1/p ≤ 1/4` and RHS `1/2`, but needs two new bridges (Stirling→volume, `exp(1/2)(e/8)² ≤ 1/2`); the `W ≤ 1/2` reading is false.
2. `no_zero_with_card_S_lt_twelve` holds only as `card < 12 → n ∈ surv23`; the 72-element census (max 210) is evidence requiring a kernel-checkable certificate.
3. Both are sound modulo those bridges; neither is verified until `lake build` passes on the extended 169-theorem baseline.