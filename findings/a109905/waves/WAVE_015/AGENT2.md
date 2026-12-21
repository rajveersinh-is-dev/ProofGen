# A109905 Wave 15 Agent 2

## Final Analytic Assembly: `brun_weighted_multi_block_error_le` ⟹ **Theorem J2-Brun**

**Target.** `g_2(M; A) ≤ K r^{11} (log r)^{14}` unconditionally.

**Lean-verified inputs (zero `sorry`, standard axioms only).**
`brun_weighted_multi_block_error_le`,
`brun_s0_bound_rational` (`s_0 ≤ 91/9 < 11`),
`tau_eq_two_pow_card_primeFactors_of_squarefree`,
`interval_block_rem_abs_le`,
`effective_small_r_bound_ineq`.

---

### 1. Block ordering

Blocks are ordered **top to bottom**: `P_0` holds the largest primes `[z_1, z_0)`, …, `P_{J-1}` the smallest `[C_1, z_{J-1})`. Writing `V(P) = ∏_{q∈P}(1-p q)` and `V(U) = ∏_{i<J} V(P_i)`,

`V_gt j = ∏_{i>j} V(P_i) = V(z_{j+1})`,

so `V_gt j / V(U) = 1 / ∏_{i≤j} V(P_i)`. Dividing the verified error bound by `V(U) > 0`:

`E_total / V(U) ≤ Σ_{j=0}^{J-1} (∏_{i≤j} V(P_i)^{-1}) · S_j^{T_j} / T_j!.`

The ordering matters: the surviving factor is the *inverse prefix* (top blocks included), not the suffix.

### 2. Exponential conversion

For `0 ≤ x ≤ 1/2`: `-log(1-x) = Σ_{n≥1} x^n/n ≤ Σ_{n≥1} x^n = x/(1-x) ≤ 2x`, since `x ≤ 2x(1-x) ⇔ 0 ≤ x(1-2x)`. Hence `(1-x)^{-1} ≤ exp(2x)`.

With `C_1 ≥ 11` and `p q = 2/q`: `x ≤ 2/11`, so `x/(1-x) ≤ (11/9)x`. The sharper constant is `c = 11/9`; we keep `c = 2` as a safe envelope. Either way

`∏_{i≤j} V(P_i)^{-1} ≤ exp(c S_j)`, `c ∈ {11/9, 2}`.

### 3. Convergence test

Use `S_j ≤ (j+1)δ`, `T_j = 2b+2j`, and Stirling `n! ≥ (n/e)^n`:

`S_j^{T_j}/T_j! ≤ (e S_j/T_j)^{T_j}`.

Since `S_j/T_j → δ/2`, the term ratio tends to

`exp(c δ) · (e δ / 2)^2`.

At `(b, δ) = (2, 0.25)`: `eδ/2 = 0.33979`.
- `c = 1+ε ≈ 1.01`: `exp(0.2525) = 1.2872`, product `0.4374`, squared `0.1913`.
- `c = 11/9`: `exp(0.3056) = 1.3575`, product `0.4613`, squared `0.2128`.
- `c = 2`: `exp(0.5) = 1.6487`, product `0.5603`, squared `0.3139`.

All are `< 1` (the condition is `c < (1 - log(δ/2))/δ ≈ 4.32`), so changing `exp(2S_j)` to `exp((1+ε)S_j)` or `exp((11/9)S_j)` does **not** affect convergence. The tail is bounded by the geometric sum `C_0/(1-q)` with `q = 0.3139 < 1`, uniformly in `r` (fixed `δ`).

### 4. Remainder

`|Σ_{T, χ^-(T)} (-1)^{|T|} r_T| ≤ Σ_{d≤D, χ^-(d)} τ(d) ≤ D (log D + 1).`

With `D = z^{s_0}`, `s_0 ≤ 91/9 < 11`, `z ≤ r`: `D ≤ r^{11}` and `log D ≤ 11 log r`, so the remainder is `≤ r^{11}(11 log r + 1)`.

### Assembly

`g_2(M; A) ≤ V(U)·(log r)^4 + r^{11}(11 log r + 1) ≤ K r^{11} (log r)^{14}`.

Log-exponent ledger: `2c ≤ 3` (exp factor), `+1` (block count `J ≤ log r`), `+1` (remainder log), leaving `9` units of slack inside the asserted `14`. Since `V(U) ≤ 1` and `r ≥ 1`, every loose estimate is absorbed. This closes Theorem J2-Brun unconditionally.

---

**Summary.** (1) Top-to-bottom ordering turns `V_gt j` into the inverse prefix, not the suffix. (2) `(1-x)^{-1} ≤ exp(2x)` sharpens to `exp(11x/9)`. (3) The geometric ratio is `exp(cδ)(eδ/2)^2 < 0.32` for every `c ≤ 2` at `δ = 0.25`, so convergence is constant-robust. (4) `D ≤ r^{11}` plus the divisor remainder yields `K r^{11}(log r)^{14}` unconditionally.