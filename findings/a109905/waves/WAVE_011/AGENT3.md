# A109905 Wave 11 Agent 3

## Is 25.0% the Exact Ceiling of All Linear-Form BV Second-Moment Methods?

Recall: for A109905, `a(n)` counts `m` with `m² | n` and `n/m² + 1` prime, so `a(n) > 0` iff some square divisor has a shifted prime quotient.

**Method class.** Fix `r`, `Q_r = P_r# = ∏_{p ≤ p_r} p`, `k mod Q_r²`, `M = ⌊(log X)²/Q_r⌋`, and `L_m(n) = Q_r m n + 1 − (Q_r m)²`. With `A(n) = Σ_{m≤M} 1_{L_m(n) prime}`, Paley–Zygmund gives `#{A>0} ≥ (Σ A)²/Σ A² ≥ μ²/(4μ) = μ/4` whenever the Selberg sieve plus BV (`θ = 1/2`, so `2/θ = 4`) yields `Σ A² ≤ 4μ(1+o(1))`. PD-1D-BV is exactly `μ/4 ≥ X/4`.

**1. Residue class.** Write `Q_r = pQ'` (`p || Q_r`). For `n ≡ k mod Q_r²`, `p² | L_m(n) ⟺ 1 + pQ'mk ≡ 0 (mod p²)`. If `p | k` this reads `1 ≡ 0`, so no `m` is lost and the gain `p/(p−1)` survives for every `m`. If `p ∤ k`, the congruence is linear in `m` with unit coefficient: exactly one class `m mod p` is lost (for odd `p`; at `p = 2` it is `2Q'mk ≡ 3 mod 4`, unsolvable). Surviving mass is then `1 − 1/p`, giving at most `p/(p−1)·(1−1/p) = 1`: the gain collapses. So `r_0 = 0` maximises `C_r` and minimises `Var(S_r)`. Caveat: the precise residual `1 + 1/(p(p−1))` depends on how the `p²` stratum is re-sieved; what is rigorous is the strict drop, `p/(p−1) > 1 + O(1/p²)`. The direction of the claim is confirmed.

**2. Weights.** With `μ_m = E[1_{L_m prime}] ≤ (1+o(1))𝔖_1/log X` uniformly in `m`, the weighted bound is `B(w) = (Σ w_m μ_m)² / (Σ_{m₁,m₂} w_{m₁}w_{m₂} E[1_{L_{m₁}}1_{L_{m₂}}])`, and `E[…] ≤ 4 S'(m₁,m₂)𝔖_1²/(log X)²(1+o(1))`. For `p ≤ p_r` we have `S_p = 1` exactly. For `p > p_r`, `S_p = p(p−2)/(p−1)² = 1 − 1/(p−1)²`, unless `p | m₁ − m₂` or `p | 1 + Q_r²m₁m₂`, where `S_p = p/(p−1) > 1`. Hence `S' ≥ ∏_{p>p_r}(1 − 1/(p−1)²) = 1 − O(1/p_r)` (Mertens), and `S' = (1+O(1/p_r))(J + E)` with `J` all-ones and `E ≥ 0`. Then `B(w) ≤ (1/4)(1+O(1/p_r)) (wᵀJw)/(wᵀS'w) ≤ (1/4)(1+O(1/p_r))` for all `w ≥ 0`. No weighting beats uniform `w_m = 1`; pairs with `S_p > 1` only enlarge the denominator.

**3. Congruence restrictions.** For `n ≡ k mod Q_r²` every `p ≤ p_r` already never divides any `L_m(n)`, so intersecting with any further class `mod Q_r` changes neither local factors nor normalisation (density `1/Q_r²` each), and summing over the `Q_r²` classes reproduces the same total. Since `2 | Q_r` for `r ≥ 1`, the classes `n ≡ 0 (mod 2)` and `n ≡ 0 (mod 6)` are already among them: no higher density follows.

**4. Conclusion.** Under BV`(θ = 1/2)` plus the one-dimensional Selberg upper bound, *every* weighted Paley–Zygmund method built from these linear forms, with any index set, nonnegative weights, and residue class, satisfies the bound `1/4`, and `1/4` is attained. To pass 25.0% one must (a) beat Selberg's `4 = 2/θ` (Chen switching, BFI, Elliott–Halberstam), or (b) leave Paley–Zygmund (higher moments, parity-breaking).

**Summary**
- 25.0% is the exact sharp limit in this method class: `r_0 = 0`, uniform weights, any congruence class all give the same ceiling.
- Escaping it requires sharper equidistribution than BV or a genuinely different sieve/parity argument.
- This bounds the method, not the true density of `{n : a(n) > 0}`, which remains a separate question.