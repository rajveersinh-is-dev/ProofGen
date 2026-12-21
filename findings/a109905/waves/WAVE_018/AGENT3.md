# Project A109905 · Wave 18 · Agent 3
## Parameter-Range Optimization of `Theorem PD-1D-BV`: Does Growing `K = X^δ` Change `25.0%`?

**Question.** Fix `K = K(X)`, take `k = P_r# · m ≤ K`, write `k_i = X^{δ_i}` and `δ = max(δ₁,δ₂)`. Does the lower density of `{n ≤ X : a(n) > 0}` move away from `1/4 = 25.0%`?

**1. Modulus (rigorous, and the only source of a power of X).** For `p = P_n(k₁) ≡ 1 (mod k₁)` the combined modulus in Bombieri–Vinogradov is `q = k₁d / gcd(k₁,k₂)` (up to a bounded factor). BV at `Q = (k₁X)^{1/2}/(log X)^B` forces
`d ≤ D(X^δ) = g·X^{(1-δ)/2}/(log X)^B`, `g = gcd(k₁,k₂) ≤ k₁`.
`D` is strictly decreasing in `δ`; `δ = 0` is the unique maximum.

**2. Log-normalization (rigorous).** `log P_n(k₁) = log n + log k₁ + O(1)`, so the prime-density denominator carries `(1+δ₁) log X`, and with `z = D^{1/2}`, `log z = ((1-δ)/4) log X - (B/2) log log X`.

**3. Second-moment ratio (heuristic, singular-series bookkeeping).** The pair correlation over shifts `h ≡ 0 (mod k₁d)` gives an extra factor `log Y / log z`, hence
`c₂(δ) = log Y / log z → 4(1+δ)/(1-δ)`, `c₂(0) = 4`, density `≥ 1/c₂`.

**4. Robustness.** `c₂` is increasing in `log Y` and decreasing in `log z`, and both effects move the same way as `δ` grows. Any formula of the shape `c₂ = F(log Y, log z)` with `F` monotone in each variable therefore gives `c₂(δ) > c₂(0)` for `δ > 0`: the *sign* does not depend on the exact constant `4`.

| δ | 0 | 0.10 | 0.25 | 0.40 | 0.49 |
|---|---|---|---|---|---|
| c₂ | 4.000 | 4.889 | 6.667 | 9.333 | 11.686 |
| 1/c₂ | 25.0% | 20.5% | 15.0% | 10.7% | 8.56% |

**5. Sub-polynomial K.** `δ → 0`, `c₂ = 4 + 8δ + O(δ²)`. For `K = exp(c√log X)`, `δ = c/√log X`, so `c₂ = 4 + 8c/√log X + O(1/log X)` and density `= 1/4 - (c/2)/√log X + O(1/log X)`: the limit stays `1/4`, only the rate worsens. For `K = (log X)^A` the same holds with `δ = A log log X/log X`.

**6. Non-uniform `k₁ ≪ k₂`.** This does not help. `g ≤ k₁` contributes only `k₁^{o(1)}`, and `d` is taken coprime to `k₁k₂`, so `a = k₂/g` is a unit mod `d`: the density of primes `p` with `ap + b ≡ 0 (mod d)` is exactly `1/d` for *every* `k₂`. Making `k₂` large adds no local factor; the loss is governed by `k₁` alone.

**Proposition (optimization theorem).** *Hypotheses: the BV input of PD-1D-BV at `Q = (k₁X)^{1/2}/(log X)^B`, the singular-series identity `c₂ = log Y/log z`, and `z = D^{1/2}`. Then `c₂(δ) = 4(1+δ)/(1-δ)` is strictly increasing and convex on `[0,1/2)`, `c₂'(δ) = 8/(1-δ)²`, and `δ = 0` is the unique global optimum. Consequently the lower density is at most `1/4`, with equality exactly in the sub-polynomial regime; `K = X^δ` with fixed `δ > 0` gives `(1-δ)/(4(1+δ))`.*

**Not checked without the full PD-1D-BV proof text:** the identity `c₂ = log Y/log z`, the choice `z = D^{1/2}` (rather than `z = D`), and the secondary effect that admitting more `k ≤ K` adds summands with smaller `φ(k)/k`. These change the constant, not the monotonicity.

**Summary.**
1. `K = X^δ` shrinks the BV range to `D = X^{(1-δ)/2}/(log X)^B` and inflates `log Y` to `(1+δ) log X`; both effects raise `c₂` above `4`.
2. Hence `25.0%` is optimal at `δ = 0`; sub-polynomial `K`, e.g. `(log X)^2` or `exp(c√log X)`, keeps `1/4` (the latter with an `O(1/√log X)` loss), while `K = X^δ` gives `(1-δ)/(4(1+δ))`.
3. The exact constant `4(1+δ)/(1-δ)` is heuristic; the strict monotonicity of `c₂` in `δ` is robust.