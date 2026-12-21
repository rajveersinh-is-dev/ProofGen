## A109905 Wave 18 A2 Audit

**1. The major-arc error.**

The W17 A1 claim `Q ~ X` is **PROVED FALSE**. Pointwise asymptotics for `S_P(a/q+β) = Σ_{p≤X²} e(p(a/q+β))` require `π(x;q,a) ~ li x/φ(q)` uniformly. Unconditionally this is known only for `q ≤ (log x)^B` (Siegel–Walfisz; ineffective, since a Siegel zero cannot be excluded). Under GRH it reaches `q ≤ x^{1/2-ε} = X^{1-2ε}` for `x = X²` — so even GRH does not license `Q ~ X`.

Bombieri–Vinogradov (`Q ≤ x^{1/2}(log x)^{-C}`) is an *average in q*; it does justify summing over major arcs up to `X^{1/2}` but not evaluating a single `a/q`. The brief's pointwise objection is correct; the stronger "BV is useless" version is not.

Even granting `Q = X^{1/2}`: `∫_m |S_P|²|S_Q|² ≪ X⁴/Q = X^{3.5}`, still `X^{1/2}` above `X³`. At the true cutoff, `∫|S_P|² ≍ X²/log X` and `sup|S_Q|² ≪ X²(log X)^{-B}`, giving `X⁴(log X)^{-B-1}`: the ratio to `X³` is `X/(log X)^{B+1}` — a **full power of X**, not `log X`. **PROVED.** (The brief's `B−1` exponent is generous by `(log X)²`; the bookkeeping must be redone. Also `sup` must exclude `a = 0`, where `|S_Q| = X` exactly.) The L²/Bessel route is **BLOCKED**: reaching `X³` needs `Q ≳ X`, precisely where no equidistribution exists and the sup bound is trivial.

**2. Non-L² alternatives for `a(2m) > 0`.**

*Fix j:* `p = m²+1−j²` is quadratic in `m`. Primes of a quadratic polynomial are open; there is no BV analogue for degree 2 in one variable (only two-variable results, e.g. Friedlander–Iwaniec `x²+y⁴`). Union over `j ≤ X` gives nothing. **BLOCKED.**

*Switch variables:* **PROVED** identity `m²−j² = (m−j)(m+j)`. With `j = m−2k` (parity is essential: odd factors force `p` even), `p = 4k(m−k)+1`. Hence `a(2m) > 0` whenever `4k(m−k)+1` is prime for some `1 ≤ k ≤ m/2`.

*Bonferroni over k:* let `E_k = {m ≤ X : 4k(m−k)+1 prime}`. Siegel–Walfisz for moduli `≤ 4K²` gives `|E_k| ~ 𝔖(k)X/log X`, `𝔖(k) = 2∏_{p|k} p/(p−1)`, and `|E_k∩E_l| ~ 𝔖(k,l)X/log² X`. Since `1_∪ ≥ Σ1_{E_k} − Σ_{k<l}1_{E_k∩E_l}` pointwise, `#{m : a(2m)>0} ≥ S₁ − S₂`. Taking `K log K ≍ c log X`: `S₁ ≈ c₁cX`, `S₂ ≈ c₂c²X`, so a **positive proportion** is provable, `max_c(c₁c − c₂c²) > 0`. **PROVED** modulo constants. Whether the optimum exceeds `1/4` is a numerical Euler-product computation: **CANDIDATE**, not blocked.

*Harman sieve / Iwaniec half-dimensional sieve:* the input is a two-parameter polynomial `4uv+1`, not a single linear sequence; parity still blocks `P₂ →` prime. Not the right tool for `25%`. **OPEN.**

**Summary**
- `Q ~ X` major arcs: **FALSE/BLOCKED**; the true cutoff `(log X)^B` loses a full factor `X`.
- L²/Bessel and fix-`j`–BV routes: **BLOCKED**; switching `k = m/2 − j/2` gives primes `4k(m−k)+1`.
- Elementary Bonferroni + Siegel–Walfisz **PROVES** a positive proportion; `25%` is **CANDIDATE** pending constant optimization.