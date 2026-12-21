# Project A109905 Wave 10 Agent 1
## Average Variance / Circle-Method Report

Recall the verified equivalence: `a(n) > 0` iff there is a prime `p` and `u, v ≥ 1` with `u + v = n` and `u·v = p − 1`. Put

`W(n) = #{(u,v) : 1 ≤ u ≤ v, u + v = n, u·v + 1 prime}`.

### 1. First moment: the constant is exactly 1/4

`Σ_{n≤X} W(n)` counts pairs in the triangle `T : u ≤ v, u + v ≤ X`, of area `X²/4`. Substitute `u = Xs`, `v = Xt`:

`∫∫_T ds dt / (log X + log st) = 1/(4 log X) + (3/4 + (log 2)/2)/log²X + O(log⁻³X)`,

using `∫∫_T log(st) = −3/4 − (log 2)/2`. The harmonic average is dominated by `u = O(1)`, `v ≈ X`, where `log(uv) ≈ log X`; this is why the geometric constant is `1/4`, not `1/8`. The arithmetic factor is the singular series `𝔖 = 3 ∏_{ℓ≥3}(1 + (ℓ−1)⁻²)`, the `ℓ = 2` factor `3` reflecting that `uv` odd forces `uv + 1` even. Hence

`Σ_{n≤X} W(n) = 𝔖 · X²/(4 log X) · (1 + o(1))`.

The prompt's `X²/(4 log X)` is the normalization `𝔖 ≡ 1`; the geometric constant is verified.

### 2. Variance

`S₂ = Σ_{n≤X} W(n)²` counts quadruples with `u₁+v₁ = u₂+v₂ ≤ X` and both `uᵢvᵢ+1` prime. Cauchy–Schwarz gives `#{W > 0} ≥ S₁²/S₂`. Heuristically `W(n) ≈ n/(2 log n)`, so `S₂ ≈ X³/(12 log²X)` and `S₁²/S₂ ≈ (3/4)X`. The diagonal `(u₁,v₁) = (u₂,v₂)` contributes only `S₁ = X²/(4 log X)`, a fraction `≈ (log X)/X` of `S₂`: negligible. **Every obstruction is genuinely off-diagonal.**

### 3. Fixing two variables

Fix `u₁ = a`, `u₂ = b` and sum over `n`: the conditions become that `a n − a² + 1` and `b n − b² + 1` both be prime. Eliminating `n` gives `b p₁ − a p₂ = const`; already for `(a,b) = (1,2)` this asks for `p, 2p − 1` both prime (Sophie Germain type). Exact asymptotics for two simultaneous primes are open: the parity barrier blocks the 2-dimensional sieve, and the circle method's minor arcs are uncontrolled already for binary Goldbach.

Bombieri–Vinogradov/BDH control `Σ_c (π(X;q,c) − Li(X)/φ(q))²` for `q ≤ X^{1/2−ε}`, i.e. prime pairs whose difference is divisible by one fixed small modulus. That suffices for a *sieve upper bound* on `S₂`, hence a positive proportion, but not for the exact constant. Diagonal/off-diagonal ratios: `U = (log X)²` gives `log X/U`; `U = X^ε` gives `X^{-ε}`; `U = X/2` gives `(log X)/X` — all tend to `0`, so truncation never removes the parity obstruction. Moreover `W_U ≤ U` caps Cauchy–Schwarz at `S₁_U/U`, so small `U` cannot reach density 1 regardless.

### 4. Verdict

Density `1 − o(1)` is a heuristic consequence only. Rigorously this 3-variable average yields at best a positive proportion via sieve; the exact `S₂` asymptotic is equivalent to prime-pair correlations and is out of reach.

---

**Summary**
1. First moment is `𝔖·X²/(4 log X)`; the geometric constant `1/4` is exact.
2. The diagonal is `o(S₂)`; the off-diagonal is a binary prime-pair problem.
3. BV/BDH plus sieve give a positive proportion, not `1 − o(1)`.