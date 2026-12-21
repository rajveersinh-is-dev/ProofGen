# A109905 Wave 17, Agent 3 Report
**Multiplicative–additive duality for `p − 1 = u v`, `u + v = N`**

**Setup.** For `N ≥ 1`, `1 ≤ k ≤ ⌊N/2⌋`, put `P_N(k) = k(N−k)+1`. Then `a(N) > 0` iff some `P_N(k)` is prime, and `P_N(k)` runs over `[N, ⌊N²/4⌋+1]`. With `u = k`, `v = N−k` (`1 ≤ u ≤ v`), the condition is exactly `u v = p−1`, `u + v = N`. **PROVED.**

## 1. Exact divisor-sum identity

Double-count pairs `(N,k)` with `N ≤ X`. Each pair maps to `(u,v,p)` with `uv+1 = p` prime and `u+v ≤ X`. For fixed `p`, pairs with `uv = p−1`, `u ≤ v` correspond to divisors `d = u` of `p−1` with `d ≤ (p−1)/d`; the constraint `u+v ≤ X` becomes `d + (p−1)/d ≤ X`. Since `uv ≤ (u+v)²/4 ≤ X²/4`, we get `p ≤ X²/4+1`, hence

`∑_{N≤X} R(N) = ∑_{p ≤ X²/4+1} #{d | p−1 : d ≤ (p−1)/d, d + (p−1)/d ≤ X}`. **PROVED.**

*Boundary:* equality `N = d+(p−1)/d = X` is allowed (`≤`). The diagonal `d = (p−1)/d` gives `p = d²+1`, `N = 2d`, `k = d = N/2`, legal for even `N`. The lower endpoint `p = N` is attained at `k = 1`.

## 2. The asymptotic: `cX²/log X` fails; the true heuristic is `C·X`

The `X²/log X` guess double-counts the log. For fixed `u`, the primes are `uv+1 ≡ 1 (mod u)`, so

`#{u ≤ v ≤ X−u : uv+1 prime} ∼ (X−2u)/(φ(u) log X)`.

Thus `S(X) := ∑_{N≤X} R(N) ∼ (1/log X) ∑_{u≤X/2}(X−2u)/φ(u)`. Using `∑_{u≤y} 1/φ(u) ∼ C log y` with `C = ζ(2)ζ(3)/ζ(6) = 1.9436…`, partial summation with `Y = X/2` gives `∑ 2(Y−u)/φ(u) ≈ 2C(Y log Y − Y)`, so

`S(X) ∼ C·X`, **not** `cX²/log X`.

The defect in the proposed constant computation is that `v` is slaved to `u`: the available `v`-mass is `X−2u`, and averaging `1/φ(u)` supplies the missing `log X`. **PROVED** (derivation). **CANDIDATE:** `S(X) ∼ C X` unconditionally, needing PNT in AP uniformly for moduli `u ≤ X^{1−ε}` plus a short-interval treatment for `u` near `X/2`. Brun–Titchmarsh gives only `S(X) ≪ X`. **PROVED lower bounds:** `P_N(1) = N`, so every prime `N` has `a(N) > 0`, i.e. `#{N≤X : a(N)>0} ≥ π(X)`; more generally `kN−(k²−1)` prime (with `N ≥ 2k`) implies `a(N)>0`, giving `π(X/k)` values for each fixed `k`.

## 3. Does divisor concentration help?

If `p−1 = 2^a M` has `τ(p−1)` divisors, each pair `{d,m}` yields at most one `N = d+m`. But `d+m ≤ X` with `dm = p−1` forces `d ≥ d₀ := (X−√(X²−4(p−1)))/2`, i.e. usable divisors lie in the window `[d₀, √(p−1)]`, which collapses to a point as `p → X²/4`. So a smooth `p−1` with huge `τ` spends its divisors at small `d` and large `m`, outside the window; the total mass remains the `C·X` double sum above. Hence smoothness yields **no new unconditional lower bound** beyond the per-`k` families: **BLOCKED** by the `u+v = N` constraint. Whether the families `{N : kN−(k²−1) prime}` are disjoint enough to push `#{N ≤ X : a(N)>0}` beyond `X/log X` is **OPEN**.

**Summary.** The duality `p−1 = uv`, `u+v = N` gives an exact divisor-sum identity, **PROVED**.
The growth is heuristically `C X` with `C = ζ(2)ζ(3)/ζ(6)`, not `cX²/log X`; the constant is **CANDIDATE**, the order `≪ X` **PROVED**.
High `τ(p−1)` adds nothing unconditional (**BLOCKED**); only `π(X)` from `k=1` is **PROVED**.