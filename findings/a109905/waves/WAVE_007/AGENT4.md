# A109905 Wave 7 / Agent 4
## Untested global structural invariants for a hypothetical zero `N > 54`

Throughout, a zero is an `N` with `a(N) = 0`, and `P_N(k) = k(N-k)+1` for `1 <= k <= floor(N/2)`. Programme B (`noAdditionalZeros`) asserts there is no zero beyond 54.

### 1. Gaussian and quadratic-field structure

For even `N = 2m`, `P_{2m}(m-e) = m^2+1-e^2`, and at `e = 0` we have `m^2+1 = (m+i)(m-i) = N_{\mathbb{Q}(i)/\mathbb{Q}}(m+i)`. If an odd prime `q | m^2+1` then `m^2 ≡ -1 (mod q)`, so `(-1/q) = 1`, i.e. `q ≡ 1 (mod 4)` (and `2 | m^2+1` exactly when `m` is odd). Thus every such value is a sum of two squares with all odd prime factors `≡ 1 mod 4` — but only one of the `m` values is constrained, and infinitude of primes `m^2+1` (Landau's problem) is open in both directions, so nothing forces a zero.

The sharper observation is on `K = \mathbb{Q}(\sqrt D)`, `D = N^2+4`. The element `ε = (N+\sqrt D)/2` has norm `-1`. If `q` is odd, `q ∤ 2D`, and `q | P_N(k)`, then `k(N-k) ≡ -1`, so

`(N-2k)^2 = N^2 - 4k(N-k) ≡ N^2 + 4 = D (mod q)`.

Hence `(D/q) = 1`: **every odd prime divisor of `∏_{k<N} P_N(k)` outside `2D` splits in `K`** (and primes `q | D` are ramified, with the double root `k ≡ N/2`). This is genuine, untested global structure, but split primes are plentiful, so it forces no zero.

### 2. Exact valuation identity

Since the roots of `x^2 - Nx - 1` are `α = (N+\sqrt D)/2 = ε`, `β = -1/ε`, we have `P_N(k) = -(k-α)(k-β)`, and

`v_q(∏_{k=1}^{N-1} P_N(k)) = Σ_{j>=1} #{k ∈ [1,N-1] : k^2 - Nk - 1 ≡ 0 mod q^j}`.

For `q ∤ 2D`, the discriminant `D` is a nonzero square so `2k-N ≢ 0`; each root lifts uniquely (Hensel), and there are `1+χ(q)` roots mod `q`, `χ(q) = (D/q)`. Therefore, up to an `O(1)`-per-prime offset,

`v_q(∏ P_N(k)) = (1+χ(q)) v_q((N-1)!)`,

and since `P_N(k) = P_N(N-k)` the half-product carries half of this. For `q | D` there is one double root `N/2`, so `v_q ≈ v_q((N-1)!) + 2v_q(D/4)`. Exponentiating, `∏_{k<N} P_N(k) = (N-1)! · L_N` up to bounded factors, where `L_N = ∏ q^{χ(q)v_q((N-1)!)}` and `log L_N ≈ -N L(1,χ_D) = -2h(D) log ε/√D · N ≈ -2h(D) log ε`. This ties the product to the class number and regulator of `K`; it constrains the *multiset* of factors but says nothing about any single factor being prime, so it does not beat Chebyshev-type estimates.

### 3. No divisibility or multiplicativity closure

Explicit counterexamples: `6 | 210` with `a(210) ≠ 0`; `30 | 210` with `a(30) = 0`, `a(210) ≠ 0`; and `6·5 = 30` (zero) while `6·35 = 210` (nonzero). Hence a zero divisor does not force its multiples to be zeros, and multiplying a zero by a prime does not preserve zeros. Note also that `2·3 = 6` and `2·15 = 30`, `6·9 = 54` being zeros is incompatible with the stated zero set `{1,2,3,6}` unless that statement is range-restricted; either way **no closure law survives**.

### 4. Conjecture assessment

The heuristic `E[# zeros > 10^9] ≈ Σ exp(-N/(4 log N))` is super-exponentially small (at `N = 10^9` the exponent is already `≈ -1.2·10^7`), so it strongly supports Outcome B, but heuristics are not proof. The one missing theorem would be a **uniform parity-breaking theorem for the quadratic family `x(N-x)+1`, `x <= N/2`**: a lower bound `#{x : P_N(x) prime} >= c N/log N` (or merely `>= 1` for `N > 54`), which current sieve theory cannot supply because of the parity problem. The most promising untested angle is the `K`-splitting constraint of §1–2: it halves the available prime divisors and links the product to `h(D) log ε`, so a conditional argument under GRH for `L(1,χ_D)` seems conceivable; it remains blind to individual factors and thus likely insufficient.

---
- New structure found: all odd prime divisors of the A109905 product split or ramify in `Q(√(N²+4))`.
- Exact valuation law: `v_q = (1+(D/q))·v_q((N-1)!) + O(1)`; it constrains the product, not primality of a factor.
- No divisibility closure (`6 | 210`, `30 | 210`); resolving A109905 needs uniform parity-breaking for `x(N-x)+1`, currently out of reach.