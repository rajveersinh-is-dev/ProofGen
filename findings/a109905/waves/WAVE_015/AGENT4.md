# Project A109905 · Wave 15 · Agent 4
## Exact CRT-Entropy and Conic Freedom for Programme B (Constructive Covering)

**Setting.** `N` even, `P_r# | N`, `q > p_r` odd, hence `q ∤ N`. For `k ∈ [1, N/2]`:

`q | P_N(k)  ⟺  (2k−N)² ≡ N²+4 (mod q)  ⟺  k(N−k) ≡ −1 (mod q)`.   (1)

### 1. Exact conic count (PROVED)

**Lemma.** For every prime `q ≥ 5` and every `r ∈ Z/q`,
`#{N : N²+4 = r²}` is `2` if `χ(r²−4) = 1`, `1` if `r = ±2`, and `0` otherwise; the total is `q − 1`.

*Proof.* `N² − r² = −4 ⟺ uv = −4` with `u = N−r`, `v = N+r`; since `2` is invertible this is a bijection onto `{(u,v) : uv = −4}`, which has `q−1` elements. For fixed `r`, `N² = r²−4` has `1+χ(r²−4)` roots, and `r² = 4 ⟺ r = ±2` forces `N = 0`. ∎

Bookkeeping for `r = 2k−N`:
- `N = 0` gives `r = ±2`: always `2` solutions (this is `Q_in`, not `Q_out`);
- `r = 0` gives `N = ±2i` (`i² = −1`): `1+χ(−1)` solutions;
- `N ≠ 0 ≠ r`: `q−4−χ(−1)` solutions, i.e. four per unordered pair `{±r}`.

Hence the number of nonzero attainable pairs is
`A(q) = (q−4−χ(−1))/4 + [χ(−1)=1] = ⌊(q−1)/4⌋`.

| q | χ(−1) | (q−4−χ(−1))/4 | r=0 attainable | A(q) |
|---|---|---|---|---|
| 5 | +1 | 0 | yes | 1 |
| 7 | −1 | 1 | no | 1 |
| 11 | −1 | 2 | no | 2 |
| 13 | +1 | 2 | yes | 3 |

For fixed `N ≠ 0` the number of classes killed in (1) is `1+χ(N²+4) ∈ {0,1,2}`: it is `2` for `(q−4−χ(−1))/2` residues, `1` for `1+χ(−1)`, `0` for `(q−χ(−1))/2`, and `Σ_{N≠0}(1+χ(N²+4)) = q−3`, because `Σ_N χ(N²+4) = −1` and the `N = 0` term is `χ(4) = 1`.

### 2. Exact CRT prescription limit

A prescription assigns `N mod q` for each `p_r < q ≤ Y`. Its modulus is `M_Y = ∏ q`, `log M_Y = θ(Y) ∼ Y`, and its entropy is exactly `Σ log(q−1) = Y + o(Y)` nats. Realizing a prescription by some `N ≤ X` needs `M_Y ≤ X`, i.e. `Y ≤ (1+o(1)) log X`; conversely every prescription with `Y ≤ (1−ε) log X` is realized by some `N ≤ X`. So the full conic freedom is available only for `Y ≲ log X`.

### 3. Exact interval-covering deficiency

Grant more than the conic allows: two arbitrary classes mod `q` for every `q ≤ Y`. Selberg's sieve (dimension 2, `z = Y`, level `D = N^{1/2}`) and the fundamental lemma with `s = log(N/2)/log Y → ∞` give
`|S| = (1+o(1)) (N/2) ∏_{q≤Y}(1−2/q) = (c₂/2 + o(1)) N (log Y)^{−2}`,
`c₂ = e^{−2γ} ∏_{q odd}(1−2/q)(1−1/q)^{−2} ≈ 0.208 > 0`.
No cap `D = N^{1/2}` binds: `Y ∼ log N ≪ N^{1/2}`. Since `log Y = loglog N + O(1)`, `|S| ≥ c N/(loglog N)²` for all large `N`.

### 4. Consequence

For every `N` and every `Y ≤ (1+o(1)) log N`, at least `c N/(loglog N)²` integers of `[1, N/2]` are untouched by all `q ≤ Y`, even under the optimal 2-class model. Hence the covered fraction is `≤ 1 − c'(loglog N)^{−2}`, and every zero of `P_N` among the survivors must come from an unprescribed prime `q > log N`. Since `q` covers at most two classes, i.e. `≤ N/q + 2` integers, the burden `Ω(N/(loglog N)²)` forces `Σ_{q>log N} 1/q ≳ c (loglog N)^{−2}`.

---

**Summary.**
1. The conic `N²+4 = r²` has exactly `q−1` points; nonzero attainable pairs number `⌊(q−1)/4⌋`, and a fixed `N ≠ 0` kills `1+χ(N²+4)` classes.
2. Independent prescription is possible only for `Y ≤ (1+o(1)) log X`, with entropy `Y + o(Y)`.
3. Even with two free classes per prime, `≥ cN/(loglog N)²` survivors remain; any further zeros must be covered by primes `q > log N`.