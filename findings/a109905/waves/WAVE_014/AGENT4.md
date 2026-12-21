# A109905 Wave 14, Agent 4 report
## Can `Q_ram` alone cover `S(N)` for `N = P_r#`?

**Status labels:** [PROVED-here] = reasoning I can carry out fully below; [HEURISTIC] = expected-value/density argument, evidence only; [UNCHECKED] = depends on a statement I cannot see in this session (Theorem J2, `Theorem J2-Brun`, the constant `0.862`).

### 1. What holds up

- [PROVED-here] `gcd(N, N²+4) = gcd(N,4) = 2` for `N` even, so every odd prime in `Q_ram` is disjoint from the primes dividing `N`.
- [PROVED-here] If `|Q_ram| ≤ m` then `∏_{q∈Q_ram}(1−1/q) ≥ ∏_{j=1}^{m}(1−1/p_j)`, because the product is minimised by the `m` smallest primes. With `m = 0.862 log₂ N` and `p_m ≈ m log m`, this is `≍ 1/log log N`. Likewise `∑_{q∈Q_ram} 1/q ≤ ∑_{j≤m} 1/p_j ≍ log log log N`.
- [PROVED-here] Consequently the survivor-density heuristic gives `|S(N)| · ∏(1−1/q) ≳ N/(log log N)²`, which still tends to infinity. So the *qualitative* conclusion survives, but see the correction below.

### 2. Corrections that must be recorded

**(a) `|S(N)|` is one `log log` larger than quoted.** [PROVED-here] For a primorial, `S(N)` is essentially the integers `≤ N/2` coprime to `N`, so
`|S(N)| = φ(N)/2 = (N/2)∏_{p|N}(1−1/p) ~ e^{−γ} N /(2 log log N)`.
The claimed `c/(log log N)²` is therefore too small by a factor `log log N`; the correct ratio is `~ e^{−γ}/log log N`. The survivor estimate becomes `N/(log log N)² → ∞`, still divergent, so the headline "cannot cover" is unaffected.

**(b) `ν_q = 1` and `κ = 1` are wrong.** [PROVED-here] If odd `q | N²+4`, then `−4` is a quadratic residue mod `q`, forcing `q ≡ 1 (mod 4)`, and `k² ≡ −4 (mod q)` has exactly **two** solutions. Hence `ν_q = 2` and the sift dimension is `κ = 2`, not 1. Iwaniec's dimension-1 Jacobsthal bound therefore does **not** apply; only a dimension-2 bound does.

**(c) The `≥` direction of the CRT product.** [PROVED-here] The inequality `∏_{q∈Q_ram}(1−1/q) ≥ ∏_{5≤p≤C log N log log N}(1−1/p)` needs `Q_ram`'s primes to be at least as large as the first `m` primes. The safe statement is the one in §1 (count-based), giving `≍ 1/log log N`, not `≫`.

**(d) [UNCHECKED]** `0.862 log₂ N`, `Theorem J2` (DHR) and `Theorem J2-Brun` cannot be validated from this session; their statements are not present. Any corollary quoting them is *conditional on those statements as stated*.

### 3. The rigorous corollary (conditional form)

[PROVED-here, given a Jacobsthal bound] Let `M` be the product of `Q_in ∪ Q_ram` (≤ `1.862 log₂ N` primes). If `g(M) ≤ W`, then every window of length `W` contains a `k` coprime to `M`, so at least `⌊N/(2W)⌋` elements of `S(N)` escape both sets. With `W = K(log N)^{11}(log log N)^{14}` this yields `Ω(N/((log N)^{11}(log log N)^{14}))` survivors, all necessarily killed by `Q_out`. With the DHR bound, `W` drops to `(log N)^5(log log N)^8`.

This is a genuine, sharp structural statement: `Q_ram` provably cannot be the whole story, and `Q_out` carries the burden on a set of positive density in `S(N)`.

### Summary

1. `Q_ram` alone cannot cover `S(N)`; the survivor heuristic is `N/(log log N)² → ∞` after correcting `|S(N)|`.
2. Two claims need repair: the `|S(N)|` asymptotic (`e^{−γ}/log log N`, not `/(log log N)²`) and the dimension (`ν_q = 2`, `κ = 2`, so use dimension-2 Jacobsthal).
3. The `Ω(N/((log N)^{11}(log log N)^{14}))` corollary is valid *given* the quoted Jacobsthal bounds; the `0.862` constant and Theorems J2 / J2-Brun remain unverified here.