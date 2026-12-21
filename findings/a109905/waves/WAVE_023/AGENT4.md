# A109905 Wave 23 · Agent 4
## Semiprime anatomy of `{30, 54}` and `P_2`-forcing obstructions on `Q_out(N)`

**Setup.** `N` even, `P_N(k) = k(N-k) + 1` for `k ∈ [1, N/2]`, `S(N)` the survivor set, `a(N) = 0` at zeros, `Q_out(N)` the covering primes.

**0. Data.** `S(6) = ∅`; `S(30) = {12}` with `P_30(12) = 7·31`; `S(54) = {6,12,18,24}` with `289 = 17²`, `505 = 5·101`, `649 = 11·59`, `721 = 7·103`. Every value is a `P_2` (`Ω = 2`), and every least factor `{7, 17, 5, 11, 7}` lies below `N/2` (`15`, `27`).

**1. Least-factor bound (unconditional).** If `P_N(k)` is composite with least prime `p_1`, then `p_1 ≤ √(k(N-k)+1) ≤ √(N²/4+1)`. Since `(N/2)² < N²/4 + 1 < (N/2+1)²` — the right inequality is `N²/4+1 < N²/4+N+1 ⇔ 0 < N` — we get `⌊√(N²/4+1)⌋ = N/2` for every even `N ≥ 4` (`N=4`: `⌊√5⌋ = 2`; `N=6`: `⌊√10⌋ = 3`). So a composite survivor always has a prime divisor `q ≤ N/2`: no `P_2` survivor can "hide" its small factor above `N/2`. Combined with the classification (least factors are split or ramified), this is exactly the statement that each survivor is covered at scale `≤ N/2` by a prime `q ≤ N/2` (`q ≥ 5` ramified, `q ≥ 7` in `Q_out(N)`). The size bound is a theorem; the covering conclusion uses the classification.

**2. Uniqueness: exact bound.** If `q | P_N(k)` and `q | P_N(k')` then `q | (k-k')(N-k-k')`, where `0 < |k-k'| ≤ N/2 - 1` and `0 < N-k-k' ≤ N-3`. Hence `q > N-3` (in particular `q ≥ N`) forces uniqueness. **`q > N/2` does not.** Counterexample: `N=12`, `q=7>6`: `P_12(2)=21`, `P_12(3)=28`, both divisible by `7`, and `12-2-3=7`. In fact for `q ∈ (N/2, N)`, divisibility forces `N-k-k' = q`, i.e. the partner `k' = N-q-k`, and `P_N(N-q-k) ≡ P_N(k) (mod q)` automatically: such `q` hits at most the pair `{k, N-q-k}`. Applying this to the data: `31` (`N=30`) and `101, 59, 103` (`N=54`) exceed `N`, so they are one-shot. The lone cofactor not exceeding `N` is `17 = p_1` of `17²` (`≤ 27`), which is reusable in principle, though it divides no other element of `S(54)`.

**3. Covering budget at `N > 10⁹`.** Since `q | P_N(k)` is the quadratic congruence `k² - Nk - 1 ≡ 0 (mod q)`, each `q` has at most two roots mod `q`, covering at most `N/q + 2` values in `[1, N/2]`. Primes `q ∈ (N/2, N)` cover at most two values, paired by `k+k' = N-q`; primes `q ≥ N` cover exactly one. A zero needs all of `[1, N/2]` covered, so `|S| ≤ Σ_{q∈Q_out, q≤N/2}(N/q+2)`. Because `Σ_{q≤x} 1/q ≈ log log x`, the budget is `≈ N log log N`: `P_2` anatomy alone gives no contradiction at `N > 10⁹`, but it charges every `P_2` survivor one small prime `p_1 ∈ Q_out` while wasting its cofactor. Forcing a zero requires `Q_out` to contain enough primes `q ≤ N/2` that the two roots of `k² - Nk - 1` per `q` cover `[1, N/2]` completely.

---
**Summary.**
1. Least factors of composite survivors always satisfy `p_1 ≤ N/2`; all data are `P_2`s with `p_1 ∈ {5,7,11,17}`.
2. Uniqueness of a covering prime is guaranteed only for `q ≥ N` (`q > N-3` suffices), not `q > N/2` (`N=12, q=7` hits two survivors).
3. Large cofactors are one-shot, so the entire covering budget for a hypothetical zero is carried by `q ≤ N/2`, totalling `≈ N Σ_{q∈Q_out} 1/q`.