# Phase 14 — Coherent Pool Programme

## 1. Criterion (kernel-checked)

`coherent_pool_mem_A` (`Phase14CoherentPool.lean`): for a finite set `S` of odd primes,
`L` a multiple of every `p − 1` (`p ∈ S`), `2 ^ E ≡ k (mod p)` on `S`, and
`∏ S ≡ E (mod L)`, one has `∏ S ∈ A k`.

`finite_pool_of_ne_two_pow`: if `k ≠ 2 ^ E`, the pool `{p : p prime, p ∣ 2 ^ E − k}` is
finite. Hence any infinite coherent family needs `E → ∞`.

## 2. Exhaustive search

`research/phase14/computational/phase14_coherent_search.py` (standard library,
deterministic; command `python research/phase14/computational/phase14_coherent_search.py`,
exit `0`). For each `E ≤ 120` it factors `|2^E − k|`, takes the odd prime factors as the
pool, enumerates subsets `S` with `L = lcm_{p∈S}(p−1)` and `∏S ≡ E (mod L)`, and validates
every hit exactly with `pow(2, n, n) == k % n`.

| k | max coherent size | distinct validated n | max n | max record | unsplit cofactors |
|---|---|---|---|---|---|
| −3 | 1 | 1 | 5 | `E=1, {5}` | 2 |
| 18 | 3 | 4 | 86555 | `E=35, {5,7,2473}` | 6 |
| 36 | 2 | 2 | 697 | `E=57, {17,41}` | 5 |
| 5 | 1 | 1 | 3 | `E=1, {3}` | 4 |

Findings:
- **No coherent set of size ≥ 4** exists in the range, and the maximum size did not grow
  from `E ≤ 60` to `E ≤ 120`.
- The largest witness is `86555 = 5·7·2473` at `E = 35 = 5·7`, i.e. the coherent set is the
  factorization of the exponent itself plus one adjoined prime. This is exactly the
  Phase 10 pre-seed chain witness `35 → 86555 ∈ A(18)`
  (`research/phase10/PHASE10_DIRECT_SEED_SEARCH.md`). The two mechanisms appear to be the
  same in the observed records (not proved in general).
- Unsplitted cofactors mean these are lower bounds on what the mechanism produces.

## 3. `HD′` denominator data

For even `k`, `D(X) = Σ_{p∈P_k, p≤X} 1/φ(d_p)` measured exactly:

| k | `|P_k|` at 10k / 50k | `D(10k)` | `D(50k)` |
|---|---|---|---|
| 18 | 243 / 1010 | 1.2768 | 1.4246 |
| 36 | 496 / 2042 | 2.4702 | 2.7728 |
| 10 | 291 / 1125 | 2.2475 | 2.4039 |
| −30 | 261 / 1080 | 1.6803 | 1.8477 |

`log log X` increments by `0.16` from `10^4` to `5·10^4`; the increments of `D` are
`0.15, 0.30, 0.16, 0.17`. This is consistent with slow (log-log-like) divergence and gives
**heuristic** support for the divergence input of `HD′`. It is not a proof; the numerator
equidistribution remains entirely open.

## 4. Conclusion

The coherent-pool mechanism produces no size growth and only tiny `n`. It is demoted
below the analytic `HD′` route. The criterion is retained as a kernel-checked tool.
