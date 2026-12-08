# Phase 29 (S3) — Outside-HD′ Mechanism Hunts: Coherent Pools & Self-Log Primes

Script: `research/phase29/computational/phase29_pools_selflog.py`
(command `python research/phase29/computational/phase29_pools_selflog.py`, exit `0`,
runtime 7.9 s). Data: `research/phase29/computational/phase29_pools_selflog.json`.
Standard library only, deterministic. Finite computation only — nothing here
proves or disproves infinitude of `A(k)` for any `k`.

## Hunt A — coherent pools at `k = 18`, extended

Exact Phase 14 criterion (`Phase14CoherentPool.lean`, `coherent_pool_mem_A`):
`S` a set of odd primes, `L` a multiple of every `p − 1` (`p ∈ S`),
`2^E ≡ 18 (mod p)` for all `p ∈ S`, and `∏S ≡ E (mod L)` imply `∏S ∈ A(18)`.
Checking the congruence modulo `L_S = lcm_{p∈S}(p−1)` is equivalent (any
admissible `L` is a multiple of `L_S`). Candidate pools here are restricted
to primes `p ≤ 10^6` with `pow(2, E, p) == 18 % p` (i.e. `p ∣ 2^E − 18`);
every non-empty subset is enumerated (Phase 14/15-style DFS, running
product/lcm) and every hit validated exactly by `pow(2, n, n) == 18 % n`.

### Headline (as specified): even `E ≤ 200` — **none**

| range | max candidate pool | subsets tested | coherent records | max coherent size | size ≥ 4 |
|---|---|---|---|---|---|
| even `2 ≤ E ≤ 200`, `p ≤ 10^6` | 5 (at `E=138`: `{23,71,79,1153,3583}`) | 369 | 0 | 0 | **none** |

This "none" is not an accident of the ranges searched — it is forced:

> **Parity obstruction.** For every non-empty `S` of odd primes, `∏S` is odd
> and every admissible `L` is even (a multiple of an even `p − 1`; `L = 0`
> would demand `∏S = E` outright). Hence `∏S ≡ E (mod L)` forces `E` odd.
> An even-`E` coherent pool is impossible for every `k`, every `E`, and
> every prime bound. (This is also visible in Phase 14: its record is at
> `E = 35`, odd.)

The enumeration was nevertheless run in full: candidate divisor pools do
exist at even `E` (pool-size distribution over the 100 even `E`: sizes
0/1/2/3/4/5 occur 13/38/25/15/8/1 times), but zero of the 369 subsets are
coherent. **No size ≥ 4 pool exists in the even range — vacuously, a
fortiori none exists at any even `E`.**

### Labelled supplement: odd `E ≤ 199` (parity-compatible range)

Because the headline range is parity-vacuous, the same enumeration was run
for odd `E` (clearly separated in the JSON as `huntA_odd_supplement`) so the
growth question has a non-trivial answer:

| range | max candidate pool | subsets tested | coherent records | max coherent size | size ≥ 4 |
|---|---|---|---|---|---|
| odd `1 ≤ E ≤ 199`, `p ≤ 10^6` | 7 (at `E=39`: `{5,23,29,47,97,101,179}`) | 2107 | 25 | **3** | **none** |

- Size 3 is first attained already at `E = 17` (`S = {7,23,37}`, `n = 5957`);
  the Phase 14 record `E = 35`, `S = {5,7,2473}`, `n = 86555` is reproduced.
- **No growth with `E`:** max coherent size by 50-blocks of `E` is
  3, 2, 2, 2. The 25 records involve only four distinct validated values,
  `n ∈ {35, 77, 5957, 86555}` (`{5,7}` and `{7,11}` recur for many `E`;
  no pool cap was hit, no `E` overflowed).
- Scope caveat: primes `> 10^6` dividing `2^E − 18` are excluded here by
  design. Phase 15 (full factorisations, all `E ≤ 500`, incomplete-`E`
  flagged) independently found max coherent size 3 at `k = 18` as well;
  the present restricted search is consistent with that.

**Hunt A verdict [none]:** no coherent pool of size ≥ 4 at `k = 18` in
`E ≤ 200` (even, as specified — parity-impossible in general; odd
supplement — none found, max size 3 flat since `E = 17`). Pool size does
not grow with `E` in range.

## Hunt B — self-log prime frequency (base 4, `k ∈ {18, 36, 6, 10}`)

For each odd prime `p ≤ 10^6`, `d_p = ord_p(4)`; `p` is admissible iff
`ord_p(k) = d_p`, equivalently `a_p` (with `4^{a_p} ≡ k (mod p)`,
`0 ≤ a_p < d_p`) satisfies `gcd(a_p, d_p) = 1`. `a_p` is computed by
Pohlig–Hellman over the factorisation of `d_p` (prime-order baby tables
shared across the four `k` per `p`); every `a_p` is verified by
`pow(4, a_p, p) == k % p` and `gcd(a_p, d_p) == 1` (assertions, all pass).
A case is a **verified self-log** iff additionally `a_p` is prime `> 2`
and `pow(4, p, a_p) == k % a_p` (i.e. `a_p ∣ 4^p − k`); then
`n = 2·p·a_p ∈ A(k)` by Phase 11 `selfLog_two_mul_mem_A`, and each such
`n` is re-validated by `pow(2, n, n) == k % n`. (`a_p = 2` never occurs
for these four `k`: it would require `p ∣ k − 16` with `p` admissible,
which no odd prime satisfies here; hence `a_prime_gt2 = a_prime` below.)

### Counts at `p ≤ 10^6` [COMPUTED]

| `k` | admissible | Phase 17/20 expected | match | `a_p` prime | verified self-log |
|---|---|---|---|---|---|
| 18 | 15296 | 15296 | ✓ | 2112 | **0** |
| 36 | 31267 | 31267 | ✓ | 4784 | **2** |
| 6 | 17584 | — (not in Phase 17/20 tracks) | new | 2552 | **1** |
| 10 | 17139 | 17139 | ✓ | 2567 | **1** |

Verified records (all `pow(2,n,n) == k % n` checked):
`k=36`: `(p,a,n) = (79,11,1738), (227,47,21338)` — exactly the Phase 11
self-log witnesses, independently reproduced;
`k=10`: `(641,13,16666)` — also the Phase 11 witness;
`k=6`: `(15667,211,6611474)` — new in this hunt;
`k=18`: none at all up to `10^6`, despite 2112 admissible `p` with prime
`a_p` (all 2112 fail `a_p ∣ 4^p − 18`).

### Density trends vs checkpoints [COMPUTED]

Admissible density `adm(X)/π(X)` is stable (e.g. `k=36`: 0.403 at
`X=10^4`, 0.398 at `10^5` and `10^6`; `k=18`: 0.197 → 0.196 → 0.195;
`k=6`: 0.221 → 0.227 → 0.224; `k=10`: 0.236 → 0.218 → 0.218).
In contrast `a_prime(X)/π(X)` **declines steadily** for every `k` —
from `10^4` to `10^6` by a factor 0.58–0.65 (`k=18`: 0.0415 → 0.0269;
`k=36`: 0.1025 → 0.0609; `k=6`: 0.0521 → 0.0325; `k=10`: 0.0561 → 0.0327),
qualitatively consistent with the `~1/log X` decay expected for
"`a_p < d_p ≤ p` is prime". Counts still grow in range
(`a_prime`: 51–126 at `10^4` → 2112–4784 at `10^6`), but the density
ratio is not stable — it falls.

The verified count is flat: `k=36` has had its 2 verified cases since
`p ≤ 227` and `k=10` its 1 since `p = 641`; `k=6` gained its single case
at `p = 15667`; `k=18` has none. Thus `verified/adm` collapses
(e.g. `k=36`: `2.9×10^-2` at `X=10^3` → `6.4×10^-5` at `10^6`), i.e.
over 99.9% of prime-`a_p` cases at `10^6` fail the divisibility
`a_p ∣ 4^p − k` (4782 of 4784 for `k=36`; 2112 of 2112 for `k=18`).

### Cross-validation

- Admissible counts at `10^6` match Phase 17/Phase 20 exactly for
  `k = 18, 36, 10` (15296 / 31267 / 17139); `k = 6` (17584) is new.
- An independent plain-BSGS reimplementation (Phase 11-style, separate
  code path) reproduces, at `X = 10^5`, every count — admissible,
  prime-`a_p`, verified — and every verified record for all four `k`.
- Phase 11's bound-5000 self-log witnesses for `k = 10, 36` are recovered
  exactly; no Phase 11 record is contradicted.

## Mechanism verdict [HEURISTIC only — no infinitude claims]

- **Hunt A suggests no supply route.** In the specified even-`E` form a
  coherent pool is parity-impossible (in general, not just in range);
  in the parity-compatible odd form pools stay at size ≤ 3 with only
  four distinct products up to `E = 199`, flat since `E = 17`. An
  infinitude mechanism via coherent pools would need coherent sets at
  unbounded `E` (a fixed `E` gives a finite pool for `k = 18` only in
  the `2^E − 18` sense; recurrence would have to produce new sets) —
  nothing in range grows that way.
- **Hunt B suggests no supply route for any specific `k`.** The prime
  `a_p` supply is plentiful and growing in count, but it is not the
  bottleneck: the binding condition `a_p ∣ 4^p − k` holds for only
  0–2 cases per `k` up to `10^6`, with no new `k = 36` or `k = 10` case
  beyond `p = 641` and no `k = 18` case at all. A self-log supply route
  to infinitude would need verified cases at arbitrarily large `p`;
  the observed verified density is collapsing toward zero, not
  stabilising at a positive rate. (Heuristic reading only: for random
  prime `a_p = q`, `4^p ≡ k (mod q)` hits a prescribed residue with
  probability about `1/ord_q(4)` when it can hit at all, which is
  typically tiny — consistent with the observed near-emptiness.)
- Neither hunt, separately or together, points to a specific `k` with a
  plausible outside-HD′ infinitude mechanism in the ranges searched.
