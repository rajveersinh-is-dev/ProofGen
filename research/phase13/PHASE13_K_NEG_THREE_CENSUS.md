# Phase 13 — Exact Census for `k = −3`

**Command:** `python research/phase13/computational/phase13_k_neg_three_exact.py`
**Exit code:** `0`
**Bound:** odd primes `p ≤ 130`; sharpness order cap `r ≤ 10^6`.
**Output:** `research/phase13/computational/phase13_k_neg_three_exact.json`

## Method

For each odd prime `p ∤ 3`: fully factor `N = 2^p + 3` (trial division + deterministic
Miller–Rabin + Pollard–Brent rho), compute `d = ord_p(2)` and `a = log_2(−3) mod p`, keep
admissible `p` (`gcd(a,d) = 1`), enumerate **every** divisor `M` of `N` with
`M ≡ a (mod d)`, test exact membership `p·M ∈ A(−3)` by `pow(2, pM, pM) == −3 % (pM)`,
and test sharpness `ord_{r^e}(2) ∣ p(M−1)` for every prime power `r^e ∥ M` with `r ≤ 10^6`.
No partial factorization was needed: **0 unsplit cases** up to `p = 130`.

## Results

| p | d | a | #divisors | reps | sharp+ | sharp− | unknown | validated |
|---|---|---|---|---|---|---|---|---|
| 5 | 4 | 1 | 4 | 2 | 1 | 0 | 1 | 1 |
| 7 | 3 | 2 | 2 | 1 | 1 | 0 | 0 | 1 |
| 11 | 10 | 3 | 4 | 1 | 1 | 0 | 0 | 1 |
| 29 | 28 | 19 | 16 | 0 | 0 | 0 | 0 | 0 |
| 53 | 52 | 43 | 32 | 3 | 1 | 1 | 1 | 1 |
| 59 | 58 | 21 | 24 | 2 | 1 | 1 | 0 | 1 |
| 79 | 39 | 10 | 16 | 0 | 0 | 0 | 0 | 0 |
| 83 | 82 | 31 | 32 | 0 | 0 | 0 | 0 | 0 |
| 97 | 48 | 43 | 96 | 0 | 0 | 0 | 0 | 0 |
| 101 | 100 | 19 | 48 | 1 | 1 | 0 | 0 | 1 |
| 107 | 106 | 17 | 8 | 0 | 0 | 0 | 0 | 0 |

Summary: `29` primes done, `11` admissible, `10` class representations, `6` sharp,
`6` validated, `0` inconsistencies, maximal validated `n` = 19 bits.

## Findings

1. **The sharpness criterion is exact where computable.** Every `M` with
   `CompositeSharp`-style sharpness gave `p·M ∈ A(−3)` (6/6), and every validated `M`
   was sharp. This is a finite consistency check of the criterion, not a proof.
2. **A necessary correction was found and is now recorded.** The first run reported one
   inconsistency at `p = M = 5`. The CRT argument requires `gcd(p, M) = 1`: when `p ∣ M`
   the modulus contains `p²` and the sharpness test at `p^e` is insufficient. Such cases
   are now marked `unknown`, not sharp. This is exactly the `Nat.Coprime p M` hypothesis
   of Phase 10's Theorem C.
3. **No growth signal.** Representations are sporadic (0 for most `p`), and the largest
   validated `n = p·M` stays at 19 bits (`p = 59, M = 5531`). There is no sign that the
   sharp semigroup is unbounded; it is sparse in the exact window.

## Decision

The exact data does **not** justify attempting a proof that the sharp semigroup at
`k = −3` is unbounded. The honest options are (a) a larger exact census with a better
factorization budget, or (b) the analytic average-supply route. The self-log mechanism
(Phase 11) remains the only one that produced many `k = −3` witnesses (5 self-log hits),
but its supply is equally open.

*Finite-window caveat: `p ≤ 130`, and nothing here proves anything about infinitude.*
