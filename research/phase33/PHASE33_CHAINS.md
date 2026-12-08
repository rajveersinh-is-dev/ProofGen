# Phase 33 (S1) — Adjoin-Chain Hunter: Greedy Prime-Adjoining Chains

**Agent:** S1 (Adjoin-Chain Hunter), Phase 33, Erdős Problem 479
**Deliverables:** `research/phase33/computational/phase33_chains.py`,
`research/phase33/computational/phase33_chains.json`, this report.
No Lean files were edited.

## Question

The Lean lemma `adjoin_prime_of_dvd` (`ProofGen/Erdos479/PrimeAdjoining.lean:44`)
states that if `n ∈ A(k)`, `p` is prime, `p ∤ n`, `(p : ℤ) ∣ 2^n − k`, and
`k^p ≡ k [ZMOD n]`, then `n·p ∈ A(k)`. Iterating it would grow one seed into
infinitely many elements of `A(k)` — *provided an admissible prime exists at
every stage*. This campaign tests that proviso computationally: starting from
each specified seed, repeatedly adjoin the smallest admissible prime
`p ≤ 10^7`, up to 10 steps.

## Method [COMPUTED]

- **Seeds:** `k=36`: 1738, 21338; `k=6`: 6611474, 10669;
  `k=−3`: 5, 917, 3223, 62911, 326329, 395819; `k=27`: 5, 174934013.
  (12 seeds total.)
- **Seed check:** `pow(2, n0, n0) == k % n0` for every seed, before any chain.
- **Candidate search:** primes `p ≤ 10^7` in increasing order (bytearray sieve;
  π(10^7) = 664579, largest such prime 9999991). A prime is a divisor candidate
  iff `pow(2, n, p) == k % p`; the integer `2^n − k` itself is never formed
  (built-in modular exponentiation, `O(log n)` multiplications).
- **Admissibility:** candidate `p` with additionally `p ∤ n` and
  `pow(k % n, p, n) == k % n`. Python's `%` with a positive modulus gives the
  correct residue for negative `k` (e.g. `k = −3`), so the congruence tests are
  sign-correct.
- **Greedy rule:** adjoin the smallest admissible `p`, replace `n` by `n·p`,
  and (in code) verify `pow(2, n·p, n·p) == k % (n·p)` directly after each
  adjoin. As no seed ever produced an admissible prime (below), that
  verification branch was never exercised in this run.
- **Stop:** after 10 successful adjoins, or at the first `n` with no admissible
  prime `≤ 10^7`; in the latter case the full scan (divisor counts and smallest
  failing examples) is recorded.
- **Reproduce:** `python research/phase33/computational/phase33_chains.py`
  from the repository root (writes `phase33_chains.json` beside the script).
  Total runtime of the recorded run: 6.14 s (sieve 0.41 s).

## Results [COMPUTED]

- **All 12 seeds verified:** `pow(2, n0, n0) == k % n0` held for every seed.
- **Every chain has length 0.** No seed reached even the first adjoin step:
  at `n = n0` (attempted step 1, for every seed) there is **no admissible
  prime `p ≤ 10^7`**, so no seed reached the 10-step cap and no `n·p`
  verification ever occurred.
- Each first-step scan examined all 664579 primes `≤ 10^7`. The full
  obstruction data is:

| k | n₀ (seed = failure point) | # prime divisors of 2^n−k with p ≤ 10⁷ | of which p ∣ n | of which k^p ≡ k (mod n) | of which k^p ≢ k (mod n) | admissible | All such divisors p (failure reason) |
|---|---|---|---|---|---|---|---|
| 36 | 1738 | 6 | 3 | 0 | 6 | 0 | 2 (p∣n, kpow fail), 11 (p∣n, kpow fail), 13 (kpow fail), 19 (kpow fail), 79 (p∣n, kpow fail), 126859 (kpow fail) |
| 36 | 21338 | 7 | 3 | 0 | 7 | 0 | 2 (p∣n, kpow fail), 11 (kpow fail), 47 (p∣n, kpow fail), 103 (kpow fail), 227 (p∣n, kpow fail), 757 (kpow fail), 69313 (kpow fail) |
| 6 | 6611474 | 3 | 3 | 0 | 3 | 0 | 2 (p∣n, kpow fail), 211 (p∣n, kpow fail), 15667 (p∣n, kpow fail) |
| 6 | 10669 | 5 | 2 | 0 | 5 | 0 | 2 (kpow fail), 11 (kpow fail), 47 (p∣n, kpow fail), 227 (p∣n, kpow fail), 757 (kpow fail) |
| −3 | 5 | 2 | 1 | 1 | 1 | 0 | 5 (p∣n only), 7 (kpow fail) |
| −3 | 917 | 4 | 2 | 0 | 4 | 0 | 5 (kpow fail), 7 (p∣n, kpow fail), 131 (p∣n, kpow fail), 599309 (kpow fail) |
| −3 | 3223 | 4 | 2 | 0 | 4 | 0 | 11 (p∣n, kpow fail), 179 (kpow fail), 293 (p∣n, kpow fail), 4349 (kpow fail) |
| −3 | 62911 | 3 | 2 | 0 | 3 | 0 | 53 (p∣n, kpow fail), 1187 (p∣n, kpow fail), 167023 (kpow fail) |
| −3 | 326329 | 5 | 2 | 0 | 5 | 0 | 5 (kpow fail), 59 (p∣n, kpow fail), 5531 (p∣n, kpow fail), 60601 (kpow fail), 5301097 (kpow fail) |
| −3 | 395819 | 5 | 2 | 0 | 5 | 0 | 7 (kpow fail), 101 (p∣n, kpow fail), 2861 (kpow fail), 3919 (p∣n, kpow fail), 6563 (kpow fail) |
| 27 | 5 | 1 | 1 | 1 | 0 | 0 | 5 (p∣n only) |
| 27 | 174934013 | 4 | 2 | 0 | 4 | 0 | 5 (kpow fail), 677 (kpow fail), 11213 (p∣n, kpow fail), 15601 (p∣n, kpow fail) |

Since every divisor count is ≤ 7 (far below the script's 25-example storage
cap), the divisor lists above are complete over `p ≤ 10^7`, not truncated
samples; they are simultaneously the smallest failing examples.

### Where the obstruction sits [COMPUTED]

Aggregating the first-step scans over all 12 seeds (49 prime divisors
`p ≤ 10^7` of some `2^n − k` in total):

- 25 divisors divide `n` (excluded by the `p ∤ n` hypothesis). This is
  expected: `2^n ≡ k (mod n)` forces every prime factor of `n` to divide
  `2^n − k` [DERIVED from the seed congruence].
- 47 of the 49 divisors **fail** the `k^p ≡ k (mod n)` condition.
- Only 2 divisors satisfy `k^p ≡ k (mod n)`: `p = 5` at `n = 5` for both
  `k = −3` and `k = 27` — and in both cases `p = n`, so they are excluded by
  `p ∤ n` alone.
- All 24 divisors with `p ∤ n` (genuinely new primes) fail `k^p ≡ k (mod n)`.

So within `p ≤ 10^7`, the binding constraint at every seed is the
`k^p ≡ k (mod n)` hypothesis: it eliminates every new prime divisor, and the
only primes passing it are the seed value `5` itself. The divisor condition
`p ∣ 2^n − k` is never the sole obstruction for a new prime — new divisors
exist at every seed (e.g. `p = 126859` for `k=36, n=1738`; `p = 5301097` for
`k=−3, n=326329`; `p = 677` for `k=27, n=174934013`), but each fails the
`k^p` congruence mod `n`.

## Honest scope

- [COMPUTED] These are **finite, bounded** computations: primes `> 10^7` were
  not searched. A failure above means only that no prime `≤ 10^7` is
  admissible at the seed `n₀` under the (here vacuous) greedy choices. An
  admissible prime `> 10^7` dividing `2^n − k` is **not** ruled out at any
  seed, and `2^n − k` certainly has prime factors beyond the bound for the
  large seeds.
- Because the failure occurs at step 1 with zero admissible primes in range,
  there is no branching to explore within the bound: non-greedy choices could
  only matter for a first prime `> 10^7`.
- Nothing here proves or disproves infinitude of `A(k)` for any `k`. The Lean
  lemma gives infinitude only conditionally on an admissible prime existing
  at *every* stage; this run shows that condition already fails inside
  `p ≤ 10^7` at the very first step for all 12 specified seeds. Whether it
  holds for larger primes (where `k^p ≡ k (mod n)` would typically require
  `p ≡ 1` modulo the order of `k` mod `n`, when that order is defined) is
  outside this computation's scope.
- No theorem is claimed proved; no Lean code was changed or built.

## Verification of the computation [COMPUTED]

The recorded JSON was cross-checked with an independent snippet (fresh sieve,
same bound):

- π(10^7) = 664579 confirmed; all 12 seed congruences re-verified.
- Divisor lists and `k^p` outcomes recomputed via direct `pow(k, p, n)`
  (negative-base form) matched the JSON exactly for all 12 seeds, with
  admissible count 0 in every case.
- For the five smallest seeds (`(k,n) = (−3,5), (27,5), (−3,917), (36,1738),
  (−3,3223)`), the literal integers `2^n − k` were formed and trial-divided by
  all primes `≤ 10^7`; the resulting divisor lists matched the
  modular-exponentiation search exactly (e.g. `2^917 + 3` has prime divisors
  `{5, 7, 131, 599309}` in range).

## Files

- `research/phase33/computational/phase33_chains.py` — search script
  (sieve, seed verification, greedy scan, obstruction recording, JSON output).
- `research/phase33/computational/phase33_chains.json` — machine-readable
  record: metadata, per-seed verification, chain steps (empty for all seeds),
  and full first-failure obstruction data.
- `research/phase33/PHASE33_CHAINS.md` — this report.
