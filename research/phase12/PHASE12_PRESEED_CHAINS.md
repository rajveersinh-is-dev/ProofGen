# Phase 12 — Preseed-chain search

## What was searched

A **preseed chain** is a sequence `M_0 | M_1 | M_2 | ...` with `M_{i+1} = M_i * p_i`,
`p_i` prime and `p_i ∤ 2 M_i`, satisfying at every step the three conditions of the
exact criterion `preseed_adjoin_prime_iff`
(`ProofGen/Erdos479/Phase10StructuralAndObstructions.lean`, ~line 65):

- **(A)** `(2^(v2 M_i) : Z) | k`
- **(B)** `p_i | 2^(M_i) - k`
- **(C)** `((2 mod oddPart(M_i))^(M_i))^(p_i) ≡ k (mod oddPart(M_i))`

Every recorded `M_{i+1}` is therefore in `A(k) = {n ≥ 1 : n | 2^n - k}` by the
iff, and each one is independently re-validated with the exact test
`pow(2, M, M) == k % M`. The script is deterministic (sorted branching,
fixed Miller–Rabin bases, fixed Pollard–Brent parameters).

## Command and result

```
python research/phase12/computational/phase12_preseed_chains.py
```

**Exit code: 0.** Runtime ~16 s. Output: `research/phase12/computational/phase12_preseed_chains.json`.

## Budget (finite, explicit)

| parameter | value |
|---|---|
| k values | −30, −6, 10, 18, 36, 50, −26, 3, 5, 7, 9, 11, 21, 25, 49, −3, −7, −11 |
| seeds | 1..30 (1..30 odd only for odd k; even seeds are pruned by (A)) |
| depth | ≤ 6 prime-adjoining steps |
| node budget | 20000 per k (max used: 43) |
| M cap | 600 |
| trial division | primes up to 10^7 (664 579 primes) |
| Pollard–Brent | 2 000 000 iterations per composite cofactor |
| Miller–Rabin | bases 2,3,5,7,11,13,17,19,23,29,31,37 |

Total nodes visited: **417**. No k hit the node budget, the depth bound, or the
M cap, so the listed results are exhaustive for this finite search space
(subject to the one incomplete factorisation noted below).

## Longest chain per k

| k | length | seed | prime chain | final M | validated `M \| 2^M − k` | last prime re-adjoinable |
|---|---|---|---|---|---|---|
| −30 | 1 | 2 | 17 | 34 | yes | no |
| −6 | 1 | 2 | 5 | 10 | yes | no |
| 10 | 1 | 2 | 3 | 6 | yes | no |
| 18 | 1 | 2 | 7 | 14 | yes | no |
| 36 | 1 | 1 | 17 | 17 | yes | no |
| 50 | 2 | 1 | 3, 7 | 21 | yes | no |
| −26 | 2 | 2 | 3, 5 | 30 | yes | no |
| 3 | 0 | — | — | — | (no extension found) | — |
| 5 | 1 | 1 | 3 | 3 | yes | no |
| 7 | 1 | 1 | 5 | 5 | yes | no |
| 9 | 1 | 1 | 7 | 7 | yes | no |
| 11 | 1 | 1 | 3 | 3 | yes | no |
| 21 | 1 | 1 | 19 | 19 | yes | no |
| 25 | 1 | 1 | 23 | 23 | yes | no |
| 49 | 1 | 1 | 47 | 47 | yes | no |
| −3 | 1 | 1 | 5 | 5 | yes | no |
| −7 | 2 | 1 | 3, 5 | 15 | yes | no |
| −11 | 1 | 1 | 13 | 13 | yes | no |

Chain-length distributions are in the JSON under `per_k[*].chains_by_length`
(e.g. `k = −26`: one chain of length 2 and ten of length 1; `k = 18`: five of
length 1). All 60 recorded extensions validate exactly.

## Repeatable-step pattern?

**No repeatable prime step was observed.** For every longest chain:

- no prime repeats inside the chain (`repeated_prime_in_chain = false`);
- adjoining the last prime once more fails at least one of (A)/(B)/(C), or the
  exact membership test (`last_prime_repeatable = false`).

So the data show no self-sustaining "adjoin p forever" pattern in this range.
This is a negative observation on a finite search, not a proof that no
repeatable step exists.

## Scope and honesty notes

- **Finite search.** The search is bounded (depth, M cap, node budget, trial
  bound, rho iterations). It is not a proof of anything about infinitely many
  `n`. A chain of length `L` proves only that the specific `M_i` on that chain
  lie in `A(k)`; it gives no lower bound on `A(k)` beyond those finite elements
  and no evidence of infinitude.
- **Primality.** All primality decisions in this run stayed below the proven
  deterministic Miller–Rabin bound `3.3·10^24` (the JSON field
  `primality_decisions_above_proven_MR_bound` is 0 for every k), so every
  factor treated as prime is actually prime.
- **One incomplete factorisation.** For `k = −26` at `M = 187`
  (`2^187 + 26`) a 46-digit composite cofactor resisted the bounded Pollard
  rho. This cannot affect the chain results: any adjoinable prime would need
  `p ≤ 600/187 = 3`, and neither `2` (divides `2M`) nor `3` (does not divide
  `2^187 + 26`) is eligible. All other factorisations are complete.
- **Condition (A) is invariant** under odd prime steps (`v2(M·p) = v2(M)`), so
  once (A) fails at a node the whole subtree is correctly pruned.
- The absence of long chains here is an empirical fact about the small `k` and
  seeds tested; larger seeds or other `k` may behave differently.
