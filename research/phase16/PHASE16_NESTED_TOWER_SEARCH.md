# Phase 16 - Nested 2-Power Tower Search (S1)

Computational search only. No Lean files were edited by this task.

## Definitions and scope

- `A(k) = {n >= 1 : n | 2^n - k}`, tested exactly as `pow(2, n, n) == k % n`.
- Primary (strict) step: adjoin a prime divisor `r` of a Fermat number `F_s = 2^(2^s) + 1` (`s = 0..8`) to a solution `n`, where `ord_r(2) = 2^(s+1)`, `r` does not divide `2n`, `r | 2^n - k`, the nesting condition `ord(2 mod oddPart(n)) | 2^(s+1)` holds, and `T = s+1` is **strictly above** every previous odd prime level. Every descendant is validated exactly before use.
- A secondary non-strict BFS (`T >= log2 L_n`, the bare nesting theorem) is reported as a sensitivity check.
- **Length/depth** = number of adjoined Fermat primes from the root seed. Seeds are `n = 1` plus every validated solution `n <= 100000` for the target `k`. The `n = 1`-rooted BFS has no seed bound on descendants.
- Reproduce (successful run exits 0):

```powershell
python research/phase16/computational/phase16_nested_tower.py
```

## Fermat factorisation (this run)

Trial division by all primes <= 1,000,000, deterministic Miller-Rabin, Pollard-Brent budget 200,000 f-evaluations per composite cofactor. Incomplete cofactors are recorded verbatim and contribute no candidates.

| s | F_s bits | complete | prime factors found | unsplit cofactor |
|---|---|---|---|---|
| 0 | 2 | true | 3 | - |
| 1 | 3 | true | 5 | - |
| 2 | 5 | true | 17 | - |
| 3 | 9 | true | 257 | - |
| 4 | 17 | true | 65537 | - |
| 5 | 33 | true | 641, 6700417 | - |
| 6 | 65 | true | 274177, 67280421310721 | - |
| 7 | 129 | false | (none) | 340282366920938463463374607431768211457 |
| 8 | 257 | false | (none) | 115792089237316195423570985008687907853269984665640564039457584007913129639937 |

Every candidate prime above was verified to satisfy `2^(2^s) == -1 (mod r)` and `2^(2^(s+1)) == 1 (mod r)`, hence `ord_r(2) = 2^(s+1)` exactly. Full values are in the JSON.

### Candidates used

| s | r | T = s+1 |
|---|---|---|
| 0 | 3 | 1 |
| 1 | 5 | 2 |
| 2 | 17 | 3 |
| 3 | 257 | 4 |
| 4 | 65537 | 5 |
| 5 | 641 | 6 |
| 5 | 6700417 | 6 |
| 6 | 274177 | 7 |
| 6 | 67280421310721 | 7 |

## Seeds (validated exactly, n <= seed bound)

- `k = -3` (5): 1, 5, 917, 3223, 62911
- `k = 5` (3): 1, 3, 19147
- `k = 9` (2): 1, 7
- `k = 18` (15): 1, 2, 14, 35, 77, 98, 686, 1715, 5957, 18995, 26075, 43921, 49901, 52334, 86555
- `k = 36` (10): 1, 2, 4, 17, 20, 697, 1738, 2060, 10180, 21338
- `k = 10` (5): 1, 2, 6, 18, 16666
- `k = -30` (7): 1, 2, 34, 3634, 17578, 28282, 46138

## Per-k results (strict primary mode)

| k | strict max depth (all seeds) | strict max depth (root 1) | non-strict max depth (all seeds) | chains at strict max depth | length >= 3 chain? |
|---|---|---|---|---|---|
| -3 | 1 | 1 | 1 | 1 --5(s=1,T=2)--> 5 | false |
| 5 | 1 | 1 | 1 | 1 --3(s=0,T=1)--> 3 | false |
| 9 | 0 | 0 | 0 | - (max depth 0) | false |
| 18 | 0 | 0 | 0 | - (max depth 0) | false |
| 36 | 1 | 1 | 1 | 1 --17(s=2,T=3)--> 17; 4 --5(s=1,T=2)--> 20 | false |
| 10 | 1 | 0 | 1 | 2 --3(s=0,T=1)--> 6 | false |
| -30 | 1 | 0 | 1 | 2 --17(s=2,T=3)--> 34 | false |

**New length >= 3 chains: none** in either mode for any target `k` (see JSON `headline` for the machine-readable statement; the maximum length found is 1 in strict mode).

### Successful strict steps (validated descendants)

- `k=-3`: root seed 1, n=1 -- adjoin r=5 (s=1, T=2) --> n*r=5 (validated: true)
- `k=5`: root seed 1, n=1 -- adjoin r=3 (s=0, T=1) --> n*r=3 (validated: true)
- `k=36`: root seed 1, n=1 -- adjoin r=17 (s=2, T=3) --> n*r=17 (validated: true)
- `k=36`: root seed 4, n=4 -- adjoin r=5 (s=1, T=2) --> n*r=20 (validated: true)
- `k=10`: root seed 2, n=2 -- adjoin r=3 (s=0, T=1) --> n*r=6 (validated: true)
- `k=-30`: root seed 2, n=2 -- adjoin r=17 (s=2, T=3) --> n*r=34 (validated: true)

### Divides-but-rejected hits (strict mode)

Cases where `r | 2^n - k` held at a visited state but the step was not enqueued. `r | 2n` rows are self-hits (the prime already divides `n`).

| k | root seed | n before (depth) | r (s, T) | reason | descendant validated? |
|---|---|---|---|---|---|
| -3 | 5 | 5 (0) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| -3 | 917 | 917 (0) | 5 (1, 2) | nesting fails: L_n not a power of 2 | false |
| -3 | 1 | 5 (1) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| 5 | 3 | 3 (0) | 3 (0, 1) | r divides 2n (prime already divides n) | false |
| 5 | 19147 | 19147 (0) | 3 (0, 1) | nesting fails: L_n not a power of 2 | false |
| 5 | 1 | 3 (1) | 3 (0, 1) | r divides 2n (prime already divides n) | false |
| 9 | 7 | 7 (0) | 17 (2, 3) | nesting fails: L_n not a power of 2 | false |
| 18 | 35 | 35 (0) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| 18 | 1715 | 1715 (0) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| 18 | 18995 | 18995 (0) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| 18 | 26075 | 26075 (0) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| 18 | 86555 | 86555 (0) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| 36 | 17 | 17 (0) | 17 (2, 3) | r divides 2n (prime already divides n) | false |
| 36 | 20 | 20 (0) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| 36 | 697 | 697 (0) | 17 (2, 3) | r divides 2n (prime already divides n) | false |
| 36 | 2060 | 2060 (0) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| 36 | 10180 | 10180 (0) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| 36 | 1 | 17 (1) | 17 (2, 3) | r divides 2n (prime already divides n) | false |
| 36 | 4 | 20 (1) | 5 (1, 2) | r divides 2n (prime already divides n) | false |
| 10 | 6 | 6 (0) | 3 (0, 1) | r divides 2n (prime already divides n) | true |
| 10 | 18 | 18 (0) | 3 (0, 1) | r divides 2n (prime already divides n) | false |
| 10 | 16666 | 16666 (0) | 3 (0, 1) | nesting fails: L_n not a power of 2 | false |
| 10 | 16666 | 16666 (0) | 641 (5, 6) | r divides 2n (prime already divides n) | false |
| 10 | 2 | 6 (1) | 3 (0, 1) | r divides 2n (prime already divides n) | true |
| -30 | 34 | 34 (0) | 17 (2, 3) | r divides 2n (prime already divides n) | false |
| -30 | 3634 | 3634 (0) | 17 (2, 3) | nesting fails: L_n not a power of 2 | false |
| -30 | 17578 | 17578 (0) | 17 (2, 3) | r divides 2n (prime already divides n) | false |
| -30 | 28282 | 28282 (0) | 17 (2, 3) | nesting fails: L_n not a power of 2 | false |
| -30 | 46138 | 46138 (0) | 17 (2, 3) | r divides 2n (prime already divides n) | false |
| -30 | 2 | 34 (1) | 17 (2, 3) | r divides 2n (prime already divides n) | false |

### GCD failures

`gcd(F_s, 2^n - k)` was computed for every `s = 0..8` at every state visited by the strict BFS. `gcd = 1` is a gcd failure at that level (no prime divisor of `F_s` - known, unknown, or in an incompletely factored cofactor - divides `2^n - k`). All state/level pairs with `gcd > 1` are listed below; every other pair has `gcd = 1`.

| k | s | visited states with gcd > 1: (n, gcd) |
|---|---|---|
| -3 | 0 | none (all gcd = 1) |
| -3 | 1 | (root=1, depth=0, n=1, gcd=5); (root=5, depth=0, n=5, gcd=5); (root=917, depth=0, n=917, gcd=5); (root=1, depth=1, n=5, gcd=5) |
| -3 | 2 | none (all gcd = 1) |
| -3 | 3 | none (all gcd = 1) |
| -3 | 4 | none (all gcd = 1) |
| -3 | 5 | none (all gcd = 1) |
| -3 | 6 | none (all gcd = 1) |
| -3 | 7 | none (all gcd = 1) |
| -3 | 8 | none (all gcd = 1) |
| 5 | 0 | (root=1, depth=0, n=1, gcd=3); (root=3, depth=0, n=3, gcd=3); (root=19147, depth=0, n=19147, gcd=3); (root=1, depth=1, n=3, gcd=3) |
| 5 | 1 | none (all gcd = 1) |
| 5 | 2 | none (all gcd = 1) |
| 5 | 3 | none (all gcd = 1) |
| 5 | 4 | none (all gcd = 1) |
| 5 | 5 | none (all gcd = 1) |
| 5 | 6 | none (all gcd = 1) |
| 5 | 7 | none (all gcd = 1) |
| 5 | 8 | none (all gcd = 1) |
| 9 | 0 | none (all gcd = 1) |
| 9 | 1 | none (all gcd = 1) |
| 9 | 2 | (root=7, depth=0, n=7, gcd=17) |
| 9 | 3 | none (all gcd = 1) |
| 9 | 4 | none (all gcd = 1) |
| 9 | 5 | none (all gcd = 1) |
| 9 | 6 | none (all gcd = 1) |
| 9 | 7 | none (all gcd = 1) |
| 9 | 8 | none (all gcd = 1) |
| 18 | 0 | none (all gcd = 1) |
| 18 | 1 | (root=35, depth=0, n=35, gcd=5); (root=1715, depth=0, n=1715, gcd=5); (root=18995, depth=0, n=18995, gcd=5); (root=26075, depth=0, n=26075, gcd=5); (root=86555, depth=0, n=86555, gcd=5) |
| 18 | 2 | none (all gcd = 1) |
| 18 | 3 | none (all gcd = 1) |
| 18 | 4 | none (all gcd = 1) |
| 18 | 5 | none (all gcd = 1) |
| 18 | 6 | none (all gcd = 1) |
| 18 | 7 | none (all gcd = 1) |
| 18 | 8 | none (all gcd = 1) |
| 36 | 0 | none (all gcd = 1) |
| 36 | 1 | (root=4, depth=0, n=4, gcd=5); (root=20, depth=0, n=20, gcd=5); (root=2060, depth=0, n=2060, gcd=5); (root=10180, depth=0, n=10180, gcd=5); (root=4, depth=1, n=20, gcd=5) |
| 36 | 2 | (root=1, depth=0, n=1, gcd=17); (root=17, depth=0, n=17, gcd=17); (root=697, depth=0, n=697, gcd=17); (root=1, depth=1, n=17, gcd=17) |
| 36 | 3 | none (all gcd = 1) |
| 36 | 4 | none (all gcd = 1) |
| 36 | 5 | none (all gcd = 1) |
| 36 | 6 | none (all gcd = 1) |
| 36 | 7 | none (all gcd = 1) |
| 36 | 8 | none (all gcd = 1) |
| 10 | 0 | (root=2, depth=0, n=2, gcd=3); (root=6, depth=0, n=6, gcd=3); (root=18, depth=0, n=18, gcd=3); (root=16666, depth=0, n=16666, gcd=3); (root=2, depth=1, n=6, gcd=3) |
| 10 | 1 | none (all gcd = 1) |
| 10 | 2 | none (all gcd = 1) |
| 10 | 3 | none (all gcd = 1) |
| 10 | 4 | none (all gcd = 1) |
| 10 | 5 | (root=16666, depth=0, n=16666, gcd=641) |
| 10 | 6 | none (all gcd = 1) |
| 10 | 7 | none (all gcd = 1) |
| 10 | 8 | none (all gcd = 1) |
| -30 | 0 | none (all gcd = 1) |
| -30 | 1 | none (all gcd = 1) |
| -30 | 2 | (root=2, depth=0, n=2, gcd=17); (root=34, depth=0, n=34, gcd=17); (root=3634, depth=0, n=3634, gcd=17); (root=17578, depth=0, n=17578, gcd=17); (root=28282, depth=0, n=28282, gcd=17); (root=46138, depth=0, n=46138, gcd=17); (root=2, depth=1, n=34, gcd=17) |
| -30 | 3 | none (all gcd = 1) |
| -30 | 4 | none (all gcd = 1) |
| -30 | 5 | none (all gcd = 1) |
| -30 | 6 | none (all gcd = 1) |
| -30 | 7 | none (all gcd = 1) |
| -30 | 8 | none (all gcd = 1) |

At the maximal-depth strict states with depth > 0, every level strictly above the state's previous maximum level has `gcd(F_s, 2^n - k) = 1`:

| k | maximal state (root -> chain) | levels above previous max: gcds |
|---|---|---|
| -3 | 1 --5(s=1,T=2)--> 5 | s=2: gcd=1; s=3: gcd=1; s=4: gcd=1; s=5: gcd=1; s=6: gcd=1; s=7: gcd=1; s=8: gcd=1 |
| 5 | 1 --3(s=0,T=1)--> 3 | s=1: gcd=1; s=2: gcd=1; s=3: gcd=1; s=4: gcd=1; s=5: gcd=1; s=6: gcd=1; s=7: gcd=1; s=8: gcd=1 |
| 9 | - (max depth 0; no eligible step from any seed) | see gcd table and rejected hits above |
| 18 | - (max depth 0; no eligible step from any seed) | see gcd table and rejected hits above |
| 36 | 1 --17(s=2,T=3)--> 17 | s=3: gcd=1; s=4: gcd=1; s=5: gcd=1; s=6: gcd=1; s=7: gcd=1; s=8: gcd=1 |
| 36 | 4 --5(s=1,T=2)--> 20 | s=2: gcd=1; s=3: gcd=1; s=4: gcd=1; s=5: gcd=1; s=6: gcd=1; s=7: gcd=1; s=8: gcd=1 |
| 10 | 2 --3(s=0,T=1)--> 6 | s=1: gcd=1; s=2: gcd=1; s=3: gcd=1; s=4: gcd=1; s=5: gcd=1; s=6: gcd=1; s=7: gcd=1; s=8: gcd=1 |
| -30 | 2 --17(s=2,T=3)--> 34 | s=3: gcd=1; s=4: gcd=1; s=5: gcd=1; s=6: gcd=1; s=7: gcd=1; s=8: gcd=1 |

## Caveats

- All-seed maxima are exact over the stated seed bound and the candidate set found in this run; they are not statements about seeds above the bound.
- Levels whose Fermat factorisation is incomplete in this run contribute no candidate primes. For those levels the gcd table above is the evidence at visited states: `gcd > 1` there would have flagged a divisor (known or unknown) and none was found (incompletely factored levels: [7, 8]).
- The persistence heuristic in Phase 15 predicts finitely many tower steps for a fixed remaining `k`; this finite search is consistent with that picture for the seven targets here and proves nothing about infinitude in either direction.

Runtime: 0.64 s. Machine-readable detail (attempt counts, every hit, every gcd record, every visited state): `research/phase16/computational/phase16_nested_tower.json`.
