# Phase 15 — Coherent Pool Search (extended to E ≤ 500)

## 1. Method

Script: `research/phase15/computational/phase15_coherent_search.py`
(standard library only, fully deterministic — no RNG anywhere; the
Pollard–Brent parameter schedule is fixed: attempt `t` uses `y = t+1`,
`c = t`).

Command (the run whose output is saved in
`research/phase15/computational/phase15_coherent_search.json`):

```
python research/phase15/computational/phase15_coherent_search.py
```

exit code `0`, total elapsed 238.48 s (recorded in the JSON).

For each `k ∈ {-3, 18, 36, 5}` and each `1 ≤ E ≤ 500` the probe:

1. forms `D = |2^E − k|` and factors it:
   - **trial division** by every prime `≤ 10^7` (664,579 primes),
     done as batched gcds against ~4096-bit products of prime chunks
     (3,590 chunks; staged `≤ 10^5`, a Miller–Rabin shortcut, then
     `≤ 10^7`), with direct division to strip multiplicities;
   - **deterministic Miller–Rabin** (fixed bases; the first 12 prime
     bases, exact for `n < 318,665,857,834,031,151,167,461`, and the
     first 25 prime bases above that — deterministic as a procedure,
     but a strong probable-prime test rather than a proof at those
     sizes; every reported hit is nevertheless validated exactly);
   - **Pollard–Brent** splitting of composite cofactors, batched gcds,
     budget 200,000 f-evaluations per cofactor.
   The factorisation of every `D` is self-checked inside the run:
   the product of the split prime powers times the unsplit cofactors
   must reproduce `D` exactly.
2. **Unsplit cofactors are never guessed.** A cofactor that survives
   the Brent budget is recorded verbatim (value as a string, plus bit
   length) in `unsplit_records`, and that `E` is flagged incomplete
   (`complete_E = false`). Subsets of the prime divisors that *were*
   found are still enumerated for such an `E`, and any hit — which is
   validated exactly, step 4 — is recorded with `complete_E = false`
   and excluded from the headline complete-`E` statistics. Such hits
   are genuine coherent pools (a subset of the true pool), but the
   search for that `E` is *not* claimed exhaustive.
3. takes the pool `S ⊆ {odd prime divisors of D}` found, with
   **pool cap 16**: if a pool had more than 16 distinct odd prime
   divisors the `E` would be recorded in `pool_overflow_E`, flagged
   incomplete, and not enumerated. The cap never triggered (largest
   pools seen: 9, 10, 10, 8 for the four `k`), so every found pool was
   enumerated in full. All non-empty subsets `S` are tested for
   `∏ S ≡ E (mod L)` with `L = lcm_{p∈S}(p−1)`.
4. validates every hit **exactly** by `pow(2, n, n) == k % n` with
   `n = ∏ S`; a validation failure would abort the run (none occurred).

## 2. Results (E ≤ 500)

Headline statistics below are over **complete `E` only** (factorisation
finished, no unsplit cofactor); the overall columns include the flagged
hits from incomplete `E`.

| k | complete E (of 500) | unsplit cofactors | max size (complete) | distinct n (complete) | max n (complete) | record attaining max n |
|---|---|---|---|---|---|---|
| −3 | 214 | 286 | 2 | 2 | 917 | `E=137, {7,131}` |
| 18 | 181 | 319 | 3 | 4 | 86555 | `E=35, {5,7,2473}` |
| 36 | 182 | 318 | 2 | 2 | 697 | `E=57, {17,41}` |
| 5 | 209 | 291 | 1 | 1 | 3 | `E=1, {3}` |

Distinct validated `n` on complete `E`: `k=−3`: {5, 917};
`k=18`: {35, 77, 5957, 86555}; `k=36`: {17, 697}; `k=5`: {3}.

Including hits from incomplete `E`, the distinct values gain
`3223 = 11·293` (at `E=303`) for `k=−3` (overall max `n = 3223`, size 2)
and `43921 = 167·263` (`E=429`) and `49901 = 139·359` (`E=497`) for
`k=18` (overall max size still 3, max `n` still 86555, 6 distinct `n`).
For `k=36` and `k=5` the overall statistics equal the complete-`E` ones.

Totals: 786 of 2000 `(k, E)` pairs fully factored; **1,214 unsplit
cofactors** (286 + 319 + 318 + 291, exactly one per incomplete `E`).
Unsplit cofactors by 100-block of `E` (rows `k = −3, 18, 36, 5`):
`[1, 52, 73, 77, 83]`, `[2, 46, 83, 92, 96]`, `[2, 46, 82, 92, 96]`,
`[4, 49, 68, 83, 87]` — i.e. factorisation is nearly always complete for
`E ≤ 100`, but most `E > 200` have a cofactor whose smallest prime
factor exceeds what 200,000 Brent steps (plus trial division to `10^7`)
can reach. All 1,214 cofactors are listed in the JSON.

## 3. Comparison with Phase 14 (E ≤ 120)

A preliminary run of the same script with `--emax 120` (6.1 s, exit 0)
reproduced the Phase 14 table exactly (max sizes 1/3/2/1, distinct
counts 1/4/2/1, maxima 5/86555/697/3 with the same records), which
cross-checks the new factoriser/enumerator against the Phase 14 probe.

Extending to `E ≤ 500` changes only the `k = −3` line: it gains a
complete-`E` coherent pair `{7,131}` at `E=137` with
`n = 917 ∈ A(−3)` (and, on an incomplete `E`, the pair
`{11,293}` giving `3223`). The maxima for `k = 18, 36, 5` are unchanged:
no new distinct `n` on complete `E`, and the largest witness is still
`86555 = 5·7·2473` at `E=35`.

## 4. Size ≥ 4?

**No coherent set of size ≥ 4 appeared** — neither among the
complete-`E` records nor among the flagged records from incomplete `E`
(478 records in total across the four `k`, most of them the recurring
singletons `{5}` for `k=−3` on `E ≡ 1 (mod 4)` and `{3}` for `k=5` on
odd `E`, and the recurring pairs `{5,7}`, `{7,11}` for `k=18` and
`{17,41}` for `k=36`).

Caveat, stated plainly: because 1,214 cofactors remain unsplit, this is
**not** an exhaustive proof that no size-≥4 coherent pool exists with
`E ≤ 500`. It is exhaustive over the 786 completely factored `E`, and
over the found prime divisors for the remaining `E`; a size-≥4 pool
involving a prime divisor hidden inside an unsplit cofactor would be
missed. Within those limits, the extension to `E ≤ 500` shows the same
pattern as Phase 14 at `E ≤ 120`: maximum coherent size does not grow
(3, attained only for `k=18`), and the values of `n` stay small
(maximum 86555 on complete `E`).

## 5. Verification of the saved output

- Final command `python research/phase15/computational/phase15_coherent_search.py`,
  exit `0`, 238.48 s; the JSON it wrote is the one summarised above.
- The factorisation self-check (step 1) and the per-hit exact
  validation `pow(2, n, n) == k % n` (step 4) both ran inside the probe;
  a failure of either aborts with a non-zero exit.
- Independent re-check of the written JSON (separate snippet, read-only):
  for all 478 records it re-verified `∏ S = n`, `n ≡ E (mod lcm(p−1))`,
  `p ∣ 2^E − k` for every `p ∈ S`, and `pow(2, n, n) == k % n` —
  0 failures.

## 6. Files

- `research/phase15/computational/phase15_coherent_search.py` — the probe
  (defaults: `E ≤ 500`, the parameters of §1; `--emax`/`--out` optional).
- `research/phase15/computational/phase15_coherent_search.json` — full
  output: per-`k` complete/overall summaries, every unsplit cofactor,
  every coherent record (`E`, `S`, `n`, size, `complete_E` flag).
- `research/phase15/PHASE15_COHERENT_POOL_SEARCH.md` — this report.

This is a finite search only; it proves nothing about `E > 500` or
about infinitude for `A(k)`.
