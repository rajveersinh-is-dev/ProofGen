# Phase 18 (S1) — Base-2 Smoothness Search: Does omega2(p) = 0 Ever Occur?

## Question and answer

For odd `k in {-3, 5, 9, 27, -7, 11, 21, 125}`, let
`P_k^(2) = admissibleTwoPrimes k` (Phase 15: odd primes `p` not dividing
`k` with `ord_p(k) = ord_p(2)`), `d_p = ord_p(2)`, and

```
omega2(p) = #{prime q | 2^p - k : q > p}.
```

**Answer within the searched range: yes, but only in three trivial
small cases:**

| k | p | 2^p - k | factorisation |
|---:|---:|---:|---|
| 5 | 3 | 3 | 3 (prime, = p) |
| 27 | 5 | 5 | 5 (prime, = p) |
| 11 | 3 | -3 | -3, i.e. \|2^p - k\| = 3 (= p) |

No other admissible `p <= 500000` for any of the eight `k` has
`omega2(p) = 0`. This is a bounded computational result only; nothing is
claimed beyond `p <= 500000`.

## Why `omega2(p) = 0` is the same as `2^p - k` being `p`-smooth

`d_p | p-1`, so `d_p <= p-1 < p < q` for every prime `q > p`. Hence the
"q does not divide d_p" condition is vacuous for `q > p`, and
`omega2(p) = 0` iff `2^p - k` has no prime factor `> p`, i.e. iff every
prime factor of `|2^p - k|` is `<= p` (`2^p - k` is `p`-smooth).

## Method

Script: `research/phase18/computational/phase18_smoothness_two.py`
(standard library only, deterministic — no randomness at all, hence no
random seeds are needed — and no full factorization of `2^p - k`).
It is adapted from `research/phase17/computational/phase17_smoothness.py`
(the base-4 version) with base `4` replaced by base `2` throughout.

1. **Admissible enumeration**: sieve odd primes `p <= P_MAX`; factor
   `p-1` by trial division; compute `d_p = ord_p(2)` and `ord_p(k)` from
   that factorization; keep `p` iff `p` does not divide `k`,
   `ord_p(k) = d_p`, and the baby-step/giant-step discrete log
   `a_p = log_2(k) mod p` (smallest `a` in `[0, d_p)` with
   `2^a == k (mod p)`, verified by `pow(2, a_p, p) == k % p`) satisfies
   `gcd(a_p, d_p) = 1`. (Given a BSGS solution, `ord_p(k) = d_p/gcd(a_p, d_p)`,
   so the order test and the gcd test are equivalent; both are checked,
   BSGS only on survivors of the cheap order test.)
2. **DLP marking**: for each odd prime `q <= Q_MAX` with `q` not dividing
   `k`, compute `D_q = ord_q(2)` and `a_{k,q} = log_2(k) mod q` in
   `[0, D_q)` if it exists (direct subgroup enumeration when
   `D_q <= 2048`, else a shared BSGS baby table with per-`k` giant steps
   after the subgroup test `pow(k, D_q, q) == 1`). Then
   `q | 2^p - k` iff `p == a_{k,q} (mod D_q)`, so all admissible `p` hit
   by `q` are marked in one arithmetic-progression sweep. The script
   enforces `Q_MAX >= P_MAX`, so the marking universe contains every
   prime `<= p` for every admissible `p` tested.
3. **Stripping**: `N = 2^p - k = (1 << p) - k` as an exact Python integer.
   Unlike Phase 17, `N` need not be positive here (it is negative for
   exactly two admissible records in range: `(k, p) = (11, 3)` and
   `(125, 3)`), and `N` is always odd (`2^p` even, `k` odd). Stripping is
   therefore done on `|N|` (prime divisibility is sign-independent;
   `N = 0` is impossible for odd `k` and would be recorded as a failure).
   All factors of 2 are removed at once via the lowbit (in fact `v2 = 0`
   for every record here), and every marked odd `q <= p` is divided out
   with multiplicity by exact `divmod`. Let `R` be the remainder:
   - `R == 1` iff `2^p - k` is `p`-smooth iff `omega2(p) = 0`;
   - `R > 1` iff `omega2(p) >= 1`. (Every prime divisor `<= p` of `N` was
     stripped — an odd prime `q | k` cannot divide `N`, since it would
     divide `2^p` — so any prime divisor of `R > 1` exceeds `p`.)
4. **Cross-validation**: for every admissible `p <= 5000` and every odd
   prime `q <= Q_MAX`, both the full DLP marking and its `q <= p` part
   were compared against the direct test `pow(2, p, q) == k % q`:
   **1395 admissible (k, p) pairs checked, over 41537 odd primes q,
   i.e. 57944115 (k, p, q) triples, 0 mismatches**.

For nonsmooth `p`, each record in the JSON stores `R.bit_length()` and,
only when `R.bit_length() <= 4096`, a Miller–Rabin verdict on `R`.
Miller–Rabin bases (fixed; diagnostic only — the smooth/nonsmooth
verdict is `R == 1` vs `R > 1` and never uses Miller–Rabin):

- `n < 2^64`: `{2, 325, 9375, 28178, 450775, 9780504, 1795265022}`
  (deterministic for `n < 2^64`);
- `n < 3317044064679887385961981`: first 13 prime bases `2..41`
  (deterministic in this range);
- larger `n <= 2^4096`: first 16 prime bases `2..53` (a fixed strong
  probable-prime test, **not** a proven deterministic bound beyond the
  range above). For most large `p`, `R` has far more than 4096 bits and
  no Miller–Rabin verdict is recorded (`null`).

## Run

Required bound was `p <= 200000`, extendable to `500000` if fast. A
preliminary run at the required bound finished quickly
(`--p-max 200000 --q-max 200000`, exit code 0, 63.5 s console total, no
inconsistencies, same three smooth examples), so the saved JSON is the
extended run at the achieved bound **500000**:

```
python research\phase18\computational\phase18_smoothness_two.py --p-max 500000 --q-max 500000
```

Exit code **0**, zero inconsistencies, runtime 125.019 s (as recorded in
the JSON `run_info`). Output:
`research/phase18/computational/phase18_smoothness_two.json`.

## Results (admissibleTwoPrimes `p <= 500000`, marking over odd `q <= 500000`)

| k | admissible count | max admissible p checked | smooth count (omega2=0) | smooth p list | nonsmooth R bits (min / mean / max) | R Miller–Rabin applied / prime / composite |
|---:|---:|---:|---:|---|---:|---:|
| -3 | 11706 | 499979 | 0 | [] | 3 / 239158.4 / 499977 | 170 / 6 / 164 |
| 5 | 11300 | 499973 | 1 | [3] | 36 / 238555.8 / 499951 | 160 / 5 / 155 |
| 9 | 9285 | 499943 | 0 | [] | 5 / 238287.4 / 499934 | 130 / 8 / 122 |
| 27 | 10310 | 499943 | 1 | [5] | 23 / 238959.4 / 499931 | 140 / 5 / 135 |
| -7 | 11246 | 499973 | 0 | [] | 3 / 239135.1 / 499960 | 146 / 5 / 141 |
| 11 | 11074 | 499957 | 1 | [3] | 4 / 237809.8 / 499906 | 149 / 4 / 145 |
| 21 | 11128 | 499979 | 0 | [] | 15 / 239395.9 / 499965 | 158 / 4 / 154 |
| 125 | 9416 | 499973 | 0 | [] | 4 / 237876.8 / 499972 | 130 / 5 / 125 |

Total admissible pairs tested: **85465**. Total smooth (`omega2(p) = 0`):
**3**.

### The three smooth cases

- `k = 5, p = 3`: `2^3 - 5 = 3`, with `d_p = 2`, `a_p = 1`, stripped
  factors `{3: 1}`, remainder `R = 1`.
- `k = 27, p = 5`: `2^5 - 27 = 5`, with `d_p = 4`, `a_p = 1`, stripped
  factors `{5: 1}`, remainder `R = 1`.
- `k = 11, p = 3`: `2^3 - 11 = -3`, with `d_p = 2`, `a_p = 1`, stripped
  factors `{3: 1}` (from `|N| = 3`), remainder `R = 1`.

For every other admissible pair above, `R > 1`, hence `omega2(p) >= 1`.

## Verification performed

- Final command exit code 0 with **0 inconsistencies** (no `a_p`
  verification failures, no DLP subgroup/BSGS failures, no marked-`q`
  strip failures, no cross-check mismatches).
- DLP marking cross-validated against direct `pow(2, p, q) == k % q` for
  all admissible `p <= 5000` over all odd `q <= 500000`: 1395 admissible
  (k, p) pairs, 57944115 (k, p, q) triples, 0 mismatches.
- Restricting the final 500000 records to `p <= 200000` reproduces the
  preliminary 200000-run admissible counts exactly for all eight `k`
  (-3: 5051, 5: 4902, 9: 4021, 27: 4453, -7: 4834, 11: 4829, 21: 4814,
  125: 4106).
- Post-run checks on the final JSON (independent of the search script):
  (a) all 85465 records pass direct field verification (`p` prime,
  `p ∤ k`, `pow(2, a_p, p) == k % p`, `gcd(a_p, d_p) = 1`,
  `pow(2, d_p, p) == 1`, smooth flags consistent with `R_bits`);
  (b) independent brute-force trial division of `|2^p - k|` by all
  primes `<= p` (bypassing the DLP marking) reproduced the recorded
  stripped factors, `R.bit_length()`, and smooth flag exactly for
  32 sampled records (first, middle, second-largest, and largest
  record per `k` — the three smooth cases are the first records for
  their `k`, and the largest sampled `p` per `k` are
  499979 / 499973 / 499943 / 499943 / 499973 / 499957 / 499979 / 499973).

## Files

- `research/phase18/computational/phase18_smoothness_two.py` — the search script.
- `research/phase18/computational/phase18_smoothness_two.json` — full per-`p`
  records (admissibility data, smooth flag, `R` bit-length, Miller–Rabin
  verdict when small enough, stripped prime factors with multiplicity).
- `research/phase18/PHASE18_SMOOTHNESS_TWO_SEARCH.md` — this report.
