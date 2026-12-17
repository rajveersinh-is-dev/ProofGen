# Phase 17 (S1) — Smoothness Search: Does omega(p) = 0 Ever Occur?

## Question and answer

For even `k`, let `P_k = {odd primes p not dividing k : ord_p(k) = ord_p(4)}`,
`d_p = ord_p(4)`, and

```
omega(p) = #{prime q | 4^p - k : q > p, q does not divide d_p}.
```

**Answer within the searched range: yes, but only once, at the trivial
small case `k = 10, p = 3`.** No other admissible `p <= 500000` for any of
`k in {18, 36, 10, -30, -6, 50, 2}` has `omega(p) = 0`. This is a bounded
computational result only; nothing is claimed beyond `p <= 500000`.

## Why `omega(p) = 0` is the same as `4^p - k` being `p`-smooth

`d_p | (p-1)/2`, because `4^((p-1)/2) = 2^(p-1) == 1 (mod p)`. Hence
`d_p <= (p-1)/2 < p < q` for every prime `q > p`, so `q` cannot divide
`d_p`: the side condition in `omega(p)` is redundant for `q > p`.
Therefore `omega(p) = 0` iff `4^p - k` has no prime factor `> p`, i.e.
iff every prime factor of `4^p - k` is `<= p` (`4^p - k` is `p`-smooth).

## Method

Script: `research/phase17/computational/phase17_smoothness.py`
(standard library only, deterministic, no randomness, no full
factorization of `4^p - k`).

1. **Admissible enumeration** (reused/optimized from
   `research/phase16/computational/phase16_hd_divergence.py`): sieve odd
   primes `p <= P_MAX`; factor `p-1` by trial division; compute
   `d_p = ord_p(4)` and `ord_p(k)` from that factorization; keep `p` iff
   `p` does not divide `k`, `ord_p(k) = d_p`, and the baby-step/giant-step
   discrete log `a_p = log_4(k) mod p` (smallest `a` in `[0, d_p)` with
   `4^a == k (mod p)`, verified by `pow(4, a_p, p) == k % p`) satisfies
   `gcd(a_p, d_p) = 1`. (Given a BSGS solution, `ord_p(k) = d_p/gcd(a_p, d_p)`,
   so the order test and the gcd test are equivalent; both are checked,
   BSGS only on survivors of the cheap order test, as in Phase 16.)
2. **DLP marking**: for each odd prime `q <= Q_MAX` with `q` not dividing
   `k`, compute `D_q = ord_q(4)` and `a_{k,q} = log_4(k) mod q` in
   `[0, D_q)` if it exists (direct subgroup enumeration when
   `D_q <= 2048`, else a shared BSGS baby table with per-`k` giant steps
   after the subgroup test `pow(k, D_q, q) == 1`). Then
   `q | 4^p - k` iff `p == a_{k,q} (mod D_q)`, so all admissible `p` hit
   by `q` are marked in one arithmetic-progression sweep. The script
   enforces `Q_MAX >= P_MAX`, so the marking universe contains every
   prime `<= p` for every admissible `p` tested.
3. **Stripping**: `N = 4^p - k = (1 << (2p)) - k` as a Python integer
   (`N > 0` in every case). All factors of 2 are removed at once via the
   lowbit (`v2(N) = bit_length(N & -N) - 1`, then one shift), and every
   marked odd `q <= p` is divided out with multiplicity by exact
   `divmod`. Let `R` be the remainder:
   - `R == 1` iff `4^p - k` is `p`-smooth iff `omega(p) = 0`;
   - `R > 1` iff `omega(p) >= 1`. (Every prime divisor `<= p` of `N` was
     stripped — an odd prime `q | k` cannot divide `N`, since it would
     divide `4^p` — so any prime divisor of `R > 1` exceeds `p`.)
4. **Cross-validation**: for every admissible `p <= 5000` and every odd
   prime `q <= Q_MAX`, both the full DLP marking and its `q <= p` part
   were compared against the direct test `pow(4, p, q) == k % q`:
   **1172 pairs checked, 0 mismatches**.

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

Required bound was `p <= 200000`, extendable to `500000` if fast. The
default `200000` run finished in 40.3 s (exit code 0), so the saved JSON
is the extended run:

```
python research\phase17\computational\phase17_smoothness.py --p-max 500000 --q-max 500000
```

Exit code **0**, zero inconsistencies, runtime 197.218 s (as recorded in
the JSON `run_info`). Output:
`research/phase17/computational/phase17_smoothness.json`.

## Results (admissible `p <= 500000`, marking over odd `q <= 500000`)

| k | admissible count | max admissible p checked | smooth count (omega=0) | smooth p list | nonsmooth R bits (min / max) | R Miller–Rabin applied / prime / composite |
|---:|---:|---:|---:|---|---:|---:|
| 18 | 8103 | 499943 | 0 | [] | 8 / 999885 | 61 / 2 / 59 |
| 36 | 16558 | 499979 | 0 | [] | 20 / 999949 | 126 / 0 / 126 |
| 10 | 9064 | 499973 | 1 | [3] | 24 / 999880 | 73 / 1 / 72 |
| -30 | 8837 | 499979 | 0 | [] | 22 / 999919 | 65 / 1 / 64 |
| -6 | 9262 | 499979 | 0 | [] | 7 / 999951 | 76 / 1 / 75 |
| 50 | 8087 | 499943 | 0 | [] | 41 / 999849 | 61 / 2 / 59 |
| 2 | 12091 | 499943 | 0 | [] | 13 / 999853 | 93 / 3 / 90 |

Total admissible pairs tested: **72002**. Total smooth (`omega(p) = 0`):
**1**.

### The sole smooth case

`k = 10, p = 3`: `4^3 - 10 = 54 = 2 * 3^3`, i.e. 3-smooth, with
`d_p = 1`, `a_p = 0`, stripped factors `{2: 1, 3: 3}`, remainder `R = 1`.
For every other admissible pair above, `R > 1`, hence `omega(p) >= 1`.

## Verification performed

- Final command exit code 0 with **0 inconsistencies** (no `a_p`
  verification failures, no DLP subgroup/BSGS failures, no marked-`q`
  strip failures, no cross-check mismatches).
- DLP marking cross-validated against direct `pow(4, p, q) == k % q` for
  all admissible `p <= 5000` over all odd `q <= 500000`: 1172 pairs,
  0 mismatches.
- Admissible counts restricted to `p <= 200000` reproduce the Phase 16
  census exactly for the five shared `k` (18: 3532, 36: 7190, 10: 3903,
  -30: 3816, -6: 4022).
- Post-run spot checks (independent brute-force trial division of
  `4^p - k` by all primes `<= p`, bypassing the DLP marking) reproduced
  the recorded stripped factors and `R.bit_length()` exactly for sampled
  records in all seven `k` families, including the largest admissible
  record for `k = 2, -6, 36` (p = 499943 / 499979 / 499979).

## Files

- `research/phase17/computational/phase17_smoothness.py` — the search script.
- `research/phase17/computational/phase17_smoothness.json` — full per-`p`
  records (admissibility data, smooth flag, `R` bit-length, Miller–Rabin
  verdict when small enough, stripped prime factors with multiplicity).
- `research/phase17/PHASE17_SMOOTHNESS_SEARCH.md` — this report.
