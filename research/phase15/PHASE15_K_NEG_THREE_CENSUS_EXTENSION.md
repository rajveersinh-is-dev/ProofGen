# Phase 15 — k = −3 Exact Census Extension to p ≤ 250

Exact census extension of the Phase 13 census
(`research/phase13/computational/phase13_k_neg_three_exact.py`, primes
p ≤ 130) to all primes p ≤ 250 for k = −3, following the Phase 13
definitions exactly.

## Deliverables (only these three files were saved by this task)

- `research/phase15/computational/phase15_k_neg_three_census.py`
- `research/phase15/computational/phase15_k_neg_three_census.json`
- `research/phase15/PHASE15_K_NEG_THREE_CENSUS_EXTENSION.md` (this file)

No Lean files were edited.

## Command and exit code

Run from the repository root (`C:\Users\davea\OneDrive\Desktop\ProofGen`),
Python 3.15.2, standard library only:

```
python research/phase15/computational/phase15_k_neg_three_census.py
```

**Exit code: 0.** The script exits nonzero only on an inconsistency
(factorization accounting failure, or sharp = true without exact
membership); the final run reported `"inconsistencies": 0` and
`"factorization_accounting_ok": true` for every prime. The JSON was
written by this final run.

## Method (as specified)

Primes considered: all primes p with 5 ≤ p ≤ 250 (p = 2, 3 excluded,
exactly as in Phase 13). The largest such prime is 241; 51 primes in total.

For each prime p:

1. **Factorization of N = 2^p + 3.** Trial division by all primes
   ≤ 10^6, then recursive Pollard–Brent splitting (batch gcd, batch
   size 128, fixed seed 20261208) under a budget of 20,000,000
   sequence steps per splitting call, with fixed-base Miller–Rabin
   primality tests. Any cofactor not split within budget is recorded
   in `unsplit`, the prime is marked `"complete": false` /
   `"incomplete_reason": "unsplit_cofactor"`, and its divisor
   enumeration is skipped.
   Miller–Rabin bases: the deterministic 7-base set
   {2, 325, 9375, 28178, 450775, 9780504, 1795265022} for n < 2^64;
   the first 13 prime bases 2..41 for n < 3,317,044,064,679,887,385,961,981
   (the proven deterministic range for those bases); the first 16 prime
   bases 2..53 above that range (fixed bases; beyond the proven bound
   this is a fixed-base strong probable-prime test — see the independent
   verification note below, which re-tested every claimed prime factor
   with the first 25 prime bases).
2. **Admissibility.** d = ord_p(2), a = log₂(−3) mod p (baby-step
   giant-step, canonical representative 0 ≤ a < d, verified by
   `pow(2, a, p) == (-3) % p`). p is admissible iff a exists and
   gcd(a, d) = 1.
3. **Representations.** For admissible p with a complete factorization,
   enumerate *all* divisors M of 2^p + 3 (exact multiplicities) with
   M ≡ a (mod d).
4. **Exact membership.** For each such M, test p·M ∈ A(−3) exactly by
   `pow(2, p*M, p*M) == (-3) % (p*M)`.
5. **Sharpness.** Test ord_{r^e}(2) | p·(M−1) for every prime power
   r^e ∥ M (orders computed from φ(r^e) = r^(e−1)(r−1) by prime-factor
   reduction). The result is recorded as unknown (`null`, test skipped)
   if p | M, or if no checkable prime power fails but some prime factor
   r of M exceeds the cap 10^6 (or shares a factor with 2). A definite
   failure on a checkable prime power is recorded `false`; this
   reproduces the Phase 13 outcomes on the overlap range p ≤ 127
   exactly (verified below).

## Summary counts

| metric | Phase 13 (p ≤ 130) | Phase 15 (p ≤ 250) | new range 131 ≤ p ≤ 241 |
|---|---|---|---|
| primes considered | 29 | 51 | 22 |
| admissible (gcd(a, d) = 1) | 11 | 18 | 7 |
| complete factorizations | 29 | 44 | 15 |
| unsplit / incomplete cases | 0 | 7 | 7 |
| admissible and complete | 11 | 15 | 4 |
| representations (admissible, complete) | 10 | 11 | 1 |
| sharp true | 6 | 7 | 1 |
| sharp false | 2 | 2 | 0 |
| sharp unknown | 2 | 2 | 0 |
| validated (exact membership) | 6 | 7 | 1 |
| inconsistencies | 0 | 0 | 0 |

New admissible primes: 131, 149, 173, 179, 197, 199, 227.
Of these, 173, 199, 227 are admissible but **incomplete** (unsplit
cofactor), so the representation/sharp/validated totals above are over
the 15 admissible-and-complete primes; they could change if those three
factorizations are completed.

**Maximum validated n: 395819** (19 bits), at p = 101, M = 3919 — unchanged
from Phase 13. The largest validated n in the new range is 917
(p = 131, M = 7; note 131·7 = 7·131 = 917, the same integer as the
Phase 13 record at p = 7, M = 131).

## Admissible primes: per-prime table

| p | d | a | divisors | reps | sharp+ | sharp− | unk | validated M |
|---|---|---|---|---|---|---|---|---|
| 5 | 4 | 1 | 4 | 2 | 1 | 0 | 1 | 1 |
| 7 | 3 | 2 | 2 | 1 | 1 | 0 | 0 | 131 |
| 11 | 10 | 3 | 4 | 1 | 1 | 0 | 0 | 293 |
| 29 | 28 | 19 | 16 | 0 | 0 | 0 | 0 | — |
| 53 | 52 | 43 | 32 | 3 | 1 | 1 | 1 | 1187 |
| 59 | 58 | 21 | 24 | 2 | 1 | 1 | 0 | 5531 |
| 79 | 39 | 10 | 16 | 0 | 0 | 0 | 0 | — |
| 83 | 82 | 31 | 32 | 0 | 0 | 0 | 0 | — |
| 97 | 48 | 43 | 96 | 0 | 0 | 0 | 0 | — |
| 101 | 100 | 19 | 48 | 1 | 1 | 0 | 0 | 3919 |
| 107 | 106 | 17 | 8 | 0 | 0 | 0 | 0 | — |
| 131 | 130 | 7 | 24 | 1 | 1 | 0 | 0 | 7 |
| 149 | 148 | 13 | 16 | 0 | 0 | 0 | 0 | — |
| 173 | 172 | 113 | — | — | — | — | — | incomplete (unsplit) |
| 179 | 178 | 19 | 32 | 0 | 0 | 0 | 0 | — |
| 197 | 196 | 83 | 96 | 0 | 0 | 0 | 0 | — |
| 199 | 99 | 85 | — | — | — | — | — | incomplete (unsplit) |
| 227 | 226 | 159 | — | — | — | — | — | incomplete (unsplit) |

All 11 representation records (p, M, n = p·M, sharp, exact membership):

| p | M | n | sharp | exact |
|---|---|---|---|---|
| 5 | 1 | 5 | true | true |
| 5 | 5 | 25 | unknown (p \| M) | false |
| 7 | 131 | 917 | true | true |
| 11 | 293 | 3223 | true | true |
| 53 | 1187 | 62911 | true | true |
| 53 | 137967362407 | 7312270207571 | unknown (r > 10^6) | false |
| 53 | 116976613697935 | 6199760525990555 | false | false |
| 59 | 5531 | 326329 | true | true |
| 59 | 25272792769 | 1491094773371 | false | false |
| 101 | 3919 | 395819 | true | true |
| 131 | 7 | 917 | true | true |

In every record, sharp = true ⟺ exact membership = true, and no
validated record has sharp ≠ true (`exact_without_sharp_true = 0`).

## Does the sharp count grow with p?

**No — not per prime.** The per-prime sharp-true count over the 15
admissible-and-complete primes, in increasing p, is

1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0  (p = 5 … 197).

No prime has more than one sharp representation (maximum per-prime
count is 1 across the whole census), most admissible primes have zero
representations at all (and hence zero sharp), and the representation
count itself does not grow with p (it is 0 for p = 149, 179, 197, and
the maximum over all admissible-complete primes remains 3, at p = 53).
The cumulative sharp-true total rises only from 6 to 7 because of the
single new example at p = 131 (M = 7, n = 917); there is no upward
trend with p, and the maximum validated n is unchanged at 395819.

## Unsplit (incomplete) cases

7 of the 51 primes could not be fully factored within the
20,000,000-step Pollard–Brent budget per splitting call. For each, the
known trial/Brent factors and the single remaining unsplit cofactor
multiply exactly to 2^p + 3 (checked in-script and independently).
Admissible incomplete primes (enumeration skipped): **173, 199, 227**.
Inadmissible incomplete primes: 163, 181, 193, 239.

| p | admissible | d | a | known factors of 2^p + 3 | unsplit cofactor (bits) | unsplit cofactor |
|---|---|---|---|---|---|---|
| 163 | false | 162 | 20 | 11 · 22277 | 146 | 47713349270332725336892427418945198909790613 |
| 173 | true | 172 | 113 | 5 · 7 · 11 · 919 · 747623507 | 126 | 45261616530479115058172324133129504919 |
| 181 | false | 180 | 146 | 5 · 68791 | 163 | 8911023481943212678160497897401166917874367996881 |
| 193 | false | 96 | 90 | 5 · 11 · 39751212131 | 153 | 5742170683271938180582342658139719788032914599 |
| 199 | true | 99 | 85 | 53 · 19471 · 9290599 | 156 | 83803333705444397987234170504081180805395778143 |
| 227 | true | 226 | 159 | 7² · 16111 · 15462443 | 184 | 17669014468351747470075991398296374707924801436034398903 |
| 239 | false | 119 | null | 7 · 15366744149699 | 193 | 8212758704149872589645780457458498290726145825723359402487 |

Each unsplit cofactor is composite (re-verified independently). The
census is therefore exact and complete for 44 of 51 primes; for the 7
primes above it is exact as far as admissibility (d, a are computed
independently of the factorization) and records the precise unsplit
cofactor, but no divisor enumeration was possible.

## Verification

- In-script: factorization accounting (known factors × unsplit
  cofactors = 2^p + 3) holds for every prime; dlog values verified by
  modular exponentiation; sharp = true ⇒ exact membership checked for
  every record; exit code 0, zero inconsistencies.
- Independent re-check (separate code, not saved): recomputed d and a
  for all primes, rebuilt every divisor/representation set from the
  recorded factorizations, recomputed exact membership by direct
  `pow` and sharpness via independently computed ord_{r^e}(2),
  re-tested every claimed prime factor with Miller–Rabin bases given
  by the first 25 primes, and confirmed every unsplit cofactor is
  composite. **0 errors.**
- Overlap with Phase 13: for all 29 primes p ≤ 127 the extension
  reproduces the Phase 13 factorizations, d, a, admissibility, divisor
  and representation counts, sharp counts, validated lists, and all
  10 records (p, M, sharp, exact membership) exactly.
