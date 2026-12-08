# Phase 23 (S1) — k = −3 Seed Hunt: Certified Finite Seeds in A(−3)

## Question and answer

Base 2, `k = −3`:

```
A(−3) = { n ≥ 1 : n | 2^n + 3 } = { n : 2^n ≡ −3 (mod n) }.
```

Admissible primes are the Phase 18 `admissibleTwoPrimes`: odd primes `p ∤ k`
with `ord_p(k) = ord_p(2)`. Put `d_p = ord_p(2)` and let `a_p ∈ [0, d_p)` be
the discrete log with `2^{a_p} ≡ k (mod p)` (so `gcd(a_p, d_p) = 1`).
A *hit* at admissible `p` is a prime `q` with `p < q ≤ Q`, `q ∤ d_p`,
`q | 2^p − k = 2^p + 3`, and `q ≡ a_p (mod d_p)`. The last congruence gives
`2^q ≡ k (mod p)`, so a hit is a reciprocal pair, and `n = p·q ∈ A(−3)`.

**[COMPUTED certified finite seeds]** Within `p ≤ 1,000,000` (admissible)
and `p < q ≤ 10,000,000`, exactly **5** hits were found, and every one was
certified by direct powmod (`pow(2,p,q)`, `pow(2,q,p)`, and
`pow(2,p·q,p·q)` all equal `k` modulo the respective modulus). These are
all of them (the list is shorter than 20, so “smallest 20” = the whole list),
sorted by `n = p·q`:

| p | q | n = p·q | d_p | a_p |
|---:|---:|---:|---:|---:|
| 7 | 131 | 917 | 3 | 2 |
| 11 | 293 | 3223 | 10 | 3 |
| 53 | 1187 | 62911 | 52 | 43 |
| 59 | 5531 | 326329 | 58 | 21 |
| 101 | 3919 | 395819 | 100 | 19 |

Smallest seed: `n = 917 = 7·131`. Largest seed in the searched box:
`n = 395819 = 101·3919`. No other reciprocal-pair seeds `p·q` exist with
admissible `p ≤ 10^6` and prime `q` in `(p, 10^7]` (for the precise
completeness statement see “Scope” below).

## Method

Script: `research/phase23/computational/phase23_seed_hunt.py`
(standard library only, deterministic — no randomness).

1. **Admissible enumeration (Phase 17/18 machinery):** sieve primes,
   factor `p−1` by trial division, compute `d_p = ord_p(2)` and
   `ord_p(k)` from that factorisation, keep `p` iff `p ∤ k` and
   `ord_p(k) = d_p`, then compute `a_p = log_2(k) mod p` by direct
   enumeration for `d_p ≤ 2048` and baby-step/giant-step otherwise,
   verifying `pow(2, a_p, p) == k % p` and `gcd(a_p, d_p) = 1`.
2. **Hit hunt over the interval `(p, Q]`:** for each admissible `p`, step
   through the arithmetic progression `q ≡ a_p (mod d_p)` with `p < q ≤ Q`
   (odd terms only when `d_p` is odd, which does not change the prime set
   reached: “`q ∤ d_p`” is automatic since `d_p < p < q`). Every prime in
   the progression is tested with `pow(2, p, q) == k % q`; every pass is
   then certified by the reciprocal check `pow(2, q, p) == k % p` and the
   seed check `pow(2, p·q, p·q) == k % (p·q)`. A seed is recorded only if
   all checks pass.
3. **Self-log hunt:** every admissible `p` is also tested directly for
   `p | 2^p + 3` (for prime `p` this is exactly `p ∈ A(−3)`); for such
   `p`, `p² ∈ A(−3)` is tested directly as well.

This AP stepping covers every unordered reciprocal pair `{r, s}` with
`r < s ≤ Q` and `r ≤ P_max`: from `2^s ≡ k (mod r)` one gets
`a_r ≡ s (mod d_r)`, and `gcd(s, d_r) = 1` because the prime `s > d_r`,
hence `gcd(a_r, d_r) = 1`, so `r` is admissible and is enumerated. The
larger prime `q` in a hit is **not** required to be admissible.

## Run

```
python research\phase23\computational\phase23_seed_hunt.py
```

Defaults: `p_max = 1,000,000`, `q_max = 10,000,000`. Exit code **0**,
**0 inconsistencies**, runtime **11.335 s** (recorded in the JSON).
Output: `research/phase23/computational/phase23_seed_hunt.json`.

Search totals: 22,164 admissible `p ≤ 10^6`; 10,322,501 AP terms visited;
1,674,656 prime candidates in the progressions actually pow-tested;
5 first-pow passes; 5 certified seeds.

## Checkpoints and density

Admissible counts by `p` checkpoint: `p ≤ 5,000`: 197;
`p ≤ 50,000`: 1,445; `p ≤ 500,000`: 11,706; `p ≤ 1,000,000`: 22,164.

Hit counts (rows = `p` bound, columns = `q` bound). All five hits already
occur at the smallest checkpoint; the staged extensions to
`p ≤ 10^6`, `q ≤ 10^7` added none:

| p ≤ \ q ≤ | 100,000 | 1,000,000 | 10,000,000 |
|---:|---:|---:|---:|
| 5,000 | 5 | 5 | 5 |
| 50,000 | 5 | 5 | 5 |
| 500,000 | 5 | 5 | 5 |
| 1,000,000 | 5 | 5 | 5 |

Density (denominators as defined in the JSON, not a density over all
integers): 5 seeds / 22,164 admissible `p` = `2.256×10⁻⁴` per admissible
`p` (5 distinct `p` values, one hit each); 5 / 1,674,656 AP prime
candidates pow-tested = `2.99×10⁻⁶` per candidate tested.

## Self-log type

Exactly one admissible `p ≤ 10^6` satisfies `p | 2^p + 3`: **`p = 5`**
(`5 | 35`, so the prime `5 ∈ A(−3)`; this is a prime element, not a
`p·q` seed, and `n = 1` is likewise excluded from the seed count).
For `p = 5`, `p² = 25 ∉ A(−3)`: the direct check
`pow(2, 25, 25) == −3 mod 25` is false. No other self-log prime occurs
in range.

## Verification performed

- **Certification:** every recorded seed passes all three direct powmod
  checks (`pow(2,p,q)`, `pow(2,q,p)`, `pow(2,p·q,p·q)`), plus
  `q > p`, `q ∤ d_p`, and sieve primality of `q`, as stored per seed in
  the JSON.
- **Phase 18 cross-validation:** admissible records `(p, d_p, a_p)` for
  `k = −3`, `p ≤ 500,000` match
  `research/phase18/computational/phase18_smoothness_two.json`
  **record by record**: ours 11,706 = Phase 18’s 11,706, exact match.
- **Brute-force completeness cross-check (in the JSON):** for all
  admissible `p ≤ 5,000` (197 primes) and all primes `q` with
  `p < q ≤ 1,000,000`, a direct `pow(2,p,q)` test with **no AP filter**
  (15,400,212 pow tests) reproduced exactly the same 5 hits in that box;
  0 mismatches.
- **Independent sample recomputation:** all 5 certified seeds (the
  sample cap is 25; there are only 5) were recomputed independently of
  the sieve/AP search: trial-division primality of `p` and `q`, the
  three direct powmods, and exact-integer divisibility
  `(2^p + 3) % q == 0`. All checks pass (`all_ok = true`).
- **Supplementary development check (not in the final JSON):** the same
  script run once with `--brute-p-max 5000 --brute-q-max 10000000`
  (130,858,169 direct pow tests, temp output) also gave 0 mismatches
  against the AP hits, i.e. the AP stepping is brute-confirmed at the
  full `Q = 10^7` for `p ≤ 5,000`, where the stepping is densest.

## Scope — what a seed does and does not imply

- Each listed `n = p·q` is a genuine, individually powmod-certified
  finite element of `A(−3)`. That is all: a certified seed is **one**
  element of `A(−3)`. It is **not** a proof of infinitude of `A(−3)`,
  and it implies nothing about hits at larger `p` or `q`.
- Absence of hits beyond `Q = 10^7` (or for admissible `p > 10^6`) says
  nothing: the hunt is a finite box computation. Within the box, the
  staged checkpoints show the five hits are all at `p ≤ 101`,
  `q ≤ 5,531`.
- The hunted form is exactly the reciprocal-pair form `n = p·q` with
  `p` admissible (equivalently, by the argument above, every unordered
  reciprocal prime pair in the box). Other elements of `A(−3)` of
  different shape (prime elements such as `5`, prime powers — only
  `5²` was tested, via the self-log hunt — or products of ≥ 3 primes)
  are outside this hunt’s scope.

## Files

- `research/phase23/computational/phase23_seed_hunt.py` — the hunt script.
- `research/phase23/computational/phase23_seed_hunt.json` — parameters,
  hunt totals, Phase 18 comparison, brute cross-check, independent
  sample results, self-log results, checkpoint matrix, density, and
  the full certified seed list with per-seed checks.
- `research/phase23/PHASE23_SEED_HUNT.md` — this report.
