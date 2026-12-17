# Phase 24 (S1) — k = 36 Seed Hunt (Base 4): Certified Finite Seeds in A(36)

## Question and answer

Base 4, `k = 36`:

```
A(36) = { n ≥ 1 : n | 2^n − 36 } = { n : 2^n ≡ 36 (mod n) }.
```

Admissible primes are the base-4 track primes `P_36`: odd primes `p ∤ 36`
with `ord_p(36) = ord_p(4)`. Put `d_p = ord_p(4)` and let `a_p ∈ [0, d_p)`
be the discrete log with `4^{a_p} ≡ 36 (mod p)` (so `gcd(a_p, d_p) = 1`).
A *hit* at admissible `p` is a prime `q` with `p < q ≤ Q`, `q ∤ d_p`,
`q | 4^p − 36`, and `q ≡ a_p (mod d_p)`. The last congruence gives
`4^q ≡ 4^{a_p} ≡ 36 (mod p)`, so a hit is a reciprocal pair in base 4, and
`n = 2·p·q ∈ A(36)` by the even-`k` construction (Phase 9
`reciprocalTwo_mem_A` / Phase 11 `selfLog_two_mul_mem_A` pattern).

**[COMPUTED certified finite seeds]** Within `p ≤ 1,000,000` (admissible)
and `p < q ≤ 10,000,000`, exactly **2** hits were found, and every one was
certified by direct powmod (`pow(4,p,q)`, `pow(4,q,p)`, and
`pow(2,2·p·q,2·p·q)` all equal `36` modulo the respective modulus). These
are all of them (the list is shorter than 20, so “smallest 20” = the whole
list; likewise “largest 20”), sorted by `n = 2·p·q`:

| p | q | n = 2·p·q | d_p | a_p | pow(4,p,q) | pow(4,q,p) | pow(2,n,n) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 79 | 1738 | 5 | 4 | 36 | 3 (=36 mod 11) | 36 |
| 47 | 227 | 21338 | 23 | 20 | 36 | 36 | 36 |

Smallest seed: `n = 1738 = 2·11·79`. Largest (and only other) seed in the
searched box: `n = 21338 = 2·47·227`. No other reciprocal-pair seeds
`2·p·q` exist with admissible `p ≤ 10⁶` and prime `q` in `(p, 10⁷]`
(for the precise completeness statement see “Scope” below).

Both seeds are also of large-orientation self-log type (see “Self-log
types”): at the larger prime, the discrete log is exactly the smaller
prime — `a_79 = 11` (`d_79 = 39`) and `a_227 = 47` (`d_227 = 113`).

## Method

Script: `research/phase24/computational/phase24_seed36.py`
(standard library only, deterministic — no randomness), adapted from
`research/phase23/computational/phase23_seed_hunt.py` (base 2, `k = −3`)
to base 4, `k = 36`, `n = 2·p·q`.

1. **Admissible enumeration:** sieve primes, factor `p−1` by trial
   division, compute `d_p = ord_p(4)` and `ord_p(36)` from that
   factorisation, keep `p` iff `p ∤ 36` and `ord_p(36) = d_p`, then
   compute `a_p = log_4(36) mod p` by direct enumeration for
   `d_p ≤ 2048` and baby-step/giant-step otherwise, verifying
   `pow(4, a_p, p) == 36 % p` and `gcd(a_p, d_p) = 1`.
2. **Hit hunt over the interval `(p, Q]`** (discrete-log marking):
   for each admissible `p`, step through the arithmetic progression
   `q ≡ a_p (mod d_p)` with `p < q ≤ Q` (odd terms only when `d_p` is
   odd, which does not change the prime set reached: “`q ∤ d_p`” is
   automatic since `d_p ≤ p−1 < q`). Every prime in the progression is
   tested with `pow(4, p, q) == 36 % q`; every pass is then certified
   by the reciprocal check `pow(4, q, p) == 36 % p` and the full seed
   check `pow(2, 2·p·q, 2·p·q) == 36 % (2·p·q)`. A seed is recorded
   **only if all checks pass**.
3. **Self-log hunts** (reported separately, never counted as pq-seeds):
   every admissible `p` is tested directly for `p | 4^p − 36`; and
   every admissible large `P` is tested for the Phase 11 shape
   (`a_P` prime, `a_P < P`, `a_P | 4^P − 36`).

This AP stepping covers every unordered reciprocal pair `{r, s}` with
`r < s ≤ Q` and `r ≤ P_max`: from `4^s ≡ 36 (mod r)` one gets
`a_r ≡ s (mod d_r)`, and `gcd(s, d_r) = 1` because the prime `s > d_r`,
hence `gcd(a_r, d_r) = 1`, so `r` is admissible and is enumerated. The
larger prime `q` in a hit is **not** required to be admissible.

## Run

```
python research\phase24\computational\phase24_seed36.py
```

Defaults: `p_max = 1,000,000`, `q_max = 10,000,000` (the full box was
achieved; no reduced staged fallback was needed). Exit code **0**,
**0 inconsistencies**, runtime **21.716 s** (recorded in the JSON).
Output: `research/phase24/computational/phase24_seed36.json`.

Search totals: 31,267 admissible `p ≤ 10⁶`; 11,846,193 AP terms visited;
2,151,921 prime candidates in the progressions actually pow-tested;
2 first-pow passes; 2 certified seeds.

## Checkpoints and density

Admissible counts by `p` checkpoint (the Phase 20 checkpoints):
`p ≤ 1,000`: 70; `p ≤ 10,000`: 495; `p ≤ 50,000`: 2,041;
`p ≤ 100,000`: 3,819; `p ≤ 200,000`: 7,190; `p ≤ 500,000`: 16,558;
`p ≤ 1,000,000`: 31,267.

Hit counts (rows = `p` bound, columns = `q` bound). Both hits already
occur at the smallest checkpoint; the staged extensions to
`p ≤ 10⁶`, `q ≤ 10⁷` added none. (Checkpoint counts at smaller `Q` are
counts of the same deterministic hit set with `q ≤ Q`, i.e. exactly
what a staged run to that `Q` finds.)

| p ≤ \ q ≤ | 100,000 | 1,000,000 | 10,000,000 |
|---:|---:|---:|---:|
| 1,000 | 2 | 2 | 2 |
| 10,000 | 2 | 2 | 2 |
| 50,000 | 2 | 2 | 2 |
| 100,000 | 2 | 2 | 2 |
| 200,000 | 2 | 2 | 2 |
| 500,000 | 2 | 2 | 2 |
| 1,000,000 | 2 | 2 | 2 |

Density (denominators as defined in the JSON, not a density over all
integers): 2 seeds / 31,267 admissible `p` = `6.397×10⁻⁵` per admissible
`p` (2 distinct `p` values, one hit each); 2 / 2,151,921 AP prime
candidates pow-tested = `9.294×10⁻⁷` per candidate tested.

## Self-log types

- **Prime self-log** `p | 4^p − 36`: **none** among the 31,267 admissible
  `p ≤ 10⁶`. Hence there is no degenerate `n = 2p` seed of this type in
  range, and no prime element is reported here.
- **Large-orientation self-log pairs** (`a_P` prime and `a_P | 4^P − 36`,
  the Phase 11 `selfLog_two_mul_mem_A` shape): exactly **2** —
  `(P, a_P) = (79, 11)` with `d_79 = 39`, and `(P, a_P) = (227, 47)` with
  `d_227 = 113`. These are the same two reciprocal pairs as the certified
  seeds above (listed separately for the formalization route, not
  double-counted): `2·79·11 = 1738` and `2·227·47 = 21338`.

## Verification performed

- **Certification:** every recorded seed passes all three direct powmod
  checks (`pow(4,p,q)`, `pow(4,q,p)`, `pow(2,2pq,2pq)`), plus `q > p`,
  `q ∤ d_p`, `q ≡ a_p (mod d_p)`, and sieve primality of `q`, as stored
  per seed in the JSON. (Values: `(11,79)`: `36, 3, 36`;
  `(47,227)`: `36, 36, 36`.)
- **Phase 20 cross-validation:** admissible counts for track `a=4,k=36`
  match `research/phase20/computational/phase20_reciprocal_attack.json`
  at **all seven** checkpoints (`70, 495, 2041, 3819, 7190, 16558, 31267`),
  and our `S = Σ_{p∈P_36, p≤10⁶} 1/φ(d_p) = 3.2581982263722153` agrees
  with Phase 20’s `S` to diff `0.0`. The Phase 20 JSON stores counts/sums
  per track but no per-prime `(p, d_p, a_p)` records, so the comparison
  is counts + `S`, not record-by-record.
- **Brute-force completeness cross-check (in the JSON):** for all
  admissible `p ≤ 5,000` (270 primes) and all primes `q` with
  `p < q ≤ 1,000,000`, a direct `pow(4,p,q)` test with **no AP filter**
  (21,105,389 pow tests) reproduced exactly the same 2 hits in that box;
  **0 mismatches**. Both brute candidates also pass the full reciprocal
  and `2pq` checks (0 failures).
- **Independent sample recomputation:** both certified seeds (the sample
  cap is 25; there are only 2) were recomputed independently of the
  sieve/AP search: trial-division primality of `p` and `q`, the three
  direct powmods, exact-integer divisibility `(4^p − 36) % q == 0`, and
  the discrete log at the larger prime recomputed (`a_79 = 11`,
  `a_227 = 47`, each with `gcd(a_q, d_q) = 1` and
  `ord_q(36) = d_q`). All checks pass (`all_ok = true`).

## Formalization feasibility (size estimates only — no Lean test here)

No Lean proof was attempted or tested in this task; the kernel `decide`
test is for the lead. The JSON stores, per seed, a
`formalization_feasibility` block with the sizes below. Direct-decide
tiers used there (for a hypothetical `decide` on `(n : ℤ) ∣ 2^n − 36`,
plus the trivial positivity component of `A`-membership):
`n ≤ 10⁴` high plausibility, `n ≤ 10⁵` moderate, `n ≤ 10⁶` borderline,
`n > 10⁶` unlikely.

| seed (p,q) | n = 2pq | digits of 2^n | direct `decide` on `(n:ℤ) ∣ 2^n−36` | pair route `reciprocalTwo_mem_A` | self-log route `selfLog_two_mul_mem_A` |
|---|---:|---:|---|---|---|
| (11, 79) | 1738 | 524 | plausible_high (`n ≤ 10⁴`) | max modulus/exponent 79 | (P,a) = (79,11); 4^79 has 48 digits |
| (47, 227) | 21338 | 6424 | plausible_moderate (`10⁴ < n ≤ 10⁵`), backup only | max modulus/exponent 227 | (P,a) = (227,47); 4^227 has 137 digits |

Recommendations:

- **1738:** direct `decide` is plausible by size (524-digit `2^1738`),
  but redundant: this seed already has the Phase 11 Lean witness
  `selfLog_witness_thirty_six` (`selfLog_two_mul_mem_A` at
  `p=79, a=11`) in `ProofGen/Erdos479/Phase11DivisorSpectrum.lean`.
- **21338:** recommend **against** making direct `decide` on
  `21338 ∣ 2^21338 − 36` (6424-digit intermediate) the primary route —
  plausible_moderate and untested. Prefer the self-log route
  `selfLog_two_mul_mem_A (k:=36) (p:=227) (a:=47)`, whose two
  hypotheses are `(4 : ZMod 227)^47 = 36` (exponent 47, modulus 227)
  and `(47 : ℤ) ∣ 4^227 − 36` (137-digit integer) — both tiny by the
  same decide pattern as the existing 1738 witness. The generic pair
  route `reciprocalTwo_mem_A` (congruences `pow(4,227,47)`,
  `pow(4,47,227)` modulo 47 and 227, binary powering) is likewise
  small. Either route needs the lead’s kernel test before being
  claimed formalized.

Both seeds have `n ≤ 10⁶`, so both pass the `n ≤ 10⁶` size threshold
mentioned in the task for direct-decide plausibility; the estimate
above distinguishes them (1738 high, 21338 moderate/backup).

## Scope — what a seed does and does not imply

- Each listed `n = 2·p·q` is a genuine, individually powmod-certified
  finite element of `A(36)`. That is all: a certified seed is **one**
  element of `A(36)`. It is **not** a proof of infinitude of `A(36)`,
  and it implies nothing about hits at larger `p` or `q`.
- Absence of hits beyond `Q = 10⁷` (or for admissible `p > 10⁶`) says
  nothing: the hunt is a finite box computation. Within the box, the
  staged checkpoints show the two hits are all at `p ≤ 47`,
  `q ≤ 227` (small orientation).
- The hunted form is exactly the reciprocal-pair form `n = 2·p·q` with
  `p` admissible (equivalently, by the argument above, every unordered
  reciprocal prime pair in the box). Other elements of `A(36)` of
  different shape (prime elements, prime powers, products of ≥ 3 odd
  primes, or the degenerate `2p` self-log-prime form — tested, none
  found) are outside this hunt’s seed count.

## Files

- `research/phase24/computational/phase24_seed36.py` — the hunt script.
- `research/phase24/computational/phase24_seed36.json` — parameters,
  hunt totals, Phase 20 comparison, brute cross-check, independent
  sample results, self-log results, checkpoint matrix, density, the
  full certified seed list with per-seed checks and formalization
  size estimates.
- `research/phase24/PHASE24_SEED36.md` — this report.
