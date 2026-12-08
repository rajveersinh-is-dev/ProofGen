# Phase 25 (S1) — k = 27 Seed Hunt (Base-2 Odd Track): Certified Finite Seeds in A(27)

## Question and answer

Base 2, `k = 27` (odd):

```
A(27) = { n ≥ 1 : n | 2^n − 27 } = { n : 2^n ≡ 27 (mod n) }.
```

Admissible primes are the Phase 18 `admissibleTwoPrimes` (base-2 track):
odd primes `p ∤ 27` (i.e. `p ≠ 3`) with `ord_p(27) = ord_p(2)`. Put
`d_p = ord_p(2)` and let `a_p ∈ [0, d_p)` be the discrete log with
`2^{a_p} ≡ 27 (mod p)` (so `gcd(a_p, d_p) = 1`). A *hit* at admissible
`p` is a prime `q` with `p < q ≤ Q`, `q ∤ d_p`, `q | 2^p − 27`, and
`q ≡ a_p (mod d_p)`. The last congruence gives `2^q ≡ 2^{a_p} ≡ 27 (mod p)`,
so a hit is a reciprocal pair, and `n = p·q ∈ A(27)` (odd-`k` pair theorem:
`trackF_pair_mem_A`).

**[COMPUTED certified finite seeds]** Within `p ≤ 1,000,000` (admissible)
and `p < q ≤ 10,000,000`, exactly **1** hit was found, and it was certified
by direct powmod (`pow(2,p,q)`, `pow(2,q,p)`, and `pow(2,p·q,p·q)` all equal
`27` modulo the respective modulus). It is also, therefore, both the
smallest and the largest seed in the box:

| p | q | n = p·q | d_p | a_p |
|---:|---:|---:|---:|---:|
| 11213 | 15601 | 174934013 | 11212 | 4389 |

Smallest seed: `n = 174934013 = 11213·15601`. Largest seed in the searched
box: the same `n = 174934013`. No other reciprocal-pair seeds `p·q` exist
with admissible `p ≤ 10⁶` and prime `q` in `(p, 10⁷]` (for the precise
completeness statement see “Scope” below).

This sole `pq`-seed is **not new**: it is exactly the existing Phase 9 Lean
witness `gap_twenty_seven_second_witness` (`174934013 ∈ A 27` via
`trackF_pair_mem_A`, `Phase9DirectSeed.lean`). Re-finding it here is a
cross-check of the hunt, not a new witness (see “Formalization feasibility”).

## Method

Script: `research/phase25/computational/phase25_seed27.py`
(standard library only, deterministic — no randomness), adapted from
`research/phase23/computational/phase23_seed_hunt.py` (base 2, `k = −3`)
to `k = 27`, with the formalization-size block adapted from
`research/phase24/computational/phase24_seed36.py`.

1. **Admissible enumeration (Phase 17/18 machinery):** sieve primes,
   factor `p−1` by trial division, compute `d_p = ord_p(2)` and
   `ord_p(27)` from that factorisation, keep `p` iff `p ∤ 27` and
   `ord_p(27) = d_p`, then compute `a_p = log_2(27) mod p` by direct
   enumeration for `d_p ≤ 2048` and baby-step/giant-step otherwise,
   verifying `pow(2, a_p, p) == 27 % p` and `gcd(a_p, d_p) = 1`.
2. **Hit hunt over the interval `(p, Q]`:** for each admissible `p`, step
   through the arithmetic progression `q ≡ a_p (mod d_p)` with `p < q ≤ Q`
   (odd terms only when `d_p` is odd, which does not change the prime set
   reached: “`q ∤ d_p`” is automatic since `d_p ≤ p−1 < q`). Every prime in
   the progression is tested with `pow(2, p, q) == 27 % q`; every pass is
   then certified by the reciprocal check `pow(2, q, p) == 27 % p` and the
   seed check `pow(2, p·q, p·q) == 27 % (p·q)`. A seed is recorded only if
   all checks pass.
3. **Prime (self-log) hunt:** every admissible `p` is also tested directly
   for `p | 2^p − 27` (for prime `p` this is exactly `p ∈ A(27)`); for such
   `p`, `p² ∈ A(27)` is tested directly as well. (By Fermat `2^p ≡ 2 (mod p)`,
   so `p | 2^p − 27` iff `p | 25`, i.e. `p = 5` is the only possible prime
   seed; the script nevertheless tests every admissible `p` directly.)

This AP stepping covers every unordered reciprocal pair `{r, s}` with
`r < s ≤ Q` and `r ≤ P_max`: from `2^s ≡ 27 (mod r)` one gets
`a_r ≡ s (mod d_r)`, and `gcd(s, d_r) = 1` because the prime `s > d_r`,
hence `gcd(a_r, d_r) = 1`, so `r` is admissible and is enumerated. The
larger prime `q` in a hit is **not** required to be admissible.

## Run

```
python research\phase25\computational\phase25_seed27.py
```

Defaults: `p_max = 1,000,000`, `q_max = 10,000,000` (the full admitted box
was achieved; no reduced staged fallback was needed). Exit code **0**,
**0 inconsistencies**, runtime **13.489 s** (recorded in the JSON).
Output: `research/phase25/computational/phase25_seed27.json`.

Search totals: 19,448 admissible `p ≤ 10⁶`; 8,953,624 AP terms visited;
1,312,079 prime candidates in the progressions actually pow-tested;
1 first-pow pass; 1 certified seed.

## Checkpoints and density

Admissible counts by `p` checkpoint: `p ≤ 1,000`: 51; `p ≤ 5,000`: 165;
`p ≤ 10,000`: 294; `p ≤ 50,000`: 1,273; `p ≤ 100,000`: 2,369;
`p ≤ 200,000`: 4,453; `p ≤ 500,000`: 10,310; `p ≤ 1,000,000`: 19,448.

Hit counts (rows = `p` bound, columns = `q` bound). The sole hit has
`p = 11213`, `q = 15601`, so it appears as soon as the `p` bound reaches
50,000 (the first checkpoint ≥ 11213) and is present at every `q`
checkpoint (15601 ≤ 100,000). In particular there are **no** hits with
`p ≤ 10,000` at any `q ≤ 10⁷` in the box. (Checkpoint counts at smaller
`Q` are counts of the same deterministic hit set with `q ≤ Q`, i.e.
exactly what a staged run to that `Q` finds.)

| p ≤ \ q ≤ | 100,000 | 1,000,000 | 10,000,000 |
|---:|---:|---:|---:|
| 1,000 | 0 | 0 | 0 |
| 5,000 | 0 | 0 | 0 |
| 10,000 | 0 | 0 | 0 |
| 50,000 | 1 | 1 | 1 |
| 100,000 | 1 | 1 | 1 |
| 200,000 | 1 | 1 | 1 |
| 500,000 | 1 | 1 | 1 |
| 1,000,000 | 1 | 1 | 1 |

Density (denominators as defined in the JSON, not a density over all
integers): 1 seed / 19,448 admissible `p` = `5.142×10⁻⁵` per admissible
`p` (1 distinct `p` value with a hit); 1 / 1,312,079 AP prime candidates
pow-tested = `7.621×10⁻⁷` per candidate tested.

## Prime (self-log) seeds

Exactly one admissible `p ≤ 10⁶` satisfies `p | 2^p − 27`: **`p = 5`**
(`d_5 = 4`, `a_5 = 1`; `pow(2,5,5) = 2 = 27 mod 5`, so the prime
`5 ∈ A(27)`; this is a prime element, not a `p·q` seed). For `p = 5`,
`p² = 25 ∉ A(27)`: the direct check `pow(2, 25, 25) = 7 ≠ 2 = 27 mod 25`.
No other prime seed occurs in range — as it must be, since by Fermat
`p | 2^p − 27` iff `p | 25`. The prime `5 ∈ A(27)` is likewise already
formalized (`gap_twenty_seven_second_witness`, first component, by
`decide`).

## Verification performed

- **Certification:** the recorded seed passes all three direct powmod
  checks (`pow(2,11213,15601) = 27`, `pow(2,15601,11213) = 27`,
  `pow(2,174934013,174934013) = 27`), plus `q > p`, `q ∤ d_p`,
  `q ≡ a_p (mod d_p)` (15601 mod 11212 = 4389 = `a_p`), and sieve
  primality of `q`, as stored per seed in the JSON.
- **Phase 18 cross-validation:** admissible records `(p, d_p, a_p)` for
  `k = 27`, `p ≤ 500,000` match
  `research/phase18/computational/phase18_smoothness_two.json`
  (`per_k["27"]`) **record by record**: ours 10,310 = Phase 18’s 10,310,
  exact match.
- **Phase 20 cross-validation:** admissible counts for base-2 track
  `a=2, k=27` match `research/phase20/computational/phase20_reciprocal_attack.json`
  at **all seven** checkpoints (`51, 294, 1273, 2369, 4453, 10310, 19448`
  at `X = 10³, 10⁴, 5·10⁴, 10⁵, 2·10⁵, 5·10⁵, 10⁶`), and our
  `S = Σ_{p admissible, p≤10⁶} 1/φ(d_p) = 1.9839128207122947` agrees with
  Phase 20’s `S` to diff `0.0`. The Phase 20 JSON stores counts/sums per
  track but no per-prime `(p, d_p, a_p)` records, so that comparison is
  counts + `S`, not record-by-record (record-by-record is supplied by
  Phase 18 up to 500,000, above).
- **Brute-force completeness cross-check (in the JSON):** for all
  admissible `p ≤ 5,000` (165 primes) and all primes `q` with
  `p < q ≤ 1,000,000` enumerated directly (no AP stepping;
  12,899,444 direct `pow(2,p,q)` tests, with the hit congruence
  `q ≡ a_p (mod d_p)` and `q ∤ d_p` applied to each pass, i.e. exactly
  the hit definition), both methods find **0** hits in that sub-box:
  **0 mismatches**, and 0 brute candidates fail the full reciprocal/`pq`
  checks. (The sole certified seed has `p = 11213 > 5,000`, so it lies
  outside the brute sub-box; the brute check confirms the AP hunt’s
  *absence* claim in the sub-box, where the stepping is densest.)
- **Independent sample recomputation:** the sole certified seed (the
  sample cap is 25; there is only 1) was recomputed independently of the
  sieve/AP search: trial-division primality of `p` and `q`, the three
  direct powmods, exact-integer divisibility `(2^11213 − 27) % 15601 == 0`,
  and the discrete log at the larger prime recomputed (`d_15601 = 2600`,
  `a_15601 = 813`, with `gcd(a_q, d_q) = 1` and `ord_q(27) = d_q`; note
  `11213 mod 2600 = 813`, so this is the same congruence in the smaller
  representative, and `a_q ≠ p` as an integer). All checks pass
  (`all_ok = true`).

## Formalization feasibility (size estimates only — no Lean test here)

No Lean proof was attempted or tested in this task; any kernel `decide`
test is for the lead. The JSON stores, per seed, a
`formalization_feasibility` block with the sizes below. Direct-decide
tiers used there (for a hypothetical `decide` on `(n : ℤ) ∣ 2^n − 27`,
with the Phase 23 `set_option exponentiation.threshold 1000000` /
`maxRecDepth 100000` pattern): `n ≤ 4·10⁵` plausible by the Phase 23
precedent (repo direct witnesses at `n = 917, 3223, 62911, 326329, 395819`
in `A(−3)`); `4·10⁵ < n ≤ 10⁶` borderline beyond precedent (the soft wall
at `~10⁶` of Phase 24 S3 §4.3: direct `21338 ∈ A(36)` fails without the
options, succeeds with them); `n > 10⁶` unlikely direct.

| seed (p,q) | n = p·q | digits of 2^n | direct `decide` on `(n:ℤ) ∣ 2^n−27` | pair route `trackF_pair_mem_A` |
|---|---:|---:|---|---|
| (11213, 15601) | 174934013 | ≈52,660,386 | **unlikely — do not use** (`n > 10⁶` tier) | max modulus/exponent 15601; see exact data below |

Exact congruence data for the sole seed (also in the JSON):

- `p = 11213`, `q = 15601`, `n = 174934013`, `d_p = 11212`, `a_p = 4389`
  (check: `15601 mod 11212 = 4389`, `gcd(4389, 11212) = 1`,
  `pow(2, 4389, 11213) = 27`).
- `(2 : ZMod 15601)^11213 = 27`  (i.e. `pow(2,11213,15601) = 27 = 27 % 15601`),
  giving `(15601 : ℤ) ∣ 2^11213 − 27`.
- `(2 : ZMod 11213)^15601 = 27`  (i.e. `pow(2,15601,11213) = 27 = 27 % 11213`),
  giving `(11213 : ℤ) ∣ 2^15601 − 27`.
- Pair route: `Nat.Prime 11213` and `Nat.Prime 15601` by `norm_num`,
  `11213 ≠ 15601` by `decide`/`norm_num`, the two divisibilities above
  (via `ZMod.intCast_zmod_eq_zero_iff_dvd` + `Int.cast_sub`/`Int.cast_pow`,
  the pattern already used in Phase 9), then
  `trackF_pair_mem_A hp hq hne hqdvd hpdvd : 11213 * 15601 ∈ A 27`.
  Both ZMod powerings are binary `npow` (≈14 squarings/multiplications
  for exponents ≈1.2–1.6·10⁴, numbers `< 15601²`): trivially small next
  to the Phase 24 S3 scratch evidence (Phase 24 S3, `PHASE24_HTAD_REDTEAM.md`
  §4.2/App. A: `(4:ZMod 9999991)^999983`, `(4:ZMod 9999991)^10000000` and
  `(4:ZMod 999983)^10000000` all by `decide` exit 0, and an end-to-end
  pair proof `21338 ∈ A(36)` via the even-`k` analogue
  `reciprocalTwo_mem_A` exit 0 — despite moduli/exponents up to `10⁷`,
  far beyond this seed’s `15601`).

Recommendations:

- **(11213, 15601), `n = 174934013` — formalize nothing new.** This seed
  is *already formalized in the repo* by exactly the pair route:
  `gap_twenty_seven_second_witness` in
  `ProofGen/Erdos479/Phase9DirectSeed.lean` proves
  `5 ∈ A 27 ∧ 174934013 ∈ A 27` with the `174934013` component via
  `trackF_pair_mem_A` at `(11213, 15601)` (using an explicit binary
  decomposition of the two exponents rather than a single plain ZMod
  `decide`). If the lead wants a Phase 25-branded witness, the cheapest
  correct move is to cite/reuse that theorem; a from-scratch re-proof
  via `trackF_pair_mem_A` with plain ZMod `decide`s (data above) is
  also size-trivial per the Phase 24 S3 evidence, but is redundant.
  **Recommend against** direct `decide` on
  `(174934013 : ℤ) ∣ 2^174934013 − 27` under any circumstances: the
  intermediate `2^n` has ≈52.7 million decimal digits, `n` is ~175× the
  `10⁶` soft wall, and binary `npow` does not help — it compresses
  exponent *depth*, not output size (Phase 24 S3 §4.3).
- **Prime seed `5 ∈ A(27)`** (`p = 5`, `d_p = 4`, `a_p = 1`,
  `pow(2,5,5) = 2 = 27 % 5`): also already formalized (first component
  of the same Phase 9 theorem, by `decide`); no new work needed.
  `25 ∉ A(27)` (direct check above) — do not formalize `25` as a seed.

In short: of the seeds found in the full `p ≤ 10⁶`, `q ≤ 10⁷` box,
**zero require new formalization** — the complete list (one `pq`-seed
and one prime seed) is already in the repo. Any future seed from an
extended hunt should be formalized by the pair route
`trackF_pair_mem_A` (two ZMod `decide`s, exponents/moduli ≤ hunt bounds),
with direct `decide` used only as a backup for `n ≤ ~4·10⁵` by the
Phase 23 precedent. Either route needs the lead’s kernel test before
being claimed formalized in a new theorem.

## Scope — what a seed does and does not imply

- The listed `n = 174934013` is a genuine, individually powmod-certified
  finite element of `A(27)` (and, independently, already a Lean theorem).
  That is all: a certified seed is **one** element of `A(27)`. It is
  **not** a proof of infinitude of `A(27)`, and it implies nothing about
  hits at larger `p` or `q`.
- Absence of other hits in the box says nothing beyond the box: the hunt
  is a finite computation over admissible `p ≤ 10⁶`, prime `q ∈ (p, 10⁷]`.
  Within the box, the staged checkpoints show the sole hit is at
  `p = 11213`, `q = 15601`, and there are no hits at `p ≤ 10,000` for any
  `q ≤ 10⁷`.
- The hunted form is exactly the reciprocal-pair form `n = p·q` with
  `p` admissible (equivalently, by the argument above, every unordered
  reciprocal prime pair in the box), plus prime elements `p ∈ A(27)`
  (only `5`, found). Other elements of `A(27)` of different shape
  (prime powers — only `5²` was tested, via the self-log hunt — or
  products of ≥ 3 primes) are outside this hunt’s scope.

## Files

- `research/phase25/computational/phase25_seed27.py` — the hunt script.
- `research/phase25/computational/phase25_seed27.json` — parameters,
  hunt totals, Phase 18 + Phase 20 comparisons, brute cross-check,
  independent sample results, self-log results, checkpoint matrix,
  density, and the full certified seed list with per-seed checks and
  formalization size estimates.
- `research/phase25/PHASE25_SEED27.md` — this report.
