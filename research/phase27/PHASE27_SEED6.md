# Phase 27 (S1) — k = 6 Seed Hunt (Base 4): Certified Finite Seeds in A(6)

## Question and answer

Base 4, `k = 6`:

```
A(6) = { n ≥ 1 : n | 2^n − 6 } = { n : 2^n ≡ 6 (mod n) }.
```

Admissible primes are the base-4 track primes `P_6`: odd primes `p ∤ 6`
with `ord_p(6) = ord_p(4)`. Put `d_p = ord_p(4)` and let `a_p ∈ [0, d_p)`
be the discrete log with `4^{a_p} ≡ 6 (mod p)` (so `gcd(a_p, d_p) = 1`).
A *hit* at admissible `p` is a prime `q` with `p < q ≤ Q`, `q ∤ d_p`,
`q | 4^p − 6`, and `q ≡ a_p (mod d_p)`. The last congruence gives
`4^q ≡ 4^{a_p} ≡ 6 (mod p)`, so a hit is a reciprocal pair in base 4, and
`n = 2·p·q ∈ A(6)` by the even-`k` construction (Phase 9
`reciprocalTwo_mem_A` / Phase 11 `selfLog_two_mul_mem_A` pattern).

**[COMPUTED certified finite seeds]** Within `p ≤ 1,000,000` (admissible)
and `p < q ≤ 10,000,000`, exactly **1** hit was found, certified by direct
powmod (`pow(4,p,q)`, `pow(4,q,p)`, and `pow(2,2·p·q,2·p·q)` all equal `6`
modulo the respective modulus). This is the complete list in the box
(“smallest 20” = “largest 20” = the whole list):

| p | q | n = 2·p·q | d_p | a_p | pow(4,p,q) | pow(4,q,p) | pow(2,n,n) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 211 | 15667 | 6611474 | 105 | 22 | 6 | 6 | 6 |

**Headline honesty point.** This sole seed is **not new**: it is the
already-formalized Phase 9 witness `even_six_anchored_witness`
(`6611474 = 2·211·15667 ∈ A 6`, `ProofGen/Erdos479/Phase9DirectSeed.lean:270-328`,
via `reciprocalTwo_mem_A`; also `research/phase9/computational/reciprocal_pair_deep_30k.json`,
the unique k=6 even-anchored pair with both primes ≤ 30,000). Re-finding
it here is a **completeness cross-check**, not a new witness: the
asymmetric extension of the Phase 9 search to admissible `p ≤ 10⁶` and
`q ≤ 10⁷` produces **zero new 2pq reciprocal-pair seeds**. See
“Prior knowledge and overlap” below.

The seed is also of large-orientation self-log type (see “Self-log
types”): at the larger prime, `a_15667 = 211` with `d_15667 = 7833`.

## Method

Script: `research/phase27/computational/phase27_seed6.py`
(standard library only, deterministic — no randomness), adapted from
`research/phase24/computational/phase24_seed36.py` (base 4, `k = 36`) to
`k = 6`, `n = 2·p·q`.

1. **Admissible enumeration:** sieve primes, factor `p−1` by trial
   division, compute `d_p = ord_p(4)` and `ord_p(6)` from that
   factorisation, keep `p` iff `p ∤ 6` and `ord_p(6) = d_p`, then
   compute `a_p = log_4(6) mod p` by direct enumeration for
   `d_p ≤ 2048` and baby-step/giant-step otherwise, verifying
   `pow(4, a_p, p) == 6 % p` and `gcd(a_p, d_p) = 1`.
2. **Hit hunt over the interval `(p, Q]`** (discrete-log marking):
   for each admissible `p`, step through the arithmetic progression
   `q ≡ a_p (mod d_p)` with `p < q ≤ Q` (odd terms only when `d_p` is
   odd, which does not change the prime set reached: “`q ∤ d_p`” is
   automatic since `d_p ≤ p−1 < q`). Every prime in the progression is
   tested with `pow(4, p, q) == 6 % q`; every pass is then certified
   by the reciprocal check `pow(4, q, p) == 6 % p` and the full seed
   check `pow(2, 2·p·q, 2·p·q) == 6 % (2·p·q)`. A seed is recorded
   **only if all checks pass**.
3. **Self-log / prime hunts** (reported separately, never counted as
   pq-seeds): every admissible `p` — and, in a separate scan, every odd
   prime `p ≤ 10⁶` with `p ∤ 6` (78,496 primes) — is tested directly
   for `p | 4^p − 6` (then `n = 2p` is tested directly); every odd
   prime `p ≤ 10⁶` is also tested directly for being a prime element
   of `A(6)` (`2^p ≡ 6 (mod p)`); and every admissible large `P` is
   tested for the Phase 11 shape (`a_P` prime, `a_P < P`, `a_P | 4^P − 6`).

This AP stepping covers every unordered reciprocal pair `{r, s}` with
`r < s ≤ Q` and `r ≤ P_max`: from `4^s ≡ 6 (mod r)` one gets
`a_r ≡ s (mod d_r)`, and `gcd(s, d_r) = 1` because the prime `s > d_r`,
hence `gcd(a_r, d_r) = 1`, so `r` is admissible and is enumerated. The
larger prime `q` in a hit is **not** required to be admissible.

## Run

```
python research\phase27\computational\phase27_seed6.py
```

Defaults: `p_max = 1,000,000`, `q_max = 10,000,000` (the full box was
achieved; no reduced staged fallback was needed). Exit code **0**,
**0 inconsistencies**, runtime **35.66 s** (recorded in the JSON).
Output: `research/phase27/computational/phase27_seed6.json`.

Search totals: 17,584 admissible `p ≤ 10⁶`; 6,397,412 AP terms visited;
1,065,564 prime candidates in the progressions actually pow-tested;
1 first-pow pass; 1 certified seed.

## Checkpoints and density

Admissible counts by `p` checkpoint:
`p ≤ 1,000`: 39; `p ≤ 10,000`: 272; `p ≤ 50,000`: 1,177;
`p ≤ 100,000`: 2,174; `p ≤ 200,000`: 4,055; `p ≤ 500,000`: 9,333;
`p ≤ 1,000,000`: 17,584. (Diagnostic `S = Σ_{p∈P_6, p≤10⁶} 1/φ(d_p) = 1.6137670348673983`.)

Hit counts (rows = `p` bound, columns = `q` bound). The single hit
already occurs at the smallest checkpoint (`p = 211 ≤ 1,000`,
`q = 15667 ≤ 100,000`); the staged extensions to `p ≤ 10⁶`, `q ≤ 10⁷`
added none. (Checkpoint counts at smaller `Q` are counts of the same
deterministic hit set with `q ≤ Q`, i.e. exactly what a staged run to
that `Q` finds.)

| p ≤ \ q ≤ | 100,000 | 1,000,000 | 10,000,000 |
|---:|---:|---:|---:|
| 1,000 | 1 | 1 | 1 |
| 10,000 | 1 | 1 | 1 |
| 50,000 | 1 | 1 | 1 |
| 100,000 | 1 | 1 | 1 |
| 200,000 | 1 | 1 | 1 |
| 500,000 | 1 | 1 | 1 |
| 1,000,000 | 1 | 1 | 1 |

Density (denominators as defined in the JSON, not a density over all
integers): 1 seed / 17,584 admissible `p` = `5.687×10⁻⁵` per admissible
`p` (1 distinct `p` value); 1 / 1,065,564 AP prime candidates pow-tested
= `9.385×10⁻⁷` per candidate tested.

## Self-log types

- **Prime self-log** `p | 4^p − 6`: **none** — neither among the 17,584
  admissible `p ≤ 10⁶`, nor among all 78,496 odd primes `p ≤ 10⁶` with
  `p ∤ 6` (direct scan). Hence there is no degenerate `n = 2p` seed of
  this type in range. This is in fact empty for **every** odd prime, in
  and out of the box: by Fermat `4^p ≡ 4 (mod p)`, so `p | 4^p − 6`
  iff `p | 2`. The scan is the empirical confirmation.
- **Prime elements** `p ∈ A(6)` (`2^p ≡ 6 (mod p)`): **none** among odd
  primes `≤ 10⁶` (direct scan). Again Fermat-complete: `2^p ≡ 2 (mod p)`
  forces `p | 4`. In particular the known witness `10669 ∈ A(6)` is
  **not** prime: `10669 = 47·227` (see prior-knowledge section).
- **Large-orientation self-log pairs** (`a_P` prime and `a_P | 4^P − 6`,
  the Phase 11 `selfLog_two_mul_mem_A` shape): exactly **1** —
  `(P, a_P) = (15667, 211)` with `d_15667 = 7833`. This is the same
  reciprocal pair as the certified seed above (listed separately for
  the formalization route, not double-counted): `2·15667·211 = 6611474`.

## Verification performed

- **Certification:** the recorded seed passes all three direct powmod
  checks (`pow(4,211,15667) = 6`, `pow(4,15667,211) = 6`,
  `pow(2,6611474,6611474) = 6`), plus `q > p`, `q ∤ d_p`,
  `q ≡ a_p (mod d_p)` (`15667 ≡ 22 (mod 105)`), and sieve primality of
  `q`, as stored per seed in the JSON.
- **Independent admissible recount (no Phase 20 k=6 track exists):**
  `research/phase20/computational/phase20_reciprocal_attack.json` has
  tracks `a=4,k=18/36/10/-30/-6` and `a=2,k=-3/5/9/27/-7` only, so the
  Phase 24-style Phase 20 comparison is impossible for k=6. Instead,
  all 9,591 odd primes `p ≤ 100,000` were recounted independently:
  `ord_p(4)` and `ord_p(6)` recomputed by brute-force iterated
  multiplication until 1 (no factorisation of `p−1`), admissible iff
  equal. Result: direct count 2,174 = main count 2,174 in range, **set
  mismatch count 0** (25.1 s). The full direct admissible list
  `p ≤ 10⁵` is stored in the JSON.
- **Brute-force completeness cross-check (in the JSON):** for all
  admissible `p ≤ 5,000` (153 primes) and all primes `q` with
  `p < q ≤ 1,000,000`, a direct `pow(4,p,q)` test with **no AP filter**
  (11,957,497 pow tests) reproduced exactly the same 1 hit in that
  box; **0 mismatches**. The brute candidate also passes the full
  reciprocal and `2pq` checks (0 failures).
- **Independent sample recomputation:** the sole certified seed (the
  sample cap is 25; there is only 1) was recomputed independently of
  the sieve/AP search: trial-division primality of `p` and `q`, the
  three direct powmods, exact-integer divisibility
  `(4^211 − 6) % 15667 == 0`, and the discrete log at the larger prime
  recomputed (`a_15667 = 211`, `d_15667 = 7833`, `gcd = 1`,
  `ord_15667(6) = 7833`). All checks pass (`all_ok = true`).

## Prior knowledge and overlap (grep of the repo)

Explicit k=6 witnesses found in Lean sources:

1. **`6611474 = 2·211·15667 ∈ A 6` — Phase 9, already formalized, and
   refound here.** `ProofGen/Erdos479/Phase9DirectSeed.lean:270-328`,
   theorem `even_six_anchored_witness` (`2 ∈ A 6 ∧ 6611474 ∈ A 6`, via
   `reciprocalTwo_mem_A` at `(211, 15667)` with explicit binary
   `ZMod` expansions). Computational origin:
   `research/phase9/computational/reciprocal_pair_deep_30k.json`
   (unique k=6 even-anchored pair with both primes ≤ 30,000:
   `ord4_p = 105`, `a_p = 22`, `e_q = 211`). The value is also recorded
   in OEIS A128122 (repo copy `erdos-479-research/research/oeis_2n_mod_n.txt`).
   **Duplication verdict: the single seed found by this hunt is this
   pair. It is flagged `already_formalized_in_repo` in the JSON; no
   new formalization is needed or claimed.**
2. **`10669 = 47·227 ∈ A 6` — formalized, but odd-shaped (outside this
   hunt).** `ProofGen/Erdos479/SubclassClassification.lean:1321-1329`
   (`have h10669 : 10669 ∈ A 6` inside
   `even_ne_zero_exists_two_gt_one_mem_A`). Here `n = 47·227` with no
   factor 2, so it is **not** of this hunt's form `2pq`. Trap to avoid:
   `2·47·227 = 21338 ∉ A(6)` — direct powmods give
   `pow(4,47,227) = 36`, `pow(4,227,47) = 36`,
   `pow(2,21338,21338) = 36` (the pair `(47,227)` is the k=36 seed
   pair of Phase 24; for k=6 it works only in the odd form `47·227`).
   The script re-verifies `pow(2,10669,10669) = 6` and records these
   values. Also note `10669` is composite — there are no odd prime
   elements of `A(6)` at all (Self-log types section).
3. **Trivial witnesses** `1, 2 ∈ A(6)`: formalized (Phase 9 theorem's
   first component / generic even-`k` lemma). Not of the form `2pq`.
4. **Phase 11 has no k=6 selfLog witness.**
   `ProofGen/Erdos479/Phase11DivisorSpectrum.lean` defines the generic
   theorem `selfLog_two_mul_mem_A` (even `k`, primes `2 < a < p`,
   `4^a ≡ k (mod p)`, `a ∣ 4^p − k` ⟹ `2pa ∈ A k`) and instantiates it
   only for `k = −30` (3634), `k = 36` (1738), `k = −7` (15), `k = 7`
   (1727). So the generic route exists in Lean for k=6, but no k=6
   instance has been formalized through it; the existing k=6 pair
   formalization (item 1) goes through `reciprocalTwo_mem_A` instead.

## Formalization feasibility (size estimates only — no Lean test here)

No Lean proof was attempted or tested in this task; the kernel `decide`
test is for the lead. The JSON stores, per seed, a
`formalization_feasibility` block with the sizes below. Direct-decide
tiers used there (for a hypothetical `decide` on `(n : ℤ) ∣ 2^n − 6`):
`n ≤ 4·10⁵` plausible within repo precedent (direct `A(−3)` witnesses
up to 395819, Phase 23/25), `4·10⁵ < n ≤ 10⁶` borderline beyond
precedent, `n > 10⁶` unlikely.

| seed (p,q) | n = 2pq | digits of 2^n | direct `decide` on `(n:ℤ) ∣ 2^n−6` | pair route `reciprocalTwo_mem_A` | self-log route `selfLog_two_mul_mem_A` |
|---|---:|---:|---|---|---|
| (211, 15667) | 6611474 | 1,990,252 | **unlikely** (`n > 10⁶`, also `> 4·10⁵` precedent) | max modulus/exponent 15667 | (P,a) = (15667, 211), `d_P = 7833`; `4^15667` has 9,433 digits |

Exact self-log data for the sole seed (for completeness, although
redundant): `large_p = 15667`, `a_p = 211`, `d_large_p = 7833`, with
`(4 : ZMod 15667)^211 = 6` and `(211 : ℤ) ∣ 4^15667 − 6`.

Recommendations:

- **Do not** make direct `decide` on `6611474 ∣ 2^6611474 − 6` (~2M-digit
  intermediate) a route at all: tier `direct_decide_unlikely`.
- **No new formalization is recommended for this seed**, because it is
  already formalized in Phase 9 (`even_six_anchored_witness`) via
  `reciprocalTwo_mem_A` with explicit `ZMod 211` / `ZMod 15667` binary
  powering — no huge integer `2^n` is formed there. The JSON flags it
  `already_formalized_in_repo`.
- If the lead ever wants a k=6 instance of the Phase 11 generic
  `selfLog_two_mul_mem_A` theorem as an exercise (not needed for the
  witness), the exact data `(k:=6)(p:=15667)(a:=211)` above is the
  input; its `Int` divisibility hypothesis forms `4^15667` (9,433
  digits), so it is less attractive than the existing pair proof.
  Either way, any claim of a *new* formalization would need the lead's
  kernel test; none is made here.

## Scope — what a seed does and does not imply

- The listed `n = 2·p·q` is a genuine, individually powmod-certified
  finite element of `A(6)` — and it is the **only** such reciprocal-pair
  element with admissible `p ≤ 10⁶` and prime `q` in `(p, 10⁷]`. It is
  already known/formalized (Phase 9); the new content of this hunt is
  purely the **completeness statement in the larger asymmetric box**
  (Phase 9 searched both primes `≤ 30,000`; here admissible `p ≤ 10⁶`,
  `q ≤ 10⁷`), plus the negative self-log/prime scans.
- A certified seed is **one** finite element of `A(6)`. It is **not** a
  proof of infinitude of `A(6)`, and it implies nothing about hits at
  larger `p` or `q`. Absence of hits beyond `Q = 10⁷` (or for
  admissible `p > 10⁶`) says nothing: the hunt is a finite box
  computation.
- The hunted form is exactly the reciprocal-pair form `n = 2·p·q` with
  `p` admissible (equivalently, by the argument above, every unordered
  reciprocal prime pair in the box). Other elements of `A(6)` of
  different shape are outside this hunt’s seed count: the odd element
  `10669 = 47·227` (formalized, noted above), prime powers, products
  of ≥ 3 odd primes, and the degenerate `2p` self-log-prime form
  (tested over all odd primes `≤ 10⁶` — none, and Fermat-empty in
  general).

## Files

- `research/phase27/computational/phase27_seed6.py` — the hunt script.
- `research/phase27/computational/phase27_seed6.json` — parameters,
  hunt totals, independent direct-order recount, brute cross-check,
  independent sample results, self-log/prime scan results,
  prior-knowledge overlap checks, checkpoint matrix, density, the
  full certified seed list (1 seed) with per-seed checks,
  already-formalized flags and formalization size estimates.
- `research/phase27/PHASE27_SEED6.md` — this report.
