# Phase 38 (S1) — All-Squarefree Divisor Census (base 4)

**Status: [COMPUTED truncated].** Computational census only; no Lean edits.
Deliverables: `research/phase38/computational/phase38_div.py`,
`research/phase38/computational/phase38_div.json` (full grids, hit lists,
cross-validation blocks), and this note. Everything below is at
truncated prime-divisor scale `q ≤ Q` with `Q ≤ QMAX = 10^7`
**[COMPUTED truncated]**: prime divisors `q > Q` are omitted from both the
counts and the expected values, which therefore are lower-truncated
quantities, not bounds on the corresponding true ratios.

Reproduction (defaults = delivered JSON; runtime 213.7 s, exit 0,
`inconsistencies: 0`):

```
python research/phase38/computational/phase38_div.py
```

## 1. Definitions used

Fix even `k`, admissible prime `p` (`ord_p(k) = ord_p(4) =: d_p`, `p ∤ k`),
`a_p ∈ [0, d_p)` with `4^{a_p} ≡ k (mod p)`, so `gcd(a_p, d_p) = 1`.
`ν^{all}_p` counts squarefree divisors `M` of `4^p − k` with
`M ≡ a_p (mod d_p)`, with **no** further restriction: no oddness, no
coprimality to `p`, no sharp/Carmichael condition. Two truncated variants
are enumerated for every admissible `p ≤ X`:

* **PRIMARY — literal `B_Q` variant (task TASK line).**
  `B_Q(p) = {prime q : p < q ≤ Q, q | 4^p − k, q ∤ d_p}` **[COMPUTED truncated]**
  (the `q ∤ d_p` condition is vacuous: `d_p ≤ p − 1 < q`; this is the
  Phase 36/37 marked set). With `ω^Q_p = |B_Q(p)|`,
  `ν^{all,Q}_p = #{S ⊆ B_Q(p) : M_S ≡ a_p (mod d_p)}` and
  `E^Q_p = 2^{ω^Q_p}/φ(d_p)`, all **[COMPUTED truncated]**.
* **SUPPLEMENTARY — faithful full-divisor variant (task context
  paragraph; `Q'_p`/`ω'_p` of the Phase 38 theory note).**
  `A'_Q(p) = {prime q ≤ Q : q | 4^p − k, q does not divide d_p}`
  **[COMPUTED truncated]**, including the factor `2` (which divides
  `4^p − k` for every admissible `(k, p)` here: 81286/81286 checked) when
  `2 ∤ d_p`, and odd divisors `q ≤ p` excluded by `B_Q`. With
  `ω'^Q_p = |A'_Q(p)|`, `ν^{allFull,Q}_p` counts subsets of `A'_Q(p)` in
  class `a_p`, and `E'^Q_p = 2^{ω'^Q_p}/φ(d_p)` — the `ω'_p` main term:
  the squarefree divisors coprime to `d_p` number `2^{ω'_p}`, and only
  they can lie in the unit class `a_p`.

Consistency facts (proved in the script docstring, checked in code):

* Any hit `M ≡ a_p (mod d_p)` automatically has `gcd(M, d_p) = 1`
  (else a prime `q | gcd(M, d_p)` divides `a_p`, contradicting
  `gcd(a_p, d_p) = 1`; verified for all 81286 admissible `(k, p)`).
  Hence restricting to `A'_Q` loses no hits versus the full truncated
  divisor set `{q ≤ Q : q | 4^p − k}`; this equality is also checked
  directly for all admissible `p ≤ 2000` (316 values of `p` over the
  four `k`; 0 mismatches).
* The empty subset `M = 1` is **included** in both counts for every `p`
  and counts iff `1 ≡ a_p (mod d_p)` (`a_p = 1`, or `d_p = 1` with
  `a_p = 0`). Size-0 totals equal `#{p admissible : a_p ≡ 1 (mod d_p)}`:
  `k=36: 0, k=18: 1 (p=7), k=10: 1 (p=3), k=6: 0` at the corner.
* `d_p` need not be odd (e.g. `p=5`, `d_p=2`). The enumeration uses the
  congruence as stated, so parity is automatic: if `d_p` is even then
  `a_p` is odd and `2 | d_p`, so no even `M` hits and `2 ∉ A'_Q`; if
  `d_p` is odd, even `M` (through the factor 2) can hit. Of the 103
  supplementary hits at `QMAX`, 44 include the factor 2 and 90 include
  at least one factor `q ≤ p`.
* Enumeration is over all `2^ω` subsets when `ω ≤ 12` (`ENUM_CAP`); above
  that an exact `(size, residue)` DP counts the hits and the `p` is
  flagged. Exactly one capped case occurs: `k=36, p=840299` in the
  supplementary variant (`ω' = 13` at stages `Q = 10^6, 10^7`; DP count
  `ν = 0` at `QMAX`, so no hit goes unverified). No `B_Q` case is capped
  (`max ω^B = 5`).

## 2. Method

Machinery (sieve, admissibility, fused discrete-log + arithmetic-
progression marking over odd primes `q ≤ QMAX`) is imported verbatim
from `research/phase36/computational/phase36_comp.py`. Grid:
`X ∈ {10^3, 10^4, 5·10^4, 10^5, 2·10^5, 5·10^5, 10^6}` crossed with
`Q ∈ {10^5, 10^6, 10^7}`, plus the staged diagonal `Q = min(10X, QMAX)`.
Every counted `M` at `QMAX` is re-verified (`pow(4,p,q) == k%q` per
factor, `M ≡ a_p (mod d_p)`, distinctness, `gcd(M, d_p) = 1`), and
`pow(2, 2pM, 2pM) == k % (2pM)` is **recorded for every hit, never
asserted** — with no sharpness imposed, `2pM ∈ A(k)` is not expected
in general (see §5).

Cross-validation (all in the JSON `run_info` / per-`k` blocks, hard
failure on any mismatch; full run: 0):

* admissible counts and `S(X) = Σ 1/φ(d_p)` vs Phase 20 JSON at every
  checkpoint (max `|ΔS| = 0.0`; `k=6` has no Phase 20 `a=4` track and is
  covered by the brute-force check);
* brute-force admissibility by direct order cycles for `p ≤ 2000`;
* `B_Q` aggregates vs **both** Phase 36 and Phase 37 JSONs on every
  `(X, Q)` cell (adm, `S`, `ω`-sum, `Main_Q`, prime-hit sums = our
  size-1 `B` hits, `2^ω/φ` scale = our `E^Q_B`; max float diff `0.0`),
  `ω^B` histograms at `QMAX`, and stored prime-hit `(p, q)` sets;
* direct `pow(4,p,q)` enumeration vs the marking sieve for admissible
  `p ≤ 500`, `q ≤ 10^6` (93 pairs, 0 mismatches), and
  `pow(4,p,q) == k%q` for all 220524 marking hits.

## 3. Headline counts at the corner `X = 10^6, QMAX = 10^7` **[COMPUTED truncated]**

| k | adm | `Σν^{all,Q}_B` | `ΣE^Q_B` | ratio B | `#p: ν_B>0` | `Σν^{allFull,Q}` | `ΣE'^Q` | ratio A′ | `#p: ν_A>0` |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 36 | 31267 | 6 | 13.3192 | 0.4505 | 5 | 62 | 76.1136 | 0.8146 | 54 |
| 18 | 15296 | 2 | 3.6931 | 0.5415 | 2 | 11 | 14.1527 | 0.7772 | 7 |
| 10 | 17139 | 3 | 5.4400 | 0.5515 | 2 | 19 | 21.6369 | 0.8781 | 15 |
| 6 | 17584 | 2 | 4.7450 | 0.4215 | 2 | 11 | 11.8158 | 0.9310 | 9 |
| **pooled** | **81286** | **13** | **27.1973** | **0.4780** | **11** | **103** | **123.7189** | **0.8325** | **85** |

Decomposition by `ω` (pooled over `k`; `ν` / `E`):

| variant | `ω=0` | `ω=1` | `ω≥2` | `ω≥1` sub-ratio |
|---|---|---|---|---|
| B (primary) | 1 / 3.3286 (0.300) | 2 / 4.4357 (0.451) | 10 / 19.4331 (0.515) | 12 / 23.8687 = 0.5027 |
| A′ (full) | 0 / 0.1914 | 0 / 1.4073 | 103 / 122.1203 (0.843) | 103 / 123.5275 = 0.8338 |

The `ω^B = 0` class is huge (59232 of 81286 admissible `p`, 73%): there
the only `B`-subset is `M = 1`, hitting iff `a_p ≡ 1 (mod d_p)` (2 such
`p` in total), while `E` still charges `1/φ(d_p)` per `p`. This
structural `ω = 0` component is 12% of `ΣE_B`; removing it moves the
`B` ratio only from 0.478 to 0.503. In the supplementary variant
`ω' = 0` for only 1586 `p` (2%), so almost every `p` carries genuine
subset diversity.

By subset size at the corner (pooled): B — sizes `0,1,2,3`:
`2, 5, 4, 2` (total 13; size-1 = the 5 Phase 29-style prime hits).
A′ — sizes `0,1,2,3,4,5,6,7+`: `2, 13, 31, 34, 13, 6, 2, 2` (total 103).

The 13 primary `B` hits at `QMAX` **[COMPUTED truncated]** are:
`k=36`: `(p,M) = (11,79), (11,80659), (19,6247225157), (47,227),
(2029,47883370768009639), (66083,284289530416299887)`;
`k=18`: `(7,1), (137,191)`; `k=10`: `(3,1), (13,641), (13,11184809)`;
`k=6`: `(211,15667), (6793,859846489)` (full subsets in the JSON).

## 4. Ratio trends **[COMPUTED truncated]**

Pooled staged diagonal `Q = min(10X, QMAX)`:

| X | Q | B: `ν` / `E` (ratio) | A′: `ν` / `E` (ratio) |
|--:|--:|--:|--:|
| 10^4 | 10^5 | 10 / 17.7632 (0.5630) | 49 / 58.0209 (0.8445) |
| 10^5 | 10^6 | 11 / 22.2673 (0.4940) | 68 / 86.4230 (0.7868) |
| 10^6 | 10^7 | 13 / 27.1973 (0.4780) | 103 / 123.7189 (0.8325) |

Pooled by `Q` at `X = 10^6`: B ratios `0.5018 → 0.4718 → 0.4780`
(`ν = 10, 11, 13`); A′ ratios `0.7673 → 0.7581 → 0.8325`
(`ν = 63, 77, 103`). Pooled by `X` at `Q = QMAX`: B `ν` saturates at 13
from `X = 10^5` while `E` creeps to 27.20 (ratio ≈ 0.48–0.50 flat —
most `B` hits come from small `p ≪ Q`); A′ grows steadily
(`ν = 52, 71, 79, 87, 93, 102, 103` for `X = 10^3 … 10^6`, ratio
0.81–0.88). Per-`k` corner ratios: B `0.42–0.55`, A′ `0.78–0.93` —
every `k` sits below 1 in both variants, consistently.

## 5. Verification of counted `M` and the `pow2` record

All enumerated hits at `QMAX` pass the classification checks
(factors `pow(4,p,q)`, class congruence, squarefree, `gcd(M,d_p)=1`):
B 13/13, A′ 103/103 (the one capped `p` contributes `ν = 0` by exact
DP, so no hit is unverified). The recorded (never asserted)
`pow(2, 2pM, 2pM) == k % (2pM)` flag is true for **exactly the
size ≤ 1 hits** (with one exception) and for **no size ≥ 2 hit**:

* B: 7/13 true — all 5 prime hits and both `M = 1` hits; 0/6 composite
  hits. (Prime hits `q > p` are the Phase 29 supply, genuinely in
  `A(k)`; the two `M = 1` cases `(k,p) = (18,7), (10,3)` also record
  true.)
* A′: 14/103 true — 13 of the 15 size ≤ 1 hits (exception:
  `(k,p,M) = (10,3,2)`, the even hit at `d_p = 1`); 0/88 size ≥ 2 hits.

So in-class squarefree supply at this scale is overwhelmingly
non-sharp: class membership alone does not put `2pM` in `A(k)`, as
expected without the Phase 36/37 sharp conditions.

## 6. Verdict **[COMPUTED truncated]**

JSON verdict (predeclared factor-2 rule, pooled at the corner):

> B_Q primary: DEVIATES from E beyond factor-2 band; A'_Q
> full-divisor: TRACKS E within factor-2 band [COMPUTED truncated]

Reading: the faithful full-divisor census (`A'_Q`, `ω'_p` expected)
tracks its expected main term within a factor 2 at truncated scale —
pooled ratio `103 / 123.72 = 0.833`, per-`k` `0.78–0.93`, stable across
the `Q` stages, the staged diagonal, and `X` — albeit with a
persistent ~17% shortfall below 1 in every slice. The literal `B_Q`
variant falls just outside the band: pooled `13 / 27.20 = 0.478`
(borderline against the 0.5 edge; per-`k` 0.42–0.55), and the shortfall
survives removal of the structural `ω = 0` component (`ω ≥ 1` ratio
0.503; `ω ≥ 2` ratio 0.515), so it is not explained by the `M = 1`
component alone. Both variants under-run `E` in every `k` and every
slice examined; whether the `B` deficit is a genuine equidistribution
bias of the `q > p` marked set or small-count fluctuation
(`ν_B = 13` pooled) cannot be separated at this truncated scale.

**Bias caveats.** All quantities are **[COMPUTED truncated]**: missing
prime divisors `q > Q` are absent from both `ν^Q` and the `ω^Q` inside
`E^Q`, so `ν^Q ≤ ν^{all}(true)` and `E^Q ≤ E(true)`, while the ratio
`ν^Q/E^Q` bounds nothing about the true ratio — it diagnoses
equidistribution at truncated scale only. For fixed `Q` the counts
saturate as `X` grows past `Q` (seen sharply for `B`); the `Q`-stage
increments at `XMAX` and the staged diagonal are the informative
growth readings. Counts of hits are in the tens (B) / ~10^2 (A′)
pooled, so per-`k` ratios are descriptive only. Full `(X, Q)` grids,
per-`ω` decompositions, by-size tables, hit lists with per-hit
verification and `pow2` flags, and all cross-validation blocks are in
`phase38_div.json`.
