# Phase 18 (S2) — Base-2 HD′ Divergence to X = 10⁶

## Summary

The Phase 17 base-4 divergence computation
(`research/phase17/computational/phase17_hd_divergence2.py`) was adapted to
**base 2** and run for odd k ∈ {−3, 5, 9, 27, −7} to **X = 10⁶**, with the
same DLP trial sieve (trial limit 10⁶), the same bounded
Pollard-Brent/Miller-Rabin protocol for cofactors at small p, and the same
rigorous lower-bound logic (`+1` for a surviving cofactor, valuation/size
trick for large p).

**Result: X = 10⁶ was reached for every k** (no early stop; wall time
190.1 s of the ~720 s hard internal budget). `S(X)` and the rigorous lower
bound `Main_lb(X)` increase strictly at every checkpoint for every k, and
growth persists in the last segment (5·10⁵ → 10⁶) with log-log slopes
0.96–1.00 (S) and 0.98–1.02 (Main_lb). Least-squares fits against log log X
over X ≥ 1000 have R² ≥ 0.991 for Main_lb and R² ≥ 0.994 for S. This is
computational evidence only: `Main_lb(X) ≤ Main(X)` rigorously at each
computed X (modulo the complete-factorization MR convention caveat below),
but divergence of `Main` is not proved.

Headline values at X = 10⁶:

| k | admissible #{p ≤ 10⁶} | S(10⁶) | Main_lb(10⁶) | ω_lb=0 count |
|---|---|---|---|---|
| −3 | 22164 | 2.531075 | 3.693441 | 0 |
| 5 | 21420 | 2.243511 | 2.048914 | 1 |
| 9 | 17603 | 1.936615 | 2.589957 | 0 |
| 27 | 19448 | 1.983913 | 2.013562 | 1 |
| −7 | 21247 | 3.064505 | 4.060596 | 0 |

## Command and run outcome

```
python research\phase18\computational\phase18_hd_divergence_two.py
EXIT=0
achieved Xmax = 1000000 (requested 1000000); stopped_early=False
inconsistencies: 0
```

Wall time 190.1 s (`run_info.runtime_seconds` = 189.567 s; budget mechanism:
default `--time-budget-seconds 600`, `--reserve-seconds 30`, checked before
**every** checkpoint segment, including the exact segments; not triggered).
Output: `research/phase18/computational/phase18_hd_divergence_two.json`
(45.5 MB, compact JSON, `run_info.xmax_achieved = 1000000`, per-pair records
for all 101882 admissible pairs).

Segment timings: preprocessing (sieve + admissible sets + DLP precompute +
trial sweep) 22.2 s, cross-check to 24.8 s; exact segments
(→10³: 12.4 s for 235 pairs; →10⁴: 151.3 s for 1374 pairs — almost all of it
bounded Pollard attempts); large segments 0.034 s (→5·10⁴), 0.041 s
(→10⁵), 0.081 s (→2·10⁵), 0.282 s (→5·10⁵), 0.533 s (→10⁶).

## Definitions (base-2 analogues of Phase 17)

For odd k, admissible primes are odd primes p ∤ k with
ord_p(k) = ord_p(2) (Lean: `admissibleTwoPrimes`); d_p = ord_p(2)
(`ordTwo`); a_p is the unique a ∈ [0, d_p) with 2^a ≡ k (mod p);
ω₂(p) = #{prime q | 2^p − k : q > p} (Lean `omegaTwo` additionally filters
q ∤ d_p, which is automatic for q > p since d_p | p−1 < q; the code keeps
Phase 17's explicit filter, vacuous on counted q);
S(X) = Σ 1/φ(d_p) and Main(X) = Σ ω₂(p)/φ(d_p) over admissible p ≤ X.

`Main_lb(X) = Σ ω_lb(p)/φ(d_p)` where ω_lb = ω_true for completely factored
p and ω_lb = ω_trial + 1{rem > 1} otherwise (ω_trial counts trial prime
divisors q ≤ 10⁶ with q > p, q ∤ d_p; rem is 2^p − k after dividing out all
trial prime powers). Termwise ω_lb ≤ ω_true, so **Main_lb(X) ≤ Main(X)**
under the same complete-factorization protocol as Phase 17 (caveat below):
the +1 is a prime factor of rem exceeding 10⁶ ≥ p, hence counted by ω_true
but invisible to trial division.

## Method: what was reused, what changed for base 2 / odd k

Reused from Phase 17: admissible-set computation with a_p verification
(BSGS, gcd(a_p, d_p) = 1 check, 0 failures); DLP sieve (ord_q(2) and
2^a ≡ k (mod q) per odd prime q ≤ 10⁶, direct enumeration for ord ≤ 4096,
shared BSGS otherwise; q | 2^p − k ⟺ p ≡ a (mod ord_q(2)) swept as
arithmetic progressions; 66169 primes q admit a solution for ≥1 k);
hit re-verification by `pow(2, p, q) == k % q` for every hit; exact path for
p ≤ 10⁴ (form 2^p − k, divide out trial primes, bounded Pollard-Brent with
budgets 40000/20000/8000 steps and fixed-base Miller-Rabin when
rem ≤ 4096 bits; seed 20261208).

Changes required by base 2 / odd k (correctness-critical):

1. **2-adic valuation.** For odd k, 2^p − k is odd, so v₂(2^p − k) = 0
   exactly and the large-p trial part T has **no factor 2**. (Phase 17's
   v₂(4^p − k) = v₂(k) for even k does not apply; the code asserts k odd on
   the large path.)
2. **Bit length.** bit_length(2^p − k) is p if k > 0
   (2^{p−1} < 2^p − k < 2^p) and p+1 if k < 0 (2^p < 2^p + |k| < 2^{p+1}),
   valid for p > 10⁴, |k| ≤ 27 — replacing Phase 17's 2p / 2p+1.
3. **Exact-path size.** N = 2^p − k is a p-bit (not 2p-bit) integer.
4. **Time-boxing of exact segments.** Phase 17 time-boxed only the large
   segments; here the exact path is also split at checkpoints (10³, 10⁴)
   and the elapsed-time projection (measured per-pair rate ×2 safety
   factor, plus reserve) is checked before **every** segment. RNG order is
   segment-ascending, k in KS order within a segment, p ascending.

Large-p path (p > 10⁴, unchanged logic): exact q-adic valuations
(successive `pow(2, p, q^{e+1})` tests, capped at 64) over all sieve hits
build T | 2^p − k; bit_length(T) < bit_length(2^p − k) proves rem > 1
without forming 2^p − k (0 fallbacks to the exact path occurred;
`large_valuation_total` = 100273). The minimum rigorous rem-bits lower
bound over large pairs is 9954, far above the 4096-bit Pollard limit, so
every large pair is incomplete under the exact protocol as well.

Cross-validation (recorded in the JSON):

- **DLP marking vs direct pow:** direct powmod trial division
  (`pow(2, p, q) == k % q` for all odd q ≤ 10⁶) for **all 126 admissible
  pairs with p ≤ 500** (across the five k): **0 mismatches**.
- Every sieve hit at every p was re-verified by powmod (0 failures).
- Deterministic exact-division sample on the large path: every 997th large
  pair per k, **103 checks, 0 failures** (T·rem = 2^p − k and the rem > 1
  decision re-verified by full division).

## Checkpoint tables

`complete` = fully factored within the bounded protocol (only small p;
see complete-subset discussion). `ω_lb=0` counts admissible p ≤ X with
ω_lb(p) = 0 — a rigorous **upper bound** on the true ω₂=0 count.

### k = −3

| X | adm | complete | S(X) | Main_lb(X) | ω_lb=0 | ω=0 (complete) |
|---|---|---|---|---|---|---|
| 1000 | 51 | 16 | 1.868299 | 2.790177 | 0 | 0 |
| 10000 | 357 | 18 | 2.149415 | 3.234799 | 0 | 0 |
| 50000 | 1445 | 18 | 2.296420 | 3.431556 | 0 | 0 |
| 100000 | 2710 | 18 | 2.352636 | 3.500637 | 0 | 0 |
| 200000 | 5051 | 18 | 2.410763 | 3.566648 | 0 | 0 |
| 500000 | 11706 | 18 | 2.481272 | 3.642394 | 0 | 0 |
| 1000000 | 22164 | 18 | 2.531075 | 3.693441 | 0 | 0 |

### k = 5

| X | adm | complete | S(X) | Main_lb(X) | ω_lb=0 | ω=0 (complete) |
|---|---|---|---|---|---|---|
| 1000 | 45 | 13 | 1.570289 | 1.169597 | 1 | 1 |
| 10000 | 343 | 15 | 1.837482 | 1.551865 | 1 | 1 |
| 50000 | 1389 | 15 | 1.990960 | 1.760937 | 1 | 1 |
| 100000 | 2587 | 15 | 2.054036 | 1.842653 | 1 | 1 |
| 200000 | 4902 | 15 | 2.120412 | 1.917401 | 1 | 1 |
| 500000 | 11300 | 15 | 2.192601 | 1.996560 | 1 | 1 |
| 1000000 | 21420 | 15 | 2.243511 | 2.048914 | 1 | 1 |

### k = 9

| X | adm | complete | S(X) | Main_lb(X) | ω_lb=0 | ω=0 (complete) |
|---|---|---|---|---|---|---|
| 1000 | 43 | 12 | 1.278695 | 1.721910 | 0 | 0 |
| 10000 | 281 | 15 | 1.529560 | 2.095715 | 0 | 0 |
| 50000 | 1150 | 15 | 1.686957 | 2.306476 | 0 | 0 |
| 100000 | 2161 | 15 | 1.749711 | 2.385123 | 0 | 0 |
| 200000 | 4021 | 15 | 1.809299 | 2.455338 | 0 | 0 |
| 500000 | 9285 | 15 | 1.885277 | 2.537315 | 0 | 0 |
| 1000000 | 17603 | 15 | 1.936615 | 2.589957 | 0 | 0 |

### k = 27

| X | adm | complete | S(X) | Main_lb(X) | ω_lb=0 | ω=0 (complete) |
|---|---|---|---|---|---|---|
| 1000 | 51 | 10 | 1.378925 | 1.214418 | 1 | 1 |
| 10000 | 294 | 11 | 1.585594 | 1.536143 | 1 | 1 |
| 50000 | 1273 | 11 | 1.743646 | 1.746795 | 1 | 1 |
| 100000 | 2369 | 11 | 1.802526 | 1.817681 | 1 | 1 |
| 200000 | 4453 | 11 | 1.862482 | 1.885799 | 1 | 1 |
| 500000 | 10310 | 11 | 1.934257 | 1.962942 | 1 | 1 |
| 1000000 | 19448 | 11 | 1.983913 | 2.013562 | 1 | 1 |

### k = −7

| X | adm | complete | S(X) | Main_lb(X) | ω_lb=0 | ω=0 (complete) |
|---|---|---|---|---|---|---|
| 1000 | 45 | 12 | 2.372085 | 3.105578 | 0 | 0 |
| 10000 | 334 | 16 | 2.660548 | 3.579441 | 0 | 0 |
| 50000 | 1386 | 16 | 2.819663 | 3.787431 | 0 | 0 |
| 100000 | 2610 | 16 | 2.885375 | 3.863986 | 0 | 0 |
| 200000 | 4834 | 16 | 2.942086 | 3.930815 | 0 | 0 |
| 500000 | 11246 | 16 | 3.013727 | 4.008503 | 0 | 0 |
| 1000000 | 21247 | 16 | 3.064505 | 4.060596 | 0 | 0 |

## Fits against log log X

Least-squares fits over the 7 checkpoints X ≥ 1000 (log log X ranges
1.93 → 2.63), with the X ≥ 10⁴ subset (6 points) as sensitivity:

| k | series | slope (X≥10³) | R² | slope (X≥10⁴) | R² |
|---|---|---|---|---|---|
| −3 | S | 0.952 | 0.9998 | 0.942 | 0.9996 |
| −3 | Main_lb | 1.299 | 0.9923 | 1.132 | 0.9983 |
| 5 | S | 0.973 | 0.9992 | 1.009 | 0.9993 |
| 5 | Main_lb | 1.281 | 0.9988 | 1.235 | 0.9978 |
| 9 | S | 0.953 | 0.9985 | 1.007 | 0.9998 |
| 9 | Main_lb | 1.264 | 0.9990 | 1.224 | 0.9980 |
| 27 | S | 0.883 | 0.9941 | 0.984 | 0.9999 |
| 27 | Main_lb | 1.170 | 0.9990 | 1.178 | 0.9969 |
| −7 | S | 1.000 | 1.0000 | 0.998 | 0.9999 |
| −7 | Main_lb | 1.375 | 0.9912 | 1.189 | 0.9974 |

Last-segment (5·10⁵ → 10⁶) growth, per unit log log X (Δlog log X = 0.0515):

| k | ΔS | S-slope | ΔMain_lb | Main_lb-slope | strictly increasing (all ckpts) |
|---|---|---|---|---|---|
| −3 | 0.049803 | 0.968 | 0.051047 | 0.992 | S and Main_lb: yes |
| 5 | 0.050910 | 0.989 | 0.052354 | 1.017 | S and Main_lb: yes |
| 9 | 0.051338 | 0.997 | 0.052642 | 1.023 | S and Main_lb: yes |
| 27 | 0.049655 | 0.965 | 0.050620 | 0.983 | S and Main_lb: yes |
| −7 | 0.050778 | 0.986 | 0.052094 | 1.012 | S and Main_lb: yes |

Both series increase strictly at **every** checkpoint for every k;
last-segment slopes show no decay toward zero (recorded per k as
`last_segment_growth` in the JSON).

## Complete-factorization subset and ω₂ = 0

75 complete factorizations in total (bounded Pollard/MR protocol; all at
p ≤ 3853), per k (p, ω₂): k=−3: (5,1),(7,1),(11,1),(29,2),(53,2),(59,3),
(79,3),(83,3),(97,5),(101,3),(107,2),(347,1),(461,1),(677,1),(821,2),
(827,4),(2909,2),(3673,2) — 18 pairs, last complete p = 3673;
k=5: (3,0),(37,3),(41,2),(53,2),(83,2),(239,2),(359,1),(373,1),(557,3),
(563,1),(613,4),(719,1),(757,2),(1151,1),(2957,4) — 15 pairs, last p = 2957;
k=9: (7,1),(17,1),(23,1),(47,1),(71,3),(79,2),(137,4),(359,3),(431,1),
(503,3),(607,1),(647,2),(1409,2),(2383,1),(3329,1) — 15 pairs, last p = 3329;
k=27: (5,0),(23,1),(29,1),(43,1),(47,2),(53,1),(71,2),(149,4),(239,1),
(383,2),(2039,2) — 11 pairs, last p = 2039;
k=−7: (3,1),(5,1),(13,1),(23,2),(59,3),(61,3),(71,3),(79,3),(83,2),(101,3),
(139,4),(509,1),(1301,2),(3307,3),(3623,1),(3853,2) — 16 pairs, last p = 3853.

Exactly **two** complete pairs have ω₂ = 0: (k=5, p=3), where
2³ − 5 = 3 has no prime divisor > 3 (this single missing term
1/φ(ord₃(2)) = 1 is why Main_lb(10⁶) = 2.049 < S(10⁶) = 2.244 for k=5), and
(k=27, p=5), where 2⁵ − 27 = 5 has no prime divisor > 5. These are also
the **only** admissible pairs p ≤ 10⁶ (any of the five k) with ω_lb = 0;
hence ω₂(p) ≥ 1 rigorously for every other admissible p ≤ 10⁶, and the
ω_lb=0 counts above (0, 1, 0, 1, 0) are exact upper bounds on the true
ω₂=0 frequencies (in fact exact, since both exceptions are complete).

## Assessment

- **Growth persists.** S and Main_lb increase at every checkpoint through
  10⁶ for all five k; log-log fits are excellent (R² ≥ 0.991) with S-slopes
  ≈ 0.88–1.00 and Main_lb-slopes ≈ 1.17–1.38 (X ≥ 1000), and the
  5·10⁵ → 10⁶ segment slopes (S: 0.96–1.00; Main_lb: 0.98–1.02) are in line
  with the overall fits — no saturation in [2·10⁵, 10⁶]. The Main_lb
  softening at X ≥ 10⁴ for k=−3, −7 reflects a steeper earliest segment,
  not large-X decay.
- **ω₂ = 0 is essentially absent** (2 of 101882 admissible pairs; above).
- **Caveats.** (i) Complete factorizations inherit the Phase 17
  Miller-Rabin convention (fixed bases; deterministic only below the
  stated bounds 2⁶⁴ and 3317044064679887385961981, strong probable-prime
  above) for prime cofactors — this affects only the values
  ω_lb = ω_true assigned to the 75 small complete pairs. The trial counts
  and the +1 for the remaining 101807 incomplete pairs rest on exact trial
  division / exact valuations and bit-length comparisons only, and are
  unaffected. (ii) Main_lb ≤ Main at each computed X is the rigorous
  content; divergence of Main itself is supported numerically, not proved.
  (iii) Fits rest on 7 points spanning log log X ∈ [1.93, 2.63]; slopes are
  indicative. (iv) Checkpoint S/Main_lb values were independently
  recomputed from the per-pair records in the JSON during report
  preparation and match exactly.

## Files

- `research/phase18/computational/phase18_hd_divergence_two.py` — script
  (standard library only; seed 20261208; CLI: `--xmax`, `--trial-limit`,
  `--exact-p-max`, `--crosscheck-p-max`, `--time-budget-seconds`,
  `--reserve-seconds`, `--out`).
- `research/phase18/computational/phase18_hd_divergence_two.json` —
  full results: per-k checkpoints, fits (X≥10³ and X≥10⁴), last-segment
  growth, per-pair records to X = 10⁶, method counts, cross-check and
  sample-check audit data, `run_info` with achieved Xmax and segment
  timings.
- This report.
