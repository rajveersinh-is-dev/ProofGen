# Phase 17 (S2) — HD′ Divergence Extension to X = 10⁶

## Summary

The Phase 16 computation (`research/phase16/computational/phase16_hd_divergence.py`,
rigorous lower bound `Main_lb(X)` up to X = 200000) was extended to
**X = 1,000,000** for k ∈ {18, 36, 10, −30, −6}, reusing the Phase 16 method
(DLP trial sieve to 10⁶, bounded Pollard-Brent/Miller-Rabin for cofactors).

**Result: the target X = 10⁶ was reached for every k** (no early stop).
`S(X)` and the rigorous lower bound `Main_lb(X)` both continue to grow at
every checkpoint up to 10⁶, with last-segment (5·10⁵ → 10⁶) log-log slopes
comparable to the overall least-squares fits against log log X
(R² ≥ 0.992 in all fits). Growth persists; there is no sign of saturation
in [2·10⁵, 10⁶]. This is computational evidence only — `Main_lb` is a
rigorous lower bound for the true main term at each computed X, not an
asymptotic proof.

Headline values at X = 10⁶:

| k | admissible #{p ≤ 10⁶} | S(10⁶) | Main_lb(10⁶) | Main_lb(2·10⁵) (Phase 16) |
|---|---|---|---|---|
| 18 | 15296 | 1.661870 | 2.534295 | 2.410017 |
| 36 | 31267 | 3.258198 | 7.188627 | 6.911121 |
| 10 | 17139 | 2.657895 | 2.911634 | 2.783267 |
| −30 | 16887 | 2.090446 | 3.499944 | 3.370757 |
| −6 | 17452 | 2.363824 | 3.385182 | 3.256692 |

## Command and run outcome

```
python research\phase17\computational\phase17_hd_divergence2.py
EXIT=0
achieved Xmax = 1000000 (requested 1000000); stopped_early=False
inconsistencies: 0
```

Runtime 125.9 s (budget mechanism: default `--time-budget-seconds 660`,
`--reserve-seconds 45`; not triggered). Output:
`research/phase17/computational/phase17_hd_divergence2.json` (44.5 MB,
compact JSON; `run_info.xmax_achieved = 1000000`).

Segment timings from the run: exact segment (p ≤ 10⁴) 102.7 s — almost all
of it bounded Pollard attempts on small cofactors, as in Phase 16;
large segments 0.04 s (→5·10⁴), 0.05 s (→10⁵), 0.10 s (→2·10⁵),
0.38 s (→5·10⁵), 0.82 s (→10⁶).

## Definitions (unchanged from Phase 16)

For even k, admissible p are odd primes p ∤ k with ord_p(k) = ord_p(4);
d_p = ord_p(4); ω(p) = #{prime q | 4^p − k : q > p, q ∤ d_p};
S(X) = Σ 1/φ(d_p) and Main(X) = Σ ω(p)/φ(d_p) over admissible p ≤ X.

`Main_lb(X) = Σ ω_lb(p)/φ(d_p)` where ω_lb = ω_true for completely factored
p and ω_lb = ω_trial + 1{rem > 1} otherwise (ω_trial counts trial prime
divisors q ≤ 10⁶ with q > p, q ∤ d_p; rem is 4^p − k after dividing out all
trial prime powers). Termwise ω_lb ≤ ω_true, so **Main_lb(X) ≤ Main(X)
rigorously**: the +1 is a prime factor of rem exceeding 10⁶ ≥ p, hence
counted by ω_true but invisible to trial division.

## Method: what was reused, what is new

Reused verbatim from Phase 16: admissible-set computation with a_p
verification; DLP sieve (ord_q(4) and 4^a ≡ k (mod q) per odd prime
q ≤ 10⁶, direct enumeration for ord ≤ 4096, shared BSGS otherwise;
q | 4^p − k ⟺ p ≡ a (mod ord_q(4)) swept as arithmetic progressions);
hit re-verification by powmod; direct-powmod cross-check of the sieve
(117 admissible pairs with p ≤ 500, **0 mismatches**); for p ≤ 10⁴ the
exact Phase 16 path (form 4^p − k, divide out trial primes, bounded
Pollard-Brent with budgets 40000/20000/8000 steps and fixed-base
Miller-Rabin when rem ≤ 4096 bits); same rng seed 20261208 consumed in
the same k-major order in the exact segment, so complete factorizations
reproduce Phase 16 exactly.

New (efficiency/time-boxing only):

1. **DLP precompute once, then sweep.** Solutions for all q ≤ 10⁶ are
   computed once (61708 primes q admit a solution for at least one k)
   and swept over the full admissible set. This replaced Phase 16's
   fused sieve; per-hit verification and the cross-check above confirm
   identical hit sets.
2. **Large-p valuation path (p > 10⁴).** Instead of forming the
   (2p)-bit integer 4^p − k (up to 2·10⁶ bits), the exact trial part
   T = 2^{v₂(k)} · Π q^{v_q(4^p−k)} is built from exact q-adic
   valuations (successive `pow(4, p, q^{e+1})` tests, capped at 64;
   v₂(4^p−k) = v₂(k) exactly because 2p > v₂(k) and the remaining factor
   is odd). T divides 4^p − k by construction, and
   bit_length(T) < bit_length(4^p − k) proves T < 4^p − k, i.e.
   rem = (4^p − k)/T > 1 — the same rigorous +1 as exact division.
   If bit lengths are not separated or a valuation hits the cap, the
   pair falls back to the Phase 16 exact path (0 fallbacks occurred).
   The path never claims completeness and never counts a prime
   factor > 10⁶; it also records the rigorous bound
   rem_bits ≥ bit_length(4^p−k) − bit_length(T).
3. **Deterministic sample verification.** Every 997th large pair per k
   (99 checks total, **0 failures**) was re-verified by full exact
   division, checking T·rem = 4^p − k and the rem > 1 decision.
4. **Checkpoint-segment time-boxing.** Segments end at
   10³, 10⁴, 5·10⁴, 10⁵, 2·10⁵, 5·10⁵, 10⁶. Before each large segment
   the script projects its duration (measured per-pair rate ×2 safety)
   and, if projection + reserve exceeds the budget, stops at the
   previous checkpoint, still writing valid JSON with
   `xmax_achieved`. This path was exercised in a separate test run
   (30 s budget): it stopped cleanly at X = 1000 with valid JSON,
   `stopped_early=true`, exit 0.

Cross-validation against Phase 16: a separate Phase 17 run with
`--xmax 200000` reproduced **every** Phase 16 checkpoint value and
**all 22463 per-pair records** (ω_lb, ω_trial, completeness) exactly
(max float difference 0.0). In the final 10⁶ run,
`large_valuation_total = 96478`, fallbacks = 0, and the minimum
rem-bits lower bound over large pairs is 19966 — far above the
4096-bit Pollard limit, so every large pair is incomplete under the
Phase 16 protocol as well, and the ω_lb classification agrees.

## Checkpoint tables

`complete` = fully factored within the bounded protocol (only small p;
see ω=0 discussion). `ω_lb=0` counts admissible p ≤ X with ω_lb(p) = 0
(an upper bound on the true ω=0 count).

### k = 18

| X | adm | complete | S(X) | Main_lb(X) | ω_lb=0 | ω=0 (complete) |
|---|---|---|---|---|---|---|
| 1000 | 35 | 7 | 1.026966 | 1.690320 | 0 | 0 |
| 10000 | 242 | 7 | 1.276639 | 2.072376 | 0 | 0 |
| 50000 | 1009 | 7 | 1.424413 | 2.266590 | 0 | 0 |
| 100000 | 1883 | 7 | 1.487564 | 2.345333 | 0 | 0 |
| 200000 | 3532 | 7 | 1.544062 | 2.410017 | 0 | 0 |
| 500000 | 8103 | 7 | 1.613187 | 2.484609 | 0 | 0 |
| 1000000 | 15296 | 7 | 1.661870 | 2.534295 | 0 | 0 |

### k = 36

| X | adm | complete | S(X) | Main_lb(X) | ω_lb=0 | ω=0 (complete) |
|---|---|---|---|---|---|---|
| 1000 | 70 | 6 | 1.945382 | 5.064409 | 0 | 0 |
| 10000 | 495 | 6 | 2.469987 | 6.097235 | 0 | 0 |
| 50000 | 2041 | 6 | 2.772697 | 6.583165 | 0 | 0 |
| 100000 | 3819 | 6 | 2.896265 | 6.754160 | 0 | 0 |
| 200000 | 7190 | 6 | 3.012804 | 6.911121 | 0 | 0 |
| 500000 | 16558 | 6 | 3.156431 | 7.081428 | 0 | 0 |
| 1000000 | 31267 | 6 | 3.258198 | 7.188627 | 0 | 0 |

### k = 10

| X | adm | complete | S(X) | Main_lb(X) | ω_lb=0 | ω=0 (complete) |
|---|---|---|---|---|---|---|
| 1000 | 39 | 5 | 1.957436 | 1.986128 | 1 | 1 |
| 10000 | 290 | 5 | 2.247229 | 2.419764 | 1 | 1 |
| 50000 | 1124 | 5 | 2.403849 | 2.626079 | 1 | 1 |
| 100000 | 2086 | 5 | 2.463415 | 2.698672 | 1 | 1 |
| 200000 | 3903 | 5 | 2.536729 | 2.783267 | 1 | 1 |
| 500000 | 9064 | 5 | 2.608550 | 2.861159 | 1 | 1 |
| 1000000 | 17139 | 5 | 2.657895 | 2.911634 | 1 | 1 |

### k = −30

| X | adm | complete | S(X) | Main_lb(X) | ω_lb=0 | ω=0 (complete) |
|---|---|---|---|---|---|---|
| 1000 | 39 | 6 | 1.449960 | 2.639118 | 0 | 0 |
| 10000 | 260 | 6 | 1.680138 | 3.015598 | 0 | 0 |
| 50000 | 1079 | 6 | 1.847548 | 3.227382 | 0 | 0 |
| 100000 | 2063 | 6 | 1.914820 | 3.308474 | 0 | 0 |
| 200000 | 3816 | 6 | 1.969440 | 3.370757 | 0 | 0 |
| 500000 | 8837 | 6 | 2.039189 | 3.447420 | 0 | 0 |
| 1000000 | 16887 | 6 | 2.090446 | 3.499944 | 0 | 0 |

### k = −6

| X | adm | complete | S(X) | Main_lb(X) | ω_lb=0 | ω=0 (complete) |
|---|---|---|---|---|---|---|
| 1000 | 39 | 8 | 1.711723 | 2.473216 | 0 | 0 |
| 10000 | 276 | 8 | 1.974632 | 2.918032 | 0 | 0 |
| 50000 | 1142 | 8 | 2.123817 | 3.115034 | 0 | 0 |
| 100000 | 2129 | 8 | 2.182144 | 3.187673 | 0 | 0 |
| 200000 | 4022 | 8 | 2.242004 | 3.256692 | 0 | 0 |
| 500000 | 9262 | 8 | 2.313149 | 3.333386 | 0 | 0 |
| 1000000 | 17452 | 8 | 2.363824 | 3.385182 | 0 | 0 |

## Fits against log log X

Least-squares fits over the 7 checkpoints X ≥ 1000 (log log X ranges
1.93 → 2.63), with the X ≥ 10000 subset (6 points) as sensitivity:

| k | series | slope (X≥10³) | R² | slope (X≥10⁴) | R² |
|---|---|---|---|---|---|
| 18 | S | 0.919 | 0.9993 | 0.954 | 0.9998 |
| 18 | Main_lb | 1.225 | 0.9975 | 1.146 | 0.9977 |
| 36 | S | 1.895 | 0.9996 | 1.949 | 0.9998 |
| 36 | Main_lb | 3.078 | 0.9923 | 2.704 | 0.9954 |
| 10 | S | 1.012 | 0.9996 | 1.024 | 0.9988 |
| 10 | Main_lb | 1.340 | 0.9963 | 1.226 | 0.9980 |
| −30 | S | 0.935 | 0.9969 | 1.010 | 0.9994 |
| −30 | Main_lb | 1.254 | 0.9979 | 1.195 | 0.9960 |
| −6 | S | 0.940 | 0.9996 | 0.962 | 0.9996 |
| −6 | Main_lb | 1.312 | 0.9934 | 1.156 | 0.9986 |

Segment slopes on the last interval 5·10⁵ → 10⁶ (per unit log log X):
S-slopes 0.95 (k=18), 1.98 (36), 0.96 (10), 1.00 (−30), 0.98 (−6);
Main_lb-slopes 0.97, 2.08, 0.98, 1.02, 1.01 respectively — in line with
the overall fits (S) and slightly below them at the top end (Main_lb
increments from 2·10⁵ → 10⁶ are +0.124, +0.278, +0.128, +0.129, +0.128
per k in the order 18, 36, 10, −30, −6). Both series increase strictly
at every checkpoint for every k.

## Assessment

- **Growth persists.** S and Main_lb increase at every checkpoint
  through 10⁶ for all five k; the log-log fits remain excellent
  (R² ≥ 0.992) and the 5·10⁵ → 10⁶ segment slopes show no decay toward
  zero. Phase 16's log-log-like growth is confirmed on a 5× longer
  range, with slopes close to Phase 16's (e.g. S-slopes ≈ 0.92, 1.89,
  1.00, 0.95, 0.92 there vs 0.92, 1.89, 1.01, 0.94, 0.94 here; point
  sets differ slightly). The mild softening of Main_lb slopes when
  restricting to X ≥ 10⁴ reflects a steeper earliest segment, not
  saturation at large X.
- **ω = 0 is essentially absent.** Among the 32 complete factorizations
  (all at p ≤ 827; complete (p, ω): k=18: (7,1),(23,2),(47,3),(71,1),
  (103,4),(137,4),(479,2); k=36: (11,3),(13,2),(19,2),(23,2),(47,4),
  (61,5); k=10: (3,0),(13,2),(197,1),(199,2),(677,2); k=−30: (11,3),
  (17,1),(23,2),(47,3),(79,3),(419,2); k=−6: (5,1),(11,2),(59,3),
  (79,2),(103,2),(107,4),(467,3),(827,3)), exactly **one** has ω = 0:
  k = 10, p = 3 — the same single exception as Phase 16, now extended
  to 10⁶. Stronger: ω_lb(p) ≥ 1 for every other admissible p ≤ 10⁶
  (all five k), hence **ω(p) ≥ 1 rigorously for all admissible
  p ≤ 10⁶ except (k=10, p=3)**.
- **Caveats.** (i) Complete factorizations inherit the Phase 16
  Miller-Rabin convention (fixed bases; deterministic only below the
  stated bounds) for prime cofactors above them — this affects only
  the 32 small complete pairs, not the large-pair lower bounds.
  (ii) Main_lb ≤ Main is rigorous at each computed X, but divergence
  of Main itself is supported numerically, not proved. (iii) Fits rest
  on 7 points spanning log log X ∈ [1.93, 2.63]; slopes are indicative.

## Files

- `research/phase17/computational/phase17_hd_divergence2.py` — script
  (standard library only; seed 20261208; CLI: `--xmax`,
  `--exact-p-max`, `--time-budget-seconds`, `--reserve-seconds`).
- `research/phase17/computational/phase17_hd_divergence2.json` —
  full results: per-k checkpoints, fits (X≥10³ and X≥10⁴), per-pair
  records to X = 10⁶, method counts, sample-check and cross-check
  audit data, `run_info` with achieved Xmax and segment timings.
- This report.
