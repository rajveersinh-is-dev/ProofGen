# Phase 130 — Computational evidence for SignedEquidHypFour at k=6,10,18

**Honest labelling:** everything below is computational **evidence** at a
bounded range. It is **never proof**. There is no theorem here about
`SignedEquidHypFour` (open), `HTADFour`, PIT, abc, or Erdős 479.
Labels: **VERIFIED FACT** = recomputed in this run (script saved) and, for
the JSON, independently rechecked by `phase130_verify_suite.py`;
**HEURISTIC** = statistical modelling only; **REFUTED** = a route tried and
shown not to work within the stated bounds.

## Question

Push the Phase 125 exact-factoring numerics (INCONCLUSIVE at k=6,10:
completeness 11/32 and 11/31 at X≤800, ~8 min sequential) to a
verdict-quality range under Gate G130 (below), prioritising a
100%-factored prefix over sparse large X. Target p≤3000–5000 for k=6,10;
k=18 if time permits after 6,10 (it ran, mostly quick-pass only — see below).

## Definitions mirrored (identical to Phase 125)

From ProofGen/Erdos479/Phase15HDBridge.lean:39-95 and
Phase9PrimePairConstruction.lean:40-41 (code copied from
`research/phase125/computational/signed_equid_evidence.py`):

- admissible p: prime, 2<p, p∤k, ord_p(k)=ord_p(4) (`admFourBool`)
- d_p = ord_p(4); a_p = discrete log of k base 4 mod p, gcd(a_p,d_p)=1 checked
- ω_p = #{prime q | 4^p−k : q>p, q∤d_p}; ν_p = #{q in set : q ≡ a_p (mod d_p)}
- main_p = ω_p/φ(d_p) (exact `Fraction`); sums over adm p≤X

## Method and bounds

Script: `signed_equid130.py` (stdlib + sympy ECM in a spawned subprocess
pool; gmpy2 2.3.2 used for powmod when importable — installed for this run
via `python -m pip install gmpy2`; script falls back to CPython `pow`).

Run command (all defaults):
`python -u research/phase130/computational/signed_equid130.py`
(k=6,10,18; XMAX_P=5000; trial_limit=10^6; PM1 B=200000; total wall budget
1200s; 11 spawn workers on 12 CPUs).
Exit code **0**, runtime **1169.2s** (19.5 min ≤ 25 min cap),
inconsistencies **0**. Phase times: quick 97.9s, ECM-A 631.5s, ECM-B 327.6s,
ECM-C 111.0s. Self-tests PASS (seeded semiprimes via quick core and ECM chunk;
a smoke run at k=6, p≤300 beforehand exposed and fixed a cross-check scoping
bug for xmax<800 — the main run is unaffected).

- **Cross-check vs Phase 125 (VERIFIED FACT):** adm sets ≤800 match exactly;
  all **22** Phase-125-included primes (k=6,10) reproduced exactly:
  d, a, φ, distinct factored set, big-prime set, hit-prime set, ω, ν, main_p
  (0 mismatches). Phase-125 included factorizations were adopted and
  independently re-verified; Phase-125 excluded residuals were adopted
  (product-checked) as starting cofactors and trial-divided further to 10^6.
- Quick pass per (k,p) (pool): trial division ≤10^6; Miller–Rabin residual
  (gmpy2 powmod); Pollard p−1, prime-power `pow(a,pe,m)`, pe≤200000;
  Pollard–Brent 0.3s slice. Result: 29 included (22 Phase-125-adopted +
  7 new k=18), 406 hard.
- Hard cofactors: sympy Lenstra ECM stages 1+2 (`_ecm_one_factor`, one
  factor per chunk — partial progress kept) in spawned subprocesses;
  levels (B1,B2) = (11000,110000), (50000,10^6), (250000,5·10^6), (10^6,10^7);
  curves/chunk by bit-length (40/25/12/4 at ≤800 bits, fewer above).
  Breadth-first by p ascending. Phases: A k=6,10 p≤1000 (→55% budget),
  B k=6,10 p≤3000 (→80%), C k=18 p≤3000 + k=6,10 p≤5000 (→93%).
  Totals: 216 ECM chunks, ≈5458 CPU-s recorded per-record ECM time
  (k=6: 104 chunks/2615s; k=10: 101/2775s; k=18: 11/68s — phase C deadlines
  were consumed mostly by small-p k=6,10 cofactors, so k=18 ECM coverage is thin).
- **Exclusion rule:** incomplete ⇒ excluded from BOTH sums, listed. No guesses.
- **Parent verification (every included record, VERIFIED FACT):** product
  with multiplicity = 4^p−k exactly; each factor divides 4^p−k and is
  prime-certified (MR first-20-prime bases + sympy `isprime`/Baillie–PSW).
  29/29 included records passed before inclusion.
- **Independent verification:** `phase130_verify_suite.py` recomputed from
  the JSON alone (products, sympy.isprime, ω/ν/main fractions, checkpoint
  counts/sums/excluded lists, prefixes, gate re-application, Phase-125
  agreement): **0 problems**. JSON size 176,227 bytes (<1MB).
- Calibration (VERIFIED FACT): Phase-125 hard residual k=6 p=211 (408 bits)
  survived sympy ECM B1=250000×15 curves (28.7s) and B1=10^6×5 (47.7s).
  Post-run bounded triage (`phase130_pm1_triage.py`, Pollard p−1 to B=10^7,
  bases 2,3,5): k=6 p=211 no factor (48.4s), k=10 p=163 no factor (31.9s),
  k=18 p=167 proper prime factor 17776711 found instantly but quotient is a
  260-bit composite — prefix still blocked. This triage is **not** part of
  the main script run (its PM1_B=200000).

## Gate G130 (operationalised in code before the run)

- **SUPPORTIVE:** complete-prefix main ≥5 AND complete-prefix ratio ≥1/2
  AND restricted ratio ≥1/2 at every checkpoint X≥1000 (main>0).
- **HOSTILE:** ≥2 checkpoints with completeness ≥90% and restricted
  main ≥10, all ratios ≤0.1 and non-increasing.
- **INCONCLUSIVE:** otherwise (exact completeness/main stated).

Scale note (**VERIFIED FACT**): Σ_{adm p≤5000} 1/φ(d_p) = 1.132 (k=6),
2.164 (k=10), 1.193 (k=18). Main grows doubly-logarithmically; even at
100% completeness to 5000, main≈(avg ω≈3, **HEURISTIC**) ≈3.4 / 6.5 / 3.6
would be expected — HOSTILE's main≥10 is almost certainly unreachable at
X≤5000, and SUPPORTIVE's main≥5 needs a long *contiguous* complete prefix.

## Headline feasibility result (VERIFIED FACT within these bounds)

**ECM added zero new complete factorizations for k=6,10.** All 22 included
k=6,10 records are the Phase-125 set (re-verified); the stronger quick pass
(trial 10^6 vs Phase-125's 10^5, PM1 200000 vs 10000) also added none among
406 hard (k,p). ECM did split cofactors — known prime factors grew beyond
Phase-125 quick factors for 16 (k=6) + 14 (k=10) hard records ≤800 — but in
every case the remaining cofactor stayed composite (residuals have ≥3 prime
factors, or the found factor was composite with composite remainder).
Completeness at X=800 is therefore **unchanged** from Phase 125:
k=6 11/32 (34%), k=10 11/31 (35%), despite 11 workers × 19.5 min wall
(vs Phase 125's ~8 min sequential). First blockers: k=6 p=211, k=10 p=163,
k=18 p=167 — all resist ECM up to B1=10^6 (few curves) and PM1 to B=10^7.
**REFUTED (within bounds):** pure-Python/sympy ECM as a route to a
100%-factored prefix beyond X≈200 at k=6,10. Extending the prefix needs
C-class ECM (gmp-ecm/yafu/msieve) or QS/NFS-class factoring — outside this
task's "Python only" scope — or the truncated methods of Phases 17/21/22.

## Results per k (restricted sums; excluded omitted from BOTH sums)

Included primes (p: ω,ν) — k=6: 19:(2,0) 23:(3,0) 29:(3,0) 47:(3,0) 53:(4,0)
67:(3,0) 71:(4,0) 167:(4,0) 269:(5,0) 359:(2,0) 577:(3,0). Hits total **0**.
k=10: 3:(0,0) 13:(2,1) 67:(4,0) 71:(4,0) 83:(3,0) 107:(3,0) 191:(4,0)
197:(1,0) 199:(2,0) 347:(5,0) 677:(2,0). Hits total **1** (p=13).
k=18 (new): 7:(1,0) 23:(2,0) 47:(3,0) 71:(1,0) 103:(4,0) 137:(4,1) 479:(2,0).
Hits total **1** (p=137).

### k=6 — adm≤5000: 153, included 11 (7.2%), excluded 142

Complete prefix: 8 primes, max p=167, next excluded p=211;
νSum=0, main=53267/27060=**1.9685**, ratio **0**.
main_R(5000)=3500877/1605560=2.1805, νSum_R=0.

| X | adm | incl | compl | νSum_R | main_R | ratio |
|---|---|---|---|---|---|---|
| 200 | 8 | 8 | 1.000 | 0 | 1.9685 | 0.000 |
| 500 | 19 | 10 | 0.526 | 0 | 2.0555 | 0.000 |
| 800 | 32 | 11 | 0.344 | 0 | 2.1805 | 0.000 |
| 1000 | 39 | 11 | 0.282 | 0 | 2.1805 | 0.000 |
| 2000 | 61 | 11 | 0.180 | 0 | 2.1805 | 0.000 |
| 3000 | 96 | 11 | 0.115 | 0 | 2.1805 | 0.000 |
| 5000 | 153 | 11 | 0.072 | 0 | 2.1805 | 0.000 |

(Max main at ≥90%-completeness checkpoints: 1.9685 at X=200.)

### k=10 — adm≤5000: 150, included 11 (7.3%), excluded 139

Complete prefix: 6 primes, max p=107, next excluded p=163;
νSum=1, main=2339/1560=**1.4994**, ratio=1560/2339=**0.667**.
main_R(5000)=2329883/1408680=1.6539, νSum_R=1.

| X | adm | incl | compl | νSum_R | main_R | ratio |
|---|---|---|---|---|---|---|
| 100 | 5 | 5 | 1.000 | 1 | 1.4417 | 0.694 |
| 200 | 10 | 9 | 0.900 | 1 | 1.6121 | 0.620 |
| 500 | 19 | 10 | 0.526 | 1 | 1.6411 | 0.609 |
| 800 | 31 | 11 | 0.355 | 1 | 1.6539 | 0.605 |
| 1000 | 39 | 11 | 0.282 | 1 | 1.6539 | 0.605 |
| 2000 | 72 | 11 | 0.153 | 1 | 1.6539 | 0.605 |
| 3000 | 98 | 11 | 0.112 | 1 | 1.6539 | 0.605 |
| 5000 | 150 | 11 | 0.073 | 1 | 1.6539 | 0.605 |

(Max main at ≥90%-completeness checkpoints: 1.6121 at X=200.)

### k=18 — adm≤5000: 132, included 7 (5.3%), excluded 125

Complete prefix: 6 primes, max p=137, next excluded p=167;
νSum=1, main=827/660=**1.2530**, ratio=660/827=**0.798**.
main_R(5000)=99073/78540=1.2614, νSum_R=1.

| X | adm | incl | compl | νSum_R | main_R | ratio |
|---|---|---|---|---|---|---|
| 100 | 4 | 4 | 1.000 | 0 | 0.8780 | 0.000 |
| 200 | 8 | 6 | 0.750 | 1 | 1.2530 | 0.798 |
| 500 | 18 | 7 | 0.389 | 1 | 1.2614 | 0.793 |
| 800 | 26 | 7 | 0.269 | 1 | 1.2614 | 0.793 |
| 1000 | 35 | 7 | 0.200 | 1 | 1.2614 | 0.793 |
| 2000 | 60 | 7 | 0.117 | 1 | 1.2614 | 0.793 |
| 3000 | 83 | 7 | 0.084 | 1 | 1.2614 | 0.793 |
| 5000 | 132 | 7 | 0.053 | 1 | 1.2614 | 0.793 |

(Max main at ≥90%-completeness checkpoints: 0.8780 at X=100.
Note X=200 row is *not* 100% complete — p=167,191 excluded — so the
complete-prefix ratio 0.798 is the X≤137 value above.)

Full checkpoint tables (50…5000) are in `signed_equid130.txt`/JSON.

## Verdicts vs Gate G130

**INCONCLUSIVE for all three k** (gate_reasons in JSON):

- **k=6: INCONCLUSIVE, hostile-leaning restricted data.** Complete-prefix
  ratio 0 <1/2 and main 1.9685 <5 both fail SUPPORTIVE; HOSTILE fails
  (max main at ≥90% completeness is 1.9685 ≪10; large-X restricted ratios
  are at 7–28% completeness, hence not the true ratios and not a bound
  either way). Descriptively: 0 hits over the 11 included primes vs
  main_R=2.18 expected under equidistribution (**HEURISTIC**: Poisson
  P(0)≈e^−2.18≈11% — a warning sign at toy range, not a refutation;
  SignedEquidHypFour is eventual and 142/153 primes ≤5000 are unfactored).
- **k=10: INCONCLUSIVE, supportive-leaning.** Complete-prefix ratio
  0.667 ≥1/2 holds, but prefix main 1.4994 <5 (toy range) fails SUPPORTIVE;
  restricted ratio ≥1/2 at all checkpoints ≥50 is at ≤28% completeness
  beyond X=200 and main_R is frozen at 1.6539 (no included prime >677).
  HOSTILE fails on main (≤1.61 at ≥90% completeness ≪10) and ratio.
- **k=18: INCONCLUSIVE, supportive-leaning (weakest data).** Prefix ratio
  0.798 ≥1/2 but prefix main 1.2530 <5; only 7/132 factored and ECM phase C
  gave k=18 just 11 chunks. HOSTILE fails on main/ratio as above.

What this run *does* establish (**VERIFIED FACT**): the exact ω_p, ν_p,
main_p for the 29 included primes (parent-verified + independently
recomputed), the adm sets ≤5000 (153/150/132, 0 failures), exact
cross-check agreement with Phase 125 on all 22 shared included primes, and
the concrete feasibility ceiling: sympy-ECM-in-Python (216 chunks,
≈5458 CPU-s, plus trial-to-10^6/PM1) cannot extend the 100%-factored
prefix beyond p=167 (k=6), 107 (k=10), 137 (k=18) within ~20 min wall —
the first blockers' cofactors (285–408 bits) resist ECM to B1=10^6 and
PM1 to B=10^7. Gate thresholds main≥5 (prefix) / main≥10 (anywhere ≤5000)
are themselves unlikely to be reached by X=5000 even with complete
factoring (**HEURISTIC** from Σ1/φ and avg ω≈3), so a verdict-quality
exact-factoring test needs both stronger factoring machinery *and* a
range/argument where main is materially larger.

## Files

- `signed_equid130.py` — runnable script (exact run command above; exit 0,
  1169.2s; requires sympy for ECM chunks, gmpy2 optional)
- `signed_equid130.json` (176,227 bytes) — per-prime records (factored
  stored once, with multiplicity; big-prime sets recomputable from
  factored/p/d; excluded residuals as bit-length+sha256 — full digits
  reproducible by rerunning), checkpoints, prefixes, gate verdicts, run_info
- `signed_equid130.txt` — human summary (same run)
- `phase130_verify_suite.py` — independent JSON recomputation (0 problems)
- `phase130_pm1_triage.py` — bounded PM1 B=10^7 blocker triage (above)
- this report
