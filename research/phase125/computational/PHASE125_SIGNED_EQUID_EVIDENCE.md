# Phase 125 — Computational evidence for SignedEquidHypFour at k=6,10

**Honest labelling:** everything below is computational **evidence** at a
bounded range. It is **never proof**. There is no theorem here about
`SignedEquidHypFour` (open), `HTADFour`, PIT, abc, or Erdős 479.

## Question

`SignedEquidHypFour k` (Phase22SignedEquid.lean:36-37) asserts
∃X₀ ∀X≥X₀: (1/2)·mainFour k X ≤ nuSumFour k X. Does exact computation of
the finite sums at k=6,10 over a feasible range support or refute it?

## Definitions mirrored (Lean → Python)

Read from ProofGen/Erdos479/Phase15HDBridge.lean:39-95 and
Phase9PrimePairConstruction.lean:40-41, implemented exactly:

- admissible p: prime, 2<p, p∤k, ord_p(k)=ord_p(4) (`admFourBool`,
  `admissibleFourPrimes`)
- d_p = ord_p(4) (`ordFour`); a_p = discrete log of k base 4 mod p in
  [0,d_p) with gcd(a_p,d_p)=1 checked (`discLogFour`)
- ω_p = #{prime q | 4^p−k : q>p, q∤d_p} (`bigPrimeDivsFour` card)
- ν_p = #{q in that set : q ≡ a_p (mod d_p)} (`nuFour`)
- main_p = ω_p/φ(d_p) (`mainTermFour`); sums over adm p≤X
  (`mainFour`, `nuSumFour`)
- admissible machinery (orders/BSGS/totient) follows
  research/phase22/computational/phase22_nusum.py; adm counts reproduced
  (k=6: 61 primes ≤2000; k=10: 72; ≤800: 32 and 31 respectively; 0 failures).

Phases 21/22 computed *truncated* counts (prime divisors q≤Q only). This
script factors 4^p−k **exactly** where feasible — the first exact
(rather than truncated) evaluation of νSum/main at these k.

## Method and bounds

Script: `signed_equid_evidence.py` (stdlib + sympy ECM in subprocesses).
Run: `python -u research/phase125/computational/signed_equid_evidence.py --xmax-p 800 --per-k-budget 235 --ecm-r1-slice 12 --ecm-r2-slice 30`
Exit code **0**, runtime **478.8s**, internal inconsistencies **0**.
Self-tests at startup: Jacobian scalar multiplication vs affine
arithmetic over GF(p) 40/40 seeded cases; seeded semiprime factoring PASS.
Every included factorization re-verified in the parent (product =
4^p−k, each factor divides it and passes Miller–Rabin: deterministic
first-12-prime bases <2⁶⁴, strong probable prime to 20 bases above).
Independent cross-check: sympy `factorint` agrees with all included
records for p≤71 (both k, incl. k=10,p=67 found via ECM).

Factoring per (k,p): trial division by primes ≤100000; residual
Miller–Rabin; Pollard p−1 (B≤10000); Pollard–Brent (1s slice); hard
residuals → sympy Lenstra ECM stages 1+2 in a spawned subprocess
(escalating (B1,B2,curves) = (11000,110000,25), (50000,10⁶,25),
(250000,5·10⁶,15)), killed at a 12s slice (round 1); per-k wall budget
235s. (A discarded first version — stage-1-only ECM, Brent-heavy
slices, X≤2000 — factored only 11/61 and 6/72 primes and was replaced;
see JSON `run_info.note_v1_discarded`.)

**Exclusion rule (per task):** if 4^p−k is not completely factored
within budget, p is excluded from *both* νSum and main. No guessed
factors. All checkpoint sums below are **restricted sums** over the
included subset; they differ from the true Lean sums by exactly the
excluded primes' (unknown) contributions. Exclusion is not random:
hard residuals (composite with two large prime factors) are exactly
the unfactorable ones, so restricted main *underestimates* true main
and the restricted ratio is **not a bound in either direction**.

## How far we credibly got

| k | adm p≤800 | included | excluded | largest included p | methods |
|---|---|---|---|---|---|
| 6 | 32 | 11 | 21 | 577 | quick 8, ECM r1 3 |
| 10 | 31 | 11 | 20 | 677 | quick 7, ECM r1 4 |

Excluded k=6: 211,263,293,307,317,383,431,479,499,503,509,523,547,599,
619,643,647,719,743,773,787.
Excluded k=10: 163,227,293,311,359,373,443,467,479,523,557,563,587,599,
641,643,653,719,769,787.
Round 2 (30s slices) received no budget: round 1 consumed each per-k
budget. Completeness is 100% only for k=6 at X≤200 (8/8) and k=10 at
X≤100 (5/5); by X=800 only ~1/3 of admissible primes are included, and
the restricted sums essentially freeze after X≈600 (no new included
primes), so ratios beyond that carry no new information.

Included primes (p, d_p, a_p, φ(d_p), ω_p, ν_p, main_p) — k=6:
(19,9,7,6,2,0,.333) (23,11,10,10,3,0,.300) (29,14,3,6,3,0,.500)
(47,23,10,22,3,0,.136) (53,26,9,12,4,0,.333) (67,33,20,20,3,0,.150)
(71,35,26,24,4,0,.167) (167,83,66,82,4,0,.049) (269,134,55,66,5,0,.076)
(359,179,35,178,2,0,.011) (577,72,53,24,3,0,.125).
k=10: (3,1,0,1,0,0,0) (13,6,5,2,2,1,1.000) (67,33,8,20,4,0,.200)
(71,35,32,24,4,0,.167) (83,41,14,40,3,0,.075) (107,53,24,52,3,0,.058)
(191,95,68,72,4,0,.056) (197,98,45,42,1,0,.024) (199,99,74,60,2,0,.033)
(347,173,139,172,5,0,.029) (677,338,233,156,2,0,.013).
Note: exactly **one hit in total** across all 22 included primes
(k=10, p=13). Most main_p are ≪1 because φ(d_p) is usually large, so
the expected hit count under equidistribution over this included set
is just main_R ≈ 2.18 (k=6) / 1.65 (k=10) — zero/one hits is not
statistically damning (rough Poisson heuristic only).

Deviation statistics (included primes): k=6 max|ν_p−main_p| = 0.5,
mean 0.198, Σ|dev| = 2.18 (= main_R, since νSum_R=0); k=10 max 0.2,
mean 0.059, Σ|dev| = 0.94 vs main_R 1.65.

## Ratio table (restricted sums)

k=6 — νSum_R = 0 at every checkpoint:

| X | adm | incl | excl | νSum_R | main_R | ratio | ≥1/2? | νSum_R−main_R |
|---|---|---|---|---|---|---|---|---|
| 50 | 4 | 4 | 0 | 0 | 1.270 | 0.000 | no | −1.270 |
| 100 | 7 | 7 | 0 | 0 | 1.920 | 0.000 | no | −1.920 |
| 200 | 8 | 8 | 0 | 0 | 1.969 | 0.000 | no | −1.969 |
| 300 | 12 | 9 | 3 | 0 | 2.044 | 0.000 | no | −2.044 |
| 800 | 32 | 11 | 21 | 0 | 2.181 | 0.000 | no | −2.181 |

k=10 — νSum_R = 1 (the single p=13 hit) at every checkpoint ≥50:

| X | adm | incl | excl | νSum_R | main_R | ratio | ≥1/2? | νSum_R−main_R |
|---|---|---|---|---|---|---|---|---|
| 50 | 2 | 2 | 0 | 1 | 1.000 | 1.000 | yes | 0.000 |
| 100 | 5 | 5 | 0 | 1 | 1.442 | 0.694 | yes | −0.442 |
| 200 | 10 | 9 | 1 | 1 | 1.612 | 0.620 | yes | −0.612 |
| 400 | 16 | 10 | 6 | 1 | 1.641 | 0.609 | yes | −0.641 |
| 800 | 31 | 11 | 20 | 1 | 1.654 | 0.605 | yes | −0.654 |

|νSum_R−main_R|/main_R: k=6 identically 1.000; k=10 0.306–0.395 and
essentially flat after X=200 — but this is an artefact of the frozen
restricted sets (no new primes enter), **not** evidence about the
o(main) (HTAD) behaviour of the true sums, whose main terms are
dominated by the 20–21 excluded primes at X=800.

## Verdict (honest)

**INCONCLUSIVE for SignedEquidHypFour at both k, with opposite-leaning
restricted data.** Specifically:

- k=10: restricted ratio ≥ 1/2 (indeed ≥0.60) at every checkpoint, and
  the *complete* prefix X≤100 (5/5 primes factored, ratio 0.694)
  satisfies the signed inequality. Weakly *supportive*, but 20/31
  primes ≤800 are excluded; their hits/main terms are unknown and
  could move the true ratio either way. Not a bound, not a proof.
- k=6: restricted ratio is 0.000 at every checkpoint, including the
  *complete* prefixes X≤200 (8/8 primes factored, νSum=0 vs
  main=1.97). This is a warning sign at small X, but it does **not**
  refute SignedEquidHypFour: the hypothesis is eventual (some X₀,
  possibly ≫200), the complete prefix has only 8 primes with expected
  hits ≈1.97 under the equidistribution heuristic (zero hits is
  heuristically unremarkable, ~e⁻²≈14% under a Poisson model), and
  21/32 primes ≤800 are unfactored. It also does not support it.
- HTAD (|νSum−main| = o(main)): **no evidence either way** — main_R
  barely grows (≤2.2) because most primes are excluded; the true
  main₄(k,800) is unknown to us.
- What this run *does* establish (VERIFIED FACT, recomputed + parent
  re-verification + sympy cross-check at p≤71): the exact
  ω_p, ν_p, main_p values listed above for the 22 included primes,
  the admissible sets ≤800, and that complete exact factoring of
  4^p−k in pure Python (even with sympy ECM stage 1+2) credibly
  reaches only ~1/3 of admissible primes ≤800 within ~8 minutes —
  a concrete feasibility ceiling for exact (non-truncated) census
  approaches at k=6,10. Beyond X≈200–300, truncated/lower-bound
  methods (Phases 17/21/22) remain the only scalable evidence route.

## Files

- `signed_equid_evidence.py` — runnable script (this exact run:
  `python -u research/phase125/computational/signed_equid_evidence.py --xmax-p 800 --per-k-budget 235 --ecm-r1-slice 12 --ecm-r2-slice 30`, exit 0, 478.8s; requires sympy for the ECM subprocess path, with an in-process Jacobian-ECM fallback)
- `signed_equid_evidence.json` (45 KB) — full per-prime records, checkpoint tables
- `signed_equid_evidence.txt` — human summary (same run)
- this report
