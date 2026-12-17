# Phase 37 — Sharp-Composite Census (base 4)

## Verdict

**NONE** — the weaker sharp (ord-Korselt) criterion yields **no** composite
supply in the box, and in fact **no sharp subset at all** (even before the
modulo condition). [COMPUTED truncated]

- Total sharp composite hits at the corner (X = 10⁶, QMAX = 10⁷), all k: **0**
- New supply p (sharp composite at a p with ν_p^prime = 0, same Q): **0**
- Sharp subsets of size ≥ 2 (without the mod condition), all k at QMAX: **0**
- Carmichael subsets of size ≥ 2 (Phase 36 comparison): **0**

## Criterion counted

For even k, admissible prime p (ord_p(4) = ord_p(k), p ∤ k), write
d_p = ord_p(4) and a_p ∈ [0, d_p) with 4^{a_p} ≡ k (mod p). A squarefree
M > 1 coprime to p with M | 4^p − k and M ≡ a_p (mod d_p) gives
2pM ∈ A(k) under the sharp condition ord_r(k) | M − 1 for every prime
r | M (ord_r(k) = order of k modulo r). Sharp is weaker than the Phase 36
Carmichael condition r − 1 | M − 1 (since ord_r(k) | r − 1), so sharp hits
are a superset of Carmichael hits. For prime M = q the sharp condition is
automatic (Fermat); those are the Phase 29 prime baseline hits ν_p counted
here as |S| = 1.

Per prime r | M the sharp condition is equivalent to
ord_r(k) | (M/r) − 1 (because r ≡ 1 mod ord_r(k)). Size-2 subsets are
*not* ruled out in principle — for S = {r, s} the conditions are
ord_r(k) | s − 1 and ord_s(k) | r − 1 — unlike Carmichael size 2, which
is impossible. The enumeration nevertheless found no sharp size-2 (or
size 3, 4, 5) subset in the box.

## Method and truncation

Script: `research/phase37/computational/phase37_sharp.py` (imports the
Phase 36 marking machinery verbatim from
`research/phase36/computational/phase36_comp.py`). Box: k ∈ {36, 18, 10, 6},
admissible p ≤ 10⁶ (checkpoints 10³, 10⁴, 5·10⁴, 10⁵, 2·10⁵, 5·10⁵, 10⁶),
marked prime divisors q ≤ Q at stages Q ∈ {10⁵, 10⁶, 10⁷}. Per admissible
p it forms B_Q(p) = {q : p < q ≤ Q, q | 4^p − k, q ∤ d_p} [COMPUTED truncated]
(the q ∤ d_p condition is vacuous: d_p ≤ p − 1 < q) and enumerates every
subset of size 2..5 (plus the size-1 prime baseline), checking
(i) ord_r(k) | M − 1 ∀r ∈ S, (ii) M ≡ a_p (mod d_p), (iii) M odd and
coprime to p (automatic since q > p > 2). Every counted hit at QMAX is
verified directly: pow(4, p, q) == k % q per factor, ord_q(k) recomputed
with a minimality check, sharp/mod divisibility, and
pow(2, 2pM, 2pM) == k % (2pM). (There were no composite hits to verify;
the verification code path runs over the empty hit list, and all 5 prime
baseline hits were verified in full — see below.)

**Truncation statement.** [COMPUTED truncated]: subsets using a prime
divisor q > Q are missing, and missing subsets can only *add* hits, so

    ν^sharp_Q ≤ ν^sharp(true)

for every p; the reported counts are lower bounds. In this box
max_p ω_p^{QMAX} = 5 (k = 36) and ≤ 4 otherwise, so the size≤5 enumeration
is exhaustive within Q (n_p_size_truncated = 0 everywhere); the only
omitted subsets are those using some q > QMAX. A zero count is therefore
a lower bound (0), not nonexistence.

## Results at the corner (X = 10⁶, QMAX = 10⁷) [COMPUTED truncated]

| k | adm. count | Σω_p^Q | Main_Q | ν_p^prime | ν^sharp,comp | by size 2/3/4/5 | sharp subsets ≥2 | Carmichael ≥2 | mod-only subsets ≥2 | subsets enumerated ≥2 |
|---|---|---|---|---|---|---|---|---|---|---|
| 36 | 31267 | 14922 | 5.206 | 2 | **0** | 0/0/0/0 | **0** | 0 | 4 | 4922 |
| 18 | 15296 | 3664 | 1.486 | 1 | **0** | 0/0/0/0 | **0** | 0 | 0 | 522 |
| 10 | 17139 | 4088 | 1.891 | 1 | **0** | 0/0/0/0 | **0** | 0 | 1 | 597 |
| 6 | 17584 | 4146 | 1.901 | 1 | **0** | 0/0/0/0 | **0** | 0 | 1 | 675 |

Totals over k: 6716 subsets of size ≥ 2 enumerated; 6 satisfy the mod
condition alone; **0 satisfy the sharp condition alone**, hence 0 satisfy
both. n_p with ν^sharp,comp > 0: 0 for every k; n_p new (ν^sharp,comp > 0
and ν_p^prime = 0): 0 for every k, at every (X, Q) grid cell.

Checkpoints: Σν^sharp,comp(X) at QMAX is 0 at X = 10³, 10⁴, 5·10⁴, 10⁵,
2·10⁵, 5·10⁵, 10⁶ for each k (full X × Q grid in
`phase37_sharp.json`). Staged diagonal (Q = min(10X, 10⁷)):

| k | X=10⁴, Q=10⁵ | X=10⁵, Q=10⁶ | X=10⁶, Q=10⁷ |
|---|---|---|---|
| 36 | 0 (adm 495, Σω=339) | 0 (adm 3819, Σω=2135) | 0 (adm 31267, Σω=14922) |
| 18 | 0 (adm 242, Σω=85) | 0 (adm 1883, Σω=564) | 0 (adm 15296, Σω=3664) |
| 10 | 0 (adm 290, Σω=95) | 0 (adm 2086, Σω=600) | 0 (adm 17139, Σω=4088) |
| 6 | 0 (adm 272, Σω=110) | 0 (adm 2174, Σω=629) | 0 (adm 17584, Σω=4146) |

Q-stage increments at X = 10⁶ are 0 for ν^sharp,comp at every stage
transition (10⁵→10⁶ and 10⁶→10⁷) for every k, even though Σω_p^Q grows
substantially (e.g. k = 36: 775 → 5354 → 14922).

## Comparison vs Phase 36 Carmichael and the φ-heuristic scale

- Phase 36 (r − 1 | M − 1): 0 composite hits, 0 Carmichael subsets, for
  every k. Phase 37 (ord_r(k) | M − 1): also 0 and 0. The weakening
  produced no additional sharp subset in the box — the bottleneck is the
  divisibility stage itself, upstream of the mod filter (which 6 subsets
  do pass).
- Requested heuristic scale Σ_p (2^{ω_p^Q} − 1 − ω_p^Q)/φ(d_p) at QMAX:
  k=36: 4.855, k=18: 0.545, k=10: 0.891, k=6: 1.230 (total 7.521). This
  scale would predict O(few) hits *if* the sharp condition were
  automatic; the refined scale Σ_p #{sharp subsets}/φ(d_p) and
  Σ_p #{sharp subsets}/d_p are both exactly 0 because the sharp-subset
  count itself is 0. (For reference Σ_p 2^{ω_p^Q}/φ(d_p): 13.319, 3.693,
  5.440, 4.745.)
- Why sharp is so restrictive here: ord_r(k) is typically a large divisor
  of r − 1 (ancillary diagnostic over primes r ≥ 100, r ≤ 5000: mean
  ord_r(k)/(r−1) ≈ 0.36 for k=36 and ≈ 0.60 for k=6), while the sharp
  condition needs ord_r(k) | (product of the *other* primes in S) − 1.
  For a pair {r, s} with r < s this in particular needs ord_s(k) | r − 1
  with r − 1 < s − 1, forcing ord_s(k)/(s−1) < 1 and exact divisibility —
  rare. In the small-box audit (X ≤ 20000, Q ≤ 10⁵, independent
  reimplementation) only 4 of 210 size-2 subsets satisfied even one of the
  two divisibilities.

## Prime baseline examples (verified, |S| = 1) [COMPUTED truncated]

No composite examples exist in the box. The complete prime baseline at
QMAX (identical to Phase 36) — every row verified:
pow(4,p,q) == k % q, ord minimality, sharp divisibility, mod condition,
and pow(2, 2pM, 2pM) == k % (2pM), all True:

| k | p | d_p | a_p | M = q | ord_q(k) | 2pM |
|---|---|---|---|---|---|---|
| 36 | 11 | 5 | 4 | 79 | 39 | 1738 |
| 36 | 47 | 23 | 20 | 227 | 113 | 21338 |
| 18 | 137 | 34 | 21 | 191 | 95 | 52334 |
| 10 | 13 | 6 | 5 | 641 | 32 | 16666 |
| 6 | 211 | 105 | 22 | 15667 | 7833 | 6611474 |

## Cross-validation

- **Phase 20** (`phase20_reciprocal_attack.json`): adm counts exact and
  S(X) within 1e-9 (observed max diff 0.0) at every checkpoint for
  k ∈ {36, 18, 10}; finals 31267 / 15296 / 17139 at 10⁶. k = 6 has no
  Phase 20 a=4 track; its count 17584 is covered by the brute-force
  small-p check and internal a_p verification.
- **Phase 36 JSON** (`phase36_comp.json`): 0 mismatches. Phase 36 stores
  no per-p B_Q(p) lists, so B_Q is validated through every exact
  aggregate stored there on the (X, Q) grid — adm, S, omega_sum_Q,
  Main_Q, nu_prime, Phase-36-rule enumerated subsets, Carmichael subset
  counts, and the 2^ω/φ and (2^ω−1−ω)/φ scales (float diffs 0.0) — plus
  the omega histogram at QMAX (exact for every k), the stored prime-hit
  (p, q) set (exact), and max omega per k.
- **Direct checks** (in the delivered run): all 220524 marking hits
  re-checked by pow(4, p, q) == k % q (0 mismatches); direct powmod
  enumeration for all admissible p ≤ 500, odd q ≤ 10⁶ agrees exactly
  with the marking sieve (93 pairs, 0 mismatches); brute-force
  admissibility by cycle iteration for p ≤ 2000 agrees for all k.
- **Independent audit of the sharp logic** (scratch check, not part of
  the delivered JSON): ord_r(k) by direct cycle iteration vs the library
  computation for all 2668 pairs (k, r ≤ 5000) — 0 mismatches; a fresh
  reimplementation of the subset enumeration with a separately coded
  order routine on the box X ≤ 20000, Q ≤ 10⁵ reproduced sharp = 0.

## Reproduction

```
python research/phase37/computational/phase37_sharp.py
```

Delivered run: exit code 0, 0 inconsistencies, runtime 231.9 s.
Output JSON: `research/phase37/computational/phase37_sharp.json`
(full X × Q grids, omega histograms, stage increments, prime-hit
verification flags, Phase 20 / Phase 36 comparison blocks, verdict).

## Interpretation

Within the box [COMPUTED truncated], weakening Carmichael (r − 1 | M − 1)
to sharp (ord_r(k) | M − 1) creates no new supply whatsoever: not one
subset of size 2..5 of any B_{10⁷}(p) (p ≤ 10⁶ admissible) satisfies the
sharp divisibilities, for any of k ∈ {36, 18, 10, 6}. Counts can only
grow with larger Q (subsets using q > Q) or larger subsets, so this is a
lower-bound statement, not nonexistence — but at matched truncation the
sharp criterion is exactly as empty as the Carmichael criterion here.
