# Phase 27 — Bilinear First-Moment Hypothesis + k=6 Census: Final Report

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 27
formalized an explicit bilinear (large-sieve-strength) first-moment
hypothesis over admLe primes and derived HT-AD from it in Lean —
honestly labeled stronger-than-HT-AD and heuristically doubtful — and
exhausted the k=6 seed box at exactly one (already-known) seed.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase27BM.lean`, 9 theorems)

1. `bmSumFour/Two`: bilinear double sums with coefficient system β.
2. `BMHypFour/Two`: uniform bounded-β first-moment hypothesis.
3. `bmSum*_one_per_prime`, `bmSum*_one`: β≡1 specialization identities.
4. `HTAD*_of_BMHyp*`: derivation by specialization.
5. Complete BM chains both tracks.
6. `mem_A_6_6611474` (alias of Phase 9 `even_six_anchored_witness`).

Audit total: **544 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S1 k=6 census:** exactly **1** certified seed in complete box
  (6611474=2·211·15667, already Phase 9 formalized; recertified with
  12M-test brute sub-box + independent direct-order recount, 0 mismatches).
  No prime/self-log-prime seeds (Fermat forcing). Density 5.7·10⁻⁵.
  Seed scarcity is universal: −3:6, 36:2, 27:1, 6:1 (boxes p≤10⁶,q≤10⁷).
- **S2 BM design:** uniform-over-β truth doubtful (per-q adversarial
  alignment ≫ Main heuristically); restricted classes assessed;
  recommended statement adopted by lead with honest labeling.
- **S3 BM red team:** specialization algebra [CONFIRMED] (scratch-compiled
  both indicator forms); uniform-β BMHyp [HEURISTIC-FALSE] (envelope
  A(X)≍Θ(Main), ratio→~2; truncated A_Q/Main_Q≈1.4–1.9); restricted
  periodic class β(q)=f(q mod M) recommended (contains β≡1, plausibly
  true modulo gcd-bias B_r) — adopted as Phase 28 BMRespHyp.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8332 jobs)`.
- Axiom audit: **exit 0**, **544** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase27_verify_suite.py`: **exit 0**, `PASS` (15 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD/AvgChar/MVHyp;
  BMHyp (stronger, doubtful); eventual ω₂ (general k); seed iteration.

## 6. Honest assessment

The large-sieve-strength layer is now explicit: BMHyp (uniform phases)
⟹ HT-AD by specialization, but uniformity over β is exactly where the
analogy breaks — adversarial phases per q make BMHyp heuristically
false while HT-AD (β≡1) remains the plausible-but-open statement.
Formalization has reached the point where every remaining input is a
named analytic conjecture and every weaker variant is refuted. Further
phases should consolidate (survey of refuted routes) rather than add
equivalent reformulations.

## 7. Recommendation

Next: commit Phase 27 (+S2/S3 follow-up); then consolidate into a
survey/boundary map document (all refuted routes with formalized
obstructions), or attack a genuinely new supply mechanism outside the
HD′ analytic framework.
