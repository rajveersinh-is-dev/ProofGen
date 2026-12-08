# Phase 33 — Adjoin-Iteration Mechanism: Formalized, Computationally Refuted at Step 1

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 33
formalized the outside-HD′ adjoin-iteration mechanism completely
(seed + adjoinability ⟹ infinitude, both forms, in Lean), then showed
computationally that **no known seed can take even its first adjoin
step** — and audited the short-interval character-sum attack to a
blocked verdict (effective-Chebotarev uniformity).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase33Adjoin.lean`, 5 theorems)

1. `AdjoinableHyp` / `AdjoinableAboveHyp` definitions (outside HD′).
2. `exists_gt_mem_A_of_adjoinableHyp/AboveHyp`: iteration steps via
   `adjoin_prime_of_dvd`.
3. `solutionSet_infinite_of_adjoinableHyp`: seed + global adjoinability
   ⟹ `(solutionSet k).Infinite` (k≠1 needed for solutionSet_eq_A).
4. `solutionSet_infinite_of_adjoinableAboveHyp`: eventual form.
5. `solutionSet_infinite_27_of_adjoinableAboveHyp`: k=27 corollary (seed 5).

Audit total: **598 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S1 chain hunt:** 12/12 seeds verified in A(k); **every chain length 0**
  at attempted step 1 (p≤10⁷): 49 prime divisors of 2^n−k found, 25 divide n,
  47 fail k^p≡k (mod n), only 2 pass congruence (both p=5=n, excluded).
  All p∤n divisors fail congruence. No admissible prime at any seed.
- **S2 adjoinability theory:** exact criterion
  `k^p≡k (mod n) ⟺ ord_{oddPart n}(k) | p−1` (nested-order is strictly
  stronger; CRT formula brute-verified 50,000 triples). Obstructions split
  (S) support-closed vs (O) order-blocked (D_n huge: 7,287,800 at
  (27,174934013) — explains S1's universal failure). Global AdjoinableHyp
  **false** for 36,6,−3,27 (explicit witnesses); AboveHyp provable only
  for ±2^m Bang classes (already-solved k); for 36/6/−3/27 open beyond
  dead witnesses, heuristically false conditional on infinitude
  (E[#qualifying]≈ω(2^n−k)/φ(D_n)→0). **Audit flag applied:** the B=5
  k=27 corollary premise was false (n=5 dead) — repaired to seed
  174934013 with B=174934013, premise now open (not known false).
- **S3 interval red team:** [BLOCKED by effective-Chebotarev uniformity]
  per-(d,q) fibres expected ≪1; exact-order sectors finite per (d,a);
  GRH error/main→∞ ∀θ>0; INT-CHEB = HT-AD restated. Lean bookkeeping
  scratch-confirmed.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8344 jobs)`.
- Axiom audit: **exit 0**, **598** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase33_verify_suite.py`: **exit 0**, `PASS` (13 records; seed-5
  no-adjoins spot-check independently re-verified).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; adjoinability at any seed (refuted in searched
  range at step 1); abc; reciprocal divergence; HT-AD and equivalents;
  eventual ω₂ (general k); any supply mechanism.

## 6. Honest assessment

Adjoin iteration was the cleanest outside-HD′ idea: one seed plus a
purely existential prime-divisor condition (no analysis) would give
infinitude. It is now formalized — and its first step is computationally
impossible from every known seed, because k^p≡k (mod n) fails for every
prime divisor p∤n of 2^n−k in range. The congruence is the obstruction,
not the existence of prime divisors. Together with Phase 29's pools/
self-log results, outside-HD′ mechanisms show no viable route at
searched targets; the remaining frontier is exactly the three named
analytic inputs of the HD′ chain.

## 7. Recommendation

Next: commit Phase 33 (+S2 follow-up); then consolidate — update the
boundary map with Phase 33 obstructions (adjoin dead at step 1) as the
durable summary, rather than further mechanism hunts in exhausted boxes.
