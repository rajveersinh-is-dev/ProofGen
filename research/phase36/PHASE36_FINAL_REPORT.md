# Phase 36 — Composite Carmichael-Divisor Supply: Formalized Outside HD′

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 36
opened a genuinely different supply route — composite Korselt divisors
instead of prime hits — formalized it end-to-end in Lean, and left its
hypothesis (divisor-class equidistribution) as the named open input.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase36Comp.lean`, 2 theorems)

1. `mem_A_of_compHit`: composite hit M at admissible p ⟹ 2·p·M ∈ A k
   (even k), via Phase 13 `carmichael_divisor_mem_A`. Definition uses
   ℤ natAbs divisors (truncated ℕ subtraction would be incorrect).
2. `solutionSet_infinite_of_CompSupplyHypFour`: CompSupplyHyp ⟹ infinite.

Audit total: **619 declarations**, standard axioms only.

## 3. Programme results (3 subagents, pending at report time)

- **S1 census:** [COMPUTED truncated] ν^comp_Q ≡ 0 at every checkpoint
  (X≤10⁶, Q≤10⁷) for all four k: of 6,716 enumerated squarefree subsets
  (1,113 of size ≥3), **0 satisfy Carmichael** (6 satisfy mod condition
  alone vs ≈7.5 heuristic) — Korselt filter is binding, composite supply
  adds 0 new p beyond the 5 prime hits. ω_p^Q ≤ 5 throughout.
- **S2 theory:** verdict **composite supply ≙ HT-AD-strength**, not
  genuinely weaker via Paley–Zygmund. Correction: exact criterion is
  sharpness ⟺ ord-Korselt `ord_r(k)∣M−1` ∀r∣M (2-prime sharp allowed;
  Carmichael strictly stronger — our formalized filter is sufficient,
  not necessary). Heuristic Σν^comp ~ C_k·S(X) ~ loglog X (c=0),
  suppressed vs prime Main~log X. Probe (p≤500, complete factorisation):
  0 sharp-compound of 389 candidates; k=2 positive control sharp
  composites exist. Paley–Zygmund moments = sharp-divisor equidistribution
  + pair/AP uniformity = HT-AD-strength; even S(X)→∞ open in that form.
- **S3 red team:** [CONFIRMED sound] scratch replica + in-place compile
  exit 0, standard axioms; hypothesis match exact (12/12 args); traps
  cleared (M=1 excluded, divisors 0 = ∅ handles k=4^p, hk1 redundant).
  Terminology correction: prime M also satisfy filter (census hits all
  prime) — CompSupplyHyp strictly weaker than prime-hit supply;
  genuinely new content is |supp M|≥3. Docstring fixed.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8350 jobs)`.
- Axiom audit: **exit 0**, **619** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase36_verify_suite.py`: **exit 0**, `PASS` (10 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; CompSupplyHyp (divisor equidistribution open);
  abc; reciprocal divergence; HT-AD and equivalents; eventual ω₂.

## 6. Honest assessment

Composite hits are far more abundant than prime hits (divisor counts
scale like (log X)³ vs Main ~ log X), so existence of hits at infinitely
many p is heuristically robust — but proving even one hit in the correct
class a_p at arbitrarily large p requires equidistribution of divisor
classes mod d_p, the same wall as HT-AD in divisor form. Phase 36's
contribution is the complete formal chain from that hypothesis to
infinitude, outside the prime-hit framework.

## 7. Recommendation

Next: commit Phase 36 (+S1–S3 follow-up); the composite route's remaining
hope is a second-moment/Paley–Zygmund argument for divisor-class counts
(S2 assessment) — if divisor correlations across p are controllable
without full equidistribution, CompSupplyHyp could fall to weaker input
than HT-AD. That is the sharpest remaining analytic question.
