# Phase 42 — Large Tail Discharged Unconditionally (One UB Input Eliminated)

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 42
proved `LargeTailHypFour k` for k∉{1,−1} by elementary divisor
counting — the first of the three SectorUBHypFour inputs eliminated
unconditionally. Remaining: FinPass main term (finite Chebotarev,
absent from Mathlib) + intermediate per-prime UB (GRH-strength).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase42LargeTail.lean`)

1. `card_primeFactors_le_log2`: ω(N) ≤ log₂N.
2. `card_smallOrder_le`: #{ord_p(a)∈[1,Y]} ≤ (log₂(|a|+1)+1)(Y+1)².
3. `largeBadSetFour_subset`: large bad ⟹ ord₄ or ord_k ≤ ⌊√X/(2logX)⌋.
4. **`LargeTailHypFour_of_ne`** (k∉{±1}): ∀ε>0 ∃X₀ ∀X≥X₀, |largeBadSet| ≤ επ(X).
5. `SectorUBHypFour'` + `SectorDensityHypFour_of_SectorUBHypFour'`.

Audit total: **647 declarations**, standard axioms only.

## 3. Programme results

- **S1 theory:** elementary Σω(a^d−1) bound sufficient (Φ_d improves
  only the constant, same Θ(Y²) order); exceptions k=±1 exact
  (falsity ⟹ at Dickman-density sketch level).
- **S2 census:** |largeBadSet| = 0 through 10⁶, ≤3 at 10⁷ for
  k∈{36,18,10,6,−30,0} (ratio ≤4.5·10⁻⁶); k=1: 0.281, k=−1: 0.117
  at 10⁷ and strictly increasing — exceptions sharp, order bound
  verified on all counted primes (Bad4 ≡ 0 in range; Badk bites).
- **S3 red team:** counterexamples showing Lemma A needs a^d≠1
  hypothesis (a=±1: LHS>RHS compiled) — as committed via
  pow_ne_one_of_ne; log₂ power rule doesn't exist, substitute
  log2_pow_le verified; Y-scale trap (√X alone insufficient) avoided.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8362 jobs)`.
- Axiom audit: **exit 0**, **647** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase42_verify_suite.py`: **exit 0**, `PASS` (11 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; SectorUBHypFour' (finite Chebotarev main term +
  intermediate per-prime UB); abc; HT-AD; DivEquidHyp; SharpCompSupply.

## 6. Honest assessment

The large-level regime (ℓ>√X·logX) was the one part of the Hooley
decomposition that is unconditional with elementary means, and it is
now fully formalized: no Chebotarev, no PNT beyond Phase 39's bounds,
just divisor counting. The UB package shrinks to two inputs, both
squarely in the intermediate range where averaged Chebotarev error
terms are needed. This is genuine progress of the required kind:
a named hypothesis has been *eliminated*, not merely renamed.

## 7. Recommendation

Next: commit Phase 42. Remaining UB inputs in order of tractability:
(a) finite Chebotarev main term for FinPass — a Mathlib formalization
project (density of complete splitting in fixed Galois extensions),
after which (b) intermediate per-prime UB remains the sole
GRH-strength input to reciprocal divergence.
