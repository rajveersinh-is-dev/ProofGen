# Phase 127 — Final Consolidation (program stop)

**Verdict of independent final audit: PASS** (whole chain,
Phases 69–126 state at HEAD `52514e2`):
- `lake build`: exit 0, **8986 jobs**, 0 errors, 0 sorry warnings.
- Axiom audit: **19590 declarations** (19584 depends + 6
  does-not-depend), only {propext, Classical.choice, Quot.sound},
  sorryAx absent.
- `Statement.lean`: 0-byte diff (untouched throughout).
- Marker sweep: 0 code hits (1 docstring mention).
- Capstones: 137 values exactly conditional (strong form);
  weakened master exactly on UniformSplitPlusOne + AbcPow10 +
  SignedEquidHypFour; no unconditional capstone beyond
  {0,−1,±2^i}.

## What was actually proved (unconditional)

1. **KMN degree formula** fully arithmetic for all m,n≠0
   (Phase 86 `finrank_KMN_eq_arithComplete_final`).
2. **Ideal counting** `IdealCountingHyp K (1−1/[K:ℚ])` for all
   number fields K (Phase 90), hence PIT for all KMN fields.
3. **Master reduction**: for even k≠0 with HrAll k and
   DeltaBasePosFour k (finite checks, discharged at 137 values),
   (A k).Infinite follows from UniformSplitPlusOneHypFour k +
   AbcPow10 + SignedEquidHypFour k (Phase 124; stronger
   UniformSplit+abc+HTADFour form at Phase 100).
4. Known families {0,−1,±2^i} unconditionally (early phases).

## What remains open (exactly)

- `UniformSplitPlusOneHypFour k` / `UBAveragedHypFour k`
  (averaged Chebotarev in Kummer families; beyond pointwise
  GRH-Chebotarev in top range; no Mathlib input).
- `SignedEquidHypFour k` (numerical evidence inconclusive).
- `AbcPow10`.
- Erdős 479 for general k≠1: **OPEN**.

## Routes closed with reasons (Phases 124–126)

Per-k batches (closed Phase 123); Selberg-sieve instantiation
(one ℓ short — blocked); elementary constructions (provably
stall); HTAD absolute form (heuristically false, Parseval).

Program stopped per user decision (2026-12-11) after Phase 126
scouts and this consolidation. No further phases planned.
