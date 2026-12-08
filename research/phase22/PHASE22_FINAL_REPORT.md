# Phase 22 — Signed Equidistribution: Final Report

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 22
named the signed equidistribution input precisely, proved the complete
chains in both tracks, and showed reachable computation cannot decide
the signed hypothesis (truncated ν counts are pure Poisson noise at
available Q).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase22SignedEquid.lean`, 7 theorems)

1. `SignedEquidHypFour` / `SignedEquidHypTwo` (defs): eventually
   `νSum ≥ (1/2)·main`.
2. `tendsto_nuSumFour_of_tendsto_mainFour_of_signed` (+Two): main divergence
   + signed ⟹ νSum divergence.
3. `solutionSet_infinite_of_tendsto_nuSumTwo` (+ supply bridge): base-2
   signed bypass completed.
4. `solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_signedEquidFour`
   — complete base-4 chain.
5. `solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_signedEquidTwo`
   — complete base-2 chain.

Audit total: **481 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S1 signed theory:** verdict **[OPEN]** — heuristically true, not
  provable by standard inputs, and not merely "uniform Chebotarev":
  Chebotarev counts primes ≤y in a Frobenius class, ν_p counts the ω_p
  *divisors* of one integer — wrong set at every scale. GRH-insufficiency
  verified in method/scale (compatible, not logical non-implication).
  Variance at natural Poisson scale is compatible with total signed
  failure (ν≡0 countermodel), so signed needs first-moment cancellation
  across p. Exact sufficient form **HT-AD**:
  `Σ_{p≤X}(ν_p − ω_p/φ(d_p)) = o(Main(X))` averaged simultaneously over
  all d_p ≤ X/2. Supporting computation: truncated V_Q/Main_Q = 344–489
  vs Cauchy threshold ~10⁻³ at X=10⁵.
- **S2 νSum growth:** [COMPUTED, WEAK] truncated νSum_Q (Q≤10⁶, X≤10⁶,
  5 even k): only 7 hits total (all p≤137), νSum_Q flat while main_lb
  grows log-log; ratios at 10⁶ = 0.30–0.59 (≥1/2 only k=−30), decreasing.
  Caveat decisive: 7 observed vs ≈11.2 expected under equidistribution
  (Poisson noise), and omitted q>10⁶ mass (≈S(X)) is comparable to the
  main/2 threshold itself — truncation cannot confirm or refute signed.
  Cross-validated exactly against Phase 17 (0 mismatches).
- **S3 signed red team (21 findings: 10 CONFIRMED, 4 CONSISTENT, 2 TENSION,
  5 FALSE):** chain logic verified line-by-line — νSum→∞ ⟹ hits at
  arbitrarily large p ⟹ supply, no quantifier/uniformity hole; Parseval
  contradicts err½, not signed. Random model: νSum/mainSum→1,
  Var≈mainSum. Complete-record true ratios 0.54–1.16 [CONSISTENT]; the
  truncated decline to 0.28–0.57 is [FALSE] as evidence against (trial
  division captures only ~16–27% of expected hits). Top risk: the direct
  form νSum→∞ is informally equivalent to supply itself (repackaging);
  the ratio form adds real content and fails exactly under main-weighted
  depletion δ̄>1−c (no mechanism found, none excluded). Abstract avoidance
  countermodel: signed independent of main→∞+ω≥1+Parseval as sequences.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8322 jobs)`.
- Axiom audit: **exit 0**, **481** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase22_verify_suite.py`: **exit 0**, `PASS` (17 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any `k`; abc; reciprocal-prime divergence; signed
  equidistribution (either track); base-2 ω₂ for general k (Bang classes
  excepted); master supply. The signed hypothesis is **not** supported by
  truncated computation at reachable Q (S2 WEAK) — only by the random model.

## 6. Honest assessment

The conditional architecture is now minimal and corrected: three named
inputs per track (abc/ω₂, Σ1/p divergence, signed equidistribution), each
major-open-problem strength, with every implication kernel-checked and
every shortcut documented as refuted. Computation has reached its limit
for ν: deciding signed needs untruncated hit counts (exact ν_p), which
requires factoring 4^p−k — infeasible beyond tiny p. This is the sharpest
honest frontier; it is not a solution.

## 7. Recommendation

Next: (1) finite-seed hunt at k=−3 with conditional-on-supply statements
(the alternative branch of the Phase 22 mandate), or (2) a GRH-conditional
*uniform* Chebotarev hypothesis formalization deriving signed from an
explicit averaged character-sum bound (stronger than pointwise GRH).
Commit Phase 22 first.
