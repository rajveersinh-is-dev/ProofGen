# Phase 30 — Boundary Map + Small/Large Split Attack: Final Report

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 30
consolidated the complete boundary map of refuted routes (730-line
survey, citations verified) and attacked HT-AD via the small/large order
split: the fixed-Y split is proved vacuous restructuring, the moving-Y
split is blocked at both parts with quantitative factors, and signed
equidistribution is proved strictly weaker than HT-AD (countermodel).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase30Split.lean`, 9 theorems)

1. `small_add_largeOrdFour/Two`: split identities.
2. `smallOrdHyp*_of_tendsto_main*`: **free small part** — ord≤Y forces
   p | 4^ord−1 (resp. 2^ord−1), hence p≤4^Y: finitely many primes,
   bounded sum, o(Main) given Main→∞. New proved content.
3. `HTAD*_of_largeOrdHyp` + converses + `largeOrdHyp*_iff_HTAD`:
   fixed-Y LargeOrdHyp ⟺ HT-AD given Main→∞ (vacuity machine-checked).
4. `signed_not_implies_HTAD_abstract`: Main=X, ν=X/2 sequence countermodel.

Audit total: **573 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S1 boundary map:** 16 routes tabled with verified Lean citations;
  remaining open inputs positively listed; appendices with provenance
  and explicit non-claims (heuristic-false ≠ disproved; finite ≠ none).
- **S2 split audit: [BLOCKED at both parts].** Correction: Phase 20
  "84–90%" was S-share (Σ1/φ) at θ=2/3, not Main share. Small part:
  ≤1–2 admissible primes per fixed d (no within-d averaging), growing-Y
  small set carries O(1) mass share with HT-AD-strength cancellation
  needed across moduli. Large part: CS overshoots Main by 77–101×
  (granting false-for-W bound) to 4149–5036× (proved Lean bound);
  weighted CS still 29–52×.
- **S3 countermodel audit:** countermodel scratch-confirmed (adopted,
  with lead's independent Lean proof); fixed-Y vacuity + iff
  recommendation adopted; moving-Y uniformity warnings recorded.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8338 jobs)`.
- Axiom audit: **exit 0**, **573** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase30_verify_suite.py`: **exit 0**, `PASS` (11 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD (all equivalent
  forms); eventual ω₂ (general k); BMRespHyp. Fixed-Y split adds no
  analytic content (proved iff).

## 6. Honest assessment

Phase 30 is the consolidation point: every route around HT-AD attempted
in Phases 21–29 now has either a formalized obstruction, a countermodel,
or a quantitative blocker on record in the boundary map. The split
attack — the last structural idea — is blocked at both ends with
measured factors. What remains is not more reformulation but new
analytic mathematics (first-moment cancellation in varying moduli) or
a supply mechanism outside the HD′ framework that no search has found.

## 7. Recommendation

Next: commit Phase 30; then either (1) accept consolidation and write
the survey as a standalone reference (boundary map + all formalized
obstructions), or (2) attack HT-AD via averaged character sums over p
with d_p in short intervals using explicit Chebotarev for each fixed
d≤Y₀ plus uniformity in Y₀ — the one sub-problem the split analysis
isolates as potentially tractable in finite pieces.
