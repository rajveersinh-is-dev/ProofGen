# Phase 26 — Large-Sieve-Strength LSQ Layer: Formalized and Refuted as Sufficient

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 26
formalized the precise second-moment (large-sieve-strength) hypothesis,
proved the Parseval identity and Cauchy–Schwarz barrier in Lean, and —
with S1/S3 countermodels — proved LSQHyp **cannot** imply HT-AD. A dead
end, now documented with theorems rather than intuition.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase26LSQ.lean`, 11 theorems)

1. `parseval_sum_norm_sq_four/two`: `Σ_χ‖T_χ‖² = φ·pairs_p` (extracted).
2. `sum_norm_sq_erase_four/two`: `φ·pairs − ω²`.
3. `pairsCard*`, `OffDiagFour/Two`, `LSQHypFour/Two` definitions.
4. `norm_sum_sq_le_card_mul_sum_norm_sq`: generic complex CS.
5. `defectSq*_term_le`: `‖ν_p−main_p‖² ≤ pairs_p` (corrected bound).
6. `defectSq*_le`: `Σ‖ν−main‖² ≤ Σ pairs_p`.
7. `norm_AvgCharSum*_sq_le`: `‖AvgCharSum‖² ≤ N_X·PairsSum` (CS barrier).

Audit total: **535 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S1 design:** LSQHyp plausibly **true** (E[OffDiag]/Main =
  main-weighted (ω−1)/φ → 0; cumulative expected OffDiag converges) but
  **insufficient**: ν≡0 countermodel (OffDiag=0 exactly, ΣD=−Main)
  checked at triple level; prompt's constant-δ model invalid, corrected.
- **S3 red team:** Parseval CONFIRMED; naive identity
  Σ|D|²=Main+OffDiag−Σmain² is **FALSE** (class-averaged W̄ ≠ W;
  counterexample φ=3,N=(3,0,0)); CS √N loss real; no natural-scale
  second moment implies HT-AD. Two fatal gaps in naive LS⇒HT-AD plan.
- **S2 computation:** OffDiag_Q/Main_Q declining at X=10⁶ (0.192 k=36 —
  exactly one collision in entire run, p=13 — 0 for k=18,10), consistent
  with LSQ true; ratio not rigorous either direction (truncation bias
  decomposition exact in report). Cross-validated vs Phase 20/21/17.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8330 jobs)`.
- Axiom audit: **exit 0**, **535** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase26_verify_suite.py`: **exit 0**, `PASS` (13 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD/AvgChar/MVHyp;
  eventual ω₂ (general k). LSQHyp itself is also unproved (plausible,
  S1/S2) — and now known insufficient regardless.

## 6. Honest assessment

Phase 26 closes the large-sieve route with theorems: second-moment
inputs (the only kind Mathlib-style analytic NT could conceivably supply
for varying moduli) provably cannot yield first-moment cancellation.
Combined with Phases 21–25, every shortcut around HT-AD is now formally
refuted: per-prime bounds, err=o (false premise), primorial base-2,
fixed-AP/small-order divergence, LSQ/second-moment, MV-L2. What remains
is exactly first-moment averaged cancellation — a theorem-shaped gap
that needs new mathematics, not more formalization layers.

## 7. Recommendation

Next: commit Phase 26; then either (1) widen seed census to k=6 (base-4
even, different structure) to complete the universality check of seed
scarcity, or (2) pause analytic-layer phases and consolidate: a survey
report mapping every refuted route with its formalized obstruction,
which is itself a durable deliverable for future workers.
