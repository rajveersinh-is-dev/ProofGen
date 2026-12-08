# Phase 26 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.** G1–G4 not achieved.

## 2. Exact missing statements (after Phase 26)

Per track, complete chains need exactly:
1. **abc** — base 4 only.
2. **Eventual ω₂ ≥ 1** — base 2 only (Bang classes done).
3. **Reciprocal-prime divergence** `Σ_{p∈P_k} 1/p = ∞`.
4. **HT-AD ≡ AvgCharHyp ≡ MVHyp** (first-moment cancellation).
   LSQHyp (OffDiag=o(Main)) is formalized, plausibly true (S1/S2), and
   **proved insufficient** (S1/S3 countermodels + CS barrier in Lean) —
   do not pursue LSQ⇒HT-AD derivations.

## 3. Recorded defects / housekeeping

1. Phase 26 to be committed (follow-up to `86a06a5`).
2. Earlier false bound `‖D‖²≤pairs/φ` corrected in Phase 26 (S1/S3 catch);
   module docstrings updated. Phase 21 sqrt theorem unaffected (its proof
   is independent; statement unchanged).
3. `PHASE11_SELFLOG_DESCENT.md` §5 still needs an explicit König's-lemma step.
