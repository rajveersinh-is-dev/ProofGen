# Phase 23 — HT-AD Formalization + k=−3 Certified Seeds: Final Report

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN; k=−3 is not
proved infinite. Phase 23 formalized the exact sufficient averaged
hypothesis (HT-AD) with complete chains in both tracks, and certified —
in Lean — every A(−3) seed in the searched box (complete census).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase23HTAD.lean`, 21 theorems)

1. `HTADFour`/`HTADTwo`: `νSum − Main = o(Main)`.
2. `signedEquidHyp*_of_HTAD` + general-δ `eventually_le_nuSum*_of_HTAD`.
3. `abs_nu*_sub_mainTerm*_le_err*`, summed `abs_nuSum*_sub_main*_le_errSum*`
   (extraction of the unexported orthogonality side).
4. `HTAD*_of_isLittleO_err` (back-compatibility chain).
5. Complete HT-AD chains both tracks; k=−3 corollaries.
6. **Six explicit witnesses**: `5, 917, 3223, 62911, 326329, 395819 ∈ A (-3)`
   — the project's first A(−3) theorems, kernel-`decide` certified.

Audit total: **502 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S1 seed hunt:** complete box p≤10⁶, q≤10⁷ (130M pow tests, 0 mismatches):
  exactly **5 reciprocal-pair seeds** (7·131, 11·293, 53·1187, 59·5531,
  101·3919) + prime seed 5 (only p≤10⁶ with p|2^p+3; 25∉A(−3)). All hits
  occur at p≤101. Cross-validated record-by-record vs Phase 18.
- **S2 k=−3 dossier:** corrections recorded — 11/12 collapses to 6 distinct
  n (no growth signal); norm-form q≡1 mod 3 is for 4^p+3, false for 2^p+3;
  base-2 chain has no abc input. Seed taxonomy caps at −3: coherent pool
  size 1, nested tower depth 1 — no iteration mechanism known.
- **S3 HT-AD audit:** derivations verified (HT-AD⟹signed at any δ<1;
  err=o⟹HT-AD strictly stronger input); general-δ forms adopted;
  Mathlib has no HT-AD-strength API. [OPEN]

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8324 jobs)`.
- Axiom audit: **exit 0**, **502** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase23_verify_suite.py`: **exit 0**, `PASS` (25 records, seeds re-verified).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k, including −3 (six finite seeds ≠ infinitude).
- HT-AD, abc, reciprocal divergence, eventual ω₂ for general k.
- Any seed-iteration/supply mechanism at −3.

## 6. Honest assessment

Phase 23 completes the conditional architecture in its weakest known
form (HT-AD averaged cancellation) and exhausts the finite-seed box at
the best-supported target k=−3: the complete census is six seeds, all
small, with no growth signal and no iteration mechanism. Further seed
hunting at −3 in larger boxes has diminishing returns; the bottleneck
remains exactly the three analytic inputs.

## 7. Recommendation

Next: commit Phase 23; then either (1) extend the certified-seed census
to a second target with different structure (e.g. even k=36 base-4, where
density is doubled) for cross-checking, or (2) formalize HT-AD from an
explicit averaged character-sum hypothesis (stronger than pointwise GRH,
per S1 Phase 22) to pinpoint the minimal analytic input.
