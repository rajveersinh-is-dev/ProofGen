# Phase 141 — Assembly V2 (weakest terminal form)

**Outcome: terminal master assembled. No unconditional infinitude proved.**

New file `Phase141AssemblyV2.lean` (6 theorems):
- `A_infinite_of_terminal`: (A k).Infinite from HrAll +
  DeltaBasePosFour + AveragedChebotarevHypFour + AbcPow10 +
  SecondMomentHypFour (Phase 134 master + Phase 138 reduction).
- `A_infinite_of_terminal_of_strong`: strong package via
  Phase 124 strong-of-weak master (explicitly not via
  AveragedChebotarev derivation).
- `pairsSecondMomentHypFour_imp_secondMomentHypFour`:
  PairsSum form ⇒ weighted form (Phase 138 bound).
- Terminal corollaries at k=6,10,162.

Honest ledger: UniformSplit ⇒ AveragedChebotarev is **false as
stated** (per-level bound sums to O(X/log X), averaged budget is
X/(log X)²) — not claimed, documented in file. Terminal package
is the weakest current sufficient set; all three analytic
hypotheses remain OPEN.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9056 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19929** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase141_verify_suite.py`: **exit 0**, `PASS` (12 checks).

## Recommendation

Commit Phase 141. Next: Phase 142 odd-a Bang extension attempt
(omegaFour eventually for k=4^a, a odd).
