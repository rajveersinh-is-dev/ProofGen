# Phase 134 — Averaged Chebotarev Hypothesis + Implication

**Outcome: conditional refactor complete. No unconditional infinitude proved.**

New file `Phase134AvgChebotarev.lean` (5 theorems + 1 def):
- `AveragedChebotarevHypFour k` (Hooley form): ∃C>0, ∃X₀, ∀X≥X₀,
  `Σ_{ℓ∈T} (|splitM4−main_ℓ| + |splitMk−main_ℓ|) ≤ C·X/(log X)²`,
  `main_ℓ = X/(ℓ²·log X)`, T = primes in [3, √X·log X] (Phase 98
  filtered form; deviation from ⌊·⌋₊ form noted in docstring).
- `UBAveragedHypFour_of_averagedChebotarev`: Phase 98 assembly
  adapted (bridges, CE=4+ω(k), main-sum via `sum_inv_sq_le`,
  error-sum via log bound, exception via log-cube).
- `A_infinite_of_averagedChebotarev_abcPow10_signed`: master
  variant on AveragedChebotarevHypFour + AbcPow10 + SignedEquid.
- Weak-form corollaries at k=6,10.

`AveragedChebotarevHypFour` remains **OPEN** (GRH-strength averaged
input). This replaces UniformSplitPlusOne upstream by the weakest
sufficient averaged form actually consumed. Walls: AveragedChebotarev
(or UBAveraged directly), AbcPow10, SignedEquidHypFour.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9042 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19751** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase134_verify_suite.py`: **exit 0**, `PASS` (11 checks).

## Recommendation

Commit Phase 134. Next: Phase 135 Brun–Titchmarsh uniform attempt
from sharp large sieve (or AbcPow10 bypass scoping per roadmap).
