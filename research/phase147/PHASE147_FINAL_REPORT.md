# Phase 147 — Parametric Delta Family II (k=2^s·3)

**Outcome: DeltaBasePosFour for the whole family proved. No
unconditional infinitude proved.**

New file `Phase147DeltaParam2.lean` (206 theorems):
- Uniform tables per parity of s over {1,2,3,6}²:
  s odd rows `[2,4,2,4],[4,8,2,4],[2,4,2,4],[2,4,2,4]`, base **35/144**
  (s=1 is k=6, matches Phase 145 odd class);
  s even rows `[2,4,2,2],[4,8,2,4],[2,2,2,2],[2,4,2,4]`, base **5/18**
  (s=2 is k=12, matches Phase 76).
- `deltaBasePosFour147 {s} (1≤s) : DeltaBasePosFour (2^s·3)`
  via Phase 145's generic yB-split (tail primes ∤k uniformly).
- `hrAll147_two_pow_mul_three (s) : HrAll (2^s·3)` ∀s (val-1 witness r=3).
- Capstones ∀s≥1: averaged form + terminal form + Pairs variant.

Finite side now parametric for two infinite families
(k=2·3^e, k=2^s·3). Walls unchanged: AveragedChebotarev,
AbcPow10, SecondMoment/SignedEquid.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9068 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20375** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase147_verify_suite.py`: **exit 0**, `PASS` (212 checks).

## Recommendation

Commit Phase 147. **Strategy change follows per user direction**
(next phase to be specified by user; roadmap options recorded in
research/ROADMAP_Erdos479.md).
