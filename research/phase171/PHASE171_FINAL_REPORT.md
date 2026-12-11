# Phase 171 — Corrected Terminal Master (tier A)

**Outcome: live corrected terminal package assembled. Infinitude
conditional on KMNCharRemainder169 + SignedEquidHypFour + AbcPow10.**

New file `Phase171CorrectedMaster.lean` (4 theorems):
- `A_infinite_of_KMNCharRemainder_SignedEquid_abc171`:
  `{k} (hk0:k≠0)(hk1:k≠1)(hkm1:k≠−1)(hkeven:Even k)
  (hHr:HrAll k)(hDelta:DeltaBasePosFour k)
  (hKMN:KMNCharRemainder169 k)(hsigned:SignedEquidHypFour k)
  (habc:AbcPow10) : (A k).Infinite`
  via Phase169 `UBAveragedHypFour_of_KMNCharRemainder169` →
  Phase168 generic weak master (SectorSplit from unconditional
  ideal counting Phase 90 + finite side; SignedEquid↔WeakSigned(1/2)
  bridge Phase 168).
- Weak-signed variant (any c>0 WeakSignedEquidFour168).
- Corollaries k=6, k=10 with finite side discharged
  (`HrAll_of_HrOne hrOne_six/ten`, `deltaBasePosFour_six/ten`).

Coefficient audit: `UBAveragedHypFour` (Phase80:56) is
`∀ε>0 ∃y₀ X₀ ∀X≥X₀, Σbad ≤ ε·π(X)` — no fixed constant;
Phase 169's 5/2 absorbed by y₀ choice. No adjustment needed.

Status table (file header): DEAD — SecondMoment/CS route,
Original AC (Phase 134), BV⟹AC. LIVE — corrected package above.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9208 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20842** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase171_verify_suite.py`: **exit 0**, `PASS` (10 checks).

## Recommendation

Commit Phase 171. Next: Phase 172 KMN remainder decomposition
(AP-deviation part via BVChi166 + trivial tail; Kummer part named).
