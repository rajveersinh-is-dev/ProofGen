# Phase 172 — KMN Remainder Split (tier B + unconditional tail)

**Outcome: decomposition proved; tail unconditional; small-ℓ AP
part reduced to three pinpointed gaps (G1/G2/G3).**

New file `Phase172RemainderSplit.lean` (16 theorems):
- Exact def decomposed: per-level identity `kmnSummand172_eq`
  into `apDev172` + `kummerDev172` (index sets/factors mirrored).
- Named hyps: `APDeviationHyp172 k`, `APDevSmallHyp172 k`
  (small ℓ≤levelCut172 X:=⌊√X/(logX)³⌋), `KummerCharRemainder172 k`.
- Assembly: `KMNCharRemainder169_of_APDev_Kummer172`,
  `..._of_APDevSmall_Kummer172`; masters
  `A_infinite_of_APDev_Kummer_SignedEquid_abc172` (+small variants,
  k=6,10 corollaries) via Phase 171 headline.
- **Unconditional tail:** `tailAPDev172_le`: Σ_{ℓ>levelCut}
  apDev ≤ X/(logX)² eventually (per-level ≤5X/ℓ²+2/ℓ via
  apFinset card ≤X/(2ℓ)+1 injection; Σ1/ℓ² tail bound).
  Hence `APDeviationHyp172_of_small172`.
- BVChi166 component: `primAbsSum166_levelCut_le172` under
  UniformVaughanPieceMeanHyp166 K 2 (≤3√K·X/(logX)²).

Blockers (exact): (G1) ψ(X)=X+O(X/(logX)²) principal rate absent
(Mathlib PNT no rate; tree Chebyshev ≤12X only); (G2) conductor
grouping induced↔primitive for psiChi mod 2ℓ absent; (G3)
two-sided π↔ψ absent (Phase135 one-sided factor-2 only).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9210 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20858** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase172_verify_suite.py`: **exit 0**, `PASS` (22 checks).

## Recommendation

Commit Phase 172. Next: Phase 173 principal ψ-rate (G1) via
corrected-Perron contour for −ζ'/ζ (ZFR β=5/8 + Phase 160 strip
bounds + Phase 162 small-Im rectangle zero-free).
