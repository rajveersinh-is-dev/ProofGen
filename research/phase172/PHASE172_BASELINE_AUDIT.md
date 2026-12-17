# Phase 172 — Baseline Audit

**Date:** 2026-12-11
**Branch:** `erdos-479-phase9`, HEAD `487a13d` (Phase 171,
independently audited PASS, 9208 jobs / 20842 declarations).
**Mandate (roadmap Track T):** decompose `KMNCharRemainder169`
into AP-deviation part (via BVChi166 + trivial tail) and Kummer
character-sum part (named).

Outcome: **tier B (+ unconditional tail).** Decomposition proved:
`KMNCharRemainder169_of_APDev_Kummer172` and small-ℓ variant;
tail ℓ>levelCut172(X)=⌊√X/(logX)³⌋ unconditional
(`tailAPDev172_le`: ≤X/(logX)² eventually). Small-ℓ AP part blocked
precisely at (G1) principal ψ-rate `ψ(X)=X+O(X/(logX)²)` absent,
(G2) conductor grouping induced↔primitive mod 2ℓ absent,
(G3) two-sided π↔ψ conversion absent — packaged as named
`APDevSmallHyp172`. Kummer part named `KummerCharRemainder172`.
Live package now: UniformVaughanPieceMeanHyp166 (for BVChi) +
APDevSmallHyp172 + KummerCharRemainder172 + SignedEquid + AbcPow10.
