# Phase 85 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.**
Conditional capstones: k∈{−6,6,10,18,30,36}. G1–G4 not achieved.

## 2. Exact missing statements (after Phase 85)

- Level-3 residual `powNegResidual85₃(s)`: |sqfRat s|=2 ∧
  16∣2l ∧ ∃x∈Fcyc, x⁸=−s² (Phase 86: descent for D_t /
  σ₁σ₂ fixed-field argument on paper, unformalized).
- Levels ≥4 residual: (|sqfRat s|∈{1,2} ∧ ∃x, x^{2^L}=−s²)
  necessity — needs: (a) prim-root maximality
  (σ(x)/x primitive 2^{L+1}-th root in ℚ(ζ_{2l}) ⟹ 2^{L+1}∣2l;
  no Mathlib lemma), (b) |sqfRat s|=2 impossibility at level≥3.
  ⟹ then d2arithAll fully arithmetic, no residuals.
- `IdealCountingHyp K θ<1` (counting estimate itself).
- `UBAveragedHypFour k`; `AbcConjecture`; err `IsLittleO`.

## 3. Recorded defects / housekeeping

1. Phase 85 to be committed (follow-up to Phase 84 `1c4f998`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
3. README "556 audited declarations" stale metric (real: 1903).
