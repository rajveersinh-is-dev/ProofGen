# Phase 181 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k`, `(A k).Infinite`. **OPEN.**

## 2. Exact missing statements (after Phase 181)

- Zero isolation: for a ζ-zero ρ with |Im ρ|≥2 and T=|Im ρ|,
  the disc of radius c/log(T+2) around ρ contains no other zero
  (from N-count: local count ≤ C·h·logT with h=c/logT < 1).
- Log-derivative bound on a zero-free disc (Borel–Carathéodory
  with the zero factored out; Mathlib has BC ✓).
- Sharp ZFR then follows from Phase 177's
  `ZeroPrincipalPartHyp177`/`LogDerivBound177` (with the log²
  variant noted in Phase 177) + Phase 179 assembly.
- APDevSmall averaging (BDH); `KummerCharRemainder172`;
  `SignedEquidHypFour`; `AbcPow10`.

## 3. Recorded defects / housekeeping

1. Phases 180–181 to be committed (follow-up to Phase 179 `24c8b6c`).
2. Spec corrections recorded honestly: Blaschke nonzero-on-ball
   (false at z=w); literal Ξ is 0 at 0,1 and non-differentiable
   there (corrected).
