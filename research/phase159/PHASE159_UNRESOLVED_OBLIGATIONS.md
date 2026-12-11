# Phase 159 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k`, `(A k).Infinite`. **OPEN.**

## 2. Exact missing statements (after Phase 159)

- `ZetaInvBoundHyp159` discharge: strip lower bound
  `‖ζ(s)‖⁻¹ ≤ K(4+log(|Im s|+2))^A` on `[1−width159,2]` via
  Borel–Carathéodory applied to `log((s−1)ζ(s))` with Phase 158
  ZFR + Phase 155/156 upper bounds (Phase 160).
- `PerronHyp157` discharge (truncated Perron; Mathlib-absent).
- Uniform Brun–Titchmarsh (roadmap next gate after Mertens).
- `AveragedChebotarevHypFour k`; `AbcPow10`; `SecondMomentHypFour k`.

## 3. Recorded defects / housekeeping

1. Phase 159 to be committed (follow-up to Phase 158 `d29c769`).
2. README "556 audited declarations" stale metric (real: 20607).
