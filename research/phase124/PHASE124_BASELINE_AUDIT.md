# Phase 124 — Baseline Audit (Hypothesis-Attack Scout + Weakening)

**Date:** 2026-12-11
**Branch:** `erdos-479-phase9`, HEAD `2e295eb` (Phase 123,
independently audited PASS).
**Mandate (user pivot):** stop per-k batches; attack/weaken the
three master hypotheses directly.

Scouts (this phase):
- Literature scout: UniformSplit full range is *beyond* GRH-Chebotarev
  (Grenié–Molteni error √X·logX swamps main term X/(ℓ²logX) for
  ℓ ≳ X^{1/4}/logX; unconditional Thorner–Zaman ranges even worse);
  HTADFour is not implied by GRH/PV/BV by any known route (divisor-supported
  sums, varying moduli; Parseval obstruction to absolute form);
  abc consumed only as AbcPow10 for ω>0. Weakest sufficient forms
  identified: UBAveraged (or +1 per-ℓ form), SignedEquid (one-sided),
  AbcPow10. None provable unconditionally today.
- Mathlib scout: NO Chebotarev, NO Dedekind-zeta continuation/nonvanishing/
  zero-free region, NO Pólya–Vinogradov/Burgess/BV/large sieve, NO effective
  PNT with uniformity. Only candidate mechanism: abstract Selberg sieve
  framework (`BoundingSieve...upperMoebius`) for a Brun–Titchmarsh-style
  instantiation — itself a large formalization project.

Outcome: **weakened master formalized** (`Phase124WeakMaster.lean`):
same conclusions from strictly weaker named hypotheses
`UniformSplitPlusOneHypFour` + `AbcPow10` + `SignedEquidHypFour`.
All three remain OPEN. No unconditional claim.
