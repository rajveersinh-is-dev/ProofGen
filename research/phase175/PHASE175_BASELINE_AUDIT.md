# Phase 175 — Baseline Audit

**Date:** 2026-12-12
**Branch:** `erdos-479-phase9`, HEAD `1cbaf73` (Phase 174,
independently audited PASS, 9214 jobs / 20902 declarations).
**Mandate (roadmap Track T):** G3 two-sided π↔ψ conversion at
modulus q with AP-aware prime-power error, enabling APDevSmall.

Outcome: **tier C+.** Components proved: exact AP Abel identity
`π(X;q,a)=θ(X;q,a)/logX+∫₂^X θ(⌊t⌋₊;q,a)/(t log²t)dt`, exact
`ψ=θ+ppCorr` with `0≤ppCorr≤√X·logX`, `∫dt/(t log²t)≤1/log2`,
interval integrability of the Abel step, named
`PsiAPDevBound175`. Main two-sided conversion theorem NOT
completed (technical failures: √-split additivity of
`∫dt/log²t`, instance gluing). Also recorded: per-level
conversion has ℓ-independent residuals whose 1/ℓ-weighted sum is
X/log-sized — does not assemble APDevSmall alone.
