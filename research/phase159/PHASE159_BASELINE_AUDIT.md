# Phase 159 — Baseline Audit

**Date:** 2026-12-11
**Branch:** `erdos-479-phase9`, HEAD `d29c769` (Phase 158,
independently audited PASS, 9180 jobs / 20593 declarations).
**Mandate (roadmap Track Z):** conditional quantitative Mertens
rate at β=5/8 — balance lemma for the Phase 157 contour error
with δ₂(T) from Phase 158, under named hypotheses.

Outcome: **tier A conditional.** At `T(N)=(log N)^{4/3}` the
contour balance closes (β=5/8<1 used essentially):
`|M(N)| ≤ C·N/(log N)^{1/3}` for N≥N0 under
`ZetaInvBoundHyp159` + `PerronHyp157` (named, Mathlib-absent).
No unconditional rate claimed. Phase 160 targets discharging
`ZetaInvBoundHyp159` via Borel–Carathéodory.
