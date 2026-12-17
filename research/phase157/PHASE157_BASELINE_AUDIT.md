# Phase 157 — Baseline Audit

**Date:** 2026-12-11
**Branch:** `erdos-479-phase9`, HEAD `59fa4a9` (Phase 156,
independently audited PASS, 9176 jobs / 20565 declarations).
**Mandate (roadmap Track Z, step 157):** quantitative Mertens
rate by contour shift from Phase 156 ZFR (width
`δ(T)≍1/(T^{5/4}(log T)⁵)`).

Outcome: **tier B/C — conditional assembly + proved obstruction.**
No Perron formula and no strip `1/ζ` lower bound exist in
Mathlib (documented searches); rectangle contour components are
proved and the assembly is completed under named hypotheses
`ZetaInvBoundHyp157` + `PerronHyp157`. Crucially,
`contourErr157_ge` proves the contour error is
`≳N(log N)^{1/5}` for every `T` at this width — worse than the
trivial bound — so **no Mertens rate follows from the Phase 156
width via this route**. The route at width exponent 5/4 is
refuted; Phase 158 targets width exponent <1. No rate claimed.
