# Phase 176 — Baseline Audit

**Date:** 2026-12-12
**Branch:** `erdos-479-phase9`, HEAD `15908e3` (roadmap state update;
Phase 175 `e86cd67` independently audited PASS, 9216 jobs /
20915 declarations).
**Mandate (roadmap Track T):** complete the two-sided π↔ψ
conversion left open in Phase 175, fixing the two documented
technical blockers.

Outcome: **tier A.** `piAP_sub_main_le176`:
`|π(X;q,a)−X/(φ(q)logX)| ≤ E/logX+E/log2+4X/log²X+11√X` under
`PsiAPDevBound175 X q a E` (`1≤q`, `2≤X`). Constants explicit
(chain 9√X+2; 11√X stated honestly). Blockers fixed: split
integral identity with explicit endpoints/integrability, and
syntactic (funext) gluing instead of `exact` across generated
expressions.
