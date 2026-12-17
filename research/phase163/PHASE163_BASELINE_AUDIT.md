# Phase 163 — Baseline Audit

**Date:** 2026-12-11
**Branch:** `erdos-479-phase9`, HEAD `0842bfd` (Phase 162,
independently audited PASS, 9188 jobs / 20639 declarations).
**Mandate (roadmap Track Z):** discharge `PerronHyp157`
(truncated Perron for μ) ⟹ unconditional Mertens rate via
Phase 162 headline.

Outcome: **hypothesis refuted as stated; corrected version
proved; unconditional rate recovered.** `PerronHyp157 Cp` is
false for every Cp: at n=N (N:ℕ) the kernel `K_T(1)=arctan(T/c)/π→1/2`,
not 1 (at N=3 integral→M(3)−μ(3)/2 at distance 1/2 from M(3)
while the claimed error →0). Phase 162's Perron-only headline is
therefore vacuous as stated. The corrected truncated Perron
(with μ(N)/2 jump term, constant 100) is proved in full, and
rerunning the Phase 162 assembly gives the **unconditional**
rate `exists_mertensReal_abs_le_div_log_rpow_v3_corrected163`.
Downstream consumers must use the corrected163 headline.
