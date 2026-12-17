# Phase 148 — Baseline Audit

**Date:** 2026-12-11
**Branch:** `erdos-479-phase9`, HEAD `c3bef43` (Phase 147,
independently audited PASS).
**Mandate (Type-II program):** central-regime dyadic bound via
double expansion + primitive orthogonality, removing Phase 136's
sup-bound M-loss.

Outcome: **tier (C)** — exact double-expansion identity and
kernel closed form `K_Q(u,v)=Σ_d M_Q(d)φ(d)[u≡v]` proved;
assembly conditional on Mertens input `|M_Q(d)|≤E(d)` proved.
Trivial |M_Q(d)|≤Q/d loses ≈Q·logQ on MN term vs sharp
(MN+Q²) target — loss localized exactly to the missing
quantitative Mertens bound (absent from Mathlib: only
pointwise |μ|≤1; PNT has no rate). No discharge claimed.
