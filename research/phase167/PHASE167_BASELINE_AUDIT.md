# Phase 167 — Baseline Audit

**Date:** 2026-12-11
**Branch:** `erdos-479-phase9`, HEAD `727c20f` (Phase 166,
independently audited PASS, 9196 jobs / 20745 declarations).
**Mandate (roadmap Track T):** discharge `SecondMomentHypFour`
(Phase 138 def) via Parseval expansion + sieve means, per
Phase 138 route assessment.

Outcome: **tier C — scale obstruction proved; hypothesis not
discharged.** Erased Parseval gives per-prime
`SM_p=(m_p−m_p²)+(P_p−ω_p)/φ_p` with off-diagonal ≥0 (no
cancellation): in the good regime (`φ_p≥2`, `m_p≤½`) the weighted
moment `W_X ≥ main/2` while the hypothesis needs
`W_X ≤ main²/(4N_X) ≤ main/8` — bound is a factor 4 below diagonal
size. `SecondMomentHypFour` as stated is false in that regime
(sharpening Phase 138's proxy barrier). Corrected natural-scale
bound `W_X≤PairsSum−main` (C=1) proved — honestly not a terminal
substitute. SignedEquid not discharged.
