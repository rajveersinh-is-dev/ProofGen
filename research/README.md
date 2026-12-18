# Research records — Erdős 479 programme

This directory holds the written record for the Erdős 479 phase programme
(Phases 1–271). It is **Erdős 479 only** — the repository is multi-problem
(WOWII Conjecture 84, proved; Conjecture 199, partial; see the root
[`README.md`](../README.md)). Exploratory notes for the other problems live in
[`../findings/`](../findings/). The Erdos479 programme home (status dashboard,
axiom registry, archives) is [`../erdos-479-research/`](../erdos-479-research/).

## Layout

- `phase<N>/` — per-phase record. Phases 12–179 (with the documented exceptions
  below) have the standard six reports
  (`PHASE<N>_BASELINE_AUDIT`, `_FINAL_REPORT`, `_VERIFICATION_REPORT`,
  `_NOVELTY_AUDIT`, `_RECURSION_LEDGER`, `_UNRESOLVED_OBLIGATIONS`).
  From Phase 180 onward the accepted pattern is a `PHASE<N>_FINAL_REPORT.md`
  with `computational/` suites where applicable; some dirs in 180–235 are
  FINAL-only or have only `computational/` material.
- Phases 236–271 [`PHASE<N>_FINAL_REPORT.md`](phase236/PHASE236_FINAL_REPORT.md)
  files are **retrospective records created 2026-12-18** during the repository
  hygiene pass (no contemporaneous suite was produced for those phases); each
  banner states its sources (git history + tracked Lean modules). Read them
  as indexes to the Lean code and commits, not as contemporaneous audits.
- Numbering skips are documented, not silent: scout-only slots 87/91/94 and
  legacy slots 1–7 have `PHASE<N>_NOTE.md` records; 241/242/243/245/248 were
  never assigned (`PHASE<N>_NOTE.md`, recorded 2026-12-18). Phases 17/18 were
  folded into the Phase 15/16 bridge modules and Phase 54 into Phase 53 — see
  the root README index.
- `ROADMAP_Erdos479.md` — the post-Phase 127 plan; superseded (banner at top).
  Current state: [`../erdos-479-research/STATUS.md`](../erdos-479-research/STATUS.md).
- `wave*/` — wave working directories. A few files under `wave2/`, `wave3/`,
  `wave13/` are tracked; the remaining `wave*` contents are untracked
  work-in-progress and are **not** part of the committed record. Do not treat
  untracked wave files as verified programme state.

Master index of all phase reports: [`../reports/README.md`](../reports/README.md).
Lean modules: [`../ProofGen/Erdos479/`](../ProofGen/Erdos479/).
