# Phase 48 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `4265b10`.
**Mandate:** continue working; try to find an infinitude mechanism;
kill stale subagent/task processes first.

Outcome: **no infinitude found** — both candidate iteration mechanisms
(T_k-orbit and prime adjoin) were tested across the census and do not
iterate unconditionally within tested bounds. Instead: stale worker
processes terminated, the direct-decide kernel ceiling was located by
binary search, and **110 further kernel-verified witnesses** were
formalized (`Phase48Seeds.lean`). Erdős 479 remains OPEN.

## 1. Stale process cleanup

10 orphaned Python worker processes (started 2026-12-08 21:50 through
2026-12-09 01:19, each having burned 27,000–38,000 CPU-seconds, plus
zero-CPU parent stubs from the same launches) were terminated.
Post-kill check: 0 remaining `python`/`lean` processes.

## 2. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8786` jobs |
| Axiom audit | exit 0, `862` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-48 baseline was 8784 jobs / 752 declarations; Phase 48 added
110 audited witness theorems. Build log: 0 errors, 0 `sorry` warnings,
30 `exponentiation.threshold` warnings (Phase 47 pair module only;
Phase 48 raises the threshold, no warnings).

## 3. New Lean module `ProofGen/Erdos479/Phase48Seeds.lean`

110 theorems `mem_A_<k>_<n> : n ∈ A k` by direct kernel `decide`
(`exponentiation.threshold 100000000`):
- 36 census-band hits with `6,611,474 < n ≤ 16,297,953` (ceiling audit:
  `16,297,953` passes, `17,009,517` and `24,372,562` fail the kernel
  numeral-size cap — consistent with a 2^21-byte cap);
- adjoin-chain endpoints and other adjoin outputs `≤ 16,297,953`
  not previously in the repository (word-boundary checked).

## 4. Scope

Touched `Phase48Seeds.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase48/`, indexes. `Statement.lean` untouched.
