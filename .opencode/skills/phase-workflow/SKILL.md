---
name: phase-workflow
description: Use for every ProofGen phase. One big verifiable change per phase, subagents with disjoint scopes, stale-process kill, verification gate, reports/indexes/commit checklist.
---

# Phase Workflow (big change per phase)

## 1. Open the phase

- Kill/check stale workers first (`lean`/`lake` processes; `python`
  processes whose command line references ProofGen/research).
- Confirm HEAD, branch, dirty-tree exclusions (Conjecture84 files;
  phase21/28/29/36 research dirt; >1MB JSONs never committed).
- State the phase goal as an exact theorem/artifact + success
  criterion. Read `erdos-479-research/STATUS.md` and the relevant
  roadmap audit before delegating.

## 2. Delegate in parallel (preserve lead context)

- **Machine resource policy (desktop):** at most **3 concurrent
  Lean-building subagents** (`lean-prover`); discovery/scout/explore
  agents build nothing and may run up to 5 at once. Before each wave
  kill stale `lean`/`lake` processes (`Get-Process lean,lake |
  Stop-Process -Force`); never run two full `lake build`s at once
  (subagents do single-file `lake env lean` checks, the lead runs the
  full build only as the final gate after the wave settles); prefer
  `LEAN_NUM_THREADS=1` and `BelowNormal` process priority when the
  user is working on the same machine.
- `lean-prover`: owns ONE assigned Phase*.lean file, exact target
  statement, mathematical plan, known pitfalls. No wiring/commits.
- `mathlib-scout` (read-only): exact Mathlib lemma names/signatures
  the prover will need. Launch alongside the prover when nontrivial.
- `computational-explorer`: owns only
  `research/phaseNN/computational/**`; bounded experiments.
- `proof-auditor`: final independent PASS/FAIL (after integration).
- Prompts must be self-contained (fresh context): repo path,
  verified baseline (jobs/declarations/HEAD), file scopes, target
  statements, and "report exact errors, label evidence honestly".

## 3. Integrate (lead only)

- Review prover output; check no statement weakening, no duplicate
  declarations, no forbidden markers (skill `prove-and-verify`).
- Wire imports in `ProofGen/Erdos479/Main.lean` (doc item +1) and
  `ProofGen.lean`; append `#print axioms` entries to
  `erdos-479-research/formal/AxiomAudit.lean`.
- Final gate AFTER last edit: `lake build` exit 0 / 0 sorry
  warnings; axiom audit exit 0 with counts; `Statement.lean`
  0-byte diff; marker scan 0 code hits. Report exact numbers.

## 4. Record and commit

- Write the six phase reports under `research/phaseNN/`
  (BASELINE/FINAL/VERIFICATION/NOVELTY/RECURSION_LEDGER/
  UNRESOLVED_OBLIGATIONS), copying the prior phase's verify suite
  and bumping numbers/names; run it (exit 0, PASS).
- Update `README.md`, `erdos-479-research/STATUS.md`,
  `reports/README.md` (Phase NN entry, job counts; note the README
  "audited declarations" figure is a stale Phase-9-era metric —
  keep consistent with prior phases' edits).
- Commit ONLY phase files (explicit `git add --` list). Local
  branch `erdos-479-phase9`; never push without saying so.
- Final message: what is proved, verified numbers, what remains
  open. Erdős 479 stays OPEN; conditional results name hypotheses.
