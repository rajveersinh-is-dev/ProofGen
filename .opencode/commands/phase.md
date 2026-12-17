---
description: Run one big ProofGen phase via subagents (stale-kill, parallel disjoint scopes, integrate, verify, commit)
agent: math-lead
---

Run a complete ProofGen phase for: $ARGUMENTS

Follow the `phase-workflow` skill exactly:
1. Kill/check stale lean/lake/worker-python processes; confirm HEAD
   and dirty-tree exclusions.
2. State the exact target theorem(s)/artifact and success criteria.
3. Delegate in parallel with disjoint file scopes (lean-prover owns
   one Phase*.lean; mathlib-scout read-only; computational-explorer
   owns only research/phaseNN/computational/**). Prompts must be
   self-contained with the verified baseline and pitfalls.
4. Integrate as lead: wire imports/audit entries, then AFTER the
   final edit run `lake build`, axiom audit, marker scan, and
   Statement.lean diff check. Report exact commands/exits/counts.
5. Write the six phase reports, run the verify suite, update
   README/STATUS/reports indexes, and commit only phase files.
Erdős 479 remains OPEN unless a complete proof verifies; name all
conditional hypotheses explicitly.
