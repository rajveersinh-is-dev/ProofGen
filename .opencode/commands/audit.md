---
description: Independent proof audit in a background subagent (read-only)
agent: proof-auditor
subagent: true
---

Independently audit the current ProofGen state (skill
`audit-proofs`): marker scan, full `lake build`, axiom audit,
Statement.lean integrity for $ARGUMENTS. Issue PASS/FAIL with
exact commands, exit codes, and counts. Do not edit any file.
