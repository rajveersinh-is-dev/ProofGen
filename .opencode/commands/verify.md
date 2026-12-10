---
description: Full verification gate — lake build, axiom audit, marker scan, statement integrity
agent: proof-auditor
---

Run the full verification gate (skill `audit-proofs`) and report
PASS/FAIL with exact evidence:

1. Marker scan: `math_marker_scan` (or grep for sorry/admit/axiom/
   native_decide/ofReduceBool/trustCompiler in ProofGen/**/*.lean).
2. Build: `math_lake_build`.
3. Axiom audit: `math_axiom_audit` — declaration count and any
   non-standard axioms (only propext/Classical.choice/Quot.sound
   permitted).
4. `git diff -- ProofGen/Erdos479/Statement.lean` must be empty.

Report each command verbatim, exit codes, job/declaration counts.
FAIL means list every offending file:line; do not soften it.
