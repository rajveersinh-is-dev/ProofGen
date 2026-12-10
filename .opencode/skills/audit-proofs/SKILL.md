---
name: audit-proofs
description: Use to perform a strict repository-wide verification and trust-base audit across proof files before concluding work or accepting a proof suite. Issues PASS/FAIL with exact evidence.
---

# Audit Proofs

Verify every theorem is genuinely machine-checked with no hidden
escapes. (Migrated and expanded from the proofgen-verifier plugin.)

## Checklist (all must pass for PASS)

1. **Marker scan.** Search proof sources for `sorry`, `admit`,
   `Admitted`, `oops`, `cheat`, `sorryAx`, `axiom`, `Axiom`,
   `postulate`, `unsafe`, `believe_me`, `native_decide`,
   `ofReduceBool`, `trustCompiler`. Use the `math_marker_scan`
   plugin tool or grep. Distinguish code hits from comments/
   docstrings mentioning the words; code hits are FAIL. Any match
   outside an explicitly approved axioms module is FAIL.
2. **Full clean build.** `lake build` after the final edit:
   exit 0, 0 errors, 0 `declaration uses 'sorry'` warnings.
   Record job count and any remaining (non-fatal) warnings.
3. **Axiom dependencies.** `#print axioms` for all audited
   declarations (`erdos-479-research/formal/AxiomAudit.lean` or
   `math_axiom_audit`). Standard only: `propext`,
   `Classical.choice`, `Quot.sound`. Count declarations and
   non-standard ones programmatically; do not eyeball.
4. **Statement integrity.** `git diff` on target statement files
   (e.g. `ProofGen/Erdos479/Statement.lean`) must be empty unless
   a change was explicitly approved and documented.
5. **Verdict.** PASS only if 1–4 all succeed. Otherwise FAIL with
   exact file paths, line numbers, commands, and exit codes.
   Never soften a FAIL; never PASS on partial evidence.
