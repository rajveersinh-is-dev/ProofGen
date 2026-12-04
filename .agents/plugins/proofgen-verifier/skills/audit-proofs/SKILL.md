---
name: audit-proofs
description: >-
  Use this skill to perform a strict repository-wide verification and trust-base audit
  across all proof files before concluding work or accepting a proof suite.
---

# Audit Proofs

Verify that every theorem in the repository is genuinely machine-checked with no hidden
escapes, placeholders, or soundness bypasses.

## Steps

1. **Scan for Forbidden Markers**:
   - Search all proof source files for incomplete-proof markers and soundness escapes:
     `sorry`, `admit`, `Admitted`, `oops`, `cheat`, `sorryAx`, `axiom`, `Axiom`,
     `postulate`, `unsafe`, `believe_me`, `native_decide`, `ofReduceBool`, `trustCompiler`.
   - Any match outside an explicitly approved axioms file or documentation comment is a **FAIL**.
2. **Run Clean Full Build**:
   - Run the full project build/type-checker from a clean or verified state and confirm exit code `0` with no warnings about incomplete proofs.
3. **Check Axiom Dependencies**:
   - Verify `#print axioms` / `Print Assumptions` for all top-level theorems.
4. **Report Audit Verdict**:
   - Output **PASS** only if all checks succeed with zero forbidden markers and exit code `0`. Otherwise output **FAIL** with exact file paths, line numbers, and findings.
