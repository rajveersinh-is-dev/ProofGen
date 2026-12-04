---
name: prove-and-verify
description: >-
  Use this skill whenever writing, editing, or completing a formal proof of a theorem
  or lemma. Enforces strict machine verification, zero-sorry completion, and axiom auditing.
---

# Prove and Verify

Develop modular, readable formal proofs and verify them strictly with the project's
proof checker before reporting completion.

## Steps

1. **Plan Proof Structure**:
   - Break the theorem into small, self-contained helper lemmas if the proof exceeds ~30 lines or involves independent sub-claims.
   - Never alter the target theorem's statement or hypotheses to make a proof easier. If the statement appears false or under-constrained, stop and report the counterexample or missing hypothesis.
2. **Implement the Proof**:
   - Write clean, structured proofs (preferring named `have`/`let`/`calc` steps over opaque tactic chains).
   - Ensure zero `sorry`, `admit`, `Admitted`, `oops`, or custom `axiom` declarations remain.
3. **Run Full Machine Verification**:
   - Execute the project's full verification command (e.g., `lake build`, `coqc`, `isabelle build`, or `z3`) after your **final** edit.
   - Confirm exit code `0`, zero errors, and zero incomplete-proof warnings.
4. **Audit Axiom Footprint**:
   - Run an axiom check on the target theorem (e.g., `#print axioms <TheoremName>` in Lean 4 or `Print Assumptions <TheoremName>.` in Coq/Rocq).
   - Confirm only standard foundational axioms are used (no `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or unexpected axioms).
5. **Report Exact Results**:
   - State the exact verification command run, its exit status, and the observed axiom output.
