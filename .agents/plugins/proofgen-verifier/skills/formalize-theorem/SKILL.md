---
name: formalize-theorem
description: >-
  Use this skill when translating an informal mathematical statement, specification,
  or conjecture into a formal theorem in a proof assistant (e.g., Lean 4, Coq/Rocq,
  Isabelle, or SMT/Z3) before attempting a proof.
---

# Formalize Theorem

Translate informal mathematical claims into exact, faithful, type-checked formal
statements without weakening or distorting the intended meaning.

## Steps

1. **Extract Mathematical Intent**:
   - Identify all quantifiers, domains, edge cases (e.g., empty sets, zero, boundary indices), and implicit assumptions.
   - Check whether the statement is constructive or relies on classical logic.
2. **Check Existing Definitions**:
   - Search the workspace and standard library (e.g., Mathlib, Coq stdlib) for canonical definitions rather than reinventing types or structures.
3. **Write the Formal Signature**:
   - State the definitions and theorem signature cleanly with explicit types and docstrings linking back to the informal statement.
   - Leave the proof body as a temporary placeholder ONLY during signature type-checking, and clearly mark it as unproved.
4. **Type-Check the Statement**:
   - Run the prover/build tool to confirm the statement itself is well-typed and free of universe or coercion ambiguities.
5. **Sanity-Check Against Triviality**:
   - Verify hypotheses are not contradictory (vacuous truth) and the conclusion is not weaker than the informal claim.
   - If any ambiguity or missing hypothesis is found, stop and confirm with the user before proving.
