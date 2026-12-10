---
name: formalize-theorem
description: Use when translating an informal mathematical statement, specification, or conjecture into a formal theorem in Lean 4/Mathlib (or another prover) before attempting a proof. Protects statement integrity.
---

# Formalize Theorem

Translate informal claims into exact, faithful, type-checked formal
statements without weakening or distorting the intended meaning.
(Migrated and expanded from the proofgen-verifier plugin.)

## Steps

1. **Extract mathematical intent.** List all quantifiers, domains,
   edge cases (0, empty index sets, boundary indices, junk values
   like `orderOf 0 = 0`), and implicit assumptions. Note whether
   classical logic is needed (noncomputable/classical choices).
2. **Check existing definitions.** Search the workspace and the
   library (Mathlib here) for canonical definitions/structures
   before inventing types. Prefer the library's notion (e.g.
   `Squarefree`, `Nat.factorization`) over ad-hoc predicates.
3. **Write the formal signature.** Explicit types, clean
   hypotheses, docstring tying it to the informal statement and to
   its source (e.g. "Phase 43 §3.5"). A `sorry` proof body is
   allowed ONLY transiently while type-checking the signature;
   label it unproved and never ship it.
4. **Type-check the statement alone.** Confirm well-typed, no
   universe/coercion ambiguity, instances found (watch for missing
   `[NeZero n]`, `Fintype`, or algebra instances — see
   `lean-pitfalls`).
5. **Sanity-check against triviality.** Hypotheses must not be
   contradictory (vacuous truth) and the conclusion must not be
   weaker than the informal claim. Test with small examples /
   computational probes when cheap.
6. **Stop on ambiguity.** Missing hypothesis, suspected false
   statement, or mismatch with the intended math = stop, present
   the counterexample/gap to the lead/user, ask before modifying
   the statement. Statement integrity beats a green build.
