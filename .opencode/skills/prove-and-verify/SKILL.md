---
name: prove-and-verify
description: Use whenever writing, editing, or completing a formal proof (Lean 4/Mathlib here). Enforces modular proofs, zero-sorry completion, full lake build after final edit, and axiom auditing before any "proved" claim.
---

# Prove and Verify

Develop modular, readable formal proofs and verify them strictly
before reporting completion. (Migrated and expanded from
`.agents/plugins/proofgen-verifier/skills/prove-and-verify`.)

## Steps

1. **Plan the structure.** Break the target into small,
   self-contained helper lemmas when the proof exceeds ~30 lines or
   has independent sub-claims. Name helpers for their mathematical
   content. Never alter/weaken the target statement to make a proof
   easier; if it looks false or under-constrained, stop and report
   the counterexample/gap (see `formalize-theorem`).
2. **Search before proving.** Grep project Phase files and Mathlib
   (`.lake/packages/mathlib`) for existing lemmas; load skill
   `mathlib-search`. Re-proving a library result wastes the phase.
3. **Implement cleanly.** Prefer named `have`/`calc`/`obtain`/
   `rcases` and `simp only [...]` over fragile non-terminal `simp`
   or opaque one-liners. Use `decide`, not `native_decide`, when
   kernel verification is required. Document non-obvious steps.
4. **Check the single file iteratively** while working:
   `lake env lean <file>` from repo root (or the `math_lean_check`
   plugin tool). Fix errors by root cause; mind the pitfalls in
   skill `lean-pitfalls`.
5. **Zero-bypass rule.** No `sorry`, `admit`, `Admitted`, `oops`,
   `cheat`, custom `axiom`/`postulate`, `Lean.ofReduceBool`,
   `Lean.trustCompiler`, `native_decide`, `Unsafe.cast`, or flags
   disabling termination/positivity/universe checks in finished
   work. A file that compiles WITH sorry is not done.
6. **Full machine verification after the FINAL edit.** Run
   `lake build`; require exit 0, zero errors, zero
   `declaration uses 'sorry'` warnings. A cached/single-file check
   is enough to iterate, never for final sign-off.
7. **Axiom audit.** `#print axioms <name>` for every new/modified
   theorem (project registry:
   `erdos-479-research/formal/AxiomAudit.lean` via the
   `math_axiom_audit` tool). Only `propext`, `Classical.choice`,
   `Quot.sound` are permitted; flag anything else immediately.
8. **Report exactly.** Command run, exit status, job counts,
   warnings, axiom outcome. No extrapolating, no omitting warnings.
