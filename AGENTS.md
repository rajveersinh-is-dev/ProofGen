# ProofGen — Strict Theorem Proving & Formal Verification Rules

This project is dedicated to **proving and verifying theorems**. Correctness and soundness are absolute requirements. Every rule below is mandatory and non-negotiable.

## 1. Zero-Bypass & No Incomplete Proofs
- **Forbidden placeholders**: `sorry`, `admit`, `Admitted`, `oops`, `cheat`, or equivalent incomplete-proof markers MUST NEVER appear in any committed or "completed" proof file.
- **No custom axioms**: Do NOT introduce `axiom`, `Axiom`, `Parameter`, `postulate`, or `unsafe` / `unchecked` / `believe_me` escapes unless explicitly requested and approved by the user in a dedicated, clearly documented axioms module.
- **No soundness bypasses**: Do NOT use `Lean.ofReduceBool`, `Lean.trustCompiler`, `native_decide` (when kernel verification is required), `Unsafe.cast`, or compiler flags that disable termination, positivity, or universe checks.

## 2. Statement Integrity
- **Never weaken the theorem**: Do NOT alter, simplify, add extra hypotheses to, or change the type/statement of a target theorem to make a proof go through.
- **Report unprovable or false statements**: If you discover a missing hypothesis, edge case, or counterexample, STOP immediately, present the counterexample or gap to the user, and ask before modifying the theorem statement.

## 3. Mandatory Machine Verification
- **No unverified claims**: NEVER state that a theorem is proved, verified, or fixed unless you have executed `lake build` (or the full project verification command) **after your final edit** and observed it exit with code `0`, zero errors, and zero `declaration uses 'sorry'` warnings.
- **Full-project build**: Checking a single snippet or relying on partial/cached state is insufficient for final sign-off; run `lake build`.
- **Exact reporting**: Report the exact command run, its exit status, and any warnings. Do not extrapolate or omit warnings.

## 4. Axiom & Trust-Base Audit
- For every newly proved or modified theorem, verify its axiom dependencies with `#print axioms <name>`.
- Only standard foundational Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) are permitted. Flag any unexpected axiom (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms) immediately.

## 5. Lean 4 & Mathlib Proof Architecture
- **Reuse Mathlib**: Search Mathlib for existing definitions and lemmas before re-proving standard results.
- **Modular decomposition**: Break complex proofs into small, reusable, well-named helper lemmas with explicit mathematical statements.
- **Maintainable tactics**: Prefer structured `calc`, `have`, `obtain`, `rcases`, and `simp only [...]` over fragile non-terminal `simp` or opaque one-line tactic chains. Use `decide` rather than `native_decide` when kernel verification is required.
- **Documentation**: Document the mathematical meaning of key definitions, invariants, and non-obvious proof strategies. Preserve existing comments and docstrings unrelated to your edits.

## Classification conventions (added 2026-12-14)

Every discovery and every problem in ProofGen reports is labelled:

- **Discovery class 1-5:** class 1 = honestly worthy of its own paper;
  class 5 = minor consequence/glue. Intermediate classes between.
- **Problem difficulty 1-5:** 1 = easiest, 5 = most difficult.

Use the labels in phase reports, subagent briefs, and summaries.

## Toolchain Rules (added 2026-12-13)

- **Rust-First CLI:** Always use `rg` instead of `grep`, `fd` instead of `find`, `sd` instead of `sed`, `eza --tree --level=2` for repo layouts, `bat --style=plain` for reading files, and `jaq`/`xan` for JSON/CSV logs.
- **Python & Math Execution:** Always use `uv run --with <pkgs>` instead of `pip`/`venv`, and format/lint scripts with `ruff check --fix`. Default to exact arithmetic (`sympy`, `fractions.Fraction`, `z3-solver`) over floating-point approximations when checking inequalities, lemmas, or counterexamples; use `mpmath` only for explicit arbitrary-precision sanity checks.
- **LaTeX Hygiene:** Prefer `tectonic` (or `latexmk -pdf -interaction=nonstopmode -halt-on-error`) and suppress verbose logs unless an error occurs, parsing failures with `rg -n \"Error|Undefined\" *.log`.
- **Proof Discipline:** Verify non-trivial algebraic manipulations, quantifier bounds, and edge cases with a concise, deterministic `uv` script before finalizing a proof step. Suppress progress bars and verbose traces; print only pass/fail assertions or explicit counterexamples.
