---
name: mathlib-search
description: Use before proving any standard result in Lean/Mathlib, and whenever a proof needs an exact lemma name/signature. Covers searching the vendored Mathlib tree, verifying names in source, and probing with #check.
---

# Mathlib Search

Rule: search Mathlib before re-proving anything standard.
Guessed lemma names are the top cause of wasted prover hours.

## Where to search

- Vendored source: `.lake/packages/mathlib/Mathlib/` (reference
  name: `@mathlib`). Search with grep/`math_search_mathlib`:
  declaration names, statement fragments, tactic usage examples.
- Project sources first: `ProofGen/Erdos479/Phase*.lean` — earlier
  phases already packaged many results (grep theorem names).
- Docs: Context7 for library documentation when a web source is
  needed; local source always wins for exact signatures.

## Method

1. Search by concept keywords AND by likely name fragments
   (e.g. `factorization`, `finrank_sup`, `mem_primeFactors`).
2. Open the actual declaration in source; copy the FULL signature
   including implicit arguments, instance args, and argument order.
   Note deprecation aliases (modern name first, e.g.
   `ite_eq_left`/`ite_eq_right` over `if_pos`/`if_neg`).
3. Probe uncertain names cheaply: a scratch check with
   `#check @Nat.factorization_lcm` via `lake env lean` on a temp
   file outside `ProofGen/` (delete after) beats guessing in a
   200-line proof. Never leave scratch files in the tree.
4. Distinguish: exists with exact needed form / exists but needs
   adapter (cast, `Nat.cast` issues, `Finset` vs `Fintype`) /
   does not exist (say so; suggest the closest tools).
5. Report to the prover as: name, signature, file:line, pitfalls.
   The `mathlib-scout` agent does exactly this job; delegate when
   the hunt is nontrivial and keep the prover moving in parallel.
