# Adversarial Reviews — Erdős Problem 479

## 1. Cycle 1 Mathematical & Template Audit (`opencode/tinsel-alpha-free`)
- Full session output preserved in `erdos-479-research/agent_outputs/cycle1_agentG_adversarial.md`.
- Audited all 5 known proof templates (`k = 0`, `k = -1`, `k = -2`, `k = 2^i`, `k = -2^i`), verified edge cases (`i = 1, 2, 3`, `N = 6` Bang exception, `946 ∈ A(-2)` failure of bare $n \mapsto 2^n + 2$), flagged the bibliographic discrepancy between Tang's Dec 2025 note (`{0, -1, -2, 2^i}`) and `mnn31/erdos-lean` (`-2^i` for `i ≥ 1`), and cataloged 7 common circular fallacies.

## 2. Cycle 3 Adversarial Lean Audit (Independent `research` Subagent)
**Verdict: PASS** (zero soundness flaws, zero statement/binder weakenings, zero forbidden bypasses, standard axioms only across all 37 declarations in `ProofGen.Erdos479`).

- **Statement Integrity:** `Erdos479Statement` (`Statement.lean:42-43`) literally matches `FormalConjectures/ErdosProblems/479.lean:35-36`; `erdos479Statement_iff` (`Statement.lean:49-50`) proves logical equivalence with `Erdos479Canonical` (`∀ k : ℤ, k ≠ 1 → (solutionSet k).Infinite`) using `[propext]` only.
- **Forbidden Markers Scan:** Zero occurrences of `sorry`, `admit`, `Admitted`, `oops`, `cheat`, `sorryAx`, `axiom`, `Axiom`, `postulate`, `unsafe`, `believe_me`, `native_decide`, `ofReduceBool`, or `trustCompiler` in `ProofGen/Erdos479/*.lean`.
- **Edge-Case & Hypothesis Checks:** Verified `k = 0, ±1`, `p = 2`, `a = 0`, `i = 1, 2, 3`, `N = 6` / `X = 3` Bang exception, `4700063497 ∈ A(3)` via kernel-checked `decide`/`norm_num`, and sharp hypothesis bounds in `StructuralTheorems.lean`.
- **Cosmetic Docstring Notes (Resolved):** Updated `Main.lean` docstring item 5 (`adjoin_prime_of_dvd`) and `LocalObstructions.lean` docstring (`prime_mem_A_iff` holds for all primes including `p = 2`).
