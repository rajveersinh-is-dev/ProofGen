# Project A109905 — Wave 1, Agent 5: Lean Formalization and Adversarial Proof Audit

You are **Agent 5** in a five-agent parallel mathematical research wave investigating OEIS A109905.

## Exact Problem
Define $P_n(k) = k(n-k) + 1$ for $n, k \in \mathbb{N}$ and
$$a(n) = \sup\{ P_n(k) : 1 \le k \le \lfloor n/2 \rfloor,\; \operatorname{Prime}(P_n(k)) \}$$
with $\sup \emptyset = 0$. Known positive zeros: $\{1, 6, 30, 54\}$.

Terminal targets (mutually exclusive):
- **Outcome A (`conjecture`):** $\exists n > 0,\; a(n) = 0 \land n \notin \{1,6,30,54\}$.
- **Outcome B (`noAdditionalZeros`):** $\forall n > 0,\; a(n) = 0 \implies n \in \{1,6,30,54\}$.

## Mandatory Rules
- **NO `sorry`, `admit`, custom `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, or `unsafe`!**
- **Do NOT edit any file under `ProofGen/` in Wave 1** (other agents run concurrently; Antigravity gates integration into `ProofGen/A109905/`). Write your complete audit report and ready-to-integrate Lean 4 proofs to:
  `findings/a109905/waves/WAVE_001/AGENT5.md`
- You may run read-only Lean verification commands (`lake build`, `lake env lean --stdin` or checking a temp snippet outside `ProofGen/`, and `rg`) to confirm exact types, Mathlib lemmas, and axiom footprints.

## Specific Wave 1 Research Assignment
1. **Complete adversarial audit of baseline `ProofGen/A109905/`:**
   Read every file in `ProofGen/A109905/`:
   - `Statement.lean`
   - `BasicLemmas.lean`
   - `Divisibility.lean`
   - `Congruences.lean`
   - `PrimeExistence.lean`
   - `Covering.lean`
   - `Main.lean`
   Verify:
   a. **Exact statement fidelity** against `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/OEIS/109905.lean` (binder types, `Nat` subtraction semantics, `Finset.Icc 1 (n / 2)`, `sup id` on `ℕ`, `{1, 6, 30, 54}`, no hidden weakening or vacuous hypothesis).
   b. **Forbidden marker scan** across `ProofGen/A109905/` (`sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`).
   c. **Axiom audit** via `lake env lean --stdin` importing `ProofGen.A109905.Main` and printing `#print axioms` for EVERY theorem in `ProofGen.A109905`. Report the exact output!
   d. **Edge-case audit** on every theorem (`n = 0, 1, 2, 3, 4, 5, 6`, `k = 0, 1, n/2, n`, `p = 2, 3`). Are any hypotheses unnecessarily strong or missing?
2. **Search Mathlib (read-only, using `rg` on `.lake/packages/mathlib` or `lean-lsp` MCP)** for reusable theorems relevant to A109905's next waves:
   - Quadratic residues / Legendre symbol (`legendreSym`, `jacobiSym`, `IsSquare` in `ZMod p`, quadratic reciprocity).
   - Hensel lifting (`hensel` / `ZMod` lifting of roots mod `p^e`).
   - Chinese Remainder Theorem (`ZMod.chineseRemainder`, `Nat.chineseRemainder`).
   - Chebyshev / Bertrand / prime-counting bounds (`Nat.exists_prime_lt_and_le_two_mul`, `Nat.primeCounting`, `ArithmeticFunction`).
   - Covering systems / Finset modular density lemmas.
   - Dirichlet's theorem on primes in arithmetic progressions (`Nat.infinite_setOf_prime_and_modEq` or similar).
   Record exact Mathlib names, file paths, and signatures!
3. **Draft and type-check (via `lake env lean --stdin`, NOT writing to `ProofGen/`)** 5–8 high-value reusable Lean 4 lemmas ready for Wave 2 integration into `Congruences.lean` and `PrimeExistence.lean`, such as:
   - `P_six_mul_mod_36`: `P (6 * m) (6 * j) % 36 = 1`
   - `P_six_mul_mod_72_of_odd`: `Odd m → P (6 * m) (6 * j) % 72 = 1`
   - `not_isSquare_n_sq_add_four`: `∀ n : ℕ, 0 < n → ¬ IsSquare (n ^ 2 + 4)` (or in `ℤ`: `n ^ 2 + 4 = s ^ 2 → n = 0`)
   - `dvd_P_iff_legendreSym`: for odd prime `p` and `p ∤ n^2 + 4`, exact connection between `∃ k, p ∣ P n k` and `legendreSym p (n^2 + 4) = 1`
   - `exists_prime_gt_of_a_eq_zero` or `a_pos_of_three_mul_sub_eight_prime` (`n ≥ 6`!)
   - `not_dvd_P_of_dvd_n_of_not_sq_modEq_one`: converse of `dvd_P_of_dvd_n_of_sq_modEq_one`! (`p ∣ n → (p ∣ P n k ↔ k ^ 2 ≡ 1 [MOD p])`)
   - Exact divisibility characterization at `p = 2`: `2 ∣ P n k ↔ Even n ∧ Odd k` (for `k ≤ n`)!
   Verify every drafted lemma actually compiles with `lake env lean --stdin` and uses ONLY `[propext, Classical.choice, Quot.sound]`!
4. **Identify the exact proof-architecture bottlenecks** and give Wave 2 recommendations for Agents 1–4.

Write your complete report to `findings/a109905/waves/WAVE_001/AGENT5.md`.
