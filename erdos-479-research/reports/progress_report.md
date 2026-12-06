# Progress Report — Autonomous Research on Erdős Problem 479

**Overall Status:** `PARTIAL RESULTS` (Full conjecture remains open for $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$).

## Accomplishments Across Cycles 0–3
1. **Verified Literature & Novelty Audit:** Audited Erdős–Graham (1980), Bloom's `erdosproblems.com/479`, Quanyu Tang's Dec 2025 note (`A_note_on_Erdos_Problem_479.tex`), *Mathematical Excalibur* Vol. 14 No. 2 (2009), `mnn31/erdos-lean`, and OEIS Wiki `2^n mod n`. Resolved the bibliographic discrepancy between Tang's note (which listed `{0, -1, -2, 2^i}`) and `479.lean` / `mnn31/erdos-lean` (`k = -2^i` for all `i ≥ 1`).
2. **Complete Lean 4 Formalization of Known Infinite Regimes (`ProofGen.Erdos479`):**
   - `erdos_479_zero`, `erdos_479_two`, `erdos_479_neg_one`, `erdos_479_two_pow` (elementary proof via `Nat.exists_prime_gt_modEq_one`), and `erdos_479_neg_two_pow` (via Bang's theorem on `2^N - 1`), unified in `erdos_479_known_infinite`.
   - Exact preservation of `479.lean` statement (`Erdos479Statement` + `erdos479Statement_iff` + `zero_not_mem_solutionSet` + `mem_A_one_iff`).
3. **New Verified Theorems & Formalizations:**
   - **Universal Non-Triviality (`exists_gt_one_mem_A`):** Every integer $k \neq 1$ admits at least one $n > 1$ in $A(k)$ (including Lean verification of $4700063497 \in A(3)$).
   - **Prime-Adjoining Without $\gcd(k, n) = 1$ (`adjoin_prime_of_dvd`, `adjoin_coprime_of_dvd`):** Exact Track 1 extension lemmas.
   - **Global Valuation Bound & Finite-Prime-Support Barrier (`odd_prime_pow_dvd_k_pow_pred_sub_one`, `finite_mem_A_of_primeFactors_subset`):** For $k \notin \{-1, 0, 1\}$, $p^a \mid n \in A(k) \implies p^a \mid k^{p-1} - 1$, proving any infinite subset of $A(k)$ requires infinitely many distinct prime factors.
   - **Fixed-Cofactor Finiteness Barrier (`finite_fixed_cofactor_prime_of_not_two_pow`):** Fixed-cofactor extensions $n = Mp$ yield only finitely many primes whenever $k \neq 2^i$.
4. **Reproducible Computational Experiments:** Pure-Python exact integer scans up to $N = 500{,}000$ and falsification of naive recursions/CRT hypotheses.
5. **Independent Verification & Axiom Audit:** Full `lake build` exited `0` (6516 jobs); `#print axioms` confirmed standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` only.
