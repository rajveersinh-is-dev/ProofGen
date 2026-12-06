# Claim Ledger — Erdős Problem 479

Status definitions:
- `PROVED`: Complete rigorous argument independently checked by ≥2 reviewers.
- `FORMALIZED`: Lean 4 proof compiles with exit code `0`, zero `sorry`, standard axioms only.
- `KNOWN`: Supported by a verified primary mathematical source.
- `COMPUTED`: Established only within a finite verified computational range.
- `CONJECTURED`: Plausible but unproved.
- `HEURISTIC`: Supported by intuition or numerical evidence only.
- `REFUTED`: Counterexample or logical contradiction established.
- `UNKNOWN`: Not yet sufficiently investigated.

| ID | Statement | Status | Source / Evidence | Reviewer Notes |
|---|---|---|---|---|
| **C-001** | `erdos_479`: `∀ᵉ (k : ℤ) (k ≠ 1), {n : ℕ \| (2 : ℤ)^n ≡ k [ZMOD n]}.Infinite` | `CONJECTURED` | Erdős–Graham (1980); `formal-conjectures/479.lean` | Main target conjecture (`OPEN` outside `{0, -1, ±2^i}`). |
| **C-002** | `0 ∉ solutionSet k` when `k ≠ 1`, `solutionSet k = A k`, and `A(1) = {1}` | `FORMALIZED` | `Statement.lean` (`zero_not_mem_solutionSet`, `solutionSet_eq_A`, `mem_A_one_iff`) | Verified in Lean 4; axioms `[propext, Classical.choice, Quot.sound]`. |
| **C-003** | `k = 0`: `(solutionSet 0).Infinite` via `n = 2^m` | `FORMALIZED` | `SpecialCases.lean` (`erdos_479_zero`) | Verified in Lean 4; standard axioms only. |
| **C-004** | `k = 2`: `(solutionSet 2).Infinite` via all odd primes | `FORMALIZED` | `SpecialCases.lean` (`erdos_479_two`) | Verified in Lean 4; standard axioms only. |
| **C-005** | `k = -1` (Novák numbers): `(solutionSet (-1)).Infinite` via `n = 3^m` | `FORMALIZED` | `SpecialCases.lean` (`erdos_479_neg_one`) | Verified in Lean 4; standard axioms only. |
| **C-006** | `k = 2^i` (`i ≥ 1`): `(solutionSet (2^i)).Infinite` via `n = i * p`, `p ≡ 1 [MOD ord_m(2)]` | `FORMALIZED` | Tang (Dec 2025); `SpecialCases.lean` (`erdos_479_two_pow`) | Uses `Nat.exists_prime_gt_modEq_one` (elementary cyclotomic proof in Mathlib). |
| **C-007** | `k = -2^i` (`i ≥ 1`): `(solutionSet (-2^i)).Infinite` via Bang's theorem & `n ↦ n * p` | `FORMALIZED` | `mnn31/erdos-lean`; `NegTwoPow.lean` (`erdos_479_neg_two_pow`) | Adapted to `ProofGen` Lean 4.36.0; standard axioms only. |
| **C-008** | Track 1 Prime/Coprime-Adjoining without `gcd(k, n) = 1`: `n ∈ A(k)`, `p ∤ n`, `p ∣ 2^n - k`, `k^p ≡ k (mod n)` $\implies np \in A(k)$ | `FORMALIZED` | `PrimeAdjoining.lean` (`adjoin_prime_of_dvd`, `adjoin_coprime_of_dvd`) | Independently checked by Cycle 3 referee; zero hidden `gcd` assumption. |
| **C-009** | Universal Non-Triviality: `∀ k ≠ 1, ∃ n > 1, n ∈ A(k)` (including `4700063497 ∈ A(3)`) | `FORMALIZED` | `LocalObstructions.lean` (`exists_gt_one_mem_A`, `witness_4700063497_mem_A_three`) | `4700063497 = 19 * 47 * 5263229` verified via CRT & `ZMod` in Lean 4. |
| **C-010** | Local Obstructions: `k` odd $\implies$ `n` odd; `2^a ∣ n ⟹ 2^a ∣ k`; odd prime `p ∣ k ⟹ p ∤ n` | `FORMALIZED` | `LocalObstructions.lean` (`odd_of_mem_A_of_odd`, `two_pow_dvd_k_of_mem_A`, `not_dvd_of_mem_A_of_odd_prime_dvd_k`) | Verified in Lean 4; standard axioms only. |
| **C-011** | Euler Global Valuation Bound (`p^a ∣ n ∈ A(k) ⟹ p^a ∣ k^{p-1} - 1` for odd `p`) & Finite-Prime-Support Barrier (`k ∉ {-1, 0, 1}`) | `FORMALIZED` | `StructuralTheorems.lean` (`odd_prime_pow_dvd_k_pow_pred_sub_one`, `finite_mem_A_of_primeFactors_subset`) | Rules out pure `p^m`-lifting and any infinite subset on finitely many primes for `k ∉ {-1, 0, 1}`. |
| **C-012** | Fixed-Cofactor Finiteness Barrier (`k ≠ 2^i ⟹` finitely many primes `p ∤ M` with `Mp ∈ A(k)`) | `FORMALIZED` | `StructuralTheorems.lean` (`finite_fixed_cofactor_prime_of_not_two_pow`) | Proves Tang's `n = M * p` template cannot work outside `k = 2^i`. |
| **C-013** | Bare map `n ↦ 2^n + 2` preserves `n ∈ A(-2)` without auxiliary invariant `n - 1 ∣ 2^n + 1` | `REFUTED` | `n = 946 ∈ A(-2)` fails `2^{946} + 2 ∈ A(-2)` (`cycle1_agentG`, Python) | Coupled invariant `n - 1 ∣ 2^n + 1` is essential. |
| **C-014** | Map `n ↦ 2^n - k` preserves `A(k)` for `k = -6, -10` | `REFUTED` | `2^{1030} + 6 ∉ A(-6)`, `2^{16394} + 10 ∉ A(-10)` (Python exact check) | Fails at third iterate due to uncontrolled new prime factors. |
| **C-015** | Alekseyev's identity `n ∈ A(c) ⟹ 2^r(2^n - 1) ∈ A(2^{2^r(c-1)})` yields new infinite `A(k)` beyond `{2^i}` | `REFUTED` | `cycle1_agentI_referee.md` algebraic check | Target `2^{2^r(c-1)}` is always a power of `2` when `c ≥ 2`. |
| **C-016** | Carmichael ansatz `λ(n) ∣ n - c` yields infinite `A(k)` for `k ≠ 2^c` | `REFUTED` | `cycle2_agentE2` / `agent_e2_analysis.md` | Forces `n ∣ 2^c - k`, bounded by `|2^c - k|`. |
