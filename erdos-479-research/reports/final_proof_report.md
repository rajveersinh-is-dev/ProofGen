# Final Research Report — Erdős Problem 479

**Overall Status:** `PARTIAL RESULTS` (The full conjecture remains **OPEN** for $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$).

---

## 1. Executive Summary

We conducted a multi-cycle autonomous mathematical research and Lean 4 formal verification program on **Erdős Problem 479** ($\forall k \in \mathbb{Z},\ k \neq 1 \implies A(k) = \{n \ge 1 : n \mid 2^n - k\}$ is infinite).

In accordance with strict mathematical integrity:
- We **do not** claim a proof of the full conjecture. Every constructive avenue tested for $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$ encounters genuine, unproved number-theoretic obstructions (formalized explicitly below).
- We **did** establish, independently verify, and machine-verify in Lean 4 + Mathlib (`v4.36.0`) a unified suite covering all known infinite regimes, universal non-triviality ($|A(k)| \ge 2$ for every $k \neq 1$), general prime-adjoining, and sharp structural barrier theorems.

---

## 2. Formalized & Verified Theorems (`ProofGen.Erdos479`)

| Theorem / Lemma | File | Mathematical Content | Axioms |
|---|---|---|---|
| `erdos479Statement_iff` | `Statement.lean` | Exact `479.lean` statement (`∀ᵉ (k : ℤ) (k ≠ 1), ...`) $\iff$ `∀ k : ℤ, k ≠ 1 → ...` | `propext` |
| `solutionSet_eq_A`, `mem_A_one_iff` | `Statement.lean` | $0 \notin \text{solutionSet}(k)$ for $k \neq 1$; $A(1) = \{1\}$ | `propext, Classical.choice, Quot.sound` |
| `adjoin_prime_of_dvd`, `adjoin_coprime_of_dvd` | `PrimeAdjoining.lean` | $n \in A(k),\ p \nmid n,\ p \mid 2^n - k,\ k^p \equiv k \pmod n \implies np \in A(k)$ (no $\gcd(k, n) = 1$ assumption) | `propext, Classical.choice, Quot.sound` |
| `exists_gt_one_mem_A` | `LocalObstructions.lean` | $\forall k \neq 1,\ \exists n > 1,\ n \in A(k)$ (including $4700063497 \in A(3)$) | `propext, Classical.choice, Quot.sound` |
| `odd_of_mem_A_of_odd`, `two_pow_dvd_k_of_mem_A`, `not_dvd_of_mem_A_of_odd_prime_dvd_k` | `LocalObstructions.lean` | Odd $k \implies$ odd $n$; $2^a \mid n \implies 2^a \mid k$; odd $p \mid k \implies p \nmid n$ | `propext, Classical.choice, Quot.sound` |
| `erdos_479_known_infinite` | `Main.lean` (`SpecialCases.lean`, `NegTwoPow.lean`) | Infinitude of `solutionSet k` for all $k \in \{0, -1\} \cup \{2^i : i \ge 1\} \cup \{-2^i : i \ge 1\}$ | `propext, Classical.choice, Quot.sound` |
| `odd_prime_pow_dvd_k_pow_pred_sub_one`, `finite_mem_A_of_primeFactors_subset` | `StructuralTheorems.lean` | Odd $p^a \mid n \in A(k) \implies p^a \mid k^{p-1} - 1$; finite prime set $S$ supports finitely many $n \in A(k)$ for $k \notin \{-1, 0, 1\}$ | `propext, Classical.choice, Quot.sound` |
| `finite_fixed_cofactor_prime_of_not_two_pow` | `StructuralTheorems.lean` | Fixed $M \ge 1$ yields finitely many $Mp \in A(k)$ whenever $k \neq 2^i$ | `propext, Classical.choice, Quot.sound` |

---

## 3. Literature & Attribution Audit

- **Erdős & Graham (1980):** Problem posed by Graham (*Old and New Problems and Results in Combinatorial Number Theory*, p. 96), attributing $k = 2^i, -1$ to unpublished Graham–Lehmer–Lehmer.
- **Novák numbers ($k = -1$):** $n = 3^m$ elementary LTE/induction; quantitative bounds in Kalmynin (*Sb. Math.* 2018, arXiv:1611.00417).
- **$k = -2$:** Chung Ping Ngai, Lam Cho Ho, Wong Ka Fai (*Math. Excalibur* 14(2), 2009, Problem 323) via coupled invariant $n$ even, $n \mid 2^n + 2$, $n - 1 \mid 2^n + 1$.
- **$k = 2^i$ ($i \ge 1$):** Quanyu Tang (Dec 2025 note) via $n = ip$ and Dirichlet's theorem; our `SpecialCases.lean` simplifies this using Mathlib's elementary cyclotomic theorem `Nat.exists_prime_gt_modEq_one`.
- **$k = -2^i$ ($i \ge 1$):** Formalized by `mnn31/erdos-lean` via base-2 Bang's theorem (`Φ_{2(n-i)}(2)`); adapted to `ProofGen` (`v4.36.0`) in `NegTwoPow.lean`.

---

## 4. Reproducibility Guide

1. **Lean 4 Verification** (from repo root `ProofGen`):
   ```powershell
   $env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
   lake build
   lake env lean erdos-479-research/formal/AxiomAudit.lean
   ```
2. **Computational Scripts**:
   ```powershell
   python erdos-479-research/research/computations/scripts/baseline_scan.py
   python erdos-479-research/research/computations/scripts/explore_patterns.py
   ```
