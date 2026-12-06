# Final Research Report — Erdős Problem 479 (Phase 1 & Phase 2)

**Overall Status:** `PARTIAL RESULTS` (The full conjecture remains **OPEN** for $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$).

---

## 1. Executive Summary

We executed a two-phase autonomous mathematical research, computational, and Lean 4 formal verification program on **Erdős Problem 479** ($\forall k \in \mathbb{Z},\ k \neq 1 \implies A(k) = \{n \ge 1 : n \mid 2^n - k\}$ is infinite).

In accordance with strict mathematical integrity:
- We **do not** claim a proof of the full conjecture. Every constructive avenue tested for generic $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$ encounters genuine unproved obstructions (single-prime dead ends like $n = 4 \in A(12)$, the two-prime-growth barrier $P_2^+(n) \to \infty$, non-binomial prime-divisor distribution in $2^n - k$, and discrete-log compatibility across multiplicative orders).
- We **did** establish, independently verify, and machine-verify in Lean 4 + Mathlib (`v4.36.0`) **40 audited declarations** across **10 modules** in `ProofGen.Erdos479`, expanding Phase 1's known families, non-triviality, and finite-support/fixed-cofactor barriers with complete Phase 2 classifications for bounded odd-prime support ($\omega_o(n) \le 1$), arbitrary-$r$ ($\omega_o(n) = r$ for $k=-1$), elementary Aurifeuillean 2-prime base-2 pseudoprimes ($k = 2$), two-prime growth ($P_2^+(n) \to \infty$), multi-prime bypass equivalences, and coupled recurrence formalizations.

---

## 2. Formalized & Verified Theorems (`ProofGen.Erdos479`)

| Module | Key Verified Declarations | Mathematical Content | Axioms |
|---|---|---|---|
| `Statement.lean` | `erdos479Statement_iff`, `zero_not_mem_solutionSet`, `solutionSet_eq_A`, `mem_A_one_iff` | Exact `479.lean` binder syntax $\iff \forall k \neq 1, (\text{solutionSet } k).\text{Infinite}$; $0 \notin A(k)$; $A(1) = \{1\}$ | `propext` / `Quot.sound` / `Classical.choice` |
| `PrimeAdjoining.lean` | `adjoin_coprime_of_dvd`, `adjoin_prime_of_dvd`, `pow_modEq_self_of_orderOf_dvd` | Coprime/prime-adjoining without $\gcd(k, n) = 1$ | Standard |
| `LocalObstructions.lean` | `exists_gt_one_mem_A`, `witness_4700063497_mem_A_three`, `odd_of_mem_A_of_odd`, `two_pow_dvd_k_of_mem_A`, `not_dvd_of_mem_A_of_odd_prime_dvd_k` | $\forall k \neq 1, \exists n > 1 \in A(k)$ ($4700063497 = 19 \cdot 47 \cdot 5263229$); parity & $p$-adic obstructions | Standard |
| `SpecialCases.lean` & `NegTwoPow.lean` | `erdos_479_zero`, `erdos_479_two`, `erdos_479_neg_one`, `erdos_479_two_pow`, `erdos_479_neg_two_pow` | Complete infinitude for $k = 0, -1, 2^i, -2^i$ ($i \ge 1$) via `Nat.exists_prime_gt_modEq_one` and base-2 Bang's theorem | Standard |
| `StructuralTheorems.lean` | `odd_prime_pow_dvd_k_pow_pred_sub_one`, `finite_mem_A_of_primeFactors_subset`, `finite_fixed_cofactor_prime_of_not_two_pow` | Odd $p^a \mid n \implies p^a \mid k^{p-1}-1$; finite-prime-set barrier; fixed-cofactor $Mp$ barrier ($k \neq 2^i$) | Standard |
| `BoundedSupport.lean` *(Phase 2)* | `A_le_one_infinite_iff`, `mem_A_neg_one_omegaO_le_one_iff`, `A_neg_one_omegaO_eq_infinite`, `A_two_omegaO_eq_two_infinite`, `A_two_pow_mul_odd_prime_pow_omegaO_eq_two`, `finite_mem_A_of_primeFactors_sdiff_card_le_one`, `two_primes_gt_of_infinite_subset_A` | Complete $\omega_o(n) \le 1$ iff ($k \in \{0, -1\} \cup \{2^{2^a}\}$); $A_{\le 1}(-1) = \{3^m\}$; arbitrary-$r$ for $k=-1$; elementary Aurifeuillean $\omega_o=2$ for $k=2$; $\omega_o=2$ for $k = 2^{2^s p^e}$; one-prime-outside-$S$ finiteness & $P_2^+(n) \to \infty$ | Standard |
| `MultiPrime.lean` *(Phase 2)* | `adjoin_coprime_iff`, `adjoin_squarefree_finset_iff`, `bypass_ten_witness`, `bypass_twelve_witness` | Exact multi-prime adjoining equivalences & strict bypass of single-prime dead ends (`4 * 23 * 1823 ∈ A 12`) | Standard |
| `Recurrences.lean` *(Phase 2)* | `ngai_lam_wong_step`, `alekseyev_map_mem_A` | Ngai–Lam–Wong coupled invariant step ($k=-2$) & boundary-corrected Alekseyev shift ($2 \le c \vee r = 0$) | Standard |
| `Main.lean` | `erdos_479_known_infinite`, `erdos_479_non_trivial`, `erdos_479_finite_support_barrier`, `erdos_479_fixed_cofactor_barrier`, `erdos_479_bounded_one_odd_prime_iff`, `erdos_479_two_prime_growth_barrier` | Unified top-level entrypoints | Standard |

---

## 3. Literature & Attribution Audit

- **Erdős & Graham (1980):** Problem posed by Graham (*Old and New Problems and Results in Combinatorial Number Theory*, p. 96).
- **Novák numbers ($k = -1$):** $n = 3^m$ elementary LTE/induction; quantitative bounds in Kalmynin (*Sb. Math.* 2018, arXiv:1611.00417).
- **$k = -2$:** Chung Ping Ngai, Lam Cho Ho, Wong Ka Fai (*Math. Excalibur* 14(2), 2009, Problem 323) via coupled invariant (`ngai_lam_wong_step`).
- **$k = 2^i$ ($i \ge 1$):** Quanyu Tang (Dec 2025 note) via $n = ip$ and Dirichlet's theorem; `SpecialCases.lean` simplifies this via `Nat.exists_prime_gt_modEq_one`.
- **$k = -2^i$ ($i \ge 1$):** Formalized by `mnn31/erdos-lean` via base-2 Bang's theorem; adapted to `ProofGen` (`v4.36.0`) in `NegTwoPow.lean`.
- **$k = 2$, 2-prime base-2 pseudoprimes:** Beeger (1951), Schinzel (1962), Rotkiewicz; realized elementarily in `A_two_omegaO_eq_two_infinite`.
- **OEIS Wiki (`oeis_2n_mod_n.txt`, Max Alekseyev):** Supplies `A(1) = {1}`, `4700063497 ∈ A(3)`, the shift identity, and sequences containing `6611474 ∈ A(6)` (`A128122`), `2228071 ∈ A(9)` (`A051447`), `16666 ∈ A(10)` (`A128123`), and `167716 ∈ A(12)` (`A128124`). Phase 2 adds the complete structural formalizations and strict bypass proofs.

---

## 4. Reproducibility Guide

1. **Lean 4 Verification** (from repo root `ProofGen`):
   ```powershell
   $env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
   lake build
   lake env lean erdos-479-research/formal/AxiomAudit.lean
   ```
2. **Phase 1 & Phase 2 Computational Scripts**:
   ```powershell
   python erdos-479-research/research/computations/scripts/baseline_scan.py
   python erdos-479-research/research/computations/scripts/explore_patterns.py
   python erdos-479-research/research/computations/phase2_scripts/phase2_bounded_support_and_families.py
   python erdos-479-research/research/computations/phase2_scripts/phase2_w1_w2_scan.py
   python erdos-479-research/research/computations/phase2_scripts/phase2_deep_scan.py
   python erdos-479-research/research/computations/phase2_scripts/phase2_experiments.py
   python erdos-479-research/research/computations/phase2_scripts/phase2_verify_aurifeuillean_and_a3.py
   ```
