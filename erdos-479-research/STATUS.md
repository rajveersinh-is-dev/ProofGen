# Erdős Problem 479 — Research Status (Phase 1 & Phase 2)

**Overall Status:** `PARTIAL RESULTS`

**Last Updated:** 2026-12-06 (Phase 2 — Verification & Independent Referee Resolution)

## Current Theorem Status
- **Target Theorem (`erdos_479`):** `OPEN` for general $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$.
- **Lean Toolchain (`ProofGen`):** `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`), full `lake build` (`6522 jobs`) verified at `exit 0`.
- **Axiom Footprint (`#print axioms`):** Verified `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]` across all **40** audited theorems in `ProofGen.Erdos479` (`AxiomAudit.lean`); zero `sorryAx`, zero custom axioms.

## Verified & Formalized Theorems (Phase 1 & Phase 2)
- **Statement Equivalence (`Statement.lean`):** `erdos479Statement_iff`, `zero_not_mem_solutionSet`, `solutionSet_eq_A`, `mem_A_one_iff`.
- **Known Infinite Families (`Main.lean`, `SpecialCases.lean`, `NegTwoPow.lean`):** `erdos_479_known_infinite` ($k \in \{0, -1\} \cup \{2^i : i \ge 1\} \cup \{-2^i : i \ge 1\}$).
- **Universal Non-Triviality (`LocalObstructions.lean`):** `erdos_479_non_trivial` / `exists_gt_one_mem_A` ($\forall k \neq 1, \exists n > 1, n \in A(k)$, including $4700063497 \in A(3)$).
- **Track 1 & Track B Adjoining (`PrimeAdjoining.lean`, `MultiPrime.lean`):** `adjoin_prime_of_dvd`, `adjoin_coprime_of_dvd`, `adjoin_coprime_iff`, `adjoin_squarefree_finset_iff`, `bypass_ten_witness`, `bypass_twelve_witness`.
- **Track A1–A3 Bounded Support & Structural Barriers (`StructuralTheorems.lean`, `BoundedSupport.lean`):**
  - `erdos_479_bounded_one_odd_prime_iff` / `A_le_one_infinite_iff`: $A_{\le 1}(k)$ infinite $\iff k \in \{0, -1\} \cup \{2^{2^a} : a \ge 0\}$.
  - `mem_A_neg_one_omegaO_le_one_iff`: $A_{\le 1}(-1) = \{3^m : m \in \mathbb{N}\}$.
  - `A_neg_one_omegaO_eq_infinite` ($\forall r \ge 1$), `A_two_omegaO_eq_two_infinite` (elementary Aurifeuillean), `A_two_pow_mul_odd_prime_pow_omegaO_eq_two` ($k = 2^{2^s p^e}$).
  - `finite_mem_A_of_primeFactors_sdiff_card_le_one` & `two_primes_gt_of_infinite_subset_A` / `erdos_479_two_prime_growth_barrier` ($P_2^+(n) \to \infty$ for $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$).
  - `odd_prime_pow_dvd_k_pow_pred_sub_one`, `finite_mem_A_of_primeFactors_subset`, `finite_fixed_cofactor_prime_of_not_two_pow`.
- **Track C Recurrences (`Recurrences.lean`):** `ngai_lam_wong_step` ($k = -2$ coupled step), `alekseyev_map_mem_A` (boundary-corrected shift identity $2 \le c \vee r = 0$).

## Computational Results and Bounds
- Phase 1 scans: $N \le 200{,}000$ (`baseline_scan.json`) and $N \le 500{,}000$ (`explore_patterns.json`).
- Phase 2 scans: $N \le 10^6$ (`bounded_support_scan.json`, 3.50s), $N \le 2 \times 10^6$ (`w1_w2_scan_2m.json`, 4.23s), $N \le 10^7$ (`deep_scan_10m.json`, 13.11s), and `S = {2, 3, 5}` Track A3 verification across $k \in [-50, 50] \setminus \{1\}$ (0 violations).

## Approaches Rejected and Why
- Naive generalization of $\omega_o \le 1$ finiteness to $\omega_o \le 2$: refuted by `A_neg_one_omegaO_eq_infinite`, `A_two_omegaO_eq_two_infinite`, and `A_two_pow_mul_odd_prime_pow_omegaO_eq_two`.
- Alekseyev shift identity at $c = 1, r \ge 1$: fails ($2^r \nmid 2^{2^r} - 1$); corrected by guard $2 \le c \vee r = 0$.
- Single-prime universal adjoining hypothesis $\forall n \in A(k)$: falsified at $n = 4 \in A(12)$ and $n = 2 \in A(6)$; replaced by multi-prime $\mathcal{H}_{\text{adjoin}}(k)$.
- Naive CRT instantiation on fixed prime set (`wave1b_agent5` §3.2): violates finite prime-support barrier (`C-011`).

## Remaining Mathematical Bottleneck
- For fixed $k \notin \{0, -1, 2^i, -2^i : i \ge 1\}$, no known unconditional method produces arbitrarily large coprime multipliers $Q > 1$ satisfying `adjoin_coprime_iff` (or solves coupled two-prime congruences $p \mid 2^{2^a q^c} - k$, $q \mid 2^{2^a p^b} - k$ as $p, q \to \infty$).

## Open Reviewer Objections
- None: Phase 2 Adversarial Auditor (`phase2_adversarial_review.md`) returned **PASS**; Phase 2 Independent Referee (`phase2_independent_referee.md`) returned **APPROVED** after resolving all three prose/attribution objections.
