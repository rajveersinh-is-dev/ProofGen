# Final Research Report — Erdős Problem 479 (Phases 1–4)

**Overall Status:** `PARTIAL RESULTS — OPEN`  
*(Target `Erdos479Statement` remains **`OPEN`** for $k \in K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$.)*

---

## 1. Executive Summary

We executed **Phase 4 — Operation Universal Construction** on isolated branch `erdos-479-phase4` (extending the verified Phase 3 checkpoint `erdos-479-phase3` commit `573e2f6`).

Adhering strictly to the Anti-Cheating Protocol and formal verification rules (`AGENTS.md`, `proofgen-verifier`):
- We **do not** claim closure of Erdős Problem 479 (`SOLVED`). Despite establishing a strictly weaker conditional reduction (`erdos_479_reduced_to_weakened`), refuting Phase 3's $\mathcal{H}_{\mathrm{adjoin}}$ on solved cases and $T_3$ everywhere on $K_{\mathrm{remaining}}$, repairing and formalizing all polynomial/cyclotomic/exponential-factor obstructions, and proving sharp subclass/transfer theorems (including the `{3, 6}` theorem and unified even-base power transfers), **no unconditional mechanism currently exists** to force simultaneous discrete-log compatibility across unbounded prime factors of $2^n - k$ for any fixed $k \in K_{\mathrm{remaining}}$.
- We **did** expand the machine-verified Lean 4 + Mathlib (`v4.36.0`) development from **59** to **119 audited declarations** across **17 modules** (`ProofGen/Erdos479/*.lean`), with `lake build` completing **6540 jobs** at exit `0`, zero errors, zero `sorry`, and purely foundational axioms (`[propext]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`).

---

## 2. Phase 4 Formalized Theorems (`ProofGen.Erdos479`)

| Module | Selected New Phase 4 Declarations | Mathematical Content | Axioms |
|---|---|---|---|
| `TwoPrimeStructure.lean` & `StructuralBarriers.lean` | `insideCofactor_le_max`, `orderOf_two_dvd_pred_and_pow_sub_one` | Exposed existing helper lemmas for cross-module obstruction proofs | Standard |
| `WeakenedReductions.lean` *(Phase 4)* | `two_pow_mul_odd_gt_one_not_mem_neg_two_pow`, `not_H_adjoin_neg_two_pow_pow`, `not_H_adjoin_zero`, `not_H_pair_zero`, `A_infinite_iff_exists_two_pow_oddPart_infinite`, `odd_k_solutionSet_infinite_iff`, `H_seeded_coprime_adjoin_implies_infinite`, `H_seeded_noncoprime_adjoin_implies_infinite`, `adjoin_odd_prime_pow_boost_iff`, `adjoin_two_pow_boost_iff`, `H_multi_pair_iff_solutionSet_infinite`, `H_anchor_pair_implies_infinite`, `not_T3_of_two_pow_gt_natAbs`, `H_analytic_iff_H_pair`, `H_analytic_anchored_implies_solutionSet_infinite`, `erdos_479_reduced_to_weakened` | General 2-adic descent; formal refutation of $\mathcal{H}_{\mathrm{adjoin}}(0)$, $\mathcal{H}_{\mathrm{pair}}(0)$, $\mathcal{H}_{\mathrm{adjoin}}(-2^{2^a})$ ($a \ge 1$), and $T_3$ on $K_{\mathrm{remaining}}$; non-coprime boosting; weakened reduction to `H_seeded_noncoprime_adjoin ∨ H_multi_pair ∨ H_analytic_anchored` | Standard |
| `CyclotomicObstructions.lean` *(Phase 4)* | `finite_mem_A_of_bounded_index_outside_support`, `exponential_factor_small_remainder_obstruction`, `mersenne_fermat_multiple_not_mem_A`, `finite_odd_of_bounded_fraction_order`, `orderOf_two_pow_sub_lower_bound`, `finite_mem_A_of_linear_order_dvd_iff`, `finite_mem_A_of_linear_order_dvd_v2_gcd`, `finite_mem_A_of_geometric_progression`, `orderOf_two_dvd_oddPart_pow_imp_eq_one`, `oddPart_minFac_dvd_of_orderOf_two_dvd_mul_pow`, `finite_mem_A_of_orderOf_two_dvd_mul_oddPart`, `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le` | Bounded-index outside-support finiteness; formalized Props 2.1, 3.1, 4.1; sharp linear order-bridge iff & $(v_2, \gcd)$ extension; geometric-progression impossibility; odd-modulus collapse, $d = 1$ finiteness, and general $d \ge 0$ monomial finiteness for $\omega_o(n) \le R$ | Standard |
| `SubclassClassification.lean` *(Phase 4)* | `orderOf_k_eq_orderOf_two_div_gcd_of_mem_A`, `finite_mem_A_of_orderOf_k_le`, `finite_mem_A_of_orderOf_two_le`, `finite_mem_A_lt_two_large_order_primes`, `finite_mem_A_lt_two_large_order_two_primes`, `non_coprime_two_pow_mul_mem_A_iff`, `non_coprime_odd_prime_pow_mul_mem_A_iff`, `two_stage_crt_repair_compat_iff`, `mem_A_omegaO_eq_zero_iff`, `three_not_dvd_mem_A_of_mod_six_eq_one`, `six_not_dvd_mem_A_of_mod_six_eq_two`, `A_inter_omegaO_eq_one_empty_iff`, `A_inter_omegaO_eq_one_empty_remaining_iff`, `even_base_unified_power_transfer_mem_A`, `even_base_unified_power_transfer_infinite`, `even_base_two_pow_transfer_mem_A`, `even_base_two_pow_transfer_infinite`, `even_or_odd_power_transfer_mem_A`, `odd_prime_pow_transfer_mem_A`, `even_or_odd_power_transfer_infinite`, `even_ne_zero_exists_two_gt_one_mem_A`, `mod_six_eq_five_exists_two_gt_one_mem_A` | Order-divisibility & two-large-order-primes laws; non-coprime boosting; two-stage CRT repair; `{3, 6}` theorem; unified even-base & mixed odd-prime LTE power transfers; unconditional $\ge 2$ nontrivial solutions for even $k \ne 0$ and $k \equiv 5 \pmod 6$ ($2/3$ of $\mathbb{Z}$) | Standard |

---

## 3. Direct Answers to Phase 4 Research Priorities (§§3–8)

1. **§3 ($\mathcal{H}_{\mathrm{adjoin}}$ Critique & Weakened Criteria):** `H_adjoin` is **not** necessary for infinitude (`not_H_adjoin_zero`, `not_H_adjoin_neg_two_pow_pow`), because $k = -2^{2^a}$ forces all multi-odd-prime solutions to have $2$-part strictly below $2^a$, blocking arbitrary coprime extensions from anchored solutions at $2^a$. Replaced by `erdos_479_reduced_to_weakened` (`H_seeded_noncoprime_adjoin ∨ H_multi_pair ∨ H_analytic_anchored`).
2. **§4 (Universal Multi-Prime Construction):** Proved exact two-stage CRT compatibility `Q_1 ≡ 1 (mod gcd d_0 D_1)`, non-coprime boosting iff laws, exact order laws `ord_m(k) = ord_m(2) / gcd(ord_m(2), n)`, and the requirement of $\ge 2$ primes of unbounded multiplicative order mod $k$ (`finite_mem_A_lt_two_large_order_primes`). No repeatable unbounded generation rule is known unconditionally on $K_{\mathrm{remaining}}$.
3. **§5 (Aurifeuillean Generalization):** Isolated why `exists_aurifeuillean_primes_gt` works solely for $k = 2^{2^s}$ (pure $2$-power $\implies$ zero shift defect at $a = s$; equal-order pairs cancel shift defect; positive sign avoids 2-adic descent). Proved any bounded-index relaxation `ord_p(2) / gcd(ord_p(2), Q - 1) ≤ C` on $K_{\mathrm{remaining}}$ is finite (`finite_mem_A_of_bounded_index_outside_support`).
4. **§6 (Obstruction Audit & Repairs):** Repaired Prop 1.1 (`B'(k) = 4(p_0 - 1) v_{p_0}(k)`, 3-case Vahlen–Capelli + $u=0$), found counterexample `k = -3, u = 3, n = 5` to Phase 3's Prop 2.1 bound (`2^u > |k| + 2 → 2^{u-1} > |k| + 1`), disproved Phase 3 candidate `T_3` everywhere on $K_{\mathrm{remaining}}$ once `2^n > |k|`, and formalized Props 2.1, 3.1, 4.1 plus sharp linear & $d = 1$ monomial bridges in `CyclotomicObstructions.lean`.
5. **§7 (Global Parameterization Search):** Proved nonconstant polynomials (all $k$), geometric progressions ($k \notin \{-1, 0, 1\}$), monic cyclotomic quotients $g(2^n)/m$ ($g \mid Y^D - 1$, $k \notin \{0\} \cup \{\pm 2^r\}$), and affine-exponential recurrences $T(n) = \alpha 2^{\beta n} + \gamma$ fail to generate infinite families on $K_{\mathrm{remaining}}$.
6. **§8 (Domain Classification, Multiplicity & Transfers):** Proved the `{3, 6}` theorem (`A_inter_omegaO_eq_one_empty_iff`), unconditionally proved `|A(k) ∩ {n > 1}| ≥ 2` for all even `k ≠ 0` and all `k ≡ 5 (mod 6)` (`2/3` of `ℤ`, plus density-`1` for `≥ r` via `ω(2 - k)`), and proved the mixed LTE + Euler power transfer (`even_or_odd_power_transfer_mem_A`, `odd_prime_pow_transfer_mem_A`, `even_base_unified_power_transfer_infinite`). No individual $k \in K_{\mathrm{remaining}}$ is unconditionally known to have $A(k).\mathrm{Infinite}$.

---

## 4. Reproducibility

```powershell
lake build
lake env lean erdos-479-research/formal/AxiomAudit.lean
python erdos-479-research/research/computations/phase4_scripts/phase4_cycle1_probes.py
python erdos-479-research/research/computations/phase4_scripts/phase4_cycle2_probes.py
python erdos-479-research/research/computations/phase4_scripts/phase4_cycle4_probes.py
```
