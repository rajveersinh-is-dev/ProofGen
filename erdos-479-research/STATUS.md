# Erdős Problem 479 — Research Status (Phases 1–4)

**Overall Status:** `PARTIAL RESULTS — OPEN`

**Last Updated:** 2026-12-06 (Phase 4 — Operation Universal Construction)

> **Honesty Gate:** Erdős Problem 479 (`erdos_479` / `Erdos479Statement`) remains **`OPEN`** for general $k \in K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$. In Phase 4 we proved that Phase 3's $\mathcal{H}_{\mathrm{adjoin}}$ fails on solved cases $k \in \{0\} \cup \{-2^{2^a} : a \ge 1\}$ and refuted Phase 3 candidate $T_3$, formalized the strictly weaker sufficient reduction `erdos_479_reduced_to_weakened`, repaired and formalized the cyclotomic/order obstructions, and proved sharp subclass/transfer theorems (including the `{3, 6}` single-odd-prime theorem and unified even-base power transfer), while confirming that simultaneous discrete-log compatibility across $K_{\mathrm{remaining}}$ remains genuinely open.

## Current Theorem & Verification Status
- **Target Theorem (`Erdos479Statement`):** `OPEN` for $k \in K_{\mathrm{remaining}}$.
- **Branch:** `erdos-479-phase4` (branched from verified Phase 3 `erdos-479-phase3` commit `573e2f6`).
- **Lean Toolchain (`ProofGen`):** `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`).
- **Full Project Build:** `lake build` (**6540 jobs**) verified at `exit 0`, zero errors, zero `sorry` warnings.
- **Axiom Footprint (`#print axioms`):** Verified `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]` across all **119** audited declarations in `ProofGen.Erdos479` (`erdos-479-research/formal/AxiomAudit.lean`); zero `sorryAx`, zero custom axioms.

## New Phase 4 Verified & Formalized Theorems
- **Weakened Criteria, Refutations & Analytic Reductions (`WeakenedReductions.lean`):**
  - `two_pow_mul_odd_gt_one_not_mem_neg_two_pow`, `not_H_adjoin_neg_two_pow_pow`, `not_H_adjoin_zero`, `not_H_pair_zero`: formal refutation of $\mathcal{H}_{\mathrm{adjoin}}$ on $k = 0$ and $k = -2^{2^a}$ ($a \ge 1$) via General 2-Adic Descent.
  - `not_T3_of_two_pow_gt_natAbs`: formal refutation of Phase 3 candidate $T_3$ ($\exists p \mid 2^n - k$ with $\operatorname{ord}_p(2) = 2^n$) for **every** $k \in K_{\mathrm{remaining}}$ once $2^n > |k|$.
  - `erdos_479_reduced_to_weakened`: reduces `Erdos479Statement` strictly to `H_seeded_noncoprime_adjoin k ∨ H_multi_pair k ∨ H_analytic_anchored k` on $K_{\mathrm{remaining}}$ (strictly weaker than `H_adjoin k ∨ H_pair k`), together with `H_analytic_iff_H_pair` and non-coprime boosting (`adjoin_odd_prime_pow_boost_iff`, `adjoin_two_pow_boost_iff`).
- **Repaired & Strengthened Cyclotomic/Order Obstructions (`CyclotomicObstructions.lean` & `research/phase4/repaired_obstructions.md`):**
  - `finite_mem_A_of_bounded_index_outside_support`: finiteness on $K_{\mathrm{remaining}}$ whenever outside-support primes satisfy $\operatorname{ord}_p(2) / \gcd(\operatorname{ord}_p(2), Q - 1) \le C$.
  - `exponential_factor_small_remainder_obstruction`, `mersenne_fermat_multiple_not_mem_A`, `finite_odd_of_bounded_fraction_order`, `orderOf_two_pow_sub_lower_bound`: machine-verified formalizations of repaired Propositions 2.1 ($2^{u-1} > |k| + 1$), 3.1 (composite odd $M$), and 4.1 ($2^{n-a-1} < |u|^{2q+1}$), plus repaired Capelli bound $B'(k) = 4(p_0 - 1) v_{p_0}(k)$.
  - `finite_mem_A_of_linear_order_dvd_iff`: complete **iff** characterization of finite vs. infinite solutions with $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A n + B$ across all $k \notin \{0, 1\}$ and $A \ne 0$.
  - `orderOf_two_dvd_oddPart_pow_imp_eq_one`, `oddPart_minFac_dvd_of_orderOf_two_dvd_mul_pow`, `finite_mem_A_of_orderOf_two_dvd_mul_oddPart`, `finite_mem_A_of_linear_order_dvd_v2_gcd`, `finite_mem_A_of_geometric_progression`, `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le`: unconditional odd-modulus collapse $\operatorname{ord}_m(2) \mid m^d \implies m = 1$, $d = 1$ monomial finiteness, $(v_2, \gcd)$ linear bridge, geometric-progression impossibility, and general $d \ge 0$ monomial finiteness under bounded $\omega_o(n) \le R$.
- **Multi-Prime Orders, Subclass Classification & Unified Transfers (`SubclassClassification.lean`):**
  - `orderOf_k_eq_orderOf_two_div_gcd_of_mem_A`, `finite_mem_A_of_orderOf_k_le`, `finite_mem_A_of_orderOf_two_le`, `finite_mem_A_lt_two_large_order_primes`, `finite_mem_A_lt_two_large_order_two_primes`: exact order-divisibility laws and two-large-order-primes requirement on $K_{\mathrm{remaining}}$.
  - `non_coprime_two_pow_mul_mem_A_iff`, `non_coprime_odd_prime_pow_mul_mem_A_iff`, `two_stage_crt_repair_compat_iff`: non-coprime boosting iff laws and two-stage CRT repair compatibility $Q_1 \equiv 1 \pmod{\gcd(d_0, D_1)}$.
  - `A_inter_omegaO_eq_one_empty_iff` & `A_inter_omegaO_eq_one_empty_remaining_iff` (**`{3, 6}` Theorem**): $A(k) \cap \{n : \omega_o(n) = 1\} = \emptyset \iff k \in \{0, 1, 3, 6\}$ (on $K_{\mathrm{remaining}}$, $\iff k \in \{3, 6\}$).
  - `even_base_unified_power_transfer_infinite` & `even_base_two_pow_transfer_infinite`: unified even-base power transfer $A(c).\mathrm{Infinite} \implies A(c^m).\mathrm{Infinite}$ (all even $c$, even $m$ with $\forall \text{ odd } p \mid m,\, p-1 \mid m$, $\gcd(c, \operatorname{oddPart}(m)) = 1$; specializing to all $m = 2^r$).
  - `even_or_odd_power_transfer_mem_A`, `odd_prime_pow_transfer_mem_A`, `even_or_odd_power_transfer_infinite`: mixed LTE + Euler power transfers unifying arbitrary $c \in \mathbb{Z}$ with odd prime divisors $p \mid t$ (`p^r * t ∈ A(c^(p^r))`) and Euler primes (`p - 1 ∣ m ∧ ¬ p ∣ c`).
  - `even_ne_zero_exists_two_gt_one_mem_A` & `mod_six_eq_five_exists_two_gt_one_mem_A`: unconditional existence of $\ge 2$ distinct nontrivial solutions ($n > 1$) in $A(k)$ for all even $k \ne 0$ and all $k \equiv 5 \pmod 6$ (covering $2/3$ of $\mathbb{Z}$).
