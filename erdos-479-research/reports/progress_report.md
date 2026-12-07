# Progress Report — Erdős Problem 479 (Phases 1–4)

**Status:** `PARTIAL RESULTS — OPEN` (`Erdos479Statement` remains **`OPEN`** on $K_{\mathrm{remaining}}$)

## Summary Across Phases
- **Phases 1–2:** Closed $\{0, -1\} \cup \{\pm 2^i : i \ge 1\}$ (`erdos_479_known_infinite`), non-triviality `A(k) \setminus \{1\} \neq \emptyset`, finite-support / fixed-cofactor barriers, exact $\omega_o(n) \le 1$ classification (`A_le_one_infinite_iff`), Aurifeuillean $\omega_o = 2$ for $k = 2, 2^{2^s p^e}$, multi-prime strict bypasses (`k = 10, 12`), and Ngai–Lam–Wong / Alekseyev formalizations (**40** audited theorems).
- **Phase 3:** Proved $A_{=2}(2^{2^s})$ infinite for all $s \ge 0$, Carmichael/equal-order outside-support finiteness barriers, exact prime-power & composite adjoining iff, $\operatorname{ord}_{\operatorname{oddPart}(n)}(k) \to \infty$, 2-adic/gcd-order barriers for $\pm 2^i$, non-existence of linear cyclotomic bridges, fixed-$L$ prime-pool collapse, and `erdos_479_reduced_to_remaining` (**59** audited theorems, `6534 jobs`).

## Phase 4 Cycle-by-Cycle Summary — Operation Universal Construction
- **Baseline & Probe:** Reproduced Phase 3 baseline (`6534 jobs`, `59` audited theorems) on branch `erdos-479-phase4`; probed all 12 `opencode` models (all quota-limited / unavailable) and executed Cycle 1–3 via parallel Antigravity `self` and `research` teams alongside exact Python scripts (`phase4_cycle1_probes.py`, `phase4_cycle2_probes.py`).
- **Cycle 1 (5 Research Groups + Refutations):**
  - Proved `H_adjoin` fails on $k = 0$ and $k = -2^{2^a}$ ($a \ge 1$) via General 2-Adic Descent; proposed weakened reductions.
  - Exposed 3 Capelli gaps in Phase 3's Prop 1.1, found counterexample $k = -3, u = 3, \varepsilon = 1, n = 5$ to Prop 2.1's `2^u > |k| + 2` bound, and proved the Bounded-Index Outside-Support Obstruction.
  - Derived exact order-divisibility laws, the two-large-order-primes barrier, non-coprime boosting laws, two-stage CRT repair compatibility, global parameterization impossibilities (polynomial, geometric, generalized Alekseyev), and the `{3, 6}` single-odd-prime theorem.
- **Cycle 2 (Synthesis, Refutation of $T_3$, and Audits):**
  - Formally disproved Phase 3 candidate $T_3$ across all $k \in K_{\mathrm{remaining}}$ once $2^n > |k|$; formulated non-circular `H_analytic` (`↔ H_pair`) and `H_analytic_anchored`.
  - Closed the Capelli norm-descent sub-gap (`B'(k) = 4(p_0 - 1) v_{p_0}(k)`) and separated monomial order bounds ($d=0, 1$ proved finite on `A k` vs. $d \ge 2$ Zsigmondy counterexample without `A k`).
  - Generalized even-base transfer to all even $m$ with $\forall \text{ odd } p \mid m,\, p - 1 \mid m$ and $\gcd(c, \operatorname{oddPart}(m)) = 1$.
- **Cycle 3 (Lean 4 Formalization & Independent Verification):**
  - Built 3 new Lean 4 modules (`WeakenedReductions.lean`, `CyclotomicObstructions.lean`, `SubclassClassification.lean`) and expanded `AxiomAudit.lean` from **59** to **111 audited declarations** (`lake build` **6540 jobs**, exit `0`, zero `sorry`, standard axioms only), reviewed by 3 independent reviewers.
- **Cycle 4 (Conditional Closure Hunt, Multiplicity Bounds & Mixed LTE Formalization):**
  - Proved why GRH+Artin, Schinzel H/Bateman–Horn, ABC, Mersenne/Wieferich primes, and covering systems do not close any subclass of $K_{\mathrm{remaining}}$; proved density-1 `|A(k) ∩ {n > 1}| ≥ r` via $\omega(2 - k)$.
  - Formalized 8 additional Cycle 4 theorems (`finite_mem_A_of_linear_order_dvd_v2_gcd`, `finite_mem_A_of_geometric_progression`, `finite_mem_A_of_orderOf_two_dvd_mul_pow_of_omegaO_le`, `even_or_odd_power_transfer_mem_A`, `odd_prime_pow_transfer_mem_A`, `even_or_odd_power_transfer_infinite`, `even_ne_zero_exists_two_gt_one_mem_A`, `mod_six_eq_five_exists_two_gt_one_mem_A`), expanding `AxiomAudit.lean` to **119 audited declarations** (`lake build` **6540 jobs**, exit `0`, standard axioms only).
