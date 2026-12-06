# Open Questions and Exact Mathematical Bottlenecks — Erdős Problem 479 (Phase 4)

## 1. Primary Open Problem
- **Erdős Problem 479 (`C-001`):** Prove or disprove that $A(k) = \{n \ge 1 : n \mid 2^n - k\}$ is infinite for every fixed integer $k \in K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$.
- By `erdos_479_reduced_to_weakened` (`WeakenedReductions.lean`, strictly weaker than Phase 3's `erdos_479_reduced_to_remaining`), proving `Erdos479Statement` reduces strictly to establishing, for every $k \in K_{\mathrm{remaining}}$, at least one of:
  1. **`H_seeded_noncoprime_adjoin k`:** There exists a nonempty subset $P \subseteq A(k)$ such that every $n \in P$ admits some $Q > 1$ with $n \cdot Q \in P$;
  2. **`H_multi_pair k`:** For every bound $B$, there exist a prime-power cofactor $2^a \mid k$ and a finite nonempty set $P$ of primes $> B$ with exponents $e_p \ge 1$ such that $\prod_{p \in P} p^{e_p}$ satisfies the exact CRT compatibility conditions mod every $p \in P$ (`two_pow_mul_prod_prime_pow_mem_A_iff_orderOf`); or
  3. **`H_analytic_anchored k`:** There exists a fixed seed $n_0 \in A(k)$ such that for every bound $B$, there exist distinct odd primes $p, q > B$ not dividing $2 n_0$ satisfying shifted-exponential compatibility mod $p$, mod $q$, and $p q \equiv 1 \pmod{\operatorname{ord}_{\operatorname{oddPart}(n_0)}(k)}$.

## 2. Refuted & Obstructed Strategies (Phases 2–4)
1. **Universal $\mathcal{H}_{\mathrm{adjoin}}$ as a Necessary Condition:** Formally refuted (`not_H_adjoin_zero`, `not_H_adjoin_neg_two_pow_pow` for $a \ge 1$, `not_H_pair_zero`).
2. **Phase 3 Candidate $T_3$ ($\operatorname{ord}_p(2) = 2^n$ with $p \mid 2^n - k$):** Formally refuted for every $k \in K_{\mathrm{remaining}}$ once $2^n > |k|$ (`not_T3_of_two_pow_gt_natAbs`).
3. **Bounded-Index & Order-Aligned Outside Support:** `finite_mem_A_of_bounded_index_outside_support` (generalizing Phase 3's equal-order and Carmichael barriers to bounded index $\operatorname{ord}_p(2)/\gcd(\operatorname{ord}_p(2), Q-1) \le C$).
4. **Linear & $d=1$ Monomial Order Bridges:** `finite_mem_A_of_linear_order_dvd_iff` (complete iff for $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A n + B$), `orderOf_two_dvd_oddPart_pow_imp_eq_one`, and `finite_mem_A_of_orderOf_two_dvd_mul_oddPart`.
5. **Repaired Capelli, Exponential-Factor, and Bounded-Fraction Obstructions:** Formalized/repaired in `CyclotomicObstructions.lean` and [repaired_obstructions.md](../phase4/repaired_obstructions.md), plus polynomial, geometric, generalized Alekseyev (`g(2^n)/m` with `g ∣ Y^D - 1`), and affine-exponential recurrence obstructions in `cycle1_groupDG_parameterization_recurrences.md`.
6. **Two-Large-Order-Primes Requirement:** `finite_mem_A_lt_two_large_order_primes` shows every infinite family for $k \in K_{\mathrm{remaining}}$ must maintain at least two odd primes with arbitrarily large $\operatorname{ord}_p(k)$ (and $\operatorname{ord}_p(2)$).

## 3. Residual Open Questions
1. **Simultaneous Shifted-Exponential Equidistribution (`H_analytic k` / `H_multi_pair k` / `H_analytic_anchored k`):** Showing that infinitely often $2^{2^a q} - k$ and $2^{2^a p} - k$ (or multi-prime CRT tuples) simultaneously have compatible prime factors above every bound $B$ for any fixed $k \in K_{\mathrm{remaining}}$.
2. **Residual $\pm 2^i$ Two-Prime Boundary ($A_{=2}(k)$):** `A_{=2}(2^i)` for $\omega_o(i) \ge 2$ (e.g., $i = 15$) and `A_{=2}(-2^i)` for $i \ge 1$ remain open (`gcd_orderOf_dvd_of_mem_A_*` and `two_adic_descent_neg_two_pow_empty` bound aligned constructions; note for $i = 2^a$, even $p = 3$ cannot coexist with single odd prime $> 3$ in $A(-2^{2^a})$).
3. **Monomial Order Bridges for $d \ge 2$ (`ord_{oddPart n}(2) ∣ A n^d`) Without Bounded $\omega_o(n)$:** While `d = 0, 1` (and bounded $\omega_o(n)$ for all $d \ge 1$) are proved finite (`finite_mem_A_of_orderOf_two_dvd_mul_oddPart`), unbounded-$\omega_o(n)$ with $d \ge 2$ remains open when $2 \mid A$ or $2 \mid k$.
4. **Seeded Even-Base Power Transfers Beyond $A(c)$:** `even_base_unified_power_transfer_infinite` establishes `A(c).Infinite → A(c^(2^r)).Infinite` for all even $c$, so resolving $A(c)$ for any even $c \in K_{\mathrm{remaining}}$ (such as $c = 6, 10, 12, 14$) would automatically resolve the entire infinite tower $c^{2^r}$.
