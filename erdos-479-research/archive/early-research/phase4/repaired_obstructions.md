# Phase 4 Repaired & Formalized Obstructions (`informal_obstructions.md` Errata + Repairs)

**Campaign:** Phase 4 — Operation Universal Construction (`erdos-479-phase4`)  
**Supersedes / Repairs:** [../phase3/informal_obstructions.md](../phase3/informal_obstructions.md) (`C-034`)  
**Lean 4 Formalizations:** `ProofGen/Erdos479/CyclotomicObstructions.lean`, `ProofGen/Erdos479/SubclassClassification.lean`  
**Audit Trail:** `erdos-479-research/agent_outputs/phase4/cycle1_groupBE_aurifeuillean_obstructions.md`, `cycle2_track2_obstruction_audit.md`

---

## Summary of Phase 3 Defects Found & Resolved in Phase 4

| Item | Phase 3 Text (`phase3/informal_obstructions.md`) | Defect Found in Phase 4 Audit | Phase 4 Resolution |
|---|---|---|---|
| **Prop 1.1 (Capelli)** | Claimed $\deg D \ge d / B(k)$ and primes $p \mid d/m'$ satisfy $p \le v_{p_0}(k)$, ignoring $u=0$ and prime-power exponents $v_p(d/m')$. | Concrete counterexamples to the $p \le v_{p_0}(k)$ claim (e.g., $k = -27, d = 6$ / $k = 5^5, d = 10$ for $p$-adic ramification via $p_0 - 1$, unproved prime-power exponents $v_p(d/m')$, and $u = 0$ breaking $d u \ge n/2$). | `[PROVED]` Repaired with exact bound $B'(k) := 4(p_0 - 1) v_{p_0}(k)$, full 3-case Vahlen–Capelli ramification/Kummer closure (Cases A, B, C), and separate $u = 0$ bound. |
| **Prop 2.1 (Exponential-Factor)** | Statement bound written `2^u > |k| + 2` instead of `2^{u-1} > |k| + 1`. | **Counterexample:** $k = -3, u = 3, \varepsilon = 1, n = 5$: $2^3 = 8 > |-3| + 2 = 5$ yet $2^3 - 1 = 7 \mid 2^5 - (-3) = 35$. Also Part 2 carried unneeded $n = M(2^u - \varepsilon)$ hypothesis. | `[FORMALIZED]` Replaced bound with exact `2^(u-1) > |k| + 1` in `exponential_factor_small_remainder_obstruction` and `mersenne_fermat_multiple_not_mem_A` (`CyclotomicObstructions.lean`). |
| **Prop 3.1 (Bounded-Fraction)** | Wrote $2^{c u + a^+}$ (negative exponent when $c < 0$) and restricted to primes $p$ with $m' = m / \gcd(c, m)$. | Negative integer exponent undefined in $\mathbb{N}$ if $c < 0$; prime restriction unnecessary. | `[FORMALIZED]` Generalized to **all odd composite moduli $M$** and fixed to $c \in \mathbb{N}$ via `(k * 2^{a^-})^m - 2^{a^+ m} \neq 0` in `finite_odd_of_bounded_fraction_order` (`CyclotomicObstructions.lean`). |
| **Prop 4.1 ($\Omega(n^2/\log|u|)$)** | Assumed unnecessary $n \in A(k)$ and stated asymptotic $2/3$ lower bound. | `n ∈ A k` unused; loose asymptotic can be made exact. | `[FORMALIZED]` Tightened unconditionally (no $A(k)$ hypothesis) to exact `2^(n - a - 1) < |u|^(2q + 1)` in `orderOf_two_pow_sub_lower_bound` (`CyclotomicObstructions.lean`). |

---

## 1. Repaired Proposition 1.1 (Capelli Polynomial-Factor Obstruction) `[PROVED]`

**Statement.** Let $k \in K_{\mathrm{remaining}}$, so $k = \pm 2^a k_{\mathrm{odd}}$ with odd prime $p_0 \mid k_{\mathrm{odd}}$ ($p_0 \ge 3$, $v_{p_0}(k) \ge 1$). Write $n = d u + r$ ($d \ge 1, u \ge 0, 0 \le r < d$). Define
$$B'(k) := 4 (p_0 - 1) v_{p_0}(k) \ge 8.$$
For every nonconstant factor $D(X) \in \mathbb{Z}[X]$ dividing $2^r X^d - k$ in $\mathbb{Z}[X]$:
1. $\deg D \ge d / v_{p_0}(k)$.
2. Factor $d = m' d'$ with $d' = \gcd(d, B'(k)) \le B'(k)$. Whenever $D(X)$ is irreducible over $\mathbb{Q}$, $D(X) = G(X^{m'})$ for some $G \in \mathbb{Z}[X]$ with $\deg G = (\deg D)/m' \ge 1$.
3. For every $k \in K_{\mathrm{remaining}}$, there exists $N_0(k)$ such that for all $n \ge N_0(k)$, any decomposition $n = d u + r$ ($0 \le r < d$) and any factor $D(X) \in \mathbb{Z}[X]$ of $2^r X^d - k$ with $\deg D \ge 1$ satisfy $|D(2^u)| > n$ (hence $D(2^u) \nmid n$).

**Complete Proof Closure (`cycle2_track2_obstruction_audit.md` §2.2):**
1. Write $D(X) = \sum_{j=0}^\delta a_j X^j$ ($a_\delta > 0, a_0 \ne 0$). Comparing leading and constant coefficients in $D(X) E(X) = 2^r X^d - k$ yields $a_\delta = 2^{r_1}$ ($0 \le r_1 \le r$) and $a_0 \mid k$. Multiplying root moduli $|\alpha| = (|k|/2^r)^{1/d}$ gives $|a_0|^d 2^{r\delta} = |k|^\delta 2^{r_1 d}$; taking $v_{p_0}$ gives $d\, v_{p_0}(a_0) = \delta\, v_{p_0}(k)$, so $v_{p_0}(a_0) \ge 1$ and $\delta \ge d / v_{p_0}(k)$.
2. Fix a prime $p \mid m'$ with $v_p(d) = e_p > E_p(k) := v_p(B'(k))$. Set $\gamma := \alpha^{p^{e_p}}$, $K_p := \mathbb{Q}(\gamma)$, $m'_p := p^{e_p - E_p(k)}$. Since $\gamma^{u_p} = k / 2^r$ ($p \nmid u_p$), ramification of $p_0$ in $K_p \subseteq \mathbb{Q}(\zeta_{u_p}, (k/2^r)^{1/u_p})$ divides $p_0^{t-1}(p_0 - 1) u_p$, so $v_p(e(\mathfrak{p}/p_0)) \le v_p(p_0 - 1)$ and $v_p(v_{\mathfrak{p}}(\gamma)) \le v_p(p_0 - 1) + v_p(v_{p_0}(k)) =: E_0(p)$.
   - **Case A ($p \ne p_0$ odd, $E_p = E_0(p)$):** $p_0$ is unramified in $F := K_p(\zeta_{p^{E_p}})$, so $\gamma \notin F^{p^{E_p+1}}$. Choosing maximal $s \le E_p$ with $\gamma = \gamma_0^{p^s}$ ($\gamma_0 \in F$) gives $\alpha^{p^{e_p - s}} = \omega \gamma_0 \notin F^p$, irreducible by Vahlen–Capelli, hence $[F(\alpha) : F] = p^{e_p - s}$ and $[\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'_p})] = m'_p$.
   - **Case B ($p = p_0$, $E_{p_0} = E_0(p_0) = v_{p_0}(v_{p_0}(k))$):** Pick maximal $s \le E_0$ with $\gamma = \gamma_0^{p_0^s}$ ($\gamma_0 \in K_{p_0} \setminus K_{p_0}^{p_0}$); then $\alpha^{p_0^{e - s}} = \omega \gamma_0$ with $\omega$ a primitive $p_0^t$-th root of unity ($0 \le t \le s$). Norming $N_{K_{p_0}(\omega)/K_{p_0}(\zeta_{p_0})}$ (when $t \ge 2$, using $K_{p_0}(\zeta_{p_0}) \cap \mathbb{Q}(\zeta_{p_0^t}) = \mathbb{Q}(\zeta_{p_0})$ since $p_0 \nmid e(\mathfrak{p}/p_0)$ in $K_{p_0}(\zeta_{p_0})/\mathbb{Q}(\zeta_{p_0})$) rules out $\omega \gamma_0 \in K_{p_0}(\omega)^{p_0}$, so Vahlen–Capelli yields $[\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'_{p_0}})] = m'_{p_0}$.
   - **Case C ($p = 2$, $E_2 = E_0(2) + 2$):** In $F := K_2(\zeta_{2^{E_2}})$, $p_0$ is unramified, $\gamma \notin F^{2^{E_0 + 1}}$, maximal $s \le E_0$ gives $\omega \gamma_0 \notin F^2$, and $i = \zeta_4 \in F \implies -4 = (2i)^2 \in F^2 \implies \omega \gamma_0 \notin -4 F^4$, so Vahlen–Capelli gives $[\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'_2})] = m'_2$.
   By CRT across all $p \mid m'$, $\alpha \mapsto \alpha^{m'}$ lowers the degree by $m'$, so $D(X) = G(X^{m'})$.
3. By (1)–(2) (applied to any irreducible factor of $D$, since $|D(2^u)| \ge |D_{\mathrm{irr}}(2^u)|$), if $u \ge 1$ then $n = d u + r < 2 d u \implies u m' > n / (2 B'(k))$ and $|D_{\mathrm{irr}}(2^u)| \ge (2^{u m'} - |k|)^{\deg G} \ge 2^{u m' - 1} > n$ for large $n$. If $u = 0$ ($n = r < d$), $2^{r_1} \ge (2^n / |k|)^{1/B'(k)}$ and $|\beta| \le 1/2$ (for $2^n \ge 2^{B'(k)} |k|$) with $\deg G \le d' \le B'(k)$ give $|D_{\mathrm{irr}}(1)| \ge (2^n / |k|)^{1/B'(k)} 2^{-B'(k)} > n$ for large $n$. $\square$

---

## 2. Formalized Propositions 2.1, 3.1, and 4.1 (`CyclotomicObstructions.lean`) `[FORMALIZED]`

All three repaired numerical/cyclotomic obstructions are now machine-verified in `ProofGen/Erdos479/CyclotomicObstructions.lean` with standard axioms only:
- **Repaired Prop 2.1:**
  - `exponential_factor_small_remainder_obstruction`: for $k \notin \{\pm 2^i : i \ge 0\}$, $\varepsilon \in \{1, -1\}$, and $u \ge 1$ with $|k| + 1 < 2^{u-1}$, we have $(2^u - \varepsilon) \nmid (2^n - k)$ unconditionally for **all** $n \in \mathbb{N}$ (via $2^n \equiv \varepsilon^q 2^r \pmod{2^u - \varepsilon}$ and $|\varepsilon^q 2^r - k| \le 2^{u-1} + |k| < 2^u - 1 \le |2^u - \varepsilon|$).
  - `mersenne_fermat_multiple_not_mem_A`: corollary — for $k \notin \{\pm 2^i : i \ge 0\}$, $u \ge 1$ with $|k| + 1 < 2^{u-1}$, and $\varepsilon \in \{1, -1\}$, no $n \in A(k)$ satisfies $(2^u - \varepsilon) \mid n$.
- **Repaired Prop 3.1:** `finite_odd_of_bounded_fraction_order`: for $k \notin \{0\} \cup \{\pm 2^i\}$, $m \ge 1$, $a \in \mathbb{Z}$, $\{M \in \mathbb{N} \mid \operatorname{Odd}(M) \wedge m \mid \operatorname{ord}_M(2) \wedge \exists c \in \mathbb{N},\ 2^{c(\operatorname{ord}_M(2)/m) + a^+} \equiv k \cdot 2^{a^-} \pmod M\}$ is finite.
- **Tightened Prop 4.1:** `orderOf_two_pow_sub_lower_bound`: for odd $|u| \ge 3$ and $n > a$ with $2^{n - a - 1} > |u| + 1$, setting $M = |2^{n-a} - u|$, $d = \operatorname{ord}_M(2)$, $q = d / (n - a)$, we have $q \ge 1$ and $2^{n - a - 1} < |u|^{2q + 1}$.
