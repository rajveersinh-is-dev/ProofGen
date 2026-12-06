# Phase 4 Cycle 2 — Track 2: Obstruction Repair, Polynomial Order Bridges & Lean-4 Formalizability Audit

**Date:** 2026-12-06  
**Scope:**
1. Exact soundness and boundary audit of `orderOf (2 : ZMod (oddPart n)) ∣ (oddPart n)^d` and `∣ A * (oddPart n)^d` (`StructuralBarriers.lean`, Group D/G).
2. Phase 4 update assessment for `erdos-479-research/research/phase3/informal_obstructions.md` and line-by-line verification (plus sub-gap closure) of the Group B/E repairs (Props 1.1, 2.1, 3.1, 4.1, especially the Capelli constant $B'(k) = 4(p_0 - 1) v_{p_0}(k)$).
3. Exact Lean-4 formalizability check against `ProofGen/Erdos479/*.lean` (Lean `v4.36.0` / Mathlib `v4.36.0`) for all six target declarations from Groups B/E and D/G.

**Epistemic Key:** Every claim is tagged `[PROVED]`, `[CONJECTURED]`, `[HEURISTIC]`, `[REFUTED]`, or `[OPEN/OBSTRUCTED]`.

---

## 1. Task 1: Monomial Order-Divisibility `orderOf (2 : ZMod (oddPart n)) ∣ (oddPart n)^d` and `∣ A * (oddPart n)^d`

### 1.1 Pure Odd-Modulus Collapse (`orderOf (2 : ZMod m) ∣ m^d → m = 1`)

**Theorem 1.1 (`[PROVED]`, Unconditional Odd-Modulus Collapse).**  
*For every odd positive integer $m$ (`Odd m`) and every $d \in \mathbb{N}$ (including $d = 0$),*
$$\operatorname{ord}_m(2) \mid m^d \implies m = 1.$$
*In particular, for every $n > 0$ and $d \in \mathbb{N}$, $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid (\operatorname{oddPart}(n))^d \implies \operatorname{oddPart}(n) = 1$ (so $n = 2^{v_2(n)}$).*

*Proof.*
- Note that `Odd m` already implies $m \ge 1$ ($0$ is even). If $d = 0$, $\operatorname{ord}_m(2) \mid 1 \implies 2 \equiv 1 \pmod m \implies m \mid 1 \implies m = 1$.
- Assume for contradiction that $m > 1$, and set $p := m.\mathrm{minFac}$.
- Since $m > 1$ and $m$ is odd, $p$ is an odd prime ($p \ge 3$) dividing $m$.
- Applying the ring homomorphism `ZMod.castHom (p ∣ m) (ZMod p) : ZMod m →+* ZMod p` to $(2 : \mathrm{ZMod}\ m)^{\operatorname{ord}_m(2)} = 1$ gives $(2 : \mathrm{ZMod}\ p)^{\operatorname{ord}_m(2)} = 1$, hence
  $$\operatorname{ord}_p(2) \mid \operatorname{ord}_m(2) \mid m^d.$$
- Since $p$ is an odd prime, $(2 : \mathrm{ZMod}\ p) \ne 0$, so Fermat's Little Theorem gives $\operatorname{ord}_p(2) \mid p - 1$.
- Because $p = m.\mathrm{minFac}$, every prime factor of $m$ is $\ge p$, whereas every prime factor of $p - 1 \ge 2$ is $\le p - 1 < p$. Hence $\gcd(m, p - 1) = 1$, and thus $\gcd(m^d, p - 1) = 1$.
- Therefore $\operatorname{ord}_p(2) \mid \gcd(m^d, p - 1) = 1$, forcing $(2 : \mathrm{ZMod}\ p) = 1$ and $p \mid 1$, contradicting `p.Prime`. Thus $m = 1$. $\square$

**Corollaries for $n \in A(k)$ (`[PROVED]`):**
1. **Odd $k$ (`k % 2 = 1`):** By `odd_of_mem_A_of_odd` (`LocalObstructions.lean` L30), $n \in A(k) \implies \mathrm{Odd}\ n \implies \operatorname{oddPart}(n) = n$, so Theorem 1.1 yields $\{n \in A(k) : \operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid n^d\} \subseteq \{1\}$ (matching Group D/G Theorem 2.3). Note that $n \in A(k)$ is only needed to deduce `Odd n`; Theorem 1.1 itself requires no $A(k)$ membership.
2. **Any $k \ne 0$ (including even $k$):** If $n \in A(k)$ and $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid (\operatorname{oddPart}(n))^d$, then Theorem 1.1 forces $\operatorname{oddPart}(n) = 1$, so $n = 2^{v_2(n)}$. By `two_pow_dvd_k_of_mem_A` (`LocalObstructions.lean` L43), $n \mid |k|$, so $\{n \in A(k) : \operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid (\operatorname{oddPart}(n))^d\}$ is **finite** (subset of divisors of $|k|$) for **every** $k \ne 0$!  
   *(Contrast $k = 0$: $2^a \in A(0)$ for all $a \ge 1$, so the set is $\{2^a : a \ge 1\}$ — infinite, yet $\operatorname{oddPart}(n) = 1$ still holds for every element.)*

---

### 1.2 Generalization to $\operatorname{ord}_m(2) \mid A \cdot m^d$ and $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid n^d$ (Even $k$)

When $2 \mid n$ ($n = 2^a m$, $m = \operatorname{oddPart}(n)$), $n^d = 2^{a d} m^d$ introduces a power of $2$ in the coefficient $A := 2^{a d}$, so $\operatorname{ord}_m(2)$ can be divisible by $2$ (or more generally by prime factors of $A$). Let us isolate **only** what is 100% sound.

**Proposition 1.2 (`[PROVED]`, Bounding `m.minFac` Without `n ∈ A k`).**  
*Let $m$ be an odd integer with $m > 1$, and let $A \ge 1, d \ge 0$ be integers. If $\operatorname{ord}_m(2) \mid A \cdot m^d$, then $p := m.\mathrm{minFac}$ satisfies*
$$\operatorname{ord}_p(2) \mid A, \qquad \text{hence} \qquad p \mid 2^A - 1 \quad \text{and} \quad p \le 2^A - 1.$$
*In particular:*
1. *If $\operatorname{ord}_m(2) \mid 2^b \cdot m^d$ ($m > 1$ odd, $b \ge 1$), then $\operatorname{ord}_{m.\mathrm{minFac}}(2) = 2^t$ for some $1 \le t \le b$, so $m.\mathrm{minFac}$ divides the Fermat number $F_{t-1} = 2^{2^{t-1}} + 1$ (and divides $2^{2^b} - 1$).*
2. *If $n \in A(k)$ with $k \ne 0$ and $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid n^d$ (with $\operatorname{oddPart}(n) > 1$), then since $2^{v_2(n)} \le |k|$ (`two_pow_dvd_k_of_mem_A`), $A := 2^{d \cdot v_2(n)} \le |k|^d$, so $(\operatorname{oddPart}(n)).\mathrm{minFac} \mid 2^{|k|^d} - 1$.*

*Proof.* Just as in Theorem 1.1, $p = m.\mathrm{minFac}$ is an odd prime with $\operatorname{ord}_p(2) \mid \operatorname{ord}_m(2) \mid A \cdot m^d$, $\operatorname{ord}_p(2) \mid p - 1$, and $\gcd(m^d, p - 1) = 1$, so $\operatorname{ord}_p(2) \mid A$. Since $A \ge 1$, $2^A - 1 \ge 1$ and $p \mid 2^{\operatorname{ord}_p(2)} - 1 \mid 2^A - 1$. For (1), $\operatorname{ord}_p(2) \mid 2^b$ and $\operatorname{ord}_p(2) \ne 1$ (since $p$ is odd) forces $\operatorname{ord}_p(2) = 2^t$ with $1 \le t \le b$, whence $p \mid 2^{2^t} - 1 = (2^{2^{t-1}} - 1)(2^{2^{t-1}} + 1)$ and $p \nmid 2^{2^{t-1}} - 1$, so $p \mid 2^{2^{t-1}} + 1$. $\square$

**Critical Question: Does $\operatorname{ord}_m(2) \mid A \cdot m^d$ bound ALL prime factors of $m$ (via `finite_mem_A_of_bounded_order_exponent` or otherwise)?**

Let us separate the regimes rigorously:

1. **Without `n ∈ A k` (`A ≥ 2, d ≥ 1`):** `[REFUTED]` **No!** The `m.minFac` bound does **not** bound all prime factors of $m$.
   - *Explicit infinite counterexample family:* Fix $A \ge 2, d \ge 1$. Pick any odd prime $p_1 \mid 2^A - 1$ (exists since $2^A - 1 \ge 3$ is odd) and set $m_1 := p_1$, so $\operatorname{ord}_{m_1}(2) \mid A \mid A m_1^d$. Wait: if $A = 2, d = 1, p_1 = 3$, note $A m_1^d = 6$, where $2^6 - 1 = 63 = 3^2 \cdot 7$ has no primitive prime divisor, so for $(A, d, p_1) = (2, 1, 3)$ take $p_2 = 7$ ($\operatorname{ord}_7(2) = 3 \mid 2 \cdot 3$, $m_2 = 21$, then $A m_2 = 42 > 6$). In general, once $A m_r^d > 6$ (true at $r = 1$ unless $(A, d, p_1) = (2, 1, 3)$, and true at $r = 2$ with $m_2 = 21$ even then), Zsigmondy's theorem guarantees a primitive prime divisor $p_{r+1} \nmid m_r$ of $2^{A m_r^d} - 1$, giving $\operatorname{ord}_{p_{r+1}}(2) = A m_r^d$. Setting $m_{r+1} := m_r p_{r+1}$, we have
     $$\operatorname{ord}_{m_{r+1}}(2) = \operatorname{lcm}(\operatorname{ord}_{m_r}(2),\, A m_r^d) = A m_r^d \mid A m_{r+1}^d,$$
     producing infinitely many odd squarefree $m_r$ with $m_r.\mathrm{minFac} = p_1$ fixed and $\omega_o(m_r) = r \to \infty$!

2. **With `n ∈ A k`, Case $d = 0$ (`orderOf (2 : ZMod (oddPart n)) ∣ A`):** `[PROVED]` **YES — ALL prime factors and $n$ are bounded for all $k \notin \{-1, 0, 1\}$.**
   - Every prime $p \mid \operatorname{oddPart}(n)$ satisfies $\operatorname{ord}_p(2) \mid \operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A$ (hence $p \mid 2^A - 1$).
   - By `finite_mem_A_of_bounded_order_exponent` (`StructuralBarriers.lean` L342, for $k \notin \{0, -1\} \cup \{2^i\}$), OR directly by `finite_mem_A_of_primeFactors_subset` (`StructuralTheorems.lean` L86, for **all** $k \notin \{-1, 0, 1\}$, including $k = 2^i$) with $S := \mathrm{insert}\ 2\ (2^A - 1).\mathrm{primeFactors}$, the set $\{n \in A(k) : \operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A\}$ is **finite**.

3. **With `n ∈ A k`, Case $d = 1$ (`orderOf (2 : ZMod (oddPart n)) ∣ A * oddPart n`, or `∣ A * n`):** `[PROVED]` **YES — $m = \operatorname{oddPart}(n)$ and $n$ are bounded for all $k \notin \{-1, 0, 1\}$ (and for $k = -1$ when $A$ is odd).**
   - Let $n = 2^a m \in A(k)$ with $m = \operatorname{oddPart}(n)$ and $A \ge 1$.
   - First suppose $\operatorname{ord}_m(2) \mid A \cdot m$. Then in $\mathrm{ZMod}\ m$, $2^{A m} = 1$, so $2^{A n} = (2^{A m})^{2^a} = 1$. Since $m \mid n$ and $n \in A(k)$, $2^n \equiv k \pmod m$, whence
     $$k^A \equiv 2^{A n} \equiv 1 \pmod m \implies m \mid k^A - 1.$$
     Since $k \notin \{-1, 0, 1\}$ (or $k = -1$ with $2 \nmid A$), $k^A - 1 \ne 0$, bounding $m \le |k^A - 1|$ and $n = 2^a m \le |k| \cdot |k^A - 1|$ (`two_pow_dvd_k_of_mem_A`).
   - If instead $\operatorname{ord}_m(2) \mid A \cdot n = (A \cdot 2^a) \cdot m$, since $2^a \le |k|$ takes only finitely many values ($a \le v_2(k)$), applying the bound with $A' = A \cdot 2^a$ yields $m \mid k^{A \cdot 2^a} - 1 \ne 0$ for each $0 \le a \le v_2(k)$, again bounding $n$! (Note: this is strictly outside `finite_mem_A_of_bounded_order_exponent`, since it uses $2^n \equiv k \pmod m$ rather than a fixed exponent $L$.)

4. **With `n ∈ A k`, Case $d \ge 2$ and $\omega_o(n) \le R$ bounded:** `[PROVED]` **YES — finiteness holds for all $k \notin \{-1, 0, 1\}$ and $A \ne 0$** (Group D/G Theorem 2.4).
   - Inducting on the ordered odd prime factors $p_1 < p_2 < \dots < p_r$ ($r \le R$) of $m$: Proposition 1.2 applied to $m / \prod_{i < j} p_i^{e_i}$ gives $\operatorname{ord}_{p_j}(2) \mid A \cdot 2^{a d} \prod_{i < j} p_i^{d e_i}$, and `odd_prime_pow_dvd_k_pow_pred_sub_one` bounds $p_j^{e_j} \mid |k^{p_j - 1} - 1|$, yielding uniform tower-exponential bounds $L_1, \dots, L_R$. (At each step $j$, $\operatorname{ord}_{p_j}(2)$ is bounded by a constant depending on $j$, so `finite_mem_A_of_bounded_order_exponent` applies per index $j$, **not** uniformly in $j$.)

5. **With `n ∈ A k`, Case $d \ge 2$ and unbounded $\omega_o(n)$ ($2 \mid A$ or $2 \mid k$):** `[OPEN/OBSTRUCTED]`
   - Only $m.\mathrm{minFac}$ (and the $j$-th smallest prime factor for each fixed $j$) is bounded by Proposition 1.2 + `odd_prime_pow_dvd_k_pow_pred_sub_one`.
   - `finite_mem_A_of_bounded_order_exponent` **cannot** be applied because the bound on $\operatorname{ord}_{p_j}(2)$ grows tower-exponentially with $j = \omega_o(n)$, and $2^n \equiv k \pmod m$ only gives $k^{A m^{d-1}} \equiv 1 \pmod m$ (whose exponent still depends on $m$ when $d \ge 2$). Thus finiteness of $\{n \in A(k) : \operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A \cdot (\operatorname{oddPart}(n))^d\}$ (or $\mid A \cdot n^d$) for $d \ge 2$ without bounding $\omega_o(n)$ remains `[OPEN/OBSTRUCTED]`.

---

## 2. Task 2: Should `informal_obstructions.md` Be Updated in Phase 4, and Full Audit of the Capelli Repair

### 2.1 Should `informal_obstructions.md` Be Updated?

**Recommendation (`[PROVED]`):** **Yes — a Phase 4 update is required**, because `erdos-479-research/research/phase3/informal_obstructions.md` currently contains:
1. A **provably false inequality** in the *statement* of Proposition 2.1 (`2^u > |k| + 2` on L31, refuted by the concrete counterexample $k = -3, u = 3, \varepsilon = 1, n = 5 = 1 \cdot 3 + 2$, where $2^3 = 8 > |-3| + 2 = 5$ and $2^u - \varepsilon = 7 \mid 1^1 \cdot 2^2 - (-3) = 7$, yet $k = -3 \ne \pm 2^r$), whereas the *proof* on L36 uses $2^{u-1} > |k| + 1$ ($2^u > 2|k| + 2$);
2. **Three gaps in Proposition 1.1 Step 4** ($u = 0$ edge case; false claim that primes $p \mid d/m'$ satisfy $p \le v_{p_0}(k)$, refuted by $k = -27, d = 6$ and $k = 5^5, d = 10$; and unproved bounding of prime-power exponents $v_p(d/m')$ across intermediate cyclotomic extensions);
3. A **sign/negative-exponent bug in Proposition 3.1** (L44 writes $2^{c u + a^+}$ when $c$ can be negative) plus an unnecessary dependence of the bound on $c$ via $m' = m/\gcd(c,m)$ (raising directly to the $m$-th power is cleaner, uniform in $c$, and extends from primes $p$ to all odd composite moduli $M$);
4. An **unneeded hypothesis ($n \in A(k)$) and informal $2/3$ asymptotic in Proposition 4.1**, which tighten cleanly to the exact error-free inequality $2^{n-a-1} < |u|^{2q+1}$ for all $n > a$ with $2^{n-a-1} > |u| + 1$.

**Suggested repository handling:** Preserve `erdos-479-research/research/phase3/informal_obstructions.md` as an auditable Phase 3 record (`C-034`) with a short Phase 4 errata banner at the top, and publish the repaired, strengthened statements and proofs in `erdos-479-research/research/phase4/informal_obstructions_repaired.md` (or update `informal_obstructions.md` directly if Phase 4 treats it as the living obstruction reference).

---

### 2.2 Line-by-Line Verification of the Repaired Capelli Proof ($B'(k) = 4(p_0 - 1) v_{p_0}(k)$)

Let $k \in K_{\mathrm{remaining}}$, so $k$ has an odd prime factor $p_0 \mid k_{\mathrm{odd}}$ ($p_0 \ge 3$, $v_{p_0}(k) \ge 1$, $v_{p_0}(2) = 0$). Let $n = d u + r$ ($d \ge 1, u \ge 0, 0 \le r < d$), and let $D(X) \in \mathbb{Z}[X]$ be an irreducible factor of $2^r X^d - k$ of degree $\delta \ge 1$.

1. **Steps 1–3 (`deg D ≥ d / v_{p₀}(k)`) — `[PROVED]` (verbatim sound):**  
   Write $D(X) = \sum_{j=0}^\delta a_j X^j$ with $a_\delta > 0$ (WLOG by negating $D, E$ if needed) and $a_0 \ne 0$. Comparing leading/constant terms gives $a_\delta = 2^{r_1}$ ($0 \le r_1 \le r$) and $a_0 \mid k$. Multiplying root moduli $|\alpha| = (|k|/2^r)^{1/d}$ gives $|a_0|^d 2^{r\delta} = |k|^\delta 2^{r_1 d}$, and taking $v_{p_0}$ gives $d v_{p_0}(a_0) = \delta v_{p_0}(k)$, forcing $v_{p_0}(a_0) \ge 1$ and $\delta \ge d / v_{p_0}(k)$. (Holds for **all** nonconstant factors $D \in \mathbb{Z}[X]$, not only irreducible ones.)

2. **Definition of $E_p(k)$, $B'(k)$, $m'$, $d'$ — `[PROVED]`:**  
   For every prime $p$,
   $$E_p(k) := v_p(p_0 - 1) + v_p(v_{p_0}(k)) + \begin{cases} 2 & \text{if } p = 2, \\ 0 & \text{if } p \ne 2. \end{cases}$$
   Then $\prod_p p^{E_p(k)} = 4(p_0 - 1) v_{p_0}(k) =: B'(k) \ge 8$. Factor $d = m' d'$ with $v_p(d') = \min(v_p(d), E_p(k))$ and $v_p(m') = \max(0, v_p(d) - E_p(k))$. Thus $d' = \gcd(d, B'(k)) \le B'(k)$, and $m'$ and $d'$ are well-defined positive integers.

3. **Audit of the Vahlen–Capelli Step (`[ℚ(α) : ℚ(α^{m'_p})] = m'_p`) — `[PROVED]` after closing a compressed step in Group B/E:**  
   Fix a root $\alpha \in \mathbb{C}$ of $D(X)$ ($\alpha^d = c := k / 2^r$) and any prime $p \mid m'$. Write $d = p^{e_p} u_p$ with $p \nmid u_p$ and $e_p > E_p(k)$. Set $\gamma := \alpha^{p^{e_p}}$, $K_p := \mathbb{Q}(\gamma)$, and $m'_p := p^{e_p - E_p(k)} \ge p$.
   - *Ramification bound in $K_p$ (`[PROVED]`):* Since $\gamma^{u_p} = c$, $K_p \subseteq L_p := \mathbb{Q}(\zeta_{u_p}, c^{1/u_p})$. In $\mathbb{Q}(\zeta_{u_p})/\mathbb{Q}$, writing $u_p = p_0^t u'_p$ ($p_0 \nmid u'_p$), the ramification index of $p_0$ is $1$ ($t = 0$) or $\phi(p_0^t) = p_0^{t-1}(p_0 - 1)$ ($t \ge 1$, in which case $p \ne p_0$ since $p \nmid u_p$). In the Galois Kummer step $L_p / \mathbb{Q}(\zeta_{u_p})$, the degree divides $u_p$ (coprime to $p$). Hence for every prime $\mathfrak{p} \mid p_0$ in $K_p$, $v_p(e(\mathfrak{p}/p_0)) \le v_p(p_0 - 1)$. From $u_p v_{\mathfrak{p}}(\gamma) = e(\mathfrak{p}/p_0) v_{p_0}(k)$ and $p \nmid u_p$, we get
     $$v_p(v_{\mathfrak{p}}(\gamma)) \le v_p(p_0 - 1) + v_p(v_{p_0}(k)) =: E_0(p).$$
   - *Compressed step in Group B/E (`cycle1_groupBE` L134–135) — explicit closure:*  
     Group B/E invokes Vahlen–Capelli directly on $\gamma \in K_p$ (or $K_p(i)$) to deduce $[\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'_p})] = m'_p$. Note that **if $E_0(p) \ge 1$, $\gamma$ CAN be a $p^s$-th power in $K_p$ for some $1 \le s \le E_0(p)$** (so $X^{p^{e_p}} - \gamma$ is *not* irreducible over $K_p$), and $\alpha^{p^{e_p - s}} = \omega \gamma_0$ introduces a $p^s$-th root of unity $\omega$! Moreover, when $p = p_0$, adjoining $\zeta_{p_0^s}$ ramifies $p_0$, and when $p = p_0$ taking $K'_p = \mathbb{Q}(\alpha^{m'_p})$ can also ramify $p_0$ (e.g., for $k = 54 = 2 \cdot 3^3$, $p = p_0 = 3$, $E_0(3) = 1$, $\beta = 3 \cdot 2^{1/3}$ has $v_{\mathfrak{p}'}(\beta) = 3$ at $\mathfrak{p}' \mid 3$ in $\mathbb{Q}(2^{1/3})$).  
     Here is the **complete, gap-free closure** for all three cases:
     - **Case A ($p \ne p_0$, $p$ odd, so $E_p(k) = E_0(p)$):** Set $F := K_p(\zeta_{p^{E_p(k)}})$. Since $p \ne p_0$, $p_0$ is **unramified** in $\mathbb{Q}(\zeta_{p^{E_p(k)}})/\mathbb{Q}$, so for any $\mathfrak{P} \mid p_0$ in $F$, $v_p(v_{\mathfrak{P}}(\gamma)) \le E_0(p) = E_p(k)$. Thus $\gamma \notin F^{p^{E_p(k) + 1}}$. Let $0 \le s \le E_p(k)$ be maximal with $\gamma = \gamma_0^{p^s}$ ($\gamma_0 \in F$), so $\alpha^{p^{e_p - s}} = \omega \gamma_0$ with $\omega^{p^s} = 1$, hence $\omega \in F$. If $\omega \gamma_0 = \theta^p \in F^p$, then $\gamma = (\omega \gamma_0)^{p^s} = \theta^{p^{s+1}} \in F^{p^{s+1}}$, contradicting maximality of $s$. By Vahlen–Capelli over $F$ ($p$ odd), $X^{p^{e_p - s}} - \omega \gamma_0$ is irreducible over $F$, so $[F(\alpha) : F] = p^{e_p - s}$. Since $\alpha^{p^{e_p - s}} \in F$ and $m'_p = p^{e_p - E_p(k)} \mid p^{e_p - s}$, $[F(\alpha) : F(\alpha^{m'_p})] = m'_p$, forcing $[\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'_p})] = m'_p$.
     - **Case B ($p = p_0$, odd, so $E_{p_0}(k) = E_0(p_0) = v_{p_0}(v_{p_0}(k))$):** Note $p_0 \nmid u_{p_0}$, so $v_{p_0}(e(\mathfrak{p}/p_0)) = 0$ and $\gamma \notin K_{p_0}^{p_0^{E_0 + 1}}$. Let $0 \le s \le E_0$ be maximal with $\gamma = \gamma_0^{p_0^s}$ ($\gamma_0 \in K_{p_0} \setminus K_{p_0}^{p_0}$), so $\alpha^{p_0^{e - s}} = \omega \gamma_0$ for a primitive $p_0^t$-th root of unity $\omega$ ($0 \le t \le s$). We prove $\omega \gamma_0 \notin K_{p_0}(\omega)^{p_0}$:
       - If $t = 0$: $\omega = 1$, $\gamma_0 \notin K_{p_0}^{p_0}$.
       - If $t = 1$: if $\zeta_{p_0} \in K_{p_0}$, then $\omega \gamma_0 \in K_{p_0}^{p_0} \implies \gamma \in K_{p_0}^{p_0^{s+1}}$, contradiction. If $\zeta_{p_0} \notin K_{p_0}$, then $n_0 := [K_{p_0}(\zeta_{p_0}) : K_{p_0}] \mid p_0 - 1$ is coprime to $p_0$ and $K_{p_0}$ has no primitive $p_0$-th root of unity; taking $N_{K_{p_0}(\zeta_{p_0})/K_{p_0}}$ of $\omega \gamma_0 = \theta^{p_0}$ yields $1 \cdot \gamma_0^{n_0} = N(\theta)^{p_0}$, forcing $\gamma_0 \in K_{p_0}^{p_0}$ (since $\gcd(n_0, p_0) = 1$), contradiction.
       - If $t \ge 2$: every prime above $p_0$ in $K_{p_0}(\zeta_{p_0})$ has ramification index dividing $u_{p_0}(p_0 - 1)$ (coprime to $p_0$), whereas in $\mathbb{Q}(\zeta_{p_0^2})$ $p_0$ has ramification index $p_0(p_0 - 1)$. Hence $K_{p_0}(\zeta_{p_0}) \cap \mathbb{Q}(\zeta_{p_0^t}) = \mathbb{Q}(\zeta_{p_0})$, so $[K_{p_0}(\zeta_{p_0^t}) : K_{p_0}(\zeta_{p_0})] = p_0^{t-1}$ and $N_{K_{p_0}(\zeta_{p_0^t})/K_{p_0}(\zeta_{p_0})}(\omega) = \omega^{p_0^{t-1}} =: \zeta'_{p_0}$ (since $p_0$ is odd). If $\omega \gamma_0 = \theta^{p_0}$ in $K_{p_0}(\zeta_{p_0^t})$, taking $N_{K_{p_0}(\zeta_{p_0^t})/K_{p_0}(\zeta_{p_0})}$ gives $\zeta'_{p_0} \gamma_0^{p_0^{t-1}} = N(\theta)^{p_0}$, forcing $\zeta'_{p_0} \in K_{p_0}(\zeta_{p_0})^{p_0}$ and hence $\zeta_{p_0^2} \in K_{p_0}(\zeta_{p_0})$, impossible!  
       Thus $X^{p_0^{e - s}} - \omega \gamma_0$ is irreducible over $K_{p_0}(\omega)$ by Vahlen–Capelli, yielding $[\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'_{p_0}})] = m'_{p_0}$ as in Case A.
     - **Case C ($p = 2$, so $E_2(k) = E_0(2) + 2$):** Set $F := K_2(\zeta_{2^{E_2(k)}})$. Since $p_0$ is odd, $p_0$ is unramified in $\mathbb{Q}(\zeta_{2^{E_2(k)}})/\mathbb{Q}$, so $v_2(v_{\mathfrak{P}}(\gamma)) \le E_0(2)$ for all $\mathfrak{P} \mid p_0$ in $F$, hence $\gamma \notin F^{2^{E_0(2) + 1}}$. Choosing $0 \le s \le E_0(2)$ maximal with $\gamma = \gamma_0^{2^s}$ ($\gamma_0 \in F$), we get $\alpha^{2^{e_2 - s}} = \omega \gamma_0$ with $\omega^{2^s} = 1$, $\omega \in F$, and $\omega \gamma_0 \notin F^2$. Moreover, since $E_2(k) \ge 2$, $i = \zeta_4 \in F$, so $-4 = (2i)^2 \in F^2$, which means $-4 F^4 \subseteq F^2$ and therefore $\omega \gamma_0 \notin -4 F^4$ automatically! By Vahlen–Capelli over $F$, $X^{2^{e_2 - s}} - \omega \gamma_0$ is irreducible over $F$; since $e_2 - E_2(k) < e_2 - E_0(2) \le e_2 - s$, $m'_2 = 2^{e_2 - E_2(k)} \mid 2^{e_2 - s}$, yielding $[\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'_2})] = m'_2$.

4. **Assembling $D(X) = G(X^{m'})$ and Size Bounds ($u \ge 1$ and $u = 0$) — `[PROVED]`:**  
   - Since $[\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'_p})] = m'_p$ for each $p \mid m'$, $D(X) = G_p(X^{m'_p})$ for every $p \mid m'$; since $\gcd$-coprime prime powers $m'_p$ multiply to $m'$, $D(X) = G(X^{m'})$ with $\deg G = \delta / m' =: \delta_0 \ge 1$ and $d' = d/m' \le B'(k)$.
   - For $u \ge 1$: $r < d \le d u \implies n = d u + r < 2 d u \implies u m' \ge (d u)/B'(k) > n/(2 B'(k))$. Every root $\beta$ of $G$ satisfies $|\beta| = (|k|/2^r)^{1/d'} \le |k|$. Once $2^{u m'} \ge 2|k| + 2$, $|D(2^u)| = 2^{r_1} \prod |\beta - 2^{um'}| \ge (2^{um'} - |k|)^{\delta_0} \ge 2^{um' - 1} > n$ for all sufficiently large $n$.
   - For $u = 0$ ($n = r < d$): $2^{r_1} = |a_0| (2^n / |k|)^{\delta_0 / d'} \ge (2^n / |k|)^{1/B'(k)}$. Once $2^n \ge 2^{B'(k)} |k|$, every root $\beta$ of $G$ has $|\beta| = (|k|/2^n)^{1/d'} \le 1/2$, while $\delta_0 \le d' \le B'(k)$, so $|D(1)| \ge (2^n / |k|)^{1/B'(k)} \cdot 2^{-B'(k)} > n$ for all large $n$.

5. **Minor Fix to Group B/E Multivariate Strengthening (`cycle1_groupBE` L140) — `[PROVED]`:**  
   Group B/E writes "whenever $n - r \ge c n$ ($c > 0$, e.g. $r < \sum d_j u_j$)". Note that $0 \le r < \sum d_j u_j$ alone allows $r = \sum d_j u_j - 1$, where $n - r = 1$ (no linear lower bound $c n$!). The valid sufficient condition is **$r < \max_j d_j$ with $u_j \ge 1$** (which implies $r < \sum d_j u_j$ and $n - r = \sum d_j u_j > n/2$, i.e. $c = 1/2$), or $n - r \ge c n$ assumed explicitly.

---

### 2.3 Verification of Repairs to Propositions 2.1, 3.1, and 4.1 (`[PROVED]`)

- **Prop 2.1 (`2^{u-1} > |k| + 1` fix):** Confirmed `[PROVED]`. Replaces the false statement bound `2^u > |k| + 2` (counterexample $k = -3, u = 3, \varepsilon = 1, n = 5$) with `2^{u-1} > |k| + 1` and removes the unnecessary hypothesis $n = M(2^u - \varepsilon)$ in Part 2.
- **Prop 3.1 (odd composite strengthening):** Confirmed `[PROVED]`. Raising $2^{c u + a^+} \equiv k \cdot 2^{a^-} \pmod M$ directly to the $m$-th power yields $M \mid (k \cdot 2^{a^-})^m - 2^{a^+ m} \ne 0$ for any odd integer $M \ge 1$ uniformly in $c \in \mathbb{N}$ (resolving the negative-exponent bug for $c < 0$ via $c \bmod m$).
- **Prop 4.1 (exact bound `2^{n-a-1} < |u|^{2q+1}`):** Confirmed `[PROVED]`. Drops the unused $n \in A(k)$ hypothesis and replaces the asymptotic $2/3$ bound with $2^{n-a} - |u| > 2^{n-a-1} + 1$, giving $|t| \le |u|^q - 1$, $2^r \le |u|^{q+1} - 2$, and $2^{n-a} \le (|u|^q + 1)(|u|^{q+1} - 2) < 2 |u|^{2q+1}$ (valid since $q \ge 1 \implies q + 1 < 2q + 1$).

---

## 3. Task 3: Exact Lean-4 Formalizability Audit (`ProofGen.Erdos479`)

All six target declarations were checked against the existing `ProofGen/Erdos479/*.lean` API (`Lean v4.36.0` / `Mathlib v4.36.0`):
- `A`, `solutionSet` (`Statement.lean`),
- `two_pow_dvd_k_of_mem_A`, `odd_of_mem_A_of_odd` (`LocalObstructions.lean`),
- `finite_mem_A_of_primeFactors_subset` (`StructuralTheorems.lean`),
- `erdos_479_neg_one`, `erdos_479_two_pow` (`SpecialCases.lean`),
- `erdos_479_neg_two_pow` (`NegTwoPow.lean`),
- `pow_prime_pow_two_zmod` (`BoundedSupport.lean`),
- `outsideOddCofactor`, `insideCofactor`, `insideCofactor_mul_outsideOddCofactor`, `insideCofactor_le_max` [currently `private` in `TwoPrimeStructure.lean` L183],
- `oddPart`, `two_pow_mul_oddPart`, `not_two_dvd_oddPart`, `oddPart_pos`, `coprime_k_oddPart_of_mem_A` (`MultiPrimeExtensions.lean`),
- `finite_mem_A_of_linear_order_dvd`, `orderOf_two_dvd_pred_and_pow_sub_one` [currently `private` in `StructuralBarriers.lean` L57].

| Declaration | Verdict | Missing Hypotheses / Tweaks | Key Lean-4 Proof Route |
|---|---|---|---|
| `finite_mem_A_of_bounded_index_outside_support` (B/E Thm 2.1) | `[PROVED]` **100% formalizable as stated** | None (`hC : 1 ≤ C` is even optional, since `C = 0` yields empty outside support). Note: `insideCofactor_le_max` (`TwoPrimeStructure.lean` L183) and `orderOf_two_dvd_pred_and_pow_sub_one` (`StructuralBarriers.lean` L57) are `private`, so either expose them or put the theorem in `TwoPrimeStructure.lean` / `StructuralBarriers.lean`. | Split `Q = p ^ (n.factorization p) * Q'`, show `gcd d_p (Q - 1) = gcd d_p (Q' - 1)` from `Q - 1 = (Q' - 1) + Q' * (p^e - 1)` and `d_p ∣ p^e - 1`; use `pow_prime_pow_two_zmod` to get `(p : ℤ) ∣ 2^(c_p * M) - k^c_p ≠ 0`, bound `p ≤ 2^(C * Mmax) + k.natAbs^C`, and apply `finite_mem_A_of_primeFactors_subset`. |
| `exponential_factor_obstruction` (`prop2_1_identity_bound` & `prop2_1_pm_one_obstruction`) | `[PROVED]` **Formalizable** (minor refinement recommended for Part 1) | `prop2_1_pm_one_obstruction` is exact and gap-free as stated. `prop2_1_identity_bound` in Group B/E is valid as stated (`2^q ≤ k.natAbs` follows directly from `hid` whenever `ε.natAbs ≥ 2`), but lacks `hr : r < u` to imply finiteness of `u`; for full Prop 2.1 Part 1, add `hr : r < u` to deduce `2^u - ε.natAbs < (q + 1) * u` and `{u | ...}.Finite`. | Part 1: `Int.natAbs_pow` + `Int.natAbs_mul` on `hid`, and `2^u < (q + 1)*u + ε.natAbs` for finiteness. Part 2: Euclidean division `n = u * (n / u) + n % u`, `Int.ModEq` reduction `2^n ≡ ε^(n/u) * 2^(n%u) [ZMOD 2^u - ε]`, strict `natAbs` comparison via `hbound`, forcing `ε^(n/u) * 2^(n%u) - k = 0`. |
| `finite_odd_of_bounded_fraction_order` (B/E Prop 3.1) | `[PROVED]` **100% formalizable as stated** | None. Note: `Odd M` ensures `M ≠ 0`; `ZMod.intCast_zmod_eq_zero_iff_dvd` and `pow_orderOf_eq_one` work on `ZMod M` for composite `M` with zero extra `Fact` instances. | Define `D := (k * 2^a.natAbs)^m - (2^(a + a.natAbs).toNat)^m`. Show `D ≠ 0` by `Int.natAbs` + `Nat.dvd_prime_pow Nat.prime_two`. Raise the witness equation in `ZMod M` to `m`, rewrite `m * (d / m) = d` (`Nat.mul_div_cancel'`), apply `pow_orderOf_eq_one`, deduce `(M : ℤ) ∣ D`, hence subset of `Set.finite_Iic D.natAbs`. |
| `orderOf_two_pow_sub_lower_bound` (B/E Prop 4.1) | `[PROVED]` **100% formalizable as stated** | None (`hbig` + `hu_ge` already implies `4 ≤ n - a`, so `ha_lt` is even redundant, though nice for readability). No `Real.log` needed. | Prove `Odd M` and `1 < M`, hence `IsUnit (2 : ZMod M)` (`ZMod.unitOfCoprime 2 hcop`) and `0 < d`. Rule out `q = 0` via `M ≤ 2^d - 1 < M`. Write `u^q * 2^r - 1 = t * M`, show `t ≠ 0`, `t.natAbs < u.natAbs^q`, `2^r ≤ (t*u - 1).natAbs ≤ u.natAbs^(q+1) - 2`, and `2^(n-a) < 2 * u.natAbs^(2*q+1)` using `q + 1 < 2*q + 1`. |
| `finite_mem_A_of_linear_order_dvd_iff` (D/G Thm 2.1) | `[PROVED]` **100% formalizable as stated** | None (`hk1 : k ≠ 1` properly excludes `i = 0, k = 1` where `A 1 = {1}`). In the `(→)` contrapositive for `k = ± 2^i`, restrict to `n ≥ i` (still infinite since `A (±2^i)` is infinite via `erdos_479_two_pow`, `erdos_479_neg_one`, `erdos_479_neg_two_pow`). | `(←)`: reduce WLOG to `A_coeff ≥ 1` (`dvd_neg`), define `D := k^A_nat * 2^Bplus - 2^Bminus`, prove `D ≠ 0` outside the two exceptional cases (checking `(-1)^A_nat = 1 → 2 ∣ A_coeff`), then reuse `finite_mem_A_of_linear_order_dvd`'s bound. `(→)`: use `Nat.Coprime (oddPart n) (2^i)` (`not_two_dvd_oddPart`) so `oddPart n ∣ 2^(n-i) - 1` (or `2^(2*(n-i)) - 1`) for `n ≥ i`. |
| `finite_mem_A_of_linear_order_dvd_v2_gcd` (D/G Thm 2.2) | `[PROVED]` **100% formalizable as stated** | None (`hM : 1 ≤ M` is essential, since `Nat.gcd n 0 = n`). | Use `2^(n.factorization 2) ≤ k.natAbs` (`two_pow_dvd_k_of_mem_A`) and `Nat.gcd n M ≤ M` to embed into the finite union `⋃ a < k.natAbs + 1, ⋃ g ≤ M, S(k, A_fn a g, B_fn a g)`, each finite by `finite_mem_A_of_linear_order_dvd_iff` (or `finite_mem_A_of_linear_order_dvd` when `A_fn ≠ 0`). |

### Concrete Visibility Note for Lean Implementation (`[PROVED]`)
Before placing `finite_mem_A_of_bounded_index_outside_support` or `finite_mem_A_of_linear_order_dvd_iff` into a separate Lean module (e.g., `ProofGen/Erdos479/ObstructionRepairs.lean` or directly into `StructuralBarriers.lean` / `TwoPrimeStructure.lean`), note two existing `private` lemmas:
1. `insideCofactor_le_max` (`TwoPrimeStructure.lean` L183) — used by `finite_mem_A_of_bounded_index_outside_support`.
2. `orderOf_two_dvd_pred_and_pow_sub_one` (`StructuralBarriers.lean` L57) — used by `finite_mem_A_of_bounded_index_outside_support`.

If placed in `TwoPrimeStructure.lean` / `StructuralBarriers.lean` respectively (or after removing `private`), all six theorems can be formalized cleanly with standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
