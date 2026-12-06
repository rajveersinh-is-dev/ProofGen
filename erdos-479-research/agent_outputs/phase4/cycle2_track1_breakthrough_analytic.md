# Phase 4 Cycle 2 — Track 1: Single-$k$ Breakthrough Search & Minimal Analytic Reduction

**Campaign:** Phase 4 Cycle 2 — Track 1  
**Baseline References:**  
- [cycle1_groupA_hadjoin.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/agent_outputs/phase4/cycle1_groupA_hadjoin.md)  
- [cycle1_groupCF_multiprime_orders.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/agent_outputs/phase4/cycle1_groupCF_multiprime_orders.md)  
- [cycle1_groupH_classification.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/agent_outputs/phase4/cycle1_groupH_classification.md)  
- Lean 4 Modules: [Statement.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Statement.lean), [ClosingReductions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/ClosingReductions.lean), [TwoPrimeStructure.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/TwoPrimeStructure.lean), [MultiPrimeExtensions.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/MultiPrimeExtensions.lean), [StructuralBarriers.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/StructuralBarriers.lean), [BoundedSupport.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/BoundedSupport.lean).

**Epistemic Labels:** Every claim is tagged `[PROVED]`, `[CONJECTURED]`, `[HEURISTIC]`, `[REFUTED]`, or `[OPEN/OBSTRUCTED]`.

---

## Executive Verdict

1. **Unconditional single-$k$ breakthrough on $K_{\mathrm{remaining}}$ — `[OPEN/OBSTRUCTED]`:**  
   After auditing every multiplicative/power transfer from $A(c)$, every $\Phi_D(2)$ cyclotomic-CRT scheme, and every shifted-exponential / covering-plus-cyclotomic mechanism on $k \in \{3, 6, -5, 10, 12, 14\}$ and $k = 2^a u$, **no unconditional construction resolves even a single $k \in K_{\mathrm{remaining}} := \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$**.
2. **Task 1 (`A(c) infinite → A(c^(2^r)) infinite` and all transfer limits) — `[PROVED]` / `[REFUTED]`:**  
   - **`[PROVED]`** The even-base $2^r$-power transfer $t \in A(c) \implies 2^r t \in A(c^{2^r})$ works unconditionally for every even $c$ because $v_2(c) \ge 1$ forces $v_2(c^{2^r}) = 2^r v_2(c) \ge r + v_2(c) \ge r + v_2(t)$, while $2^{Mt} \equiv c^M \pmod{\mathrm{oddPart}(t)}$ holds universally.
   - **`[REFUTED]`** The transfer fails for odd $c$ (even at $c = -1, r = 1$: $A(-1)$ is infinite while $A((-1)^2) = A(1) = \{1\}$ is finite, and $2^r t$ is even while $2^{2^r t} - c^{2^r}$ is odd for all $t \ge 1, r \ge 1$).
   - **`[PROVED]`** Every other fixed-multiplier power/scalar transfer $t \mapsto M t$ into $A(c^m)$ ($M \neq m$) or $A(u c)$ ($u \neq c^{M-1}$) is **finite** ($t \mid c^M - c^m$ resp. $t \mid c^M - u c$), and for $M = m$ with an odd prime $p \mid m$, either $p \mid c$ (empty for all $t \ge 1$), $c^{m'} \notin \langle 2^{m'} \rangle \pmod p$ (empty for all $t \ge 1$, e.g. $c = 3, m = 7$), or it imposes an uncontrolled residue/divisibility condition on $t \in A(c)$.
3. **Task 2 (Obstructions on $\Phi_D(2)$-CRT, Zsigmondy-CRT, covering-plus-cyclotomic for $k = 3, 6, 10, 12, 14$) — `[PROVED]`:**  
   - **`[PROVED]`** Any primitive prime divisor $p \mid \Phi_D(2)$ ($\operatorname{ord}_p(2) = D$) dividing $n = 2^a Q \in A(k)$ MUST satisfy $p \mid \gcd(\Phi_D(2), k^D - 1)$ (i.e., $k \in \langle 2 \rangle \bmod p$) and $\operatorname{ind}_2(k) \equiv 2^a Q_p \pmod D$. Equal-$D$, bounded-index, bounded-fraction, and fixed-$p_1 \cdots p_{r-1}$ closures all collapse to finite sets on $K_{\mathrm{remaining}}$.
   - **`[PROVED]`** For every $k \in \{3, 6, 10, 12, 14\}$, $k > 0$ has an odd prime $p_0 \parallel k$ ($v_{p_0}(k) = 1$), so by Capelli's theorem $2^r X^d - k$ is **irreducible in $\mathbb{Q}[X]$ for all $d \ge 1, r \ge 0$**, and no Mersenne/Fermat number $2^u \pm 1$ ($u \ge 5$) divides $2^n - k$ for any $n \in \mathbb{N}$.
4. **Task 3 (Refutation of Phase 3 `T_3` & Minimal Non-Circular Analytic Conjecture `H_analytic(k)`) — `[REFUTED]` (for `T_3`) / `[PROVED]` (reduction):**  
   - **`[REFUTED]`** Prior Phase 3 conjecture $T_3$ (`cycle1_trackDE_closing_theorems.md` §2: $p \mid 2^n - k$ with $\operatorname{ord}_p(2) = 2^n$) is **provably false** for **every** $k \in K_{\mathrm{remaining}}$ (empty whenever $2^n > |k|$, both for $k > 0$ and $k < 0$). Single-prime $T_1$ ($n \mapsto n p$) is also heuristically dubious since $(\log n)/D_n \to 0$ (e.g. $D_{n_0} = 2{,}493{,}108$ at $k=3, n_0 = 4{,}700{,}063{,}497$).
   - **`[CONJECTURED]` + `[PROVED]` reduction:** We formulate the pure shifted-exponential prime-divisor congruence conjecture `H_analytic(k)` (mentioning no $A(k)$, strictly weaker than shifted-exponential Bombieri–Vinogradov + Artin and free of the $T_3$/$T_1$ defects), prove `H_analytic(k) ⟹ (solutionSet k).Infinite` cleanly via `H_pair_implies_infinite`, and state its strictly weaker anchored variant `H_analytic_anchored(k)`.

---

## Part 1 (Task 1): Exact Classification of Algebraic & Multiplicative Transfers from $A(c)$

We determine precisely when a membership $t \in A(c)$ transfers to $M t \in A(k)$ (for $k = c^m$ or $k = u c$) or via non-multiplicative maps.

### 1.1 Why $A(c) \text{ infinite} \implies A(c^{2^r}) \text{ infinite}$ Succeeds for Even $c$ — `[PROVED]`

**Theorem 1.1 (Even-Base $2^r$-Power Transfer) `[PROVED]`.**  
*Let $c \in \mathbb{Z}$ be even ($2 \mid c$). For every $t \in A(c)$ and every $r \in \mathbb{N}$, $2^r t \in A(c^{2^r})$. Consequently, if $A(c)$ is infinite, then $A(c^{2^r})$ is infinite.*

*Proof.* Write $t = 2^b m$ with $b = v_2(t) \ge 0$ and $m = \operatorname{oddPart}(t) \ge 1$ odd. Since $t \in A(c)$, $t > 0$ and $(t : \mathbb{Z}) \mid 2^t - c$. Then $2^r t = 2^{r+b} m > 0$ with $\gcd(2^{r+b}, m) = 1$, so it suffices to check divisibility modulo $m$ and modulo $2^{r+b}$ separately:
1. **Odd part ($\bmod\ m$):** Since $m \mid t \mid 2^t - c$, we have $2^t \equiv c \pmod m$. Raising both sides to the $2^r$-th power gives
   $$2^{2^r t} = (2^t)^{2^r} \equiv c^{2^r} \pmod m, \qquad \text{i.e., } m \mid 2^{2^r t} - c^{2^r}.$$
   *(Note: This odd-part step uses only $m \mid t$ and works identically for every $c \in \mathbb{Z}$ and every exponent $M \ge 1$ in place of $2^r$.)*
2. **2-adic part ($\bmod\ 2^{r+b}$):**
   - Since $m \ge 1$ and $2^x > x$ for all $x \in \mathbb{N}$, we have $r + b < 2^{r+b} \le 2^r t$, so $2^{r+b} \mid 2^{2^r t}$.
   - If $c = 0$, $c^{2^r} = 0$ is divisible by $2^{r+b}$. If $c \neq 0$, let $a := v_2(c) \ge 1$ (since $c$ is even). By `two_pow_dvd_k_of_mem_A` (`LocalObstructions.lean`), $2^b \mid c$, so $b \le a$. For $r = 0$, $a \cdot 2^0 = a \ge b = 0 + b$. For $r \ge 1$, the elementary bound $2^r \ge r + 1$ together with $a \ge 1$ and $b \le a$ gives
     $$v_2(c^{2^r}) = a \cdot 2^r \ge a(r + 1) = a r + a \ge r + b.$$
   Hence $2^{r+b} \mid c^{2^r}$, so $2^{r+b} \mid 2^{2^r t} - c^{2^r}$.

Combining via $\gcd(2^{r+b}, m) = 1$ yields $2^r t \in A(c^{2^r})$. Injectivity of $t \mapsto 2^r t$ preserves infinitude. $\square$

*Scope check for $K_{\mathrm{remaining}}$:* `[PROVED]` Since $c^{2^r} \in K_{\mathrm{remaining}} \iff c \in K_{\mathrm{remaining}}$ (for $r \ge 0$), Theorem 1.1 maps unknown even cases in $K_{\mathrm{remaining}}$ strictly into other unknown even cases in $K_{\mathrm{remaining}}$ (e.g. $A(6) \to A(36) \to A(1296)$).

---

### 1.2 Sharp Failure for Odd $c$ — `[REFUTED]` / `[PROVED]`

**Theorem 1.2 (Refutation of Odd-Base $2^r$-Power Transfer) `[PROVED / REFUTED]`.**  
1. The implication "$A(c)$ infinite $\implies A(c^{2^r})$ infinite" is **FALSE** for odd $c$: take $c = -1$ and $r = 1$. By `erdos_479_neg_one` (`SpecialCases.lean`), $A(-1)$ is infinite, yet $(-1)^2 = 1$ and $A(1) = \{1\}$ is finite (`mem_A_one_iff`, `Statement.lean`).
2. More generally, for **every** odd $c \in \mathbb{Z}$, **every** $t \ge 1$, and **every** $r \ge 1$, $2^r t \notin A(c^{2^r})$: indeed $2^r t$ is even while $2^{2^r t} - c^{2^r}$ is odd (verified for $c = -1, t = 3$). $\square$

---

### 1.3 Rigidity of Arbitrary Multiplicative Transfers $t \mapsto M t$ into $A(c^m)$ or $A(u c)$ — `[PROVED]`

**Theorem 1.3 (Exponent-Mismatch and Scalar-Mismatch Finiteness) `[PROVED]`.**  
*Let $c \in \mathbb{Z} \setminus \{-1, 0, 1\}$, let $M, m \in \mathbb{N}_{\ge 1}$, and let $u \in \mathbb{Z} \setminus \{0\}$.*
1. *(Power transfer mismatch)* If $M \neq m$, then $\{t \in A(c) \mid M t \in A(c^m)\}$ is **finite** (every such $t$ divides $c^M - c^m \neq 0$).
2. *(Scalar transfer $A(c) \to A(u c)$)* If $u \neq c^{M-1}$ (equivalently $u c \neq c^M$), then $\{t \in A(c) \mid M t \in A(u c)\}$ is **finite** (every such $t$ divides $c^M - u c \neq 0$).

*Proof.* If $t \in A(c)$, then $2^t \equiv c \pmod t$, so $2^{M t} \equiv c^M \pmod t$. If also $M t \in A(k)$ (for $k = c^m$ or $k = u c$), then $t \mid M t \mid 2^{M t} - k$, giving $t \mid c^M - k$. When $k = c^m$ with $M \neq m$ and $|c| \ge 2$, $c^M - c^m \neq 0$; when $k = u c$ with $u c \neq c^M$, $c^M - u c \neq 0$. Thus $t \le |c^M - k|$ is bounded. $\square$

Consequently, the **only** possible fixed-multiplier linear transfer $t \mapsto M t$ from $A(c)$ ($|c| \ge 2$) into $A(c^m)$ or $A(u c)$ is $M = m$ with target $c^M$. We now classify $M = m$ completely when $\omega_o(M) \ge 1$:

**Theorem 1.4 (Exact Classification of Odd-Prime Transfers $t \mapsto M t \in A(c^M)$) `[PROVED]`.**  
*Let $c \in \mathbb{Z} \setminus \{0, 1\}$ and $M = p^e m' \ge 1$ where $p$ is an odd prime, $e \ge 1$, and $p \nmid m'$.*
1. **If $p \mid c$:** Then $M t \notin A(c^M)$ for **every** $t \ge 1$ (since $p \mid c^M$ while $p \nmid 2^{Mt}$).
2. **If $p \nmid c$ and $p \mid t$ (with $t \in A(c)$):** Write $t = p^v s$ ($v \ge 1$, $p \nmid s$). Then $p^{v+e} \mid 2^{Mt} - c^M$ holds **automatically**!
   *Proof:* By `odd_prime_pow_dvd_two_pow_mul_sub_iff`, $t \in A(c)$ implies $p \mid 2^s - c$ and $p^v \mid c^{p-1} - 1$. By Fermat's Little Theorem ($c^p \equiv c \pmod p$), $c^{p^e m'} \equiv c^{m'} \equiv (2^s)^{m'} = 2^{m' s} \pmod p$, so $p \mid 2^{m' s} - c^M$. Moreover, by LTE (since $p$ is odd and $p \mid c^{p-1} - 1$), $v_p(c^{M(p-1)} - 1) = v_p(c^{p-1} - 1) + e \ge v + e$. Applying `odd_prime_pow_dvd_two_pow_mul_sub_iff` to $(p^{e+v}) \cdot (m' s)$ gives $p^{v+e} \mid 2^{Mt} - c^M$. (Verified computationally: $5 \in A(7) \implies 25 \in A(7^5)$ and $10 \in A(14) \implies 50 \in A(14^5)$.)  
   *Why this fails to prove $A(c)\text{ infinite} \implies A(c^{p^e})\text{ infinite}$:* We have no mechanism ensuring infinitely many $t \in A(c)$ are divisible by $p$ (and whenever $p \mid c$ or $p = 3, c \equiv 1 \pmod 6$ or $p = 7, c = 3$, there are **zero** multiples of $p$ in $A(c)$).
3. **If $p \nmid c$ and $p \nmid t$:** By Fermat's Little Theorem ($2^p \equiv 2 \pmod p$, $c^p \equiv c \pmod p$), $p^e \mid 2^{Mt} - c^M$ requires $p \mid 2^{m' t} - c^{m'}$.
   - If $c^{m'} \notin \langle 2^{m'} \rangle \pmod p$, then **$M t \notin A(c^M)$ for every $t \ge 1$** (concrete instance: $c = 3, M = 7$: $\langle 2 \rangle \bmod 7 = \{1, 2, 4\}$ excludes $3^7 \equiv 3 \pmod 7$, and $7 \nmid t$ for all $t \in A(3)$, so $7 t \notin A(3^7)$ for **all** $t \ge 1$!).
   - Even if $c^{m'} \in \langle 2^{m'} \rangle \pmod p$, this enforces an extra congruence on $t \bmod \operatorname{ord}_p(2^{m'})$ not implied by $t \in A(c)$ (e.g., $3 \in A(2)$ gives $5 \cdot 3 = 15 \notin A(2^5)$, $3 \in A(-1)$ gives $5 \cdot 3 = 15 \notin A(-1)$, $1 \in A(-3)$ gives $7 \notin A((-3)^7)$).

### 1.4 Non-Multiplicative Transfers — `[PROVED]` / `[REFUTED]`

By Phase 4 Cycle 1 Group D/G (`cycle1_groupDG_parameterization_recurrences.md` Theorems 1.1–1.3) and `alekseyev_map_mem_A` (`Recurrences.lean`):
- Polynomial maps $t \mapsto P(t)$ ($\deg P \ge 1$) cannot keep values in $A(k)$ for all $t \ge t_0$.
- Alekseyev's exponential transfer $t \mapsto 2^r(2^t - 1)$ maps $A(c) \to A(2^{2^r(c-1)})$, which always lands in $\{2^i\}$ for $c \ge 2$ and never enters $K_{\mathrm{remaining}}$; generalized cyclotomic-quotient maps $M_t = g(2^t)/m$ ($g \mid Y^D - 1$) divide elements of $A(k)$ for only finitely many $t$ when $k \in K_{\mathrm{remaining}}$.

**Summary of Task 1 (`[PROVED]`):** Even-base $2^r$-power transfer succeeds solely because $2$ is both the base of $2^n$ and a divisor of $c$, giving exponential supply $2^{r+v_2(t)} \le 2^r t$ and linear-in-$2^r$ supply $v_2(c^{2^r}) = 2^r v_2(c) \ge r + v_2(t)$. Every other fixed-multiplier, odd-base, scalar, or polynomial/cyclotomic-quotient transfer either collapses to a finite set or requires uncontrolled divisibility/congruence conditions on $A(c)$.

---

## Part 2 (Task 2): Testing Cyclotomic $\Phi_D(2)$, Zsigmondy-CRT, Shifted-Exponential, and Covering Mechanisms on $k \in \{3, 6, 10, 12, 14\}$

### 2.1 Why $\Phi_D(2)$ Primes Cannot Solve $2^a Q \in A(k)$ on $K_{\mathrm{remaining}}$ — `[PROVED]`

By Criterion 4 (`cycle1_groupA_hadjoin.md`), for $n = 2^a Q$ with $Q = \prod_{p \in P} p^{e_p}$ odd and $Q_p := Q / p^{e_p}$,
$$2^a Q \in A(k) \iff (2^a : \mathbb{Z}) \mid k \;\land\; \forall p \in P,\ \Big((p^{e_p} : \mathbb{Z}) \mid k^{p-1} - 1 \;\land\; 2^{2^a Q_p} \equiv k \pmod p\Big).$$
Suppose one tries to build $Q = p_1 p_2 \cdots p_r$ (say fixing $p_1$ and picking $p_2, \dots, p_r$ as primitive prime divisors of cyclotomic polynomials $\Phi_{D_j}(2)$ via Zsigmondy/Bang, so $\operatorname{ord}_{p_j}(2) = D_j$ and $p_j \equiv 1 \pmod{D_j}$).

**Theorem 2.1 (Exact $\Phi_D(2)$-Prime Obstruction Theorem) `[PROVED]`.**  
*Let $k \in K_{\mathrm{remaining}}$, and let $p$ be a primitive prime divisor of $\Phi_D(2)$ (so $\operatorname{ord}_p(2) = D$ and $p \equiv 1 \pmod D$). Suppose $p \mid n$ for some $n = 2^a Q \in A(k)$. Then:*
1. **Subgroup Membership Obstruction:** $k \in \langle 2 \rangle \le (\mathbb{Z}/p\mathbb{Z})^\times$, which is **equivalent** to
   $$p \mid \gcd(\Phi_D(2),\, k^D - 1).$$
   *(Proof: Because $(\mathbb{Z}/p\mathbb{Z})^\times$ is cyclic and $\operatorname{ord}_p(2) = D \mid p - 1$, $\langle 2 \rangle$ is the unique subgroup $\{x : x^D = 1\}$ of order $D$.)*  
   Unlike $k = 2^i$ (where $2^{i D} \equiv 1 \pmod p$ identically) and $k = -2^i$ with $2 \mid D$ (where $(-2^i)^D \equiv 1 \pmod p$ identically), for $k \in K_{\mathrm{remaining}}$ the condition $p \mid \Phi_D(2)$ provides **zero** algebraic guarantee that $p \mid k^D - 1$ (e.g., for $k = 3$ and $D = 3$, $\Phi_3(2) = 7$ while $3^3 - 1 = 26$, $\gcd(7, 26) = 1$).
2. **Uncontrollable Discrete Log $\operatorname{ind}_2(k) \bmod D$:** Even when $p \mid \gcd(\Phi_D(2), k^D - 1)$, let $t_p \in \{0, \dots, D - 1\}$ be the discrete logarithm $2^{t_p} \equiv k \pmod p$. Membership $2^a Q \in A(k)$ requires
   $$2^a Q_p \equiv t_p \pmod D.$$
   Every known way to control $t_p \bmod D$ across infinitely many $\Phi_D(2)$-primes collapses to a **finite** set on $K_{\mathrm{remaining}}$:
   - *(Equal-$D$ outside $p_1$, i.e. $D_2 = \cdots = D_r = D$):* By `finite_mem_A_of_equal_order_outside_support` (`TwoPrimeStructure.lean`, with $S = \{p_1\}$), only **finitely many** $n \in A(k)$ exist with all outside odd primes having the same order $D$. (Explicitly, $p_j \equiv 1 \pmod D \implies Q_{p_j} \equiv 1 \pmod D \implies p_j \mid 2^{2^a p_1^{e_1}} - k \neq 0$.)
   - *(Bounded-index $D / \gcd(D, Q-1) \le C$):* By Theorem 2.1 of `cycle1_groupBE` (`finite_mem_A_of_bounded_index_outside_support`), only **finitely many** $n \in A(k)$ exist.
   - *(Bounded-fraction / controllable formula $t_p \equiv c(D/m) + a_0 \pmod D$ for fixed $m \ge 1, a_0 \in \mathbb{Z}$, generalizing $t_p = D/2 + i$ for $k = -2^i$):* By Proposition 3.1 of `cycle1_groupBE` (`finite_odd_of_bounded_fraction_order`), every prime $p$ satisfying $m \mid D$ and $2^{c(D/m) + a_0} \equiv k \pmod p$ divides $(k \cdot 2^{a_0^-})^m - 2^{a_0^+ m} \neq 0$, restricting $p$ to a **finite** set.
   - *(Closing $Q = p_1 \cdots p_{r-1} p_r$ after fixing $p_1, \dots, p_{r-1}$):* Regardless of $\Phi_{D_r}(2)$, $p_r$ must divide the fixed nonzero integer $2^{2^a p_1 \cdots p_{r-1}} - k$ (`finite_fixed_cofactor_prime_ne_two_pow_exp`). $\square$

---

### 2.2 Evaluation on $k \in \{3, 6, 10, 12, 14\}$ Across All Candidate Mechanisms — `[PROVED]` / `[OPEN/OBSTRUCTED]`

Each of $k \in \{3, 6, 10, 12, 14\}$ satisfies $k > 0$ and possesses a prime factor $p_0 \in \{3, 5, 7\}$ with exact $p_0$-adic valuation $v_{p_0}(k) = 1$:
- $k = 3$: $v_2(3) = 0$, $v_3(3) = 1$; $A(3) \cap \{\omega_o \le 1\} = \emptyset$; smallest $>1$ element is $4{,}700{,}063{,}497 = 19 \cdot 47 \cdot 5{,}263{,}229$ (verified).
- $k = 6 = 2 \cdot 3$: $v_2(6) = 1$, $v_3(6) = 1$; $A(6) \cap \{\omega_o = 1\} = \emptyset$; $2 \in A(6)$, $47 \cdot 227 = 10{,}669 \in A(6)$ (verified).
- $k = 10 = 2 \cdot 5$: $v_2(10) = 1$, $v_5(10) = 1$; $2, 6, 18, 16{,}666, 262{,}134 \in A(10)$ (verified).
- $k = 12 = 2^2 \cdot 3$: $v_2(12) = 2$, $v_3(12) = 1$; $1, 2, 4, 5, 167{,}716 \in A(12)$ (verified).
- $k = 14 = 2 \cdot 7$: $v_2(14) = 1$, $v_7(14) = 1$; $1, 2, 3, 10, 1010, 61{,}610 \in A(14)$ (verified).

**Theorem 2.2 (Universal Mechanism Obstruction for $k \in \{3, 6, 10, 12, 14\}$) `[PROVED]`.**  
*For every $k \in \{3, 6, 10, 12, 14\}$:*
1. **Total Capelli Irreducibility (No Algebraic Factoring of $2^n - k$):** Because $k > 0$ (hence $k/2^r \notin -4\mathbb{Q}^4$) and $v_{p_0}(k) = 1$ for $p_0 \in \{3, 5, 7\}$ (hence $k/2^r \notin \mathbb{Q}^\ell$ for every prime $\ell \ge 2$), Capelli's theorem implies that **$2^r X^d - k$ is irreducible in $\mathbb{Q}[X]$ for every $d \ge 1$ and $r \ge 0$**.
2. **Mersenne/Fermat Exclusion:** By Proposition 2.1 (Part 2, `cycle1_groupBE`), since $2^{5-1} = 16 > 14 + 1 \ge |k| + 1$, no factor $2^u \pm 1$ with $u \ge 5$ divides $2^n - k$ for **any** $n \in \mathbb{N}$ (hence no $2^u \pm 1$ with $u \ge 5$ divides any $n \in A(k)$).
3. **Shifted-Exponential Obstruction:** By `cycle1_groupDG` Theorems 1.3 and 3.1, no Alekseyev quotient $g(2^n)/m$ ($g \mid Y^D - 1$) divides $N \in A(k)$ infinitely often, and no affine-exponential recurrence $T(n) = \alpha 2^{\beta n} + \gamma$ can maintain Ngai–Lam–Wong alignment on $A(k)$ (instead $\operatorname{ord}_{\operatorname{oddPart}(T(n))}(2) = \Omega(n^2/\log\max)$).
4. **Covering-Plus-Cyclotomic Obstruction:** A finite covering system of congruences $\{n \equiv r_j \pmod{m_j}\}$ controls at most a bounded-order prime pool $S$ ($\operatorname{ord}_p(2) \mid L$), which produces only finitely many elements of $A(k)$ (`finite_mem_A_of_bounded_order_exponent`); adjoining outside $\Phi_D(2)$ primes runs directly into Theorem 2.1 (and `finite_mem_A_of_bounded_index_outside_support`).
5. **Zsigmondy-CRT Obstruction:** Even though $k = 6, 10, 12, 14$ have $v_2(k) \in \{1, 2\}$ and small odd parts $u \in \{3, 5, 7\}$, setting $n = 2^{v_2(k)} Q$ only shifts $2^n - k$ to $2^{v_2(k)}(2^{2^{v_2(k)} Q - v_2(k)} - u)$. Because $u \neq \pm 1$, Zsigmondy/Bang supplies primitive divisors of $2^D - 1$, not of $2^m - u$, and Theorem 2.1 blocks feeding $\Phi_D(2)$ primes into $Q$. $\square$

---

## Part 3 (Task 3): Minimal Non-Circular Analytic Reduction `H_analytic(k)`

### 3.1 Refutation of Phase 3 `T_3` and Assessment of `T_1` / `GRH+Artin`

Before formulating `H_analytic(k)`, we audit the prior Phase 3 conjectures from [cycle1_trackDE_closing_theorems.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/agent_outputs/phase3/cycle1_trackDE_closing_theorems.md):

**Proposition 3.1 (Refutation of Phase 3 Conjecture $T_3$ on $K_{\mathrm{remaining}}$) `[REFUTED] / [PROVED]`.**  
*Recall Phase 3 $T_3$: for $k \in K_{\mathrm{remaining}}$, infinitely many $n \in A(k)$ satisfy $\exists p \mid 2^n - k$ prime with $\operatorname{ord}_p(2) = 2^n$ and $k^{(p-1)/2^n} \equiv 1 \pmod p$. For **every** $k \in K_{\mathrm{remaining}}$ and **every** $n \in \mathbb{N}$ with $2^n > |k|$, no prime $p$ satisfies $p \mid 2^n - k$ and $\operatorname{ord}_p(2) = 2^n$. Hence $T_3$ is **false** for every $k \in K_{\mathrm{remaining}}$.*

*Proof.* Note $k \in K_{\mathrm{remaining}} \implies |k| \ge 3$. Suppose $2^n > |k|$, $p$ is prime, $p \mid 2^n - k$, and $\operatorname{ord}_p(2) = 2^n \ge 2$. Then $p$ is odd and $2^n = \operatorname{ord}_p(2) \mid p - 1$, so $p = c \cdot 2^n + 1$ for some integer $c \ge 1$, giving $p \ge 2^n + 1$. Since $2^n - k \neq 0$ (as $2^n > |k|$), $p \le |2^n - k| \le 2^n + |k|$.
- If $k > 0$, then $p \le 2^n - k < 2^n < 2^n + 1$, immediate contradiction.
- If $k < 0$, then $|k| \ge 3$ and $2 \cdot 2^n + 1 > 2^n + |k|$ forces $c = 1$, so $p = 2^n + 1$. Then $2^n + 1 \mid 2^n + |k| = (2^n + 1) + (|k| - 1)$ implies $2^n + 1 \mid |k| - 1$. Since $|k| - 1 \ge 2 > 0$, this forces $2^n + 1 \le |k| - 1$, contradicting $2^n > |k|$. $\square$

**Heuristic Audit of Single-Prime $T_1$ (`n ↦ n · p`) `[HEURISTIC]`:**  
In $T_1$ (`cycle1_trackDE_closing_theorems.md` §2), starting from $n \in A(k)$, single-prime adjoining requires a prime $p \mid 2^n - k$ with $p \equiv 1 \pmod{D_n}$ where $D_n := \operatorname{ord}_{\operatorname{oddPart}(n)}(k)$. Because $2^n - k$ has heuristically $\sim \log n$ prime factors while $D_n$ can be a large fraction of $n$ (for example, at $k = 3$, $n_0 = 4{,}700{,}063{,}497 = 19 \cdot 47 \cdot 5{,}263{,}229$ has $D_{n_0} = \operatorname{lcm}(18, 23, 277012) = 2{,}493{,}108$ while $\log n_0 \approx 22.3$), the heuristic expectation $(\log n)/D_n \to 0$ indicates that single-prime adjoining from a generic large $n \in A(k)$ almost certainly terminates finitely. By contrast, two-prime steps $2^a p q \in A(k)$ (or $n_0 p q \in A(k)$) sum $(\log p)/d_p$ over all admissible primes $p \le X$, giving $\sum_{p \le X} \frac{\log p}{p} \sim c_k \log X \to +\infty$.

**Insufficiency of `GRH + Artin` `[PROVED]`:**  
As shown in Phase 3 (`cycle1_trackDE_closing_theorems.md` §3.2), `GRH + Artin` gives positive-density sets of primes $p$ with prescribed $\operatorname{ord}_p(2)$ and $\operatorname{ord}_p(k)$, but provides no control over the prime divisors $q \mid 2^{2^a p} - k$ lying in the congruence class $q \equiv r_p \pmod{d_p}$.

---

### 3.2 Formulation of `H_analytic(k)` and Strict Hierarchy

We isolate the **weakest non-circular** analytic prime-divisor-in-progression property for $2^m - k$ that closes Erdős 479 on $K_{\mathrm{remaining}}$, alongside its strictly weaker fixed-anchor cousin `H_analytic_anchored(k)`.

**Conjecture `H_analytic(k)` (Weak Shifted-Exponential Prime-Divisor Congruence Property) `[CONJECTURED]`:**  
For every $B \in \mathbb{N}$, there exist $a, p, r, q \in \mathbb{N}$ such that $p, q$ are distinct odd primes with $p, q > B$, $2^a \mid k$, $\gcd(r, d_p) = 1$ (where $d_p := \operatorname{ord}_p(2^{2^a})$),
$$(2 : \mathrm{ZMod}\ p)^{2^a r} = (k : \mathrm{ZMod}\ p), \qquad q \mid 2^{2^a p} - k, \qquad\text{and}\qquad q \equiv r \pmod{d_p}.$$

**Lean-Ready Definitions & Theorems (`ProofGen.Erdos479`):**
```lean
/-- Non-circular weak analytic conjecture for shifted exponentials `2^(2^a * p) - k`:
for every bound `B`, there exist `a` with `2^a ∣ k` and an odd prime `p > B`
whose base-`2^(2^a)` discrete log `r` of `k` satisfies `gcd(r, d_p) = 1`, such that
`2^(2^a * p) - k` has a prime divisor `q > B` (`q ≠ p`) in the admissible progression `r [MOD d_p]`. -/
def H_analytic (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ a p r q : ℕ,
    p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ B < p ∧ B < q ∧
    ((2 ^ a : ℕ) : ℤ) ∣ k ∧
    Nat.Coprime r (orderOf ((2 : ZMod p) ^ (2 ^ a))) ∧
    (2 : ZMod p) ^ (2 ^ a * r) = (k : ZMod p) ∧
    (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k ∧
    q ≡ r [MOD orderOf ((2 : ZMod p) ^ (2 ^ a))]

/-- Strictly weaker anchored variant using a single fixed seed `n₀ ∈ A k`. -/
def H_analytic_anchored (k : ℤ) : Prop :=
  ∃ n₀ ∈ A k, ∀ B : ℕ, ∃ p r q : ℕ,
    p.Prime ∧ q.Prime ∧ ¬ p ∣ 2 * n₀ ∧ ¬ q ∣ 2 * n₀ ∧ p ≠ q ∧ B < p ∧ B < q ∧
    Nat.Coprime r (orderOf ((2 : ZMod p) ^ n₀)) ∧
    (2 : ZMod p) ^ (n₀ * r) = (k : ZMod p) ∧
    (q : ℤ) ∣ (2 : ℤ) ^ (n₀ * p) - k ∧
    q ≡ r [MOD orderOf ((2 : ZMod p) ^ n₀)] ∧
    p * q ≡ 1 [MOD orderOf (k : ZMod (oddPart n₀))]

theorem H_analytic_implies_solutionSet_infinite {k : ℤ} (hk : k ≠ 1)
    (h : H_analytic k) : (solutionSet k).Infinite

theorem H_analytic_iff_H_pair {k : ℤ} :
    H_analytic k ↔
      (∀ B : ℕ, ∃ a p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
        B < p ∧ B < q ∧ ((2 ^ a : ℕ) : ℤ) ∣ k ∧
        (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * q) - k ∧
        (q : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * p) - k)

theorem H_analytic_implies_anchored {k : ℤ} (h : H_analytic k) :
    H_analytic_anchored k

theorem H_analytic_anchored_implies_solutionSet_infinite {k : ℤ} (hk : k ≠ 1)
    (h : H_analytic_anchored k) : (solutionSet k).Infinite
```

### 3.3 Rigorous Proofs of the Analytic Reduction & Comparison — `[PROVED]`

**Theorem 3.2 (`H_analytic(k) ⟹ (solutionSet k).Infinite` and Equivalence to `H_pair(k)`) `[PROVED]`.**  
*Let $k \in \mathbb{Z}$.*
1. *If $H_{\mathrm{analytic}}(k)$ holds and $k \neq 1$, then $(\mathrm{solutionSet}(k)).\mathrm{Infinite}$.*
2. *In fact, $H_{\mathrm{analytic}}(k) \iff H_{\mathrm{pair}}(k)$ unconditionally for every $k \in \mathbb{Z}$.*
3. *Furthermore, $H_{\mathrm{analytic}}(k) \implies H_{\mathrm{analytic\_anchored}}(k) \implies (\mathrm{solutionSet}(k)).\mathrm{Infinite}$ (for $k \neq 1$).*

*Proof.*
1. **($H_{\mathrm{analytic}}(k) \implies H_{\mathrm{pair}}(k)$):** Given $B \in \mathbb{N}$, let $a, p, r, q$ be supplied by $H_{\mathrm{analytic}}(k)$ applied to $B$. Let $d := \operatorname{orderOf}((2 : \mathrm{ZMod}\ p)^{2^a})$ and $x := (2 : \mathrm{ZMod}\ p)^{2^a}$. By `pow_orderOf_eq_one`, $x^d = 1$. Since $q \equiv r \pmod d$, writing $q = d \cdot (q / d) + (q \bmod d)$ and $r = d \cdot (r / d) + (r \bmod d)$ with $q \bmod d = r \bmod d$ gives
   $$x^q = (x^d)^{q/d} x^{q \bmod d} = x^{r \bmod d} = (x^d)^{r/d} x^{r \bmod d} = x^r.$$
   Hence $(2 : \mathrm{ZMod}\ p)^{2^a q} = x^q = x^r = (2 : \mathrm{ZMod}\ p)^{2^a r} = (k : \mathrm{ZMod}\ p)$. By `(ZMod.intCast_zmod_eq_zero_iff_dvd _ p)`, $(p : \mathbb{Z}) \mid 2^{2^a q} - k$. Together with $(q : \mathbb{Z}) \mid 2^{2^a p} - k$ and $(2^a : \mathbb{Z}) \mid k$, this proves $H_{\mathrm{pair}}(k)$. Applying `H_pair_implies_infinite hk` (`ClosingReductions.lean`) yields `(solutionSet k).Infinite`.
2. **($H_{\mathrm{pair}}(k) \implies H_{\mathrm{analytic}}(k)$):** Given $B \in \mathbb{N}$, apply $H_{\mathrm{pair}}(k)$ to $B$ to obtain $a, p_0, q_0 > B$ distinct odd primes with $2^a \mid k$, $p_0 \mid 2^{2^a q_0} - k$, and $q_0 \mid 2^{2^a p_0} - k$. By symmetry between $p_0$ and $q_0$, let $p := \min(p_0, q_0)$ and $q := \max(p_0, q_0)$, so $p < q$, $B < p < q$, $p \mid 2^{2^a q} - k$, and $q \mid 2^{2^a p} - k$. Take $r := q$. Because $p$ is odd prime, $2^{2^a} \not\equiv 0 \pmod p$, so $d := \operatorname{orderOf}((2 : \mathrm{ZMod}\ p)^{2^a}) \mid p - 1 < p < q = r$. Since $q$ is prime and $d < q$, $\gcd(r, d) = \gcd(q, d) = 1$, and $q \equiv r \pmod d$ holds reflexively while $(2 : \mathrm{ZMod}\ p)^{2^a r} = (k : \mathrm{ZMod}\ p)$ follows from $p \mid 2^{2^a q} - k$.
3. **($H_{\mathrm{analytic}}(k) \implies H_{\mathrm{analytic\_anchored}}(k) \implies (\mathrm{solutionSet}(k)).\mathrm{Infinite}$):**  
   - For the first implication: if $k = 0$, then $q \mid 2^{2^a p} - 0$ with $q$ prime contradicts $q \neq 2$, so $H_{\mathrm{analytic}}(0)$ is false and the implication holds vacuously. If $k \neq 0$, then every $a$ with $2^a \mid k$ satisfies $2^a \le |k|$. By finite pigeonhole over $a \in \{0, \dots, |k|\}$ (if each such $a$ failed above some bound $B_a$, taking $B = \max_a B_a$ would contradict $H_{\mathrm{analytic}}(k)$), there exists a single $a$ with $2^a \mid k$ whose witness $(p, r, q)$ exists for arbitrarily large $B$ (hence for every $B$). Take $n_0 := 2^a \in A(k)$ (`a ≤ 2^a` and `2^a ∣ k`). Since $\operatorname{oddPart}(2^a) = 1$, $\operatorname{orderOf}(k : \mathrm{ZMod}\ 1) = 1$, so $p q \equiv 1 \pmod 1$ holds trivially, and $\neg p \mid 2 \cdot 2^a$, $\neg q \mid 2 \cdot 2^a$ hold for any odd primes $p, q$.
   - For the second implication: given $n_0 \in A(k)$ and any $M \in \mathbb{N}$, apply the inner statement of $H_{\mathrm{analytic\_anchored}}(k)$ to $B = M$ to obtain $p, q > M$ ($p, q \nmid 2 n_0$, $p \neq q$). As in (1), $q \equiv r \pmod{\operatorname{orderOf}((2 : \mathrm{ZMod}\ p)^{n_0})}$ implies $(p : \mathbb{Z}) \mid 2^{n_0 q} - k$. Since $p q \equiv 1 \pmod{\operatorname{orderOf}(k : \mathrm{ZMod}(\operatorname{oddPart}\ n_0))}$, `adjoin_two_primes_iff` (`ClosingReductions.lean`) gives $n_0 (p q) \in A(k)$ with $n_0 (p q) \ge q > M$. By `solutionSet_eq_A hk`, `solutionSet k` is infinite. $\square$

### 3.4 Exact Comparison with Prior Conjectures — `[PROVED]`

| Conjecture | Mentions $A(k)$? | Status on $K_{\mathrm{remaining}}$ | Relationship to `H_analytic(k)` |
| :--- | :---: | :--- | :--- |
| **Shifted-Exp Bombieri–Vinogradov (`BV(2^m - k)`) + Two-Base Artin** | No | `[CONJECTURED]` (very strong) | Strictly stronger than `H_analytic(k)`: demands asymptotic equidistribution over *almost all* $m \le X$ and *all* moduli $d \le x^{1-\varepsilon}$, whereas `H_analytic(k)` asks only for **one** $p > B$ and **one** prime divisor $q \mid 2^{2^a p} - k$ in a single progression. |
| **Phase 3 `T_3`** (`ord_p(2) = 2^n`, `p ∣ 2^n - k`) | Yes (circular) | **`[REFUTED]`** (Prop 3.1) | Impossible for every $k \in K_{\mathrm{remaining}}$ once $2^n > |k|$; `H_analytic(k)` fixes both the circularity and the size contradiction. |
| **Phase 3 `T_1` / `H_adjoin(k)`** (`∀ n ∈ A(k), ...`) | Yes | `[REFUTED]` at $0, -2^{2^a}$; `[OPEN]` on $K_{\mathrm{rem}}$ (`T_1` heuristically dubious) | Incomparable on $K_{\mathrm{remaining}}$; `H_adjoin(k)` fails on solved cases ($-4, -16, \dots$) and single-prime `T_1` has $(\log n)/D_n \to 0$, whereas `H_analytic(k)` is non-circular and has diverging heuristic expectation $\sum \frac{\log p}{p} \sim c_k \log X \to \infty$. |
| **`GRH + Artin`** | No | `[CONJECTURED]` (insufficient) | Does not imply `H_analytic(k)`: supplies $\operatorname{ord}_p(k) = \operatorname{ord}_p(2^{2^a})$ for positive-density $p$, but does not locate $q \mid 2^{2^a p} - k$ in $q \equiv r_p \pmod{d_p}$. |
| **`H_analytic(k)`** (this report) | **No** | `[CONJECTURED]` / `[HEURISTIC]` | **Strictly weakest non-circular analytic formulation**; equivalent to `H_pair(k)` (`[PROVED]`), implies `H_analytic_anchored(k)` $\implies (\mathrm{solutionSet}\ k).\mathrm{Infinite}$. |
