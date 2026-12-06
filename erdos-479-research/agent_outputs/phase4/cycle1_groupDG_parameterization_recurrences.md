# Phase 4 Cycle 1 — Groups D & G: Global Parameterizations, Generalized Order-Divisibility Barriers, and Coupled Recurrences

**Campaign:** Phase 4 Cycle 1 (Groups D & G)  
**Target Problem:** Erdős Problem 479 (`Erdos479Statement` / `A(k) = { n > 0 : n ∣ 2^n - k }` for `k ∈ K_remaining := ℤ \ ({0, -1, 1} ∪ {±2^i : i ≥ 1})`).  
**Epistemic Labels Used:** `[PROVED]`, `[CONJECTURED]`, `[HEURISTIC]`, `[REFUTED]`, `[OPEN/OBSTRUCTED]`.

---

## Executive Summary

1. **Global Parameterizations (`n = F(k, t)`):**
   - `[REFUTED]` / `[PROVED]` **No nonconstant polynomial** $P(t) \in \mathbb{Z}[t]$ satisfies $P(t) \in A(k)$ for all $t \ge t_0$ (or on any infinite arithmetic progression), for **every** $k \in \mathbb{Z}$ (Theorem 1.1).
   - `[REFUTED]` / `[PROVED]` **No geometric progression** $M b^t$ ($b \ge 2, M \ge 1$) lies in $A(k)$ infinitely often for any $k \notin \{-1, 0, 1\}$ (Theorem 1.2).
   - `[REFUTED]` / `[PROVED]` **No Alekseyev / cyclotomic-quotient factor** $M_n = g(2^n)/m$ (where $g(Y) \in \mathbb{Z}[Y]$ is nonconstant, monic, and divides $Y^D - 1$ for some $D \ge 1$, e.g. $2^{sn} \pm 1$ or $\Phi_d(2^n)$) can divide any $N \in A(k)$ for infinitely many $n$, for **every** $k \notin \{0\} \cup \{\pm 2^r : r \ge 0\}$ (Theorem 1.3).
   - `[REFUTED]` / `[PROVED]` **Every finite-state / bounded-exponent / CRT-aligned multiplicative template** (fixed prime support, fixed order exponent $L$, fixed cofactor $M$, or Carmichael outside-support alignment $Q \equiv 1 \pmod{\operatorname{ord}_p(2)}$) produces only finitely many elements of $A(k)$ on $K_{\mathrm{remaining}}$.
   - `[OPEN/OBSTRUCTED]` **General prime-indexed polynomials** $P(p)$ ($\deg P \ge 2$ or $P(0) \neq 0$) and **unbounded-chain dynamic CRT templates** $n_{t+1} = n_t Q_t$ with $\operatorname{ord}_{\operatorname{oddPart}(n_t)}(k) \mid Q_t - 1$ remain unproved (no global closed-form parameterization $F(k, t)$ on $K_{\mathrm{remaining}}$ was found; conjectured none exists `[CONJECTURED]`).

2. **Strengthening `finite_mem_A_of_linear_order_dvd` (`StructuralBarriers.lean`):**
   - `[PROVED]` **Exact Sharp Linear Barrier (Theorem 2.1):** For every $k \neq 0$, $A \in \mathbb{Z} \setminus \{0\}$, $B \in \mathbb{Z}$, $\{n \in A(k) : \operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A n + B\}$ is **finite** if and only if $(k \neq 2^i \text{ or } A i + B \neq 0)$ and $(k \neq -2^i \text{ or } 2 \nmid A \text{ or } A i + B \neq 0)$ for all $i \ge 0$ (except $k = 1$, which is always finite since $A(1) = \{1\}$).
   - `[PROVED]` **Dependence on $v_2(n)$ and $\gcd(n, M)$ (Theorem 2.2):** Allowing $A, B$ to be arbitrary functions of $v_2(n)$, $\gcd(n, k)$, and $\gcd(n, M)$ for any fixed $M \ge 1$ preserves finiteness for all $k \notin \{0\} \cup \{\pm 2^i : i \ge 0\}$ (since $v_2(n) \le v_2(k)$ and $\gcd(n, |k|) = 2^{v_2(n)}$ on $A(k)$).
   - `[PROVED]` **Pure-Monomial Bridges $P(n) = A n^d$ ($d \ge 1$) (Theorems 2.3 & 2.4):**
     - If $k$ is odd and $A = \pm 1$, $\{n \in A(k) : \operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid \pm n^d\} \subseteq \{1\}$ unconditionally for all odd $k$.
     - For any $k \notin \{-1, 0, 1\}$, $A \neq 0$, $d \ge 1$, and fixed bound $R \ge 0$ on $\omega_o(n)$, $\{n \in A(k) : \omega_o(n) \le R \wedge \operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A n^d\}$ is finite.
   - `[OPEN/OBSTRUCTED]` **General Quadratic / Higher-Degree Bridges $P(n) = A n^2 + B n + C$ and Exponential Bridges:** For $(B, C) \neq (0, 0)$ (or unbounded $\omega_o(n)$ with $2 \mid A k$), $2^{An^2 + Bn + C} \equiv k^{An + B} 2^C \pmod{\operatorname{oddPart}(n)}$ retains $n$ in the exponent of $k$. Because $\operatorname{ord}_{\operatorname{oddPart}(n)}(k) \to \infty$ along any infinite subset of $A(k)$ (`unbounded_orderOf_k_mod_oddPart_of_infinite`), the linear collapse fails and finiteness is `[OPEN/OBSTRUCTED]`.

3. **Coupled Exponential Recurrences & Multi-Component Invariants:**
   - `[PROVED]` **Affine-Exponential Dichotomy (Theorem 3.1):** For $T(n) = \alpha 2^{\beta n} + \gamma$ ($\alpha, \beta \ge 1$) and any coupled affine-modulus invariant $(a_j n + b_j) \mid 2^{e_j n} - c_j$ ($c_j \neq 0$), persistence under $T(n)$ requires $a_j \gamma + b_j \neq 0$. Moreover:
     - If $\operatorname{oddPart}(a_j \gamma + b_j) = \operatorname{oddPart}(a_j \alpha)$ (the Ngai–Lam–Wong alignment), then necessarily $c_j = \pm 2^{r_j}$ for large $n$ — **impossible** for the main relation $T(n) \in A(k)$ when $k \in K_{\mathrm{remaining}}$.
     - If $\operatorname{oddPart}(a_j \gamma + b_j) \neq \operatorname{oddPart}(a_j \alpha)$, then $\operatorname{ord}_{\operatorname{oddPart}(a_j T(n) + b_j)}(2) = \Omega\!\bigl(n^2 / \log \max(\operatorname{oddPart}(a_j\gamma + b_j), a_j\alpha)\bigr)$, ruling out all linear-in-$n$ order bridges.
   - `[PROVED]` **Divisibility-Preserving Exponential Steps ($n \mid T(n)$) (Theorem 3.2):** If $T(n) = \alpha 2^{\beta n} + \gamma \in A(k)$ and $n \mid T(n)$ for infinitely many $n \in A(k)$ ($k \neq 0$), then $\gamma = -\alpha k^\beta$ (i.e. $T(n) = \alpha(2^{\beta n} - k^\beta)$), $\alpha$ is odd, and $\beta = 1$ whenever $k$ is even.
   - `[REFUTED]` **Finite Chains Observed for $T(n) = 2^n - k$ on $K_{\mathrm{remaining}}$:** Computational probes show $k = -6$ ($2 \to 10 \to 1030 \nrightarrow$), $k = -10$ ($2 \to 14 \to 16394 \nrightarrow$), and $k = 10$ ($18 \to 262134 \nrightarrow$) terminate as soon as the cofactor $(2^n - k)/n$ is composite (`p = 14563` witnesses failure for $2^{262134} - 10$).

---

## 1. Search for Global Parameterizations $n = F(k, t)$ (Task 1)

We systematically tested four classes of global parameterizations $n = F(k, t)$ for $n \in A(k)$:

| Candidate Class | Template $F(k, t)$ | Known Infinite Regimes ($k \in \{0, -1, \pm 2^i\}$) | Status on $K_{\mathrm{remaining}}$ | Obstruction / Mechanism |
|---|---|---|---|---|
| Polynomial (all $t \ge t_0$) | $P(t) \in \mathbb{Z}[t]$, $\deg P \ge 1$ | None (even $k=0, 2, -1$ fail!) | `[REFUTED]` / `[PROVED]` | Schur prime divisors + $\operatorname{ord}_p(2) \mid M$ (Thm 1.1) |
| Linear prime-indexed | $M p$ ($M$ fixed, $p$ prime) | $k = 2^i$ ($M = i$, $p \equiv 1 \pmod{\operatorname{ord}_m(2)}$) | `[REFUTED]` / `[PROVED]` | `finite_fixed_cofactor_prime_ne_two_pow_exp` |
| Higher-deg prime-indexed | $P(p)$ ($\deg P \ge 2$ or $P(0)\neq 0$) | None known | `[OPEN/OBSTRUCTED]` | Bunyakovsky / composite values unblocked; `[CONJECTURED]` finite |
| Geometric / pure power | $M \cdot b^t$ ($b \ge 2$) | $k = 0$ ($2^t$), $k = -1$ ($3^t$) | `[REFUTED]` / `[PROVED]` | `finite_mem_A_of_primeFactors_subset` (Thm 1.2) |
| Exponential tower | $2^{2^s} + 1$, $T^t(2)$ ($T(x)=2^x+2$) | $k = 2$ ($2^{2^s}+1$), $k = -2$ ($T^t(2)$) | `[REFUTED]` for affine-aligned; `[OPEN/OBSTRUCTED]` general | Thm 1.3 & Thm 3.1 ($\operatorname{ord}(2) = \Omega(n^2)$ on $K_{\mathrm{remaining}}$) |
| Alekseyev / Cyclotomic quotient | $2^r (2^{s n} - 1)/m$, $g(2^n)/m$ ($g \mid Y^D - 1$) | $k = 2^{2^r(c-1)}$ ($m=s=1$) | `[REFUTED]` / `[PROVED]` | Exact size-gap collapse (Thm 1.3) |
| Rational / $p$-adic lift | $n \mapsto n \cdot p$ ($p \mid n$) | $k = 0$ ($p=2$), $k = -1$ ($p=3$) | `[REFUTED]` / `[PROVED]` | `odd_prime_pow_dvd_two_pow_mul_sub_iff` ($p^{e} \mid k^{p-1} - 1$) |
| Finite-state CRT / fixed order | $n \equiv r_s \pmod M$ or $\operatorname{ord}_p(2) \mid L$ | $k = 2^i$ (Carmichael $M = i$) | `[REFUTED]` / `[PROVED]` | `finite_mem_A_of_bounded_order_exponent`, `unbounded_orderOf_k_mod_oddPart_of_infinite` |

### 1.1 Polynomial Impossibility Theorem

**Theorem 1.1 (`[PROVED]`).** *Let $k \in \mathbb{Z}$ and let $P(X) \in \mathbb{Z}[X]$ be any nonconstant polynomial ($\deg P \ge 1$). Then there are infinitely many $t \in \mathbb{N}$ such that $P(t) \notin A(k)$ (equivalently, no arithmetic progression $t = a s + b$ satisfies $P(t) \in A(k)$ for all $s \ge s_0$).*

*Proof.* Assume for contradiction that $P(t) \in A(k)$ for all $t \ge t_0$ (replacing $P(X)$ by $P(a X + b)$ handles any infinite arithmetic progression). Since $\deg P = D \ge 1$ and $P(t) > 0$ for all $t \ge t_0$, the leading coefficient of $P$ is positive and $P(t) \to +\infty$ as $t \to \infty$.
1. Since $P$ is nonconstant, $P(X) - P(0)$ has at most $D$ roots, so there exists $x_0 \in \{1, \dots, D\}$ with $M := |P(x_0) - P(0)| > 0$.
2. Let $S := \{2\} \cup \{q \text{ prime} : q \mid 2^M - 1\}$ (finite since $M \ge 1 \implies 2^M - 1 \neq 0$), and set $Q := \prod_{q \in S} q$.
3. Choose $t_1 \ge t_0$ with $P(t_1) > 1$. For every $y \ge 1$, $t_1 + y Q P(t_1) \ge t_0$ and $P(t_1 + y Q P(t_1)) - P(t_1)$ is divisible by $y Q P(t_1)$, so
   $$u(y) := \frac{P(t_1 + y Q P(t_1))}{P(t_1)} \in \mathbb{Z}, \qquad u(y) \equiv 1 \pmod Q.$$
   Since $P(t_1 + y Q P(t_1)) \to +\infty$ as $y \to \infty$, choose $y \ge 1$ with $u(y) > 1$. Any prime $p \mid u(y)$ satisfies $p \nmid Q$, so $p \notin S$ (hence $p$ is odd and $p \nmid 2^M - 1$), and $p \mid P(t_2)$ for $t_2 := t_1 + y Q P(t_1) \ge t_0$.
4. Let $d := \operatorname{ord}_p(2)$. Since $p$ is odd, $d \mid p - 1$, so $\gcd(p, d) = 1$. Hence there exist $j_1, j_2 \in \mathbb{N}$ such that $u_1 := t_2 + j_1 p \ge t_0$ satisfies $u_1 \equiv 0 \pmod d$, and $u_2 := t_2 + j_2 p \ge t_0$ satisfies $u_2 \equiv x_0 \pmod d$.
5. Because $u_1 \equiv u_2 \equiv t_2 \pmod p$ and $p \mid P(t_2)$, we have $p \mid P(u_1)$ and $p \mid P(u_2)$. By $P(u_1), P(u_2) \in A(k)$,
   $$2^{P(u_1)} \equiv k \equiv 2^{P(u_2)} \pmod p.$$
   Since $p$ is odd, $\gcd(2, p) = 1$, which gives $P(u_1) \equiv P(u_2) \pmod d$. On the other hand, $u_1 \equiv 0 \pmod d$ and $u_2 \equiv x_0 \pmod d$ yield $P(0) \equiv P(x_0) \pmod d$, so $d \mid M$. Therefore $p \mid 2^d - 1 \mid 2^M - 1$, contradicting $p \notin S$. $\square$

### 1.2 Geometric-Progression Impossibility Theorem

**Theorem 1.2 (`[PROVED]`).** *For every $k \notin \{-1, 0, 1\}$, $M \ge 1$, and $b \ge 2$, the set $\{t \in \mathbb{N} : M b^t \in A(k)\}$ is finite.*

*Proof.* Every prime factor of $M b^t$ lies in the finite set $S = (M b).\mathrm{primeFactors}$. By `finite_mem_A_of_primeFactors_subset` (`StructuralTheorems.lean`), $A(k) \cap \{n : n.\mathrm{primeFactors} \subseteq S\}$ is finite; since $t \mapsto M b^t$ is strictly increasing ($b \ge 2, M \ge 1$), only finitely many $t$ can satisfy $M b^t \in A(k)$. $\square$

### 1.3 Generalized Alekseyev / Cyclotomic-Quotient Obstruction

**Theorem 1.3 (`[PROVED]`).** *Let $k \in \mathbb{Z}$ satisfy $k \neq 0$ and $\forall r \in \mathbb{N},\; k \neq \pm 2^r$. Let $g(Y) \in \mathbb{Z}[Y]$ be a monic polynomial of degree $\delta \ge 1$ dividing $Y^D - 1$ for some $D \ge 1$, and let $m \ge 1$ be an integer. Then there are only finitely many $n \in \mathbb{N}$ such that $M_n := g(2^n)/m$ is an integer with $|M_n| > 1$ dividing some $N \in A(k)$.*

*Proof.* Note that $g(2^n) \sim 2^{\delta n}$ as $n \to \infty$, so $M_n > 0$ for all large $n$. Let $R_q(Y) \in \mathbb{Z}[Y]$ ($0 \le q \le D$) be the polynomial remainder of $Y^q$ upon Euclidean division by the monic polynomial $g(Y)$, so $\deg R_q < \delta$ and $Y^q \equiv R_q(Y) \pmod{g(Y)}$ in $\mathbb{Z}[Y]$. Since $D$ is fixed, $C := \max_{0 \le q \le D} \|R_q\|_\infty$ is finite and independent of $n$.
Suppose $M_n \mid N \in A(k)$. Since $g(Y) \mid Y^D - 1$, $M_n \mid g(2^n) \mid 2^{Dn} - 1$, and $M_n \mid 2^N - k$. Write $N \bmod (D n) = q n + s$ with $0 \le q < D$ and $0 \le s < n$. Then $2^N \equiv 2^{q n + s} \equiv 2^s R_q(2^n) \pmod{M_n}$, so
$$M_n \mid \bigl(2^s R_q(2^n) - k\bigr).$$
Since $\deg R_q \le \delta - 1$, $|R_q(2^n)| \le C \delta 2^{(\delta - 1) n}$ for all $n \ge 1$. Choose $C_0 \in \mathbb{N}$ such that $2^{C_0} > 4 m C \delta$.
- **Case 1 ($s \le n - C_0$):** Then $|2^s R_q(2^n) - k| \le 2^{\delta n - C_0} C \delta + |k| < \frac{1}{4 m} 2^{\delta n} + |k| < M_n$ for all sufficiently large $n$. Divisibility forces $2^s R_q(2^n) = k$.
  - If $\deg R_q \ge 1$, $|R_q(2^n)| \to \infty$ as $n \to \infty$, impossible since $|k|$ is fixed.
  - If $\deg R_q = 0$, then $R_q(Y) = c_0 \in \mathbb{Z}$ is constant, so $g(Y) \mid Y^q - c_0$. Because $g(Y) \mid Y^D - 1$, every complex root $\zeta$ of $g$ has $|\zeta| = 1$, forcing $|c_0| = |\zeta^q| = 1$, i.e. $c_0 = \pm 1$. Thus $k = \pm 2^s$, contradicting $\forall r,\, k \neq \pm 2^r$.
- **Case 2 ($n - C_0 < s < n$):** Put $w := n - s \in \{1, \dots, C_0\}$. Multiplying $2^s R_q(2^n) \equiv k \pmod{M_n}$ by $2^w$ gives
  $$2^n R_q(2^n) \equiv 2^w k \pmod{M_n}.$$
  Now $Y R_q(Y) \equiv Y^{q+1} \equiv R_{q+1}(Y) \pmod{g(Y)}$, so $M_n \mid (R_{q+1}(2^n) - 2^w k)$. Since $\deg R_{q+1} \le \delta - 1$ and $w \le C_0$, $|R_{q+1}(2^n) - 2^w k| \le C \delta 2^{(\delta - 1)n} + 2^{C_0}|k| < M_n$ for all sufficiently large $n$. Hence $R_{q+1}(2^n) = 2^w k$.
  - If $\deg R_{q+1} \ge 1$, $|R_{q+1}(2^n)| \to \infty$ contradicts $2^w |k| \le 2^{C_0}|k|$.
  - If $\deg R_{q+1} = 0$, then $R_{q+1} = c_0 \in \{\pm 1\}$ as above, forcing $\pm 1 = 2^w k$, impossible since $w \ge 1$.

In all cases $n$ is bounded. $\square$

*Immediate Corollaries (`[PROVED]`):*
1. Taking $g(Y) = Y^s - 1$ (resp. $Y^s + 1$, using $g(Y) \mid Y^{2s} - 1$), no Alekseyev quotient $(2^{sn} \pm 1)/m$ can divide any $N \in A(k)$ for infinitely many $n$, for any $k \notin \{0\} \cup \{\pm 2^r : r \ge 0\}$.
2. Taking $g(Y) = \Phi_d(Y)$, no cyclotomic value $\Phi_d(2^n)/m$ can divide any $N \in A(k)$ for infinitely many $n$ on $K_{\mathrm{remaining}}$.

### 1.4 Finite-State, CRT, and Multiplicative Templates

1. **Fixed-order / fixed-residue-period pools:** `[PROVED]` By `finite_mem_A_of_bounded_order_exponent` (`StructuralBarriers.lean`), for every $k \notin \{0, -1\} \cup \{2^i : i \ge 0\}$ and $L \ge 1$, $\{n \in A(k) : \forall p \in n.\mathrm{primeFactors} \setminus \{2\},\, \operatorname{ord}_p(2) \mid L\}$ is finite, regardless of residue classes $n \bmod L$.
2. **Fixed-support + Carmichael CRT alignments:** `[PROVED]` By `finite_mem_A_of_order_aligned_outside_support` (`TwoPrimeStructure.lean`), any template $n = M \cdot Q$ with $M$ supported on a finite prime set $S \cup \{2\}$ and $\operatorname{ord}_p(2) \mid Q - 1$ for all $p \mid Q$ ($p \notin S \cup \{2\}$) is finite on $k \notin \{0, -1\} \cup \{2^i\}$.
3. **Iterated multiplicative CRT adjoining ($n_{t+1} = n_t \cdot Q_t$):** `[PROVED]` By `pow_modEq_self_mem_A_iff_orderOf` and `unbounded_orderOf_k_mod_oddPart_of_infinite` (`MultiPrimeExtensions.lean`), any infinite chain requires $\operatorname{ord}_{\operatorname{oddPart}(n_t)}(k) \mid Q_t - 1$ with $\operatorname{ord}_{\operatorname{oddPart}(n_t)}(k) \to \infty$, ruling out any finite-state CRT modulus $M$ for $Q_t$. Existence of unbounded dynamic chains on $K_{\mathrm{remaining}}$ is `[OPEN/OBSTRUCTED]` (equivalent to $\mathcal{H}_{\mathrm{adjoin}}(k)$ when combined with $H_{\mathrm{pair}}(k)$).

---

## 2. Strengthening `finite_mem_A_of_linear_order_dvd` (Task 2(a) & 2(b))

### 2.1 Exact Sharp Linear Order-Divisibility Barrier

**Theorem 2.1 (`[PROVED]`).** *Let $k \in \mathbb{Z} \setminus \{0, 1\}$, $A \in \mathbb{Z} \setminus \{0\}$, and $B \in \mathbb{Z}$. Define*
$$S(k, A, B) := \bigl\{ n \in A(k) \;\big|\; (\operatorname{ord}_{\operatorname{oddPart}(n)}(2) : \mathbb{Z}) \mid A \cdot n + B \bigr\}.$$
*Then $S(k, A, B)$ is **finite** if and only if neither of the following holds:*
1. *$\exists i \in \mathbb{N},\; k = 2^i \;\wedge\; A i + B = 0$, or*
2. *$\exists i \in \mathbb{N},\; k = -2^i \;\wedge\; 2 \mid A \;\wedge\; A i + B = 0$.*

*Proof.* Replacing $(A, B)$ by $(-A, -B)$ leaves the divisibility condition and the two exceptional conditions invariant, so assume $A \ge 1$.
- **($\Leftarrow$) Finiteness outside the exceptional locus:** Set $B^- := |B|$ and $B^+ := (B + |B|).\mathrm{toNat}$, so $B^+ - B^- = B$. Let $D := k^A 2^{B^+} - 2^{B^-}$. If $D = 0$, then $|k|^A 2^{B^+} = 2^{B^-}$, forcing $|k| = 2^i$ for some $i \ge 0$ and $A i + B^+ = B^-$, i.e. $A i + B = 0$. Moreover, if $k = -2^i$, $k^A 2^{B^+} = (-1)^A 2^{B^-} = 2^{B^-}$ requires $2 \mid A$. Thus outside (1) and (2), $D \neq 0$. The exact argument of `finite_mem_A_of_linear_order_dvd` (`StructuralBarriers.lean`, lines 286–336) then shows that every $n \in S(k, A, B)$ satisfies either $n \le |B|$ (if $A n + B < 0$) or $\operatorname{oddPart}(n) \mid D$ and $2^{v_2(n)} \le |k|$, giving $n \le \max(|B|, |k| \cdot |D|)$.
- **($\Rightarrow$) Infiniteness on the exceptional locus:**
  - Under (1), $k \neq 1 \implies i \ge 1$, so $A(2^i)$ is infinite (`erdos_479_two_pow`). For every $n \in A(2^i)$ with $n \ge i$, $\operatorname{oddPart}(n) \mid 2^n - 2^i = 2^i(2^{n-i} - 1)$ with $\operatorname{oddPart}(n)$ odd, so $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid n - i \mid A(n - i) = A n + B$.
  - Under (2), $A(-2^i)$ is infinite (`erdos_479_neg_one` for $i=0$, `erdos_479_neg_two_pow` for $i \ge 1$). For every $n \in A(-2^i)$ with $n \ge i$, $\operatorname{oddPart}(n) \mid 2^n + 2^i = 2^i(2^{n-i} + 1) \mid 2^i(2^{2(n-i)} - 1)$, so $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid 2(n - i) \mid A(n - i) = A n + B$ since $2 \mid A$. $\square$

*(Note: For $k = 1$, $S(1, A, B) \subseteq A(1) = \{1\}$ is always finite.)*

### 2.2 Generalization to Coefficients Depending on $v_2(n)$, $\gcd(n, k)$, and $\gcd(n, M)$ (Task 2(a))

**Theorem 2.2 (`[PROVED]`).** *Let $k \in \mathbb{Z}$ satisfy $k \neq 0$ and $\forall i \in \mathbb{N},\; k \neq \pm 2^i$. Let $M \ge 1$ be fixed, and let $A : \mathbb{N} \times \mathbb{N} \to \mathbb{Z} \setminus \{0\}$ and $B : \mathbb{N} \times \mathbb{N} \to \mathbb{Z}$ be arbitrary functions. Then*
$$\bigl\{ n \in A(k) \;\big|\; (\operatorname{ord}_{\operatorname{oddPart}(n)}(2) : \mathbb{Z}) \mid A(v_2(n), \gcd(n, M)) \cdot n + B(v_2(n), \gcd(n, M)) \bigr\}$$
*is finite. Moreover, on $A(k)$ we have $\gcd(n, k.\mathrm{natAbs}) = 2^{v_2(n)}$, so arbitrary dependence on $\gcd(n, k.\mathrm{natAbs})$ is subsumed by dependence on $v_2(n)$.*

*Proof.*
1. For any $n \in A(k)$, `two_pow_dvd_k_of_mem_A` gives $2^{v_2(n)} \mid k$, so $v_2(n) \le v_2(k)$ (finitely many values $a \in \{0, \dots, v_2(k)\}$). Also `coprime_k_oddPart_of_mem_A` gives $\gcd(\operatorname{oddPart}(n), |k|) = 1$, whence $\gcd(n, |k|) = \gcd(2^{v_2(n)} \operatorname{oddPart}(n), |k|) = 2^{v_2(n)}$.
2. Also $\gcd(n, M) \mid M$, so $\gcd(n, M)$ takes values in the finite set $\operatorname{divisors}(M)$.
3. Hence the target set is contained in the finite union
   $$\bigcup_{\substack{0 \le a \le v_2(k) \\ g \mid M}} S\bigl(k, A(a, g), B(a, g)\bigr),$$
   and each $S(k, A(a, g), B(a, g))$ is finite by Theorem 2.1. $\square$

### 2.3 Higher-Degree Polynomial & Exponential Bridges (Task 2(b))

What happens when we replace $A n + B$ by a polynomial $P(n)$ of degree $\ge 2$ or an exponential expression $E(n)$?

#### Positive Results for Pure-Monomial Bridges $P(n) = A n^d$

**Theorem 2.3 (`[PROVED]`, Odd-$k$ Unitary Monomial Collapse).** *For EVERY odd integer $k \in \mathbb{Z}$ and every $d \ge 1$,*
$$\bigl\{ n \in A(k) \;\big|\; \operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid n^d \bigr\} \subseteq \{1\}.$$

*Proof.* Let $n \in A(k)$ with $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid n^d$. Since $k$ is odd, `odd_of_mem_A_of_odd` implies $n$ is odd, so $\operatorname{oddPart}(n) = n$. Suppose for contradiction that $n > 1$, and let $p := n.\mathrm{minFac}$. Then $p$ is an odd prime dividing $n$, and every prime divisor of $n$ is $\ge p$. Hence $\gcd(n^d, p - 1) = 1$. On the other hand, $p \mid n$ gives $\operatorname{ord}_p(2) \mid \operatorname{ord}_n(2) \mid n^d$, and Fermat's Little Theorem gives $\operatorname{ord}_p(2) \mid p - 1$. Therefore $\operatorname{ord}_p(2) \mid \gcd(n^d, p - 1) = 1$, so $p \mid 2^1 - 1 = 1$, contradiction. Thus $n = 1$. $\square$

**Theorem 2.4 (`[PROVED]`, Bounded-$\omega_o$ Monomial Order-Divisibility Barrier).** *For every $k \notin \{-1, 0, 1\}$, $A \in \mathbb{Z} \setminus \{0\}$, $d \ge 1$, and $R \in \mathbb{N}$, the set*
$$\bigl\{ n \in A(k) \;\big|\; \omega_o(n) \le R \;\wedge\; (\operatorname{ord}_{\operatorname{oddPart}(n)}(2) : \mathbb{Z}) \mid A \cdot n^d \bigr\}$$
*is finite.*

*Proof.* For $n \in A(k)$ with $\omega_o(n) = r \le R$, write $n = 2^a \prod_{j=1}^r p_j^{e_j}$ with odd primes $p_1 < p_2 < \dots < p_r$ and $e_j \ge 1$.
1. `two_pow_dvd_k_of_mem_A` gives $2^a \le |k|$.
2. We construct uniform bounds $L_0 \le L_1 \le \dots \le L_R$ (depending only on $k, A, d, R$) such that $\prod_{i=1}^{\min(j, r)} p_i^{e_i} \le L_j$:
   - Set $L_0 := 1$.
   - Given $L_{j-1}$ and assuming $j \le r$: we have $\operatorname{ord}_{p_j}(2) \mid \operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A \cdot 2^{a d} \prod_{i=1}^r p_i^{d e_i}$ and $\operatorname{ord}_{p_j}(2) \mid p_j - 1$. Because $p_j < p_{j+1} < \dots < p_r$, every prime factor of $p_j - 1$ is strictly smaller than $p_j$, so $\gcd\bigl(p_j - 1,\, \prod_{i=j}^r p_i^{d e_i}\bigr) = 1$. Therefore
     $$\operatorname{ord}_{p_j}(2) \;\Big|\; A \cdot 2^{a d} \prod_{i=1}^{j-1} p_i^{d e_i} \le |A| \cdot |k|^d \cdot L_{j-1}^d =: M_j.$$
     Hence $p_j$ lies in the finite set $S_j := \{p \text{ prime} : p \neq 2 \;\wedge\; \exists m \in \{1, \dots, M_j\},\, p \mid 2^m - 1\}$.
   - By `odd_prime_pow_dvd_k_pow_pred_sub_one`, for each $p_j \in S_j$, $p_j^{e_j} \mid k^{p_j - 1} - 1 \neq 0$ (as $k \notin \{-1, 0, 1\}$ and $p_j \ge 3$). Setting $L_j := L_{j-1} \cdot \max\bigl(1,\, \max_{p \in S_j} |k^{p - 1} - 1|\bigr)$ uniformly bounds $\prod_{i=1}^{\min(j, r)} p_i^{e_i}$.
3. Hence $n \le |k| \cdot L_R$ for all $n$ in the set, proving finiteness. $\square$

#### Why General Quadratic / Exponential Bridges Are `[OPEN/OBSTRUCTED]`

1. **Quadratic $P(n) = A n^2 + B n + C$ (`[OPEN/OBSTRUCTED]`):**
   Suppose $n \in A(k)$ and $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A n^2 + B n + C$ ($A \neq 0$). Substituting $2^n \equiv k \pmod{\operatorname{oddPart}(n)}$ gives
   $$k^{A n + B} \cdot 2^C \equiv 1 \pmod{\operatorname{oddPart}(n)}$$
   (when exponents are nonnegative). Unlike the linear case $k^A 2^B \equiv 1 \pmod{\operatorname{oddPart}(n)}$, the exponent $A n + B$ still depends linearly on $n$. Even for $n = 2^a p q$ ($\omega_o(n) = 2$), Fermat's Little Theorem mod $p$ only reduces $k^{A \cdot 2^a p q + B} \equiv k^{A \cdot 2^a q + B} \pmod p$, leaving $q$ in the exponent, and $\operatorname{ord}_p(2) \mid A(2^a q)^2 + B(2^a q) + C$ remains an algebraic-exponential coupling akin to $H_{\mathrm{pair}}(k)$. Meanwhile, `unbounded_orderOf_k_mod_oddPart_of_infinite` proves that $\operatorname{ord}_{\operatorname{oddPart}(n)}(k) \to \infty$ along any infinite subset of $A(k)$, so $k^{A n + B}$ cannot collapse to a constant modulus-by-modulus without solving coupled discrete-log problems. Thus finiteness for general quadratic $P(n)$ on $K_{\mathrm{remaining}}$ cannot be proved without gaps by current algebraic methods.
2. **Unbounded-$\omega_o(n)$ monomials $P(n) = A n^d$ when $2 \mid A k$ (`[OPEN/OBSTRUCTED]`):**
   In Theorem 2.4, $L_j$ grows tower-exponentially with $j$. Without bounding $r = \omega_o(n)$, an infinite prime chain $p_j \mid 2^{A \cdot 2^{ad} \prod_{i<j} p_i^{de_i}} - 1$ cannot be ruled out by our local congruence bound alone.
3. **Exponential bridges $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A \cdot b^n + C$ (`[OPEN/OBSTRUCTED]`):**
   Because $2^n \equiv k \pmod{\operatorname{oddPart}(n)}$ holds modulo $\operatorname{oddPart}(n)$ rather than modulo $\operatorname{ord}_{\operatorname{oddPart}(n)}(2)$, $b^n$ in the exponent of $2$ does not reduce via $n \in A(k)$. Indeed, even for $A = 1, b = 2, C = 0$ (i.e. $\operatorname{ord}_{\operatorname{oddPart}(n)}(2)$ a power of $2$, meaning odd prime factors of $n$ divide Fermat numbers $F_s$), finiteness on $K_{\mathrm{remaining}}$ is open (and for $k = 2$, every Fermat number $F_s = 2^{2^s} + 1 \in A(2)$ satisfies $\operatorname{ord}_{F_s}(2) = 2^{s+1} \mid 2^{F_s}$).

---

## 3. Multi-Component Coupled Invariants & Generalized Recurrences (Task 2(c))

We formalize the exact structural barrier separating Ngai–Lam–Wong's $k = -2$ recurrence ($n \mapsto 2^n + 2$ preserving $n - 1 \mid 2^n + 1$) from all generalized coupled exponential recurrences $n_{t+1} = f(2^{n_t})$ on $K_{\mathrm{remaining}}$.

### 3.1 Exact Dichotomy for Affine-Exponential Steps & Coupled Invariants

**Theorem 3.1 (`[PROVED]`, Coupled Affine-Exponential Dichotomy).** *Let $T(n) := \alpha \cdot 2^{\beta n} + \gamma$ with $\alpha, \beta \in \mathbb{N}_{\ge 1}$ and $\gamma \in \mathbb{Z}$. Let $a_j \in \mathbb{N}_{\ge 1}$, $b_j \in \mathbb{Z}$, $e_j \in \mathbb{N}_{\ge 1}$, and $c_j \in \mathbb{Z} \setminus \{0\}$ ($1 \le j \le s$) represent coupled invariants $(a_j m + b_j) \mid (2^{e_j m} - c_j)$. Suppose $m = T(n)$ satisfies $(a_j m + b_j) \mid (2^{e_j m} - c_j)$ for infinitely many $n \to \infty$. Then for each $j$:*
1. **$B_j := a_j \gamma + b_j \neq 0$:** (If $B_j = 0$, then $2^{\beta n} \mid a_j m + b_j \mid 2^{e_j m} - c_j$ forces $2^{\beta n} \mid c_j$ for large $n$, contradicting $c_j \neq 0$.)
2. **Linear-order alignment forces $c_j = \pm 2^{r_j}$:** Write $A_j := a_j \alpha = 2^{s_j} u_j$ ($u_j \ge 1$ odd) and $B_j = 2^{a'_j} v_j$ ($v_j \in \mathbb{Z}$ odd). If $|v_j| = u_j$, then $a_j m + b_j$ is divisible by $2^{\beta n + s_j - a'_j} + \operatorname{sgn}(v_j)$ for large $n$, so Theorem 1.3 (with $g(Y) = Y \pm 1, m = 1$) forces $c_j = \pm 2^{r_j}$ for some $r_j \in \mathbb{N}$.
3. **Quadratic order lower bound outside alignment:** If $|v_j| \neq u_j$, then $M_j(n) := \operatorname{oddPart}(a_j T(n) + b_j) = u_j \cdot 2^{\beta n + s_j - a'_j} + v_j$ (for $\beta n + s_j > a'_j$) satisfies
   $$\operatorname{ord}_{M_j(n)}(2) = \Omega\!\left(\frac{n^2}{\log \max(|v_j|, u_j)}\right).$$

*Proof of (3).* Let $L := \beta n + s_j - a'_j$, so $M_j(n) = u_j 2^L + v_j$ is odd and $u_j 2^L \equiv -v_j \pmod{M_j(n)}$. Write $d_n := \operatorname{ord}_{M_j(n)}(2) = q L + r$ with $q \ge 0$ and $0 \le r < L$.
- If $q = 0$, $1 \le d_n = r < L$, impossible for large $n$ since $2^r - 1 < 2^{L-1} < |u_j 2^L + v_j| = |M_j(n)|$. Thus $q \ge 1$.
- Multiplying $2^{q L + r} \equiv 1 \pmod{M_j(n)}$ by $u_j^q$ gives $(-v_j)^q 2^r - u_j^q = t \cdot (u_j 2^L + v_j)$ for some $t \in \mathbb{Z}$.
- Since $|v_j| \neq u_j$ and $u_j, |v_j|$ are odd, $\operatorname{oddPart}((-v_j)^q 2^r) = |v_j|^q \neq u_j^q$, so $t \neq 0$.
- Rearranging yields $t u_j 2^L - (-v_j)^q 2^r = -(t v_j + u_j^q)$. Note $t v_j + u_j^q \neq 0$, for otherwise $t u_j 2^L = (-v_j)^q 2^r$, whose odd parts give $|t| u_j = |v_j|^q$ while $t v_j = -u_j^q$ gives $|t||v_j| = u_j^q$, forcing $|v_j|^{q+1} = u_j^{q+1}$ and $|v_j| = u_j$, contradiction.
- Since $r < L$, $2^r$ divides the LHS, hence $2^r \mid (t v_j + u_j^q)$, giving $2^r \le |t| |v_j| + u_j^q$.
- Let $C := \max(|v_j|, u_j) \ge 3$. If $u_j^q \ge 2^L$, already $q \ge L / \log_2 C$. Otherwise $u_j^q < 2^L$; then for $u_j 2^L \ge 2|v_j|$, $|M_j(n)| \ge \frac{1}{2} u_j 2^L$, so $|t| \le \frac{|v_j|^q 2^{L-1} + u_j^q}{\frac{1}{2} u_j 2^L} \le |v_j|^q + 2 \le C^q + 2$. Substituting $2^r \le (C^q + 2) C + C^q$ into
  $$2^L \le |t| u_j 2^L = \bigl|(-v_j)^q 2^r - (t v_j + u_j^q)\bigr| \le (C^q + 1)(C^{q+1} + 2C + C^q) \le 4 C^{2q + 1}$$
  yields $L \le (2q + 1) \log_2 C + 2$, so $q = \Omega(n / \log C)$ and $d_n \ge q L = \Omega(n^2 / \log C)$. $\square$

**Corollary 3.1a (`[PROVED]`, Main Component on $K_{\mathrm{remaining}}$).** *Taking $(a_1, b_1, e_1, c_1) = (1, 0, 1, k)$ for $k \in K_{\mathrm{remaining}}$: if $T(n) = \alpha 2^{\beta n} + \gamma \in A(k)$ for infinitely many $n$, then $\gamma \neq 0$, $\operatorname{oddPart}(\gamma) \neq \operatorname{oddPart}(\alpha)$, and $\operatorname{ord}_{\operatorname{oddPart}(T(n))}(2) = \Omega\!\bigl(n^2 / \log \max(\operatorname{oddPart}(\gamma), \alpha)\bigr)$.*

### 3.2 Divisibility-Preserving Exponential Recurrences ($n \mid T(n)$)

In Ngai–Lam–Wong ($k = -2$), $n \mid T(n) = 2^n + 2$ holds automatically at every step.

**Theorem 3.2 (`[PROVED]`, Rigidity of Divisibility-Preserving Maps).** *Let $k \in \mathbb{Z} \setminus \{0\}$ and $T(n) = \alpha \cdot 2^{\beta n} + \gamma$ ($\alpha, \beta \in \mathbb{N}_{\ge 1}$, $\gamma \in \mathbb{Z}$). Suppose $n \mid T(n)$ and $T(n) \in A(k)$ for infinitely many $n \in A(k)$. Then:*
1. *$\gamma = -\alpha k^\beta$, so $T(n) = \alpha (2^{\beta n} - k^\beta)$;*
2. *$v_2(\alpha) = 0$ ($\alpha$ is odd); and*
3. *if $k$ is even, then $\beta = 1$.*

*Proof.* For $n \in A(k)$, $2^n \equiv k \pmod n$, so $n \mid T(n)$ gives $n \mid (\alpha k^\beta + \gamma)$. Since this holds for infinitely many $n$, the constant $\alpha k^\beta + \gamma$ must vanish, proving (1). For $T(n) \in A(k)$, `two_pow_dvd_k_of_mem_A` requires $v_2(T(n)) \le v_2(k) =: a$. For $\beta n > a \beta$, $v_2(2^{\beta n} - k^\beta) = v_2(k^\beta) = a \beta$, so $v_2(\alpha) + a \beta \le a$. Since $a \ge 0, \beta \ge 1, v_2(\alpha) \ge 0$, this forces $v_2(\alpha) = 0$ and (if $a \ge 1$) $\beta = 1$. $\square$

### 3.3 Computational Audit of $T(n) = 2^n - k$ on $K_{\mathrm{remaining}}$

Why do $T(n) = 2^n - k$ steps occasionally produce length-2 or length-3 finite chains on $K_{\mathrm{remaining}}$ before collapsing?
- `[PROVED]` **Observed finite chains (exact arithmetic):**
  - $k = -6$: $2 \to 2^2 + 6 = 10 \to 2^{10} + 6 = 1030 \in A(-6)$ ($1030 = 10 \cdot 103$, $103$ prime), then $2^{1030} + 6 \notin A(-6)$.
  - $k = -10$: $2 \to 2^2 + 10 = 14 \to 2^{14} + 10 = 16394 \in A(-10)$ ($16394 = 14 \cdot 1171$, $1171$ prime), then $2^{16394} + 10 \notin A(-10)$.
  - $k = 10$: $18 \to 2^{18} - 10 = 262134 \in A(10)$ ($262134 = 18 \cdot 14563$, $14563$ prime), then $2^{262134} - 10 \notin A(10)$ (fails modulo $p = 14563$).
  - $k = 7$: $5 \to 25 \to 33554425 = 25 \cdot 1342177 \in A(7)$ ($1342177$ prime).
  - $k = -12$: $4 \to 28 \to 268435468 = 28 \cdot 9586981 \in A(-12)$ ($9586981$ prime).
- **Mechanism:** Whenever $n_1 \in A(k)$ happens to satisfy $\operatorname{ord}_{\operatorname{oddPart}(n_1)}(k) \mid (p - 1)$ AND the quotient $p = (2^{n_1} - k)/n_1$ is **prime**, $n_2 = n_1 p \in A(k)$ follows automatically from Fermat's Little Theorem on $p$. Once the cofactor $(2^{n_t} - k)/n_t$ is composite (which occurs immediately as $n_t$ grows), the $\Omega(n_t^2)$ order barrier of Theorem 3.1 breaks alignment.

---

## 4. Lean-4-Ready Theorem Statements (Task 3)

All declarations below match the namespace `ProofGen.Erdos479` and existing definitions (`A`, `oddPart`, `omegaO`, `two_pow_dvd_k_of_mem_A`, `finite_mem_A_of_primeFactors_subset`, `odd_prime_pow_dvd_k_pow_pred_sub_one`).

```lean
import ProofGen.Erdos479.StructuralBarriers
import ProofGen.Erdos479.ClosingReductions

namespace ProofGen.Erdos479

/-- Theorem 1.1: No nonconstant polynomial `P : Polynomial ℤ` satisfies `P(t) ∈ A k`
for all sufficiently large `t : ℕ`, for ANY `k : ℤ`. -/
theorem not_forall_ge_poly_mem_A (k : ℤ) (P : Polynomial ℤ) (hdeg : 1 ≤ P.natDegree)
    (t₀ : ℕ) :
    ∃ t ≥ t₀, (P.eval (t : ℤ)).toNat ∉ A k ∨ P.eval (t : ℤ) ≤ 0 := by sorry

/-- Theorem 1.2: No geometric progression `M * b ^ t` (`b ≥ 2, M ≥ 1`) lies in `A k`
for infinitely many `t`, when `k ∉ {-1, 0, 1}`. -/
theorem finite_geometric_mem_A {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {M b : ℕ} (hM : 1 ≤ M) (hb : 2 ≤ b) :
    { t : ℕ | M * b ^ t ∈ A k }.Finite := by sorry

/-- Theorem 1.3 (Cyclotomic-Quotient Obstruction): For any `k ∉ {0} ∪ {±2^r : r ≥ 0}`,
monic `g : Polynomial ℤ` with `1 ≤ g.natDegree` dividing `X ^ D - 1`, and `m ≥ 1`,
only finitely many `n` have `(g.eval ((2 : ℤ) ^ n)) / m` dividing some `N ∈ A k`. -/
theorem finite_cyclotomic_quotient_dvd_mem_A {k : ℤ}
    (hk0 : k ≠ 0) (hk_pos : ∀ r : ℕ, k ≠ (2 : ℤ) ^ r) (hk_neg : ∀ r : ℕ, k ≠ -((2 : ℤ) ^ r))
    {g : Polynomial ℤ} (hg_monic : g.Monic) (hg_deg : 1 ≤ g.natDegree)
    {D m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m)
    (hg_dvd : g ∣ Polynomial.X ^ D - 1) :
    { n : ℕ | ∃ N ∈ A k, 1 < (g.eval ((2 : ℤ) ^ n) / (m : ℤ)).natAbs ∧
      ((m : ℤ) ∣ g.eval ((2 : ℤ) ^ n)) ∧
      (g.eval ((2 : ℤ) ^ n) / (m : ℤ)) ∣ (N : ℤ) }.Finite := by sorry

/-- Theorem 2.1: Exact sharp iff characterization of linear order-divisibility finiteness
for all `k ∉ {0, 1}`, `A_coeff : ℤ` (`A_coeff ≠ 0`), and `B : ℤ`. -/
theorem finite_mem_A_of_linear_order_dvd_iff {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    {A_coeff : ℤ} (hA : A_coeff ≠ 0) (B : ℤ) :
    { n : ℕ | n ∈ A k ∧
      (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣ A_coeff * n + B }.Finite ↔
      (∀ i : ℕ, k = (2 : ℤ) ^ i → A_coeff * i + B ≠ 0) ∧
      (∀ i : ℕ, k = -((2 : ℤ) ^ i) → 2 ∣ A_coeff → A_coeff * i + B ≠ 0) := by sorry

/-- Theorem 2.2: Linear order-divisibility barrier with `A, B` depending on `v_2(n)`
and `gcd(n, M)` for any fixed `M ≥ 1` on `k ∉ {0} ∪ {±2^i}`. -/
theorem finite_mem_A_of_linear_order_dvd_v2_gcd {k : ℤ}
    (hk0 : k ≠ 0) (hk_pos : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk_neg : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i))
    {M : ℕ} (hM : 1 ≤ M)
    (A_fn : ℕ → ℕ → ℤ) (hA_ne : ∀ a g, A_fn a g ≠ 0) (B_fn : ℕ → ℕ → ℤ) :
    { n : ℕ | n ∈ A k ∧
      (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣
        A_fn (n.factorization 2) (Nat.gcd n M) * n +
        B_fn (n.factorization 2) (Nat.gcd n M) }.Finite := by sorry

/-- Theorem 2.3: Odd-`k` unitary monomial order-divisibility collapses to `⊆ {1}`. -/
theorem odd_k_monomial_order_dvd_subset_one {k : ℤ} (hk_odd : k % 2 = 1)
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (hn : n ∈ A k)
    (hord : orderOf (2 : ZMod (oddPart n)) ∣ n ^ d) : n = 1 := by sorry

/-- Theorem 2.4: Bounded-`omegaO` monomial order-divisibility finiteness for `k ∉ {-1, 0, 1}`. -/
theorem finite_mem_A_of_bounded_omegaO_monomial_order_dvd {k : ℤ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    {A_coeff : ℤ} (hA : A_coeff ≠ 0) {d R : ℕ} (hd : 1 ≤ d) :
    { n : ℕ | n ∈ A k ∧ omegaO n ≤ R ∧
      (orderOf (2 : ZMod (oddPart n)) : ℤ) ∣ A_coeff * (n : ℤ) ^ d }.Finite := by sorry

/-- Theorem 3.1 (Main Affine-Exponential Order Lower Bound on `K_remaining`):
If `T(n) = α * 2^(β * n) + γ` (`α, β ≥ 1`) lands in `A k` (`k ∉ {0} ∪ {±2^i}`),
then `γ ≠ 0`, `oddPart γ.natAbs ≠ oddPart α`, and `orderOf (2 : ZMod (oddPart (T n))) ≥ c * n^2`. -/
theorem affine_exp_mem_A_order_lower_bound {k : ℤ}
    (hk0 : k ≠ 0) (hk_pos : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk_neg : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i))
    {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (γ : ℤ) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (α * 2 ^ (β * n) + γ).toNat ∈ A k →
      (orderOf (2 : ZMod (oddPart (α * 2 ^ (β * n) + γ).toNat)) : ℝ) ≥ C * (n : ℝ) ^ 2 := by sorry

/-- Theorem 3.2 (Divisibility-Preserving Exponential Map Rigidity):
If `T(n) = α * 2^(β * n) + γ` satisfies `n ∣ T(n)` and `T(n) ∈ A k` (`k ≠ 0`)
for infinitely many `n ∈ A k`, then `γ = -α * k^β`, `¬ 2 ∣ α`, and `(2 ∣ k → β = 1)`. -/
theorem divisibility_preserving_exp_map_rigidity {k : ℤ} (hk0 : k ≠ 0)
    {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (γ : ℤ)
    (hinf : { n : ℕ | n ∈ A k ∧ 0 < (α : ℤ) * (2 : ℤ) ^ (β * n) + γ ∧
      (n : ℤ) ∣ (α : ℤ) * (2 : ℤ) ^ (β * n) + γ ∧
      ((α : ℤ) * (2 : ℤ) ^ (β * n) + γ).toNat ∈ A k }.Infinite) :
    γ = -((α : ℤ) * k ^ β) ∧ ¬ 2 ∣ α ∧ ((2 : ℤ) ∣ k → β = 1) := by sorry

end ProofGen.Erdos479
```

*(Note: The `sorry` placeholders above are strictly inside a Markdown report proposing candidate Lean 4 theorem signatures for future formalization — no `.lean` project files were modified.)*
