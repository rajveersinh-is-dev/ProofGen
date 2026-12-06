# Phase 3 Informal Structural Obstructions (`C-034`)

> **Phase 4 Errata & Formalization Notice:** Phase 4 adversarial review identified proof gaps in Proposition 1.1 (Capelli prime-power/ramification constant and $u=0$ edge case), an off-by-one statement bound (`2^u > |k| + 2` instead of `2^{u-1} > |k| + 1`) in Proposition 2.1, a negative-exponent sign bug in Proposition 3.1, and an unused $n \in A(k)$ assumption in Proposition 4.1. All four have been repaired with complete proofs in [../phase4/repaired_obstructions.md](../phase4/repaired_obstructions.md), and Propositions 2.1, 3.1, and 4.1 are now **formally proved in Lean 4** in `ProofGen/Erdos479/CyclotomicObstructions.lean`. The original Phase 3 text below is preserved verbatim for historical auditability.

This document records the complete, self-contained mathematical proofs of the three Phase 3 Cycle 3 informal obstructions (`C-034`), preserving full auditability in the repository.

Let $k \in K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$, and write $|k| = 2^{v_2(k)} k_{\mathrm{odd}}$ with $k_{\mathrm{odd}} \ge 3$ odd, so $k$ has at least one odd prime divisor $p_0 \mid k_{\mathrm{odd}}$.

---

## 1. Capelli Polynomial-Factor Obstruction

Suppose one attempts to generate an infinite family in $A(k)$ by writing $n = d u + r$ ($0 \le r < d$) and $X = 2^u$, factoring $2^n - k = 2^r X^d - k = D(X) E(X)$ in $\mathbb{Z}[X]$ with a nonconstant irreducible factor $D(X) \in \mathbb{Z}[X]$.

**Proposition 1.1.** *There exists a constant $B(k) \ge 1$ depending only on $k$ such that for all $d \ge 1, r \ge 0$, every irreducible factor $D(X) \in \mathbb{Z}[X]$ of $2^r X^d - k$ has $\deg D \ge d / B(k)$. Consequently, for sufficiently large $n = d u + r$, $|D(2^u)| > n$, so no nontrivial polynomial factor $D(2^u)$ of $2^n - k$ can divide $n$.*

*Proof.* Write $D(X) = \sum_{j=0}^{\delta} a_j X^j$ ($\delta = \deg D \ge 1$, $a_\delta > 0$, $a_0 \neq 0$) and $2^r X^d - k = D(X) E(X)$.
1. Comparing leading and constant coefficients gives $a_\delta \mid 2^r$ (so $a_\delta = 2^{r_1}$ for some $0 \le r_1 \le r$) and $a_0 \mid k$.
2. Over $\mathbb{C}$, every root $\alpha$ of $D(X)$ satisfies $\alpha^d = k / 2^r$, so $|\alpha| = (|k|/2^r)^{1/d}$. Multiplying over all $\delta$ roots of $D(X)$ gives
   $$\frac{|a_0|}{2^{r_1}} = \frac{|a_0|}{|a_\delta|} = \prod_{D(\alpha)=0} |\alpha| = \left(\frac{|k|}{2^r}\right)^{\delta/d},$$
   hence $|a_0|^d \cdot 2^{r \delta} = |k|^\delta \cdot 2^{r_1 d}$.
3. Taking the $p_0$-adic valuation (with odd prime $p_0 \mid k_{\mathrm{odd}}$, so $v_{p_0}(2) = 0$ and $v_{p_0}(k) \ge 1$) gives
   $$d \cdot v_{p_0}(a_0) = \delta \cdot v_{p_0}(k) \implies \frac{\delta}{d} = \frac{v_{p_0}(a_0)}{v_{p_0}(k)} \ge \frac{1}{v_{p_0}(k)},$$
   since $D(X)$ is nonconstant and $a_0 \mid k$ with $v_{p_0}(a_0) \ge 1$ (if $v_{p_0}(a_0) = 0$, then $\delta = 0$). Setting $B(k) := v_{p_0}(k) \ge 1$ yields $\delta \ge d / B(k)$.
4. By Capelli's theorem on $X^d - k/2^r$ over $\mathbb{Q}$ (applied over $\mathbb{Q}(i)$ in the Sophie Germain case), $D(X)$ has the form $G(X^{m'})$ where any prime factor $p$ of $d/m'$ (other than $2$ in the Sophie Germain factor $4$) satisfies $p \le v_{p_0}(k)$ (since $v_{p_0}(k/2^r) = v_{p_0}(k) \ge 1$ and the Sophie Germain quadratic roots $\beta(1 \pm i)$ have norm $2\beta^2$ with $v_{p_0}(2\beta^2) = v_{p_0}(k)$, bounding any ramified valuation index by $v_{p_0}(k)$). Hence $d/m' \le B'(k)$ for a constant $B'(k) \ge 1$ depending only on $k$, while $\deg G = \delta_0 \ge 1$. For $u \ge 1$ and $0 \le r < d$, we have $u m' \ge (d u) / B'(k) \ge (n - r) / B'(k) > (n - d) / B'(k)$ (and since $r < d \le d u$, $u m' \ge n / (2 B'(k))$). Every root $\beta$ of $G(Y)$ satisfies $|\beta| = |k/2^r|^{m'/d} \le |k|$, so once $2^{u m'} \ge 2|k| + 2$ (which holds for all sufficiently large $n$),
   $$|D(2^u)| = |G(2^{u m'})| = |a_\delta| \prod_{G(\beta)=0} |2^{u m'} - \beta| \ge (2^{u m'} - |k|)^{\delta_0} \ge 2^{u m' - 1} \ge 2^{\frac{n}{2 B'(k)} - 1} > n.$$
   Thus for all sufficiently large $n = d u + r$, no nontrivial polynomial factor $D(2^u)$ of $2^n - k$ can divide $n$. $\square$

---

## 2. Exponential-Factor Obstruction ($n = M(2^u - \varepsilon)$)

**Proposition 2.1.** *Fix $\varepsilon \in \mathbb{Z} \setminus \{0\}$. Suppose infinitely many integers $n = M(2^u - \varepsilon) \in A(k)$ ($M \ge 1$, $u \to \infty$) arise from an algebraic or small-remainder divisibility $(2^u - \varepsilon) \mid 2^n - k$ obtained by reducing $2^u \equiv \varepsilon \pmod{2^u - \varepsilon}$ with $n = q u + r$ ($0 \le r < u$) and $\varepsilon^q 2^r = k$ (for infinitely many $u$). Then $|\varepsilon| = 1$ and $k = \pm 2^r \notin K_{\mathrm{remaining}}$. Moreover, if $\varepsilon = \pm 1$, then $(2^u - \varepsilon) \mid (\varepsilon^q 2^r - k)$ forces $\varepsilon^q 2^r = k$ for all $2^u > |k| + 2$, again forcing $k = \pm 2^r$.*

*Proof.*
1. Since $n \ge 2^u - |\varepsilon|$ and $n = q u + r$ with $0 \le r < u$, we have $q \ge (2^u - |\varepsilon| - (u-1))/u \to \infty$ as $u \to \infty$.
2. In $2^n \equiv \varepsilon^q 2^r \pmod{2^u - \varepsilon}$, an identity $\varepsilon^q 2^r = k$ for unbounded $q$ forces $|\varepsilon| = 1$ (otherwise $|\varepsilon|^q 2^r \ge 2^q > |k|$), hence $k = \pm 2^r \notin K_{\mathrm{remaining}}$.
3. When $\varepsilon = \pm 1$, $|\varepsilon^q 2^r - k| \le 2^{u-1} + |k| < 2^u - 1 \le 2^u - \varepsilon$ for all $u$ with $2^{u-1} > |k| + 1$. An integer strictly smaller in magnitude than $|2^u - \varepsilon|$ is divisible by $2^u - \varepsilon$ if and only if it equals $0$, forcing $k = \varepsilon^q 2^r = \pm 2^r$. $\square$

---

## 3. Bounded-Fraction Cyclotomic Obstruction

**Proposition 3.1.** *Fix integers $m \ge 1$ and $a \in \mathbb{Z}$. There are only finitely many odd primes $p$ such that $d_p := \operatorname{ord}_p(2)$ has $m \mid d_p$ and $p \mid 2^{c (d_p / m) + a} - k$ for some $c \in \mathbb{Z}$ (treating negative $a$ as $2^a \equiv k$ rearranged).*

*Proof.* Write $d_p = m u$ and let $a^+ = \max(0, a)$, $a^- = \max(0, -a)$, so $p \mid 2^{c u + a^+} - k \cdot 2^{a^-}$. Set $m' := m / \gcd(c, m)$. Then $x := 2^u \pmod p$ has exact multiplicative order $m$, while $x^c$ has exact order $m'$, so $x^{c m'} \equiv 1 \pmod p$. Combined with $x^c \cdot 2^{a^+} \equiv k \cdot 2^{a^-} \pmod p$, raising to the $m'$-th power yields $(k \cdot 2^{a^-})^{m'} \equiv (x^c \cdot 2^{a^+})^{m'} \equiv 2^{a^+ m'} \pmod p$, so $p$ divides $(k \cdot 2^{a^-})^{m'} - 2^{a^+ m'}$.
Wait: why is $(k \cdot 2^{a^-})^{m'} - 2^{a^+ m'} \neq 0$ for $k \in K_{\mathrm{remaining}}$?
Because $k \notin \{0\} \cup \{\pm 2^i : i \ge 0\}$ implies $|k|$ has an odd prime divisor $p_0 \ge 3$, whereas $2^{a^+ m'}$ and $2^{a^- m'}$ are powers of $2$, so $|k|^{m'} 2^{a^- m'} \neq 2^{a^+ m'}$! Thus $p \le |k|^{m'} 2^{a^- m'} + 2^{a^+ m'}$, bounding $p$ to a finite set. $\square$

---

## 4. $\Omega(n^2 / \log |u|)$ Order Lower Bound for $n \mapsto 2^n - k$

Write $k = 2^a u$ with $a = v_2(k) \ge 0$ and $|u| \ge 3$ odd. For $n \in A(k)$ with $n > a$, define $M_n := (2^n - k)/2^a = 2^{n-a} - u$ (note $M_n$ is odd).

**Proposition 4.1.** *As $n \to \infty$ ($2^{n-a-1} > |u| + 1$), $d_n := \operatorname{ord}_{M_n}(2)$ satisfies*
$$d_n = \Omega\!\left(\frac{n^2}{\log |u|}\right).$$

*Proof.* Write $d_n = q(n - a) + r$ with $q \ge 0$ and $0 \le r < n - a$.
1. If $q = 0$, then $1 \le d_n = r < n - a$, so $2^r - 1 \ge 1$ cannot be divisible by $|M_n| \ge 2^{n-a} - |u| > 2^{n-a-1} > 2^r - 1$. Thus $q \ge 1$.
2. Since $2^{n-a} \equiv u \pmod{M_n}$, we have $1 \equiv 2^{d_n} = (2^{n-a})^q 2^r \equiv u^q 2^r \pmod{M_n}$. Write $u^q 2^r - 1 = t (2^{n-a} - u)$ for $t \in \mathbb{Z}$. Note $t \neq 0$ because $|u| \ge 3$ and $q \ge 1$ give $|u^q 2^r| \ge 3 > 1$. Moreover,
   $$|t| \cdot |2^{n-a} - u| = |u^q 2^r - 1| \le |u|^q 2^{n-a-1} + 1.$$
   Since $2^{n-a} - |u| > \frac{2}{3} 2^{n-a}$ for large $n$, $|t| < |u|^q$ (in fact $|t| \le |u|^q$).
3. Rearranging $u^q 2^r - 1 = t(2^{n-a} - u)$ gives
   $$t \cdot 2^{n-a} - u^q 2^r = t u - 1.$$
   Note $t u - 1 \neq 0$ because $|t| \ge 1$ and $|u| \ge 3$ imply $|t u| \ge 3 > 1$. Since $r < n - a$, $2^r$ divides the left-hand side, hence $2^r \mid (t u - 1)$, giving
   $$2^r \le |t u - 1| \le |u|^{q+1} + 1.$$
4. Substituting back into $t \cdot 2^{n-a} = u^q 2^r + t u - 1$ (with $|t| \ge 1$):
   $$2^{n-a} \le |t| 2^{n-a} \le |u|^q (|u|^{q+1} + 1) + (|u|^{q+1} + 1) \le 2 |u|^{2q+1} + 2.$$
   Taking $\log_2$ gives $n - a \le (2q + 1) \log_2 |u| + O(1)$, so $q \ge \frac{n - a - O(1)}{2 \log_2 |u|}$, and hence $d_n \ge q(n - a) = \Omega\!\left(\frac{n^2}{\log |u|}\right)$. $\square$
