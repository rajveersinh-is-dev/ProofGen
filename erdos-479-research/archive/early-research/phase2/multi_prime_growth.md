# Phase 2 Track B: Multi-Prime Growth ($n \mapsto nQ$)

**Status Summary:**
- **Exact Coprime & Squarefree Multi-Prime Adjoining:** `FORMALIZED` & `PROVED` (`adjoin_coprime_iff`, `adjoin_squarefree_finset_iff` in `ProofGen/Erdos479/MultiPrime.lean`).
- **Strict Bypass of Single-Prime Dead Ends:** `FORMALIZED` & `COMPUTED` (`bypass_ten_witness`, `bypass_twelve_witness`).
- **Repeatable Unconditional Invariant $\mathcal{I}(k, n)$ for Generic $k$:** `OPEN / OBSTRUCTED`.

---

## 1. Exact Multi-Prime Equivalence Theorems

Given $n \in A(k)$ and $Q > 0$ with $\gcd(n, Q) = 1$:

### General Coprime Adjoining (`adjoin_coprime_iff`)
$$n Q \in A(k) \iff \bigl(k^Q \equiv k \pmod n\bigr) \ \wedge\ \bigl(Q \mid 2^{nQ} - k\bigr).$$
- Notice: $\gcd(k, n) = 1$ is **not** required (important whenever $k$ is even and $2 \mid n$). Modulo $n$, $2^{nQ} = (2^n)^Q \equiv k^Q \pmod n$, so $n \mid 2^{nQ} - k \iff k^Q \equiv k \pmod n$.

### Squarefree Finite Set of Primes (`adjoin_squarefree_finset_iff`)
Let $P$ be a finite set of primes not dividing $n$, and $Q = \prod_{p \in P} p$. By Fermat's Little Theorem ($2^p \equiv 2 \pmod p$),
$$n Q \in A(k) \iff \bigl(k^Q \equiv k \pmod n\bigr) \ \wedge\ \forall p \in P,\ p \mid 2^{n \cdot (Q / p)} - k.$$

### Prime-Power Extension ($Q = p^b$, $p \nmid n$, $b \ge 2$)
Writing $Q = p^b$, we need simultaneously:
1. $k^{p^b} \equiv k \pmod n$,
2. $p \mid 2^n - k$ (by $2^{n p^b} \equiv 2^n \pmod p$),
3. $v_p(2^{n p^b} - k) \ge b$.
Wait: Unlike the binomial $2^{n p^b} - 1$ (where LTE gives $v_p(2^{n p^b} - 1) = v_p(2^n - 1) + b$ whenever $p \mid 2^n - 1$ and $p$ odd), here **$2^{n p^b} - k = (2^{n p^b} - 2^n) + (2^n - k)$**! Since $p^2 \mid 2^{n p} - 2^n$ (wait: $\operatorname{ord}_{p^2}(2) \mid p(p-1)$, wait $2^{np} - 2^n = 2^n(2^{n(p-1)} - 1)$ has $p \mid 2^{n(p-1)} - 1$, NOT $p^2$ unless $n$ cancels or $p$ is Wieferich/order-special!), raising $v_p(2^{n p^b} - k)$ to $\ge b$ is constrained by `odd_prime_pow_dvd_k_pow_pred_sub_one` ($p^b \mid k^{p-1} - 1$!), which **blocks** prime-power growth for all non-Wieferich primes ($b = 1$ max unless $p^2 \mid k^{p-1} - 1$).

---

## 2. Strict Bypass of Single-Prime Obstructions

Two concrete Phase 2 witnesses prove that multi-prime adjoining **strictly escapes** single-prime dead ends:

1. **$k = 10$, Seed $n = 2 \in A(10)$ (`bypass_ten_witness`):**
   - Here $2^2 - 10 = -6$ has primes $\{2, 3\}$, so neither $p_1 = 13$ nor $p_2 = 641$ satisfies $2 p_j \in A(10)$.
   - Yet for $Q = 13 \cdot 641$, $13 \mid 2^{2 \cdot 641} - 10$, $641 \mid 2^{2 \cdot 13} - 10$, and $10^Q \equiv 0 \equiv 10 \pmod 2$, giving $16666 \in A(10)$!
2. **$k = 12$, Seed $n = 4 \in A(12)$ (`bypass_twelve_witness`):**
   - Here $2^4 - 12 = 4$ has **NO odd prime divisors whatsoever**: **no prime $p \nmid 4$ satisfies $4 p \in A(12)$**!
   - Yet with $Q = 23 \cdot 1823$, $4 \cdot 23 \cdot 1823 = 167716 \in A(12)$!
3. **Order-Cancellation Mechanism (General Principle):**
   Even when $k^{p_1} \not\equiv k \pmod n$ and $k^{p_2} \not\equiv k \pmod n$, if $\operatorname{ord}_n(k) \mid p_1 p_2 - 1$ (e.g. $p_1 p_2 \equiv 1 \pmod{\operatorname{ord}_n(k)}$), then $k^{p_1 p_2} \equiv k \pmod n$ holds without holding for either factor individually.

---

## 3. Why Repeatability Remains Obstructed for Generic $k$

To make $n \mapsto n Q$ unconditionally repeatable for arbitrary fixed $k \notin \{0, -1, \pm 2^i\}$, an invariant $\mathcal{I}(k, n)$ must guarantee, given $n$, the existence of primes $P = \{p_1, \dots, p_r\}$ disjoint from $n$ satisfying:
$$\prod_{p \in P} p \text{ shifts } k^Q \equiv k \pmod n \qquad\text{AND}\qquad p_j \mid 2^{n \prod_{i \neq j} p_i} - k \quad (\forall j).$$
When $k \notin \{0, -1, \pm 2^i\}$, $2^{n (Q/p_j)} - k$ is a non-binomial shifted exponential whose prime divisors are coupled cyclically across $j = 1, \dots, r$. No known unconditional theorem produces a mutually self-consistent tuple $(p_1, \dots, p_r)$ even for $r = 2$, matching our Phase 2 Track A2 obstruction (`n = 2^a p q`).
