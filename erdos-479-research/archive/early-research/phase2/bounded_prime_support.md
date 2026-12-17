# Phase 2 Track A1 & A3: Bounded Odd-Prime Support Classification & Barriers

**Status Summary:**
- **Track A1 ($\omega_o(n) \le 1$):** `FORMALIZED` & `PROVED` (`A_le_one_infinite_iff` in `ProofGen/Erdos479/BoundedSupport.lean`).
- **Track A3 (Finite-Support-Plus-One-Prime-Power):** `FORMALIZED` & `PROVED` (`finite_mem_A_of_primeFactors_sdiff_card_le_one`, `two_primes_gt_of_infinite_subset_A`).

---

## 1. Complete One-Odd-Prime Classification ($\omega_o(n) \le 1$)

Let $\omega_o(n) = \#\{p : p \text{ odd prime},\ p \mid n\}$ (`omegaO n`) and $A_{\le 1}(k) = \{n \in A(k) : \omega_o(n) \le 1\}$.

### Theorem (`A_le_one_infinite_iff`)
For **every** integer $k \in \mathbb{Z}$,
$$A_{\le 1}(k) \text{ is infinite} \iff k \in \{0, -1\} \cup \{2^{2^a} : a \in \mathbb{N}\}.$$

*(Note: $k = 1$ is automatically excluded on both sides because $2^{2^a} \ge 2 > 1$ for all $a \in \mathbb{N}$, and $A(1) = \{1\}$ is finite.)*

### Proof Breakdown & Boundary Checks

1. **($\Leftarrow$) Infinitude on the Exact Characterizing Set:**
   - **$k = 0$:** $2^m \in A(0)$ for all $m \ge 1$ (`m ≤ 2^m`), and $\omega_o(2^m) = 0 \le 1$.
   - **$k = -1$ (`mem_A_neg_one_omegaO_le_one_iff`):** All $n = 3^m$ ($m \ge 0$) lie in $A(-1)$ by `three_pow_succ_dvd_two_pow_three_pow_add_one` with $\omega_o(3^m) \le 1$. Conversely, any $n \in A(-1)$ with $\omega_o(n) \le 1$ is odd (`odd_of_mem_A_of_odd`), so either $n = 1 = 3^0$ or $n = p^b$ ($p$ odd prime). Since $2^{p^b} \equiv 2 \pmod p$ by induction on $b$ using Fermat's Little Theorem, $p \mid 2^{p^b} + 1 \implies p \mid 3 \implies p = 3$. Thus
     $$A_{\le 1}(-1) = \{3^m : m \in \mathbb{N}\}.$$
   - **$k = 2^{2^a}$ (`two_pow_two_pow_mul_prime_mem_A`):** Fix $a \ge 0$ and take **any** odd prime $p$. Then $\gcd(2^a, p) = 1$, $a \le 2^a \le 2^a p \implies 2^a \mid 2^{2^a p} - 2^{2^a}$, and $2^{2^a p} = (2^p)^{2^a} \equiv 2^{2^a} \pmod p$ by Fermat's Little Theorem. Thus $2^a p \in A(2^{2^a})$ with $\omega_o(2^a p) = 1$ for infinitely many primes $p$.

2. **($\Rightarrow$) Finiteness Outside $\{0, -1\} \cup \{2^{2^a}\}$:**
   Suppose $k \notin \{0, -1\} \cup \{2^{2^a} : a \in \mathbb{N}\}$. If $k = 1$, $A(1) = \{1\}$ is finite. Assume $k \notin \{-1, 0, 1\}$. For any $n \in A_{\le 1}(k)$ and any prime factor $q \mid n$:
   - Either $q = 2$,
   - Or $q$ is the unique odd prime dividing $n$, so $n = 2^a q^b$ ($a = v_2(n), b = v_q(n) \ge 1$).
     By `two_pow_dvd_k_of_mem_A`, $2^a \mid k$, forcing $a < |k| + 1$.
     Modulo $q$, $(2^{q^b})^{2^a} \equiv 2^{2^a} \pmod q$, so $q \mid 2^{2^a} - k$. Because $k \neq 2^{2^a}$, $2^{2^a} - k \neq 0$, restricting $q$ to a finite set of primes `S` independent of $n$. Applying `finite_mem_A_of_primeFactors_subset` proves $A_{\le 1}(k)$ is finite.

3. **Notable Edge Case ($k = 2^i \neq 2^{2^a}$, e.g. $k = 8, 32$):**
   Even though $A(8)$ is infinite, $A_{\le 1}(8)$ is **finite** (up to $2 \times 10^6$, $A_{\le 1}(8)$ contains only 7 elements), because $a \le v_2(8) = 3 \implies 2^{2^a} - 8 \in \{-6, -4, 8, 248\} \neq 0$.

---

## 2. Track A3: General Fixed-Support & Two-Prime-Growth Barriers

### Theorem (`finite_mem_A_of_primeFactors_sdiff_card_le_one`)
Suppose $k \in \mathbb{Z} \setminus (\{0, -1\} \cup \{2^i : i \in \mathbb{N}\})$ (notice $k = 1 = 2^0$ is also excluded here, though $A(1) = \{1\}$ is finite). For **every** finite set of primes $S \subset \mathbb{P}$,
$$\{ n \in A(k) : \#(\operatorname{primeFactors}(n) \setminus S) \le 1 \} \text{ is finite},$$
even allowing an arbitrary prime power $q^c$ ($q \notin S$, $c \ge 1$ unbounded) outside $S$.

### Proof Structure
1. Decompose $n = M \cdot q^c$ where $\operatorname{primeFactors}(M) \subseteq S$ and $q \notin S$.
2. Because `odd_prime_pow_dvd_k_pow_pred_sub_one` and `two_pow_dvd_k_of_mem_A` depend only on $p^e \mid n$ (not on the cofactor $n / p^e$), every $p \in S$ satisfies $p^{v_p(n)} \le B(p)$, bounding $M \le M_{\max} := \prod_{p \in S} B(p)$ uniformly in $n$.
3. If $q = 2$, $2^c \mid k$ bounds $q = 2$. If $q$ is odd, Fermat gives $2^n \equiv 2^M \pmod q$, so $q \mid 2^M - k \neq 0$ (since $k \neq 2^M$), bounding $q \le 2^{M_{\max}} + |k|$.
4. Thus `n.primeFactors` stays inside the single fixed finite set $S' = \{2\} \cup S \cup [0, 2^{M_{\max}} + |k|]$, and `finite_mem_A_of_primeFactors_subset` yields finiteness.

### Two-Prime-Growth Corollary (`two_primes_gt_of_infinite_subset_A`)
For every $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$ (including $k = 1$ vacuously), on every infinite subset $T \subseteq A(k)$, the **second-largest prime factor** $P_2^+(n) \to \infty$ (for every $B$, some $n \in T$ has two distinct prime factors $> B$).

### Sharpness of Excluded Regimes
- $k = 0$: $S = \emptyset$ has $n = 2^m$ infinite ($\omega_o = 0$).
- $k = -1$: $S = \{3\}$ has $n = 3^m \cdot 19 \in A(-1)$ infinite ($q = 19$ outside $S$).
- $k = 2^i$ ($i \ge 1$): $S = \operatorname{primeFactors}(i)$ has $n = i \cdot q \in A(2^i)$ infinite for primes $q \equiv 1 \pmod L$.
- $k = -2^i$ ($i \ge 1$): **NOT** excluded! Every infinite subset of $A(-2^i)$ must satisfy $P_2^+(n) \to \infty$.

---

## 3. Higher Fixed Bound $\omega_o(n) \le r$ ($r \ge 2$)

- By `finite_mem_A_of_primeFactors_sdiff_card_le_one`, for any fixed $r \ge 2$ and $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$, no infinite subset of $A(k)$ with $\omega_o(n) \le r$ can keep $(r - 1)$ of its odd prime factors bounded. Every odd prime except possibly the top one? No — even stronger: **at least two** distinct odd prime factors must tend to infinity simultaneously!
- Unconditional finiteness of $\{n \in A(k) : \omega_o(n) \le r\}$ for $r \ge 2$ and generic $k$ is **OPEN** (see [two_prime_support.md](./two_prime_support.md)).
