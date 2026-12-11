# Phase 2 Track A2: Two-Prime Support ($\omega_o(n) \le 2$) Analysis

**Status Summary:**
- **Resolved infinite families with $\omega_o(n) = 2$:** `FORMALIZED` for $k = -1$ (for all $r \ge 1$ via `A_neg_one_omegaO_eq_infinite`), $k = 2$ (via Aurifeuillean `A_two_omegaO_eq_two_infinite`), $k = 2^{2^a}$ (`ω_o = 1`), and $k = 2^{2^s p^e}$ (`A_two_pow_mul_odd_prime_pow_omegaO_eq_two`).
- **One-prime-bounded $\omega_o(n) \le 2$ finiteness ($k \notin \{0, -1, 2^i\}$):** `PROVED` & `FORMALIZED` (`finite_mem_A_of_primeFactors_sdiff_card_le_one`).
- **Unrestricted $\omega_o(n) = 2$ ($p, q \to \infty$ simultaneously) for generic $k$:** `OPEN` (and heuristically expected to be *infinite*, not finite!).

---

## 1. Which Known Cases Have Infinite $A_{=2}(k)$?

| Family of $k$ | Infinite in $A_{=2}(k)$? | Proof / Mechanism | Formalized Lemma |
|---|---|---|---|
| $k = 0$ | **NO** ($A_{=2}(0) = \emptyset$) | Odd primes cannot divide $2^n$ | `A(0) = {2^m}` |
| $k = -1$ | **YES** (for all $r \ge 1$, $A_{=r}(-1)$ infinite) | $n = 3^m \cdot 19$ ($m \ge 2$) gives $\omega_o = 2$; more generally $3^m \prod_{j=2}^r p_j$ where $\operatorname{ord}_{p_j}(2) = 2 \cdot 3^j$ | `A_neg_one_omegaO_eq_infinite` |
| $k = 2$ | **YES** | Elementary Aurifeuillean factorization $2^{2\ell} + 1 = L_\ell R_\ell$ for primes $\ell \ge 7$; $v_5(4^\ell + 1) = 1 \implies p \mid L_\ell, q \mid R_\ell$ ($p,q \neq 5$) satisfy $\operatorname{ord}_p(2) = \operatorname{ord}_q(2) = 4\ell$, so $pq \in A(2)$ | `A_two_omegaO_eq_two_infinite` |
| $k = 2^{2^s p^e}$ ($p$ odd prime, $e \ge 1$) | **YES** | $n = (2^s p^e) q$ for infinitely many primes $q \equiv 1 \pmod{\operatorname{ord}_{p^e}(2)}$ | `A_two_pow_mul_odd_prime_pow_omegaO_eq_two` |
| $k = 2^{2^s}$ ($s \ge 1$, $\omega_o(i) = 0$) | Unknown whether $A_{=2}(2^{2^s})$ is infinite ($n = ip$ gives $\omega_o = 1$, not $2$) | e.g. $k = 4$ ($i = 2$) has 2-prime hits (`30, 132, 170, ...`) requiring $\gcd(2pq/2, \dots)$-type couplings | `OPEN` |
| $k = 2^i$ with $\omega_o(i) \ge 2$ | Unknown ($n = ip$ gives $\omega_o = \omega_o(i) + 1 \ge 3$) | Requires $M \neq i$ or coupled varying primes | `OPEN` |
| $k = -2^i$ ($i \ge 1$) | **Bounded-min is FINITE**; unrestricted $p,q \to \infty$ **OPEN** | Bang lift multiplies $n \mapsto np$ so $\omega_o \to \infty$; e.g. $k=-2$ has `66, 946, 383846, 3757426` up to $10^7$ | `two_primes_gt_of_infinite_subset_A` |

---

## 2. Structural Equations for $n = 2^a p^b q^c \in A(k)$ ($p < q$ odd primes)

For $k \notin \{0, -1\} \cup \{2^i : i \ge 0\}$ and $n = 2^a p^b q^c \in A(k)$ ($b, c \ge 1$):

1. **$2$-adic constraint:** $2^a \mid k$, so $0 \le a \le v_2(k)$ (`two_pow_dvd_k_of_mem_A`).
2. **Valuation / Wieferich constraints:**
   $$p^b \mid k^{p-1} - 1, \qquad q^c \mid k^{q-1} - 1$$
   (`odd_prime_pow_dvd_k_pow_pred_sub_one`). Note $k \notin \{-1, 0, 1\} \implies k^{p-1} - 1 \neq 0$, bounding $b, c$ for fixed $p, q$, though $b \ge 2$ occurs when $p$ is a base-$k$ Wieferich prime (e.g. $3^2 \mid (-8)^2 - 1 = 63$, giving `2412 = 4*9*67 ∈ A(-8)`).
3. **Coupled Fermat Reduction:** Since $2^{p^b} \equiv 2 \pmod p$ and $2^{q^c} \equiv 2 \pmod q$,
   $$\boxed{\; p \mid 2^{2^a q^c} - k \qquad\text{and}\qquad q \mid 2^{2^a p^b} - k. \;}$$
   In terms of multiplicative orders $d_p = \operatorname{ord}_p(2)$ and $d_q = \operatorname{ord}_q(2)$, when $b = c = 1$ and $p, q \nmid k$:
   $$2^a q \equiv \operatorname{ind}_2(k) \pmod{d_p}, \qquad 2^a p \equiv \operatorname{ind}_2(k) \pmod{d_q}.$$

---

## 3. Why Neither Finiteness Nor Infinitude Follows Unconditionally for Generic $k$

- **If $\min(p, q) \le X$ (one odd prime bounded):** Track A3 (`finite_mem_A_of_primeFactors_sdiff_card_le_one` with $S = \{2\} \cup \{\text{odd primes } \le X\}$) proves **unconditionally** that there are only **finitely many** solutions $n = 2^a p^b q^c \in A(k)$ for $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$.
- **If $p \to \infty$ and $q \to \infty$ simultaneously:**
  - **Heuristic (`HEURISTIC`):** Fix $a \le v_2(k)$ and vary $p$. The integer $2^{2^a p} - k$ has $\approx \log p$ prime factors $q$, each falling in the required residue class modulo $d_p \le p - 1$ with heuristic probability $\sim 1 / d_p \ge 1/p$ (when compatible). By Mertens' first theorem, $\sum_{p \le X} \frac{\log p}{p} \sim \log X$ already diverges (and $\sum_{p \le X} \frac{\log p}{d_p}$ can grow even faster when $d_p \ll p$), so heuristic models predict **infinitely many** two-prime solutions $n = 2^a p q \in A(k)$ even for $k = -3, -4, 6, 12$, though their magnitudes are sparse (in $[1, 10^7]$, $k = -4$ has 12 such solutions with the smaller odd prime reaching `677` in `5722004 = 4 * 677 * 2113` and the larger odd prime reaching `8681` in `3784916 = 4 * 109 * 8681`; $k = -3$ has 5 reaching `101 * 3919`; $k = 6$ has `10669` and `6611474`).
  - **Proof Obstruction:** Proving infinitude requires showing $2^{2^a p} - k$ infinitely often possesses a prime factor $q$ hitting the base-$k$ discrete-log congruence modulo $\operatorname{ord}_p(2)$ — strictly beyond Zsigmondy/Stewart/Dirichlet. Conversely, proving finiteness would refute this natural random-residue heuristic and confront base-$k$ Wieferich / coupled exponential congruences.
