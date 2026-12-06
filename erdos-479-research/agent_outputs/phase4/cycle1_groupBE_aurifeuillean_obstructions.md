# Phase 4 Cycle 1 — Groups B & E: Aurifeuillean Generalization & Cyclotomic Obstructions

**Date:** 2026-12-06  
**Scope:** Line-by-line analysis of `exists_aurifeuillean_primes_gt` (`ProofGen/Erdos479/BoundedSupport.lean`) and `A_two_pow_two_pow_omegaO_eq_two` (`ProofGen/Erdos479/TwoPrimeStructure.lean`), algebraic/order obstructions on $K_{\mathrm{remaining}}$ and $\pm 2^i$, full audit of all four obstructions in `erdos-479-research/research/phase3/informal_obstructions.md` with Lean-4-formalizable statements, and isolation of the minimal missing analytic/cyclotomic ingredient.

**Status Key:** Every claim is tagged `[PROVED]`, `[CONJECTURED]`, `[HEURISTIC]`, `[REFUTED]`, or `[OPEN/OBSTRUCTED]`.

---

## 1. Line-by-Line Analysis of the Aurifeuillean Construction (`k = 2^(2^s)`)

### 1.1 `exists_aurifeuillean_primes_gt` (`BoundedSupport.lean` L539–730)

`[PROVED]` Given any bound $M \in \mathbb{N}$, `exists_aurifeuillean_primes_gt M` produces a prime $l \ge 7$ and distinct odd primes $p, q > M$ with $\operatorname{ord}_p(2) = \operatorname{ord}_q(2) = 4l$ and $4l \mid p - 1$, $4l \mid q - 1$:

1. **Prime parameter & parity (L543–550):** Picks a prime $l > \max(M, 7)$ (`Nat.exists_infinite_primes`), so $l \ge 7$ and $l$ is odd. Sets $t := (l + 1)/2$ so $2t = l + 1$ and $t < l$.
2. **Sophie Germain / base-2 Aurifeuillean identity (L551–570):** Defines
   $$L := 2^l + 1 - 2^t, \qquad R := 2^l + 1 + 2^t.$$
   Algebraically, this is the $x = 1$, $y = 2^{(l-1)/2}$ specialization of $x^4 + 4y^4 = (x^2 + 2y^2 - 2xy)(x^2 + 2y^2 + 2xy)$, yielding
   $$L \cdot R = (2^l + 1)^2 - 2^{2t} = 2^{2l} + 2^{l+1} + 1 - 2^{l+1} = 2^{2l} + 1.$$
3. **Oddness & coprimality of $L, R$ (L571–589):** Since $2^{2l} + 1$ is odd, both $L$ and $R$ are odd. Any common prime divisor $d \mid L, R$ divides $R - L = 2^{t+1}$, forcing $d = 2$, contradiction; hence $\gcd(L, R) = 1$.
4. **Elimination of $5^2$ (`not_dvd_25_two_pow_two_mul_add_one`, L503–533, L590–627):** Over `ZMod 25`, $2^{2l} + 1 \equiv 4^l + 1$, and $\operatorname{ord}_{25}(4) = 10$. Checking residues $l \bmod 10$ via `interval_cases` shows $25 \mid 2^{2l} + 1 \iff l \equiv 5 \pmod{10}$, impossible for prime $l \ge 7$. Since $L > 5$ and $R > 5$ (L611–623), `extract_ne5` extracts prime factors $p \mid L$ and $q \mid R$ with $p \ne 5$, $q \ne 5$. Coprimality $\gcd(L, R) = 1$ gives $p \ne q$ (L628–630).
5. **Exact order pinning `ord_eq_4l` (L633–725):** For any prime $r \mid 2^{2l} + 1$ with $r \ne 5$:
   - $2^{2l} \equiv -1 \pmod r$, so $r \ne 2$, $\operatorname{ord}_r(2) \mid 4l$, and $\operatorname{ord}_r(2) \nmid 2l$.
   - Since $l$ is prime and $l \ge 7$, $\operatorname{ord}_r(2) \in \{4, 4l\}$.
   - If $\operatorname{ord}_r(2) = 4$, then $r \mid 2^4 - 1 = 15$, forcing $r \in \{3, 5\}$; $r = 3$ contradicts $2^{2l} \equiv 1 \not\equiv -1 \pmod 3$, and $r = 5$ is excluded.
   - Hence $\operatorname{ord}_r(2) = 4l$, which implies $4l \mid r - 1$ and $r > 4l > M$.

**Key structural role of `exists_aurifeuillean_primes_gt`:** `[PROVED]` Unlike Bang/Zsigmondy alone (which only guarantees at least one primitive prime divisor of $2^{4l} - 1$), the Aurifeuillean splitting $2^{2l} + 1 = L \cdot R$ with $\gcd(L, R) = 1$ guarantees **two distinct odd primes $p, q$ sharing the exact same multiplicative order $4l$**. Note that this lemma is independent of $k$.

---

### 1.2 `A_two_pow_two_pow_omegaO_eq_two` (`TwoPrimeStructure.lean` L62–155)

`[PROVED]` Given $s \in \mathbb{N}$, `A_two_pow_two_pow_omegaO_eq_two` sets $n := 2^s \cdot p \cdot q$ using $(p, q)$ from `exists_aurifeuillean_primes_gt M`, and proves $n \in A(2^{2^s})$ and $\omega_o(n) = 2$:

1. **Exact exponent matching at $2^s$ (L88–95, L115–125):** Factoring out $k = 2^{2^s}$ gives
   $$2^{2^s p q} - 2^{2^s} = 2^{2^s} \left( 2^{2^s (p q - 1)} - 1 \right).$$
   - **2-adic divisibility (L123–125):** $2^s \mid 2^{2^s}$ holds unconditionally because $s \le 2^s$ (`Nat.lt_two_pow_self.le`), so $2^s \mid 2^{2^s p q} - 2^{2^s}$.
   - **Vanishing of the shift defect (L77–104):** Because $k = 2^i$ with **$i = 2^s$ equal to the 2-part of $n$**, subtracting $i$ from $n = 2^s p q$ yields $n - i = 2^s(pq - 1)$. Since $p \equiv q \equiv 1 \pmod{4l}$, we have $pq \equiv 1 \pmod{4l}$, so $\operatorname{ord}_p(2) = \operatorname{ord}_q(2) = 4l \mid pq - 1 \mid n - i$. Thus $p, q \mid 2^{n - i} - 1 \mid 2^n - 2^i$.
2. **Coprimality and $\omega_o(n) = 2$ (L70–76, L105–155):** $2^s, p, q$ are pairwise coprime, `oddPrimeSupport (2^s * (p * q)) = {p, q}`, so $\omega_o(n) = 2$ and $n > M$.

### 1.3 Which Exact Structural Properties Depend on $k = 2^{2^s}$?

`[PROVED]` Three properties specific to $k = 2^{2^s}$ are indispensable in `A_two_pow_two_pow_omegaO_eq_two`:

1. **$k$ is a pure power of $2$ ($k = 2^i$, $\operatorname{oddPart}(k) = 1$):** This makes $2^n - k = 2^i(2^{n-i} - 1)$ when $n \ge i$, converting $p \mid 2^n - k$ into a pure multiplicative-order condition $\operatorname{ord}_p(2) \mid n - i$ with **no residue dependence on $k_{\mathrm{odd}}$**.
2. **The exponent $i$ is itself a power of $2$ ($i = 2^s$):** For $n = 2^a \cdot Q$ with all odd primes of $Q$ having equal order $d$, $Q \equiv 1 \pmod d$ forces $n = 2^a Q \equiv 2^a \pmod d$, while $2^n \equiv 2^i \pmod p$ forces $n \equiv i \pmod d$, yielding $d \mid 2^a - i$. Since $2^a \mid k = 2^i$ requires $a \le i$, the defect $2^a - i$ can vanish ($d \mid 0$, allowing $d = 4l \to \infty$) **if and only if $i = 2^s$** (with $a = s$).
3. **Positive sign ($k = +2^{2^s}$, not $-2^{2^s}$):** For $k = -2^{2^s}$, $2^n - k = 2^{2^s}(2^{2^s(pq-1)} + 1)$ requires $\operatorname{ord}_p(2) \parallel 2 \cdot 2^s(pq-1)$ with $2$-adic valuation strictly larger than $v_2(pq - 1) + s$, which by symmetry between $p$ and $q$ yields the contradiction $v_2(\operatorname{ord}_p(2)) > v_2(\operatorname{ord}_q(2)) > v_2(\operatorname{ord}_p(2))$ (`two_adic_descent_neg_two_pow_empty`, `StructuralBarriers.lean` L126–158).

---

## 2. Generalizability vs. Obstructions for Aurifeuillean, Sophie Germain, Lucas, and Cyclotomic Factorizations

### 2.1 Status for $k = 2^i$ ($\omega_o(i) \ge 1$) and $k = -2^i$ ($i \ge 1$)

- **Case $k = 2^i$ with $\omega_o(i) \ge 1$ (`i ≠ 2^s`):**
  1. `[PROVED]` **Pure 2-part + equal-order $Q$ (`n = 2^a Q`) is FINITE:** By `finite_two_pow_equal_order_odd_primes` (`TwoPrimeStructure.lean` L355–440), if $i \ne 2^s$ for all $s$, then $\{n \in A(2^i) \mid \exists d,\ \forall p \in n.\mathrm{primeFactors} \setminus \{2\},\ \operatorname{ord}_p(2) = d\}$ is **finite**. More generally, by `gcd_orderOf_dvd_of_mem_A_two_pow` (`StructuralBarriers.lean` L163–202), any $n = 2^a p^b q^c \in A(2^i)$ ($i \le 2^a q^c$) satisfies $\gcd(\operatorname{ord}_p(2), \operatorname{ord}_q(2)) \mid 2^a - i \ne 0$ (for $a \le i$, since $i \ne 2^a$).
  2. `[PROVED]` **General finite-support $S$ + order-aligned outside $Q$:** By `peel_aligned_prime_dvd_two_pow_sub` (`TwoPrimeStructure.lean` L234–268), if $n = M Q \in A(2^i)$ ($M = \operatorname{insideCofactor}(S, n)$) has $\operatorname{ord}_p(2) \mid Q - 1$ for all outside primes $p \mid Q$, then $p \mid 2^M - 2^i$. Hence any infinite equal-order outside family **must** satisfy $M = i$ for infinitely many $n$ (in particular $\operatorname{supp}(i) \subseteq S \cup \{2\}$, so $\omega_o(n) \ge \omega_o(i) + 2$ if $Q$ has $\ge 2$ distinct odd primes). Even when $M = i = 2^s m$ ($m \ge 3$ odd) and $Q = p q$ uses Aurifeuillean primes of order $4l$, one still needs $\operatorname{ord}_m(2) \mid i(pq - 1)$, which is not automatic from $4l \mid pq - 1$ unless $\operatorname{ord}_m(2) \mid 4i$ (e.g., it fails for $m = 7$, $\operatorname{ord}_7(2) = 3 \nmid 28l$ for prime $l \ge 7$, unless $l$ is replaced by a composite odd multiple $3l$ in $2^{6l} + 1$, or one enforces $p \equiv q \pmod 3$). Meanwhile `A_two_pow_mul_odd_prime_pow_omegaO_eq_two` (`BoundedSupport.lean` L922–1013) already achieves $\omega_o(n) = 2$ for $i = 2^s p^e$ using $n = i q$ without Aurifeuillean pairs, and `erdos_479_two_pow` (`SpecialCases.lean` L86–158) resolves all $k = 2^i$ via $n = i p$.

- **Case $k = -2^i$ ($i \ge 1$):**
  1. `[PROVED]` **No order-aligned or equal-order outside-support family exists:** Because $k = -2^i$ satisfies $k \ne 0$, $k \ne -1$, and $\forall j,\ k \ne 2^j$, `finite_mem_A_of_order_aligned_outside_support` and `finite_mem_A_of_equal_order_outside_support` (`TwoPrimeStructure.lean` L304–349) **already apply directly to $k = -2^i$**! Every fixed-support-plus-equal-order (or $\operatorname{ord}_p(2) \mid Q - 1$) subset of $A(-2^i)$ is **finite**.
  2. `[PROVED]` For two-prime triples $n = 2^a p^b q^c \in A(-2^i)$, `two_adic_descent_neg_two_pow_empty` rules out $i = 2^a$ completely, and `gcd_orderOf_dvd_of_mem_A_neg_two_pow` bounds $\gcd(\operatorname{ord}_p(2), \operatorname{ord}_q(2)) \mid 2(2^a - i) \ne 0$ whenever $2^a \ne i$. (The true construction in `NegTwoPow.lean` uses growing non-aligned orders $\operatorname{ord}_p(2) = 2(n - i)$.)

---

### 2.2 Exact Obstructions for $k \in K_{\mathrm{remaining}}$: Why No Aurifeuillean / Equal-Order / Bounded-Index Construction Works

Let $K_{\mathrm{remaining}} := \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$. Every $k \in K_{\mathrm{remaining}}$ has $|k| = 2^{v_2(k)} k_{\mathrm{odd}}$ with $k_{\mathrm{odd}} \ge 3$ odd, hence has at least one odd prime divisor $p_0 \mid k$.

We consider every way an Aurifeuillean, Sophie Germain ($x^4 + 4y^4$), Lucas, or cyclotomic factorization $f(u) = L(u) R(u)$ could be parameterized to try to build an infinite subset of $A(k)$:

1. **Direct algebraic factorization of $2^n - k$ (`[PROVED]`):**
   Even in the rare cases where $2^r X^d - k$ DOES factor over $\mathbb{Z}[X]$ (e.g., Sophie Germain $k = -4 \cdot 3^4 = -324$ with $4 \mid d$, $r = 0$, or $k = 9 = 3^2$ with $2 \mid d$, $2 \mid r$), the Capelli Obstruction (Theorem 3.1 below, correcting and strengthening Prop 1.1) proves that every nonconstant factor $D(X) \in \mathbb{Z}[X]$ of $2^r X^d - k$ satisfies $\deg D \ge d / v_{p_0}(k)$ and $|D(2^u)| > n$ for all sufficiently large $n = d u + r$. Hence no factor $L(2^u)$ or $R(2^u)$ can divide $n$.

2. **Equal-order / order-aligned prime generation (`[PROVED]`):**
   If $f(u) = L(u) R(u)$ divides $2^{N(u)} \pm 1$ or $\Phi_{N(u)}(2)$ so that prime factors $p_1, \dots, p_r$ of $L(u), R(u)$ share a common order $d$ (or satisfy $\operatorname{ord}_p(2) \mid Q - 1$ for $Q = \prod p_j^{e_j}$), then `finite_mem_A_of_equal_order_outside_support` (`TwoPrimeStructure.lean` L343–349) proves that for any fixed finite prime set $S$, $\{n = M Q \in A(k) \mid M = \operatorname{insideCofactor}(S, n),\ \exists d,\ \forall p \mid Q,\ \operatorname{ord}_p(2) = d\}$ is **finite**.

3. **Generalized Bounded-Index Order Obstruction (`[PROVED]` — New Theorem):**
   What if an Aurifeuillean or cyclotomic factorization produces primes $p_j$ whose orders $\operatorname{ord}_{p_j}(2)$ are not equal, nor divide $Q - 1$, but lie within a **bounded index** $C$ of $\gcd(\operatorname{ord}_{p_j}(2), Q - 1)$ (for example, two primes $p, q$ with bounded order ratio $d_p / \gcd(d_p, d_q) \le C$)? We prove this is **also impossible** for every $k \in K_{\mathrm{remaining}}$:

> **Theorem 2.1 (Bounded-Index Order Obstruction on $K_{\mathrm{remaining}}$) `[PROVED]`.**  
> Let $k \in \mathbb{Z}$ satisfy $k \ne 0$, $\forall i \in \mathbb{N},\ k \ne 2^i$, and $\forall i \in \mathbb{N},\ k \ne -2^i$ (equivalently $k \in K_{\mathrm{remaining}}$). Fix any finite prime set $S \subset \mathbb{N}$ and any integer $C \ge 1$. For $n \in A(k)$, write $M := \operatorname{insideCofactor}(S, n)$ and $Q := \operatorname{outsideOddCofactor}(S, n)$. Then the set
> $$\mathcal{B}_{k, S, C} := \left\{ n \in A(k) \;\middle|\; \forall p \in n.\mathrm{primeFactors} \setminus (\{2\} \cup S),\; \frac{\operatorname{ord}_p(2)}{\gcd(\operatorname{ord}_p(2),\, Q - 1)} \le C \right\}$$
> is **finite**. Moreover, for every $n \in A(k)$ and every $p \in n.\mathrm{primeFactors} \setminus (\{2\} \cup S)$, setting $c_p := \operatorname{ord}_p(2) / \gcd(\operatorname{ord}_p(2), Q - 1) \ge 1$, we have
> $$p \mid 2^{c_p M} - k^{c_p} \neq 0, \qquad \text{hence} \qquad c_p \ge \frac{\log p}{M_{\max}(S, k) \log 2 + \log |k| + \log 2},$$
> where $M_{\max}(S, k)$ is the finite upper bound on $\operatorname{insideCofactor}(S, n)$ from `insideCofactor_le_max`.

*Proof.* Let $n \in A(k)$, $M = \operatorname{insideCofactor}(S, n)$, $Q = \operatorname{outsideOddCofactor}(S, n)$, so $n = M Q$ and $M \le M_{\max}(S, k)$ (`insideCofactor_le_max`, `TwoPrimeStructure.lean` L183–229). Take any $p \in n.\mathrm{primeFactors} \setminus (\{2\} \cup S)$, let $e_p = v_p(n) \ge 1$, and write $Q = p^{e_p} Q'$.
1. Since $p$ is odd, $d_p := \operatorname{ord}_p(2) \mid p - 1 \mid p^{e_p} - 1$, so $p^{e_p} \equiv 1 \pmod{d_p}$, hence $Q \equiv Q' \pmod{d_p}$ and $\gcd(d_p, Q - 1) = \gcd(d_p, Q' - 1)$.
2. Setting $g_p := \gcd(d_p, Q - 1)$ and $c_p := d_p / g_p \ge 1$, we have $d_p = c_p g_p \mid c_p (Q' - 1)$, so $2^{c_p M Q'} \equiv 2^{c_p M} \pmod p$.
3. By Fermat's Little Theorem, $2^{p^{e_p}} \equiv 2 \pmod p$ (`pow_prime_pow_two_zmod`), so $2^n = 2^{M p^{e_p} Q'} \equiv 2^{M Q'} \pmod p$. Since $p \mid n \mid 2^n - k$, we obtain $2^{M Q'} \equiv k \pmod p$.
4. Raising to the $c_p$-th power gives $k^{c_p} \equiv 2^{c_p M Q'} \equiv 2^{c_p M} \pmod p$, i.e., $p \mid 2^{c_p M} - k^{c_p}$.
5. Because $k \notin \{0\} \cup \{\pm 2^i : i \ge 0\}$, $|k|$ has an odd prime factor $p_0 \ge 3$, so $p_0 \mid |k|^{c_p} = |k^{c_p}|$ while $p_0 \nmid 2^{c_p M}$; hence $2^{c_p M} - k^{c_p} \ne 0$ for every $c_p \ge 1$ and $M \ge 0$.
6. If $c_p \le C$, then $p \le |2^{c_p M} - k^{c_p}| \le 2^{C M_{\max}} + |k|^C$. Thus every $n \in \mathcal{B}_{k, S, C}$ has all prime factors in $\{2\} \cup S \cup \{0, \dots, 2^{C M_{\max}} + |k|^C\}$, which is finite by `finite_mem_A_of_primeFactors_subset`. For general $n \in A(k)$, $p \le 2^{c_p M_{\max}} + |k|^{c_p} \le 2 \cdot \max(2^{M_{\max}}, |k|)^{c_p}$, yielding the logarithmic lower bound on $c_p$. $\square$

> **Corollary 2.2 (Two-Prime Order-Ratio Obstruction on $K_{\mathrm{remaining}}$) `[PROVED]`.**  
> For $k \in K_{\mathrm{remaining}}$, finite $S$, and $C \ge 1$, there are only finitely many $n = M p^b q^c \in A(k)$ ($M = \operatorname{insideCofactor}(S, n)$, $p, q \notin S \cup \{2\}$ distinct odd primes) satisfying $\min(d_p, d_q) / \gcd(d_p, d_q) \le C$ (or $\max(d_p, d_q) / \gcd(d_p, d_q) \le C$ — indeed if $d_p / \gcd(d_p, d_q) \le C$, then $p$ is bounded, reducing to `finite_mem_A_of_primeFactors_sdiff_card_le_one` with $S \cup \{p\}$!). Along any infinite two-prime family $n = M p^b q^c \in A(k)$, **both** $d_p / \gcd(d_p, d_q) = \Omega_{k,S}(\log p)$ and $d_q / \gcd(d_p, d_q) = \Omega_{k,S}(\log q)$ must grow without bound.

*Proof of Corollary 2.2.* Since $d_q \mid q - 1 \mid q^c - 1$, we have $\gcd(d_p, d_q) \mid \gcd(d_p, q^c - 1) = \gcd(d_p, Q - 1)$, so $c_p \le d_p / \gcd(d_p, d_q)$. Thus if $d_p / \gcd(d_p, d_q) \le C$, then $p \le 2^{C M_{\max}} + |k|^C$ lies in a fixed finite set $S_C$. Applying `finite_mem_A_of_primeFactors_sdiff_card_le_one` to $S \cup S_C$ bounds the remaining single prime power $q^c$ as well! $\square$

**Note on $k = -2^i$:** When $k = -2^i$ ($i \ge 1$) and $M = i$ with $c_p$ even, $2^{c_p i} - (-2^i)^{c_p} = 0$, which is why Theorem 2.1 requires $k \ne -2^i$ for arbitrary $C \ge 2$ (whereas for $C = 1$, i.e. $c_p = 1$, `finite_mem_A_of_order_aligned_outside_support` holds for $k = -2^i$ as well).

**Exact Lean-4-formalizable statement of Theorem 2.1:**
```lean
theorem finite_mem_A_of_bounded_index_outside_support {k : ℤ}
    (hk0 : k ≠ 0) (hk_pos : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk_neg : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i))
    (S : Finset ℕ) (C : ℕ) (hC : 1 ≤ C) :
    { n : ℕ | n ∈ A k ∧
      ∀ p ∈ n.primeFactors \ insert 2 S,
        orderOf (2 : ZMod p) / Nat.gcd (orderOf (2 : ZMod p)) (outsideOddCofactor S n - 1) ≤ C }.Finite
```

---

## 3. Complete Audit of All Four Obstructions in `informal_obstructions.md`

### 3.1 Obstruction 1: Capelli Polynomial-Factor Obstruction (Proposition 1.1)

**Original claim (`informal_obstructions.md` L9–25):** For $k \in K_{\mathrm{remaining}}$, $n = d u + r$ ($0 \le r < d$), $X = 2^u$, every irreducible factor $D(X) \in \mathbb{Z}[X]$ of $2^r X^d - k$ has $\deg D \ge d / B(k)$, and for sufficiently large $n = d u + r$, $|D(2^u)| > n$.

**Audit Findings:**
1. **Steps 1–3 (`deg D ≥ d / v_{p₀}(k)`) — `[PROVED]` (completely sound):**  
   Writing $D(X) = \sum_{j=0}^\delta a_j X^j$ ($\delta \ge 1$, $a_\delta = 2^{r_1} > 0$, $a_0 \mid k$, $a_0 \ne 0$) and multiplying root moduli $|\alpha| = (|k|/2^r)^{1/d}$ yields $|a_0|^d 2^{r\delta} = |k|^\delta 2^{r_1 d}$. Taking $v_{p_0}$ ($p_0 \mid k_{\mathrm{odd}}$ odd prime) gives $d \cdot v_{p_0}(a_0) = \delta \cdot v_{p_0}(k)$. Since $\delta \ge 1$ and $v_{p_0}(k) \ge 1$, $v_{p_0}(a_0) \ge 1$, so $\delta \ge d / v_{p_0}(k)$. (This holds for **every** nonconstant factor $D \in \mathbb{Z}[X]$, not only irreducible ones.)
2. **Step 4 — THREE gaps identified and repaired (`[PROVED]` after repair):**
   - **Gap 1 ($u = 0$ edge case):** The proposition states "for sufficiently large $n = d u + r$" without assuming $u \ge 1$, while Step 4 assumes $u \ge 1$ so that $u m' \ge n/(2 B'(k))$. If $u = 0$, then $n = r < d$ and $X = 2^0 = 1$, so $u m' = 0$. *Repair:* When $u = 0$, $r = n$; from $|a_0| / 2^{r_1} = (|k|/2^n)^{\delta/d}$ with $d' = d/m' = \delta / \delta_0 \le B'(k)$ and $\delta_0 \ge 1$, we have $2^{r_1} = |a_0| (2^n / |k|)^{\delta_0 / d'} \ge (2^n / |k|)^{1/B'(k)}$. Since every root $\beta$ of $G(Y)$ has $|\beta| = (|k|/2^n)^{1/d'} \le 1/2$ for $n$ large enough, $|D(1)| = |G(1)| = 2^{r_1} \prod_{G(\beta)=0} |1 - \beta| \ge (2^n / |k|)^{1/B'(k)} \cdot 2^{-B'(k)} > n$ for large $n$!
   - **Gap 2 (Prime factors of $d/m'$ vs. $v_{p_0}(k)$ and intermediate cyclotomic fields):** Line 23 asserts that "any prime factor $p$ of $d/m'$ (other than $2$ in the Sophie Germain factor $4$) satisfies $p \le v_{p_0}(k)$". Counterexample test: when $k = -27$ ($v_3(k) = 3$) and $d = 6$, $X^6 + 27 = (X^2 + 3)(X^2 - 3X + 3)(X^2 + 3X + 3)$ has irreducible factor $D(X) = X^2 - 3X + 3$ with $m' = 1$ and $d/m' = 6 > v_3(k) = 3$; similarly for $k = 5^5$ ($v_5(k) = 5$) and $d = 10$, $X^{10} - 5^5$ has irreducible factor $X^4 - 5X^3 + 15X^2 - 25X + 25$ with $m' = 1$ and $d/m' = 10 > v_5(k) = 5$. Notice prime factors $q$ of $p - 1$ (where $p \mid v_{p_0}(k)$) still satisfy $q < p \le v_{p_0}(k)$, EXCEPT:
   - **Gap 3 (Missing proof that prime-power exponents $v_p(d/m')$ are bounded):** Bounding prime factors of $d/m'$ by $v_{p_0}(k)$ does **not** by itself bound $d/m'$ unless the prime-power exponents $v_p(d/m')$ are also bounded; line 23 invoked ramification index bounds without checking intermediate cyclotomic extensions $\mathbb{Q}(\zeta_u)$.
   - *Complete Rigorous Repair of Step 4:* Fix an odd prime $p_0 \mid k$, and define for each prime $p$:
     $$E_p(k) := v_p(p_0 - 1) + v_p(v_{p_0}(k)) + \begin{cases} 2 & \text{if } p = 2, \\ 0 & \text{if } p \ne 2. \end{cases}$$
     Write $d = m' \cdot d'$ where $p^{e_p} \parallel d$ contributes $p^{\max(0, e_p - E_p(k))}$ to $m'$ and $p^{\min(e_p, E_p(k))}$ to $d'$, so $d' = d / m' \le B'(k) := 4(p_0 - 1) v_{p_0}(k)$ (a constant depending only on $k$). Let $\alpha \in \mathbb{C}$ be a root of $D(X)$ ($\alpha^d = c := k/2^r$). For each prime $p \mid m'$ (writing $d = p^{e_p} u_p$ with $p \nmid u_p$ and $K_p := \mathbb{Q}(\alpha^{p^{e_p}})$):
     - $K_p \subseteq \mathbb{Q}(\zeta_{u_p}, c^{1/u_p})$. In $\mathbb{Q}(\zeta_{u_p})/\mathbb{Q}$, the ramification index of $p_0$ is $1$ (if $p_0 \nmid u_p$) or $\phi(p_0^{v_{p_0}(u_p)})$ (if $p_0 \mid u_p$, in which case $p \ne p_0$ since $p \nmid u_p$). In the Kummer step $\mathbb{Q}(\zeta_{u_p}, c^{1/u_p})/\mathbb{Q}(\zeta_{u_p})$, the degree divides $u_p$ (coprime to $p$). Hence for every prime $\mathfrak{p} \mid p_0$ in $K_p$, $v_p(e(\mathfrak{p}/p_0)) \le v_p(p_0 - 1)$.
     - Since $u_p v_{\mathfrak{p}}(\alpha^{p^{e_p}}) = e(\mathfrak{p}/p_0) v_{p_0}(k)$ and $p \nmid u_p$, we have $v_p(v_{\mathfrak{p}}(\alpha^{p^{e_p}})) \le v_p(p_0 - 1) + v_p(v_{p_0}(k))$.
     - By the Vahlen–Capelli theorem over $K_p$ (handling $\alpha^{p^{e_p}} \in -4 K_p^4$ when $p = 2$ by passing to $K_p(i)$, where $p_0$ remains unramified since $p_0$ is odd and $N_{\mathbb{Q}(i)/\mathbb{Q}}(1 \pm i) = 2$ is a $p_0$-unit), writing $m'_p := p^{e_p - E_p(k)} \mid m'$, we obtain $[\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'_p})] = m'_p$.
     - Since the divisors $m'_p$ ($p \mid m'$) are pairwise coprime with product $m'$, $m' \mid [\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'})] \le m'$, so $[\mathbb{Q}(\alpha) : \mathbb{Q}(\alpha^{m'})] = m'$. Thus $D(X) = G(X^{m'})$ for an irreducible $G \in \mathbb{Z}[Y]$ with $\deg G = \delta / m' \ge 1$ and $d / m' \le B'(k) = 4(p_0 - 1) v_{p_0}(k)$.
     - For $u \ge 1$, $2^{u m'} \ge 2|k| + 2 \implies |D(2^u)| \ge 2^{n / (2 B'(k)) - 1} > n$ as in `informal_obstructions.md`; for $u = 0$, the repaired argument above also gives $|D(1)| > n$.

**Strengthenings of Proposition 1.1 (`[PROVED]`):**
1. **Arbitrary nonconstant factors:** Holds for any nonconstant $D(X) \in \mathbb{Z}[X]$ dividing $2^r X^d - k$ (not just irreducible factors), by applying the bound to any irreducible factor of $D$ and noting $|E(2^u)| \ge 1$ for $E(2^u) \in \mathbb{Z} \setminus \{0\}$ (valid once $2^n \ne k$, i.e. for all large $n$).
2. **Multivariate polynomials:** If $n = \sum_{j=1}^t d_j u_j + r$ ($u_j \ge 1$, $0 \le r < \sum d_j u_j$, or $r < \max_j d_j$) and $2^r X_1^{d_1} \cdots X_t^{d_t} - k = D(X_1,\dots,X_t) E(X_1,\dots,X_t)$ in $\mathbb{Z}[X_1,\dots,X_t]$, setting $g = \gcd(d_1,\dots,d_t)$ and $Y = \prod_{j=1}^t X_j^{d_j / g}$, Gauss's lemma and Vahlen–Capelli over $\mathbb{Q}(X_2,\dots,X_t)$ force every irreducible factor of $2^r \prod X_j^{d_j} - k$ to be a polynomial $G(Y^{m'})$ with $g / m' \le B'(k)$. Substituting $X_j = 2^{u_j}$ gives $Y = 2^{(n-r)/g}$, so $Y^{m'} \ge 2^{(n-r)/B'(k)}$, and hence $|D(2^{u_1},\dots,2^{u_t})| > n$ for all sufficiently large $n$ whenever $n - r \ge c n$ ($c > 0$, e.g. $r < \sum d_j u_j$).

*(Note: Prop 1.1 relies on Vahlen–Capelli over intermediate radical/cyclotomic fields, so it is a algebraic-number-theory theorem rather than a pure `ZMod` elementary lemma; the prompt specifically requests Lean-4-formalizable statements for Props 2.1, 3.1, and 4.1.)*

---

### 3.2 Obstruction 2: Exponential-Factor Obstruction (`Proposition 2.1`)

**Original claim (`informal_obstructions.md` L31–36):** Fix $\varepsilon \in \mathbb{Z} \setminus \{0\}$. If infinitely many $n = M(2^u - \varepsilon) \in A(k)$ ($M \ge 1$, $u \to \infty$) arise from $(2^u - \varepsilon) \mid 2^n - k$ via $n = q u + r$ ($0 \le r < u$) and $\varepsilon^q 2^r = k$, then $|\varepsilon| = 1$ and $k = \pm 2^r \notin K_{\mathrm{remaining}}$. Moreover, if $\varepsilon = \pm 1$, $(2^u - \varepsilon) \mid (\varepsilon^q 2^r - k)$ forces $\varepsilon^q 2^r = k$ for $2^u > |k| + 2$.

**Audit Findings (`[PROVED]`):**
1. **Part 1 (identity $\varepsilon^q 2^r = k$):** Sound for $k \ne 0$. Check edge cases: $M \ge 1$ and $u \to \infty$ ensure $2^u > |\varepsilon|$ for large $u$, so $n \ge 2^u - |\varepsilon|$, and $q = \lfloor n/u \rfloor \ge (2^u - |\varepsilon| - u + 1)/u \to \infty$. If $|\varepsilon| \ge 2$, then $|\varepsilon^q 2^r| \ge 2^q > |k|$ once $2^q > |k|$, contradiction.
2. **Part 2 ($\varepsilon = \pm 1$ small-remainder bound):** Notice line 31 writes "$2^u > |k| + 2$" while line 36 proves it under "$2^{u-1} > |k| + 1$" (which is $2^u > 2|k| + 2$, a factor-of-2 stronger condition than $2^u > |k| + 2$!). Let's check whether $2^u > |k| + 2$ is enough or if $2^{u-1} > |k| + 1$ is needed:
   - Test $k = 3$, $u = 3$, $\varepsilon = 1$, $r = 2$, $q = 1$: $2^u = 8 > |3| + 2 = 5$, while $2^{u-1} = 4 = |3| + 1$ (fails strict $2^{u-1} > |k|+1$!). Here $2^u - 1 = 7$, and $\varepsilon^q 2^r - k = 1 \cdot 4 - 3 = 1$, not divisible by $7$. What if $k = -3$, $u = 3$, $\varepsilon = 1$, $r = 2$? Then $2^2 - (-3) = 7 = 2^3 - 1$ IS DIVISIBLE BY $7$!!
   - **COUNTEREXAMPLE TO THE STATEMENT BOUND $2^u > |k| + 2$!** Take $k = -3$, $u = 3$, $\varepsilon = 1$, $n = 5 = 1 \cdot 3 + 2$ ($q = 1, r = 2$): then $2^3 = 8 > |-3| + 2 = 5$, and $2^u - \varepsilon = 7 \mid 1^1 \cdot 2^2 - (-3) = 7$, YET $k = -3 \ne \pm 2^r$!
   - **Exact repair:** The bound in the *statement* of Prop 2.1 MUST be $2^{u-1} > |k| + 1$ (i.e., $2^u > 2|k| + 2$), matching what the *proof* in line 36 actually uses! (Under $2^{u-1} > |k| + 1$, $|\varepsilon^q 2^r - k| \le 2^{u-1} + |k| < 2^u - 1 \le 2^u - \varepsilon$, forcing $\varepsilon^q 2^r - k = 0$.)
3. **Critical Strengthening of Part 2 (`[PROVED]`):** The proof of Part 2 **never uses $n = M(2^u - \varepsilon)$**! For ANY $n \in \mathbb{N}$ and ANY $u \ge 1$ with $2^{u-1} > |k| + 1$ and $\varepsilon \in \{1, -1\}$, $(2^u - \varepsilon) \mid (2^n - k)$ forces $k = \varepsilon^{\lfloor n/u \rfloor} 2^{n \bmod u} = \pm 2^{n \bmod u} \notin K_{\mathrm{remaining}}$. Thus for $k \in K_{\mathrm{remaining}}$, no $2^u \pm 1$ with $2^{u-1} > |k| + 1$ can divide $2^n - k$ for **any** $n \in \mathbb{N}$!
4. **Limitation for $|\varepsilon| \ge 2$ (`[OPEN/OBSTRUCTED]`):** Note that Part 1 only rules out the *identity* $\varepsilon^q 2^r = k$, not the *congruence* $(2^u - \varepsilon) \mid (2^n - k)$ when $|\varepsilon| \ge 2$ (e.g., if $2^u - \varepsilon$ is prime, $2^u \equiv \varepsilon \pmod{2^u - \varepsilon}$ does not force $\operatorname{ord}_{2^u-\varepsilon}(2)$ to be small).

**Exact Lean-4-formalizable statements for Proposition 2.1:**
```lean
/-- Prop 2.1 (Part 1, algebraic identity bound for general `ε ≠ 0`):
If `M * (2^u - ε) = q * u + r` with `r < u`, `1 ≤ M`, and `ε ^ q * 2 ^ r = k` for `k ≠ 0`,
then either `|ε| = 1` (so `k = ± 2^r`) or `2 ^ q ≤ k.natAbs` (bounding `q` and `u`). -/
theorem prop2_1_identity_bound {k ε : ℤ} (hk0 : k ≠ 0) (hε0 : ε ≠ 0)
    {M u q r : ℕ} (hM : 1 ≤ M) (hu : 1 ≤ u) (h2u : ε.natAbs < 2 ^ u)
    (hdiv_eq : (M : ℤ) * ((2 : ℤ) ^ u - ε) = (q : ℤ) * u + r)
    (hid : ε ^ q * (2 : ℤ) ^ r = k) :
    ε.natAbs = 1 ∨ 2 ^ q ≤ k.natAbs

/-- Prop 2.1 (Part 2, strengthened for `ε = ±1`, arbitrary `n`):
For `k ∉ {±2^r : r ≥ 0}` and `ε ∈ {1, -1}`, no `2^u - ε` with `2^(u-1) > k.natAbs + 1`
can divide `2^n - k` for any `n : ℕ`. -/
theorem prop2_1_pm_one_obstruction {k : ℤ}
    (hk_pos : ∀ r : ℕ, k ≠ (2 : ℤ) ^ r) (hk_neg : ∀ r : ℕ, k ≠ -((2 : ℤ) ^ r))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {u n : ℕ} (hu : 1 ≤ u)
    (hbound : k.natAbs + 1 < 2 ^ (u - 1)) :
    ¬ (((2 : ℤ) ^ u - ε) ∣ (2 : ℤ) ^ n - k)
```

---

### 3.3 Obstruction 3: Bounded-Fraction Cyclotomic Obstruction (`Proposition 3.1`)

**Original claim (`informal_obstructions.md` L42–46):** Fix integers $m \ge 1$ and $a \in \mathbb{Z}$. There are only finitely many odd primes $p$ such that $d_p := \operatorname{ord}_p(2)$ has $m \mid d_p$ and $p \mid 2^{c(d_p/m) + a} - k$ for some $c \in \mathbb{Z}$.

**Audit Findings:**
1. **Sign/domain edge case for $c < 0$ (`[PROVED]` after minor clarification):** Line 44 writes $2^{c u + a^+} - k \cdot 2^{a^-}$, which is not an integer when $c < 0$ and $c u + a^+ < 0$. *Repair:* Because $p$ is odd, $2$ is invertible mod $p$, and since $x := 2^u \pmod p$ has order $m$, $x^c \equiv x^{c \bmod m} \pmod p$ where $c \bmod m \in \{0, \dots, m-1\}$ is nonnegative (or work directly in $(\mathbb{Z}/p\mathbb{Z})^\times$ with `zpow`).
2. **Simplification & uniformity in $c$ (`[PROVED]`):** Line 44 introduces $m' = m / \gcd(c, m)$, making the bound $p \le |k|^{m'} 2^{a^- m'} + 2^{a^+ m'}$ depend on $c$. Raising directly to the $m$-th power instead of $m'$-th power uses $(2^{c u})^m = (2^{m u})^c = (2^{d_p})^c \equiv 1 \pmod p$, immediately giving $p \mid (k \cdot 2^{a^-})^m - 2^{a^+ m} \ne 0$, a single nonzero integer **independent of $c$**.
3. **Hypothesis necessity (`[PROVED]`):** For $k = 0$ or $k = 2^i$, $(k \cdot 2^{a^-})^m - 2^{a^+ m}$ vanishes when $a = i$; for $k = -1$ or $k = -2^i$ with $m$ even, it vanishes when $a = 0$ or $a = i$. Thus $k \notin \{0\} \cup \{\pm 2^i : i \ge 0\}$ (which holds for all $k \in K_{\mathrm{remaining}}$) is both necessary and sufficient for $(k \cdot 2^{a^-})^m - 2^{a^+ m} \ne 0$ uniformly over all $m \ge 1, a \in \mathbb{Z}$.
4. **Strengthenings (`[PROVED]`):**
   - **Composite odd moduli $M$:** Replacing prime $p$ by **any odd positive integer $M$** (with $d_M := \operatorname{ord}_M(2)$), $2$ is still a unit in `ZMod M`, and the same $m$-th power argument proves $M \mid (k \cdot 2^{a^-})^m - 2^{a^+ m} \ne 0$, bounding $M$ itself to a finite set! (Applied to $M = \operatorname{oddPart}(n)$ for $n \in A(k)$, this rules out $n \equiv c (d_M / m) + a \pmod{d_M}$ for fixed $m, a$.)
   - **Polynomial / higher-power residue generalization:** If $p \mid F(2^{c(d_p/m) + a}, k)$ for a polynomial $F(X, k) \in \mathbb{Z}[X]$ having no root of the form $\zeta_d \cdot 2^a$ ($d \mid m$), then $\operatorname{Res}_X(X^m - 2^{a m}, F(X, k)) \ne 0$ similarly bounds $p$ to a finite set.

**Exact Lean-4-formalizable statement for Proposition 3.1 (strengthened to odd composite moduli `M`):**
```lean
theorem finite_odd_of_bounded_fraction_order {k : ℤ}
    (hk0 : k ≠ 0) (hk_pos : ∀ i : ℕ, k ≠ (2 : ℤ) ^ i) (hk_neg : ∀ i : ℕ, k ≠ -((2 : ℤ) ^ i))
    {m : ℕ} (hm : 0 < m) (a : ℤ) :
    { M : ℕ | Odd M ∧ m ∣ orderOf (2 : ZMod M) ∧
      ∃ c : ℕ, (2 : ZMod M) ^ (c * (orderOf (2 : ZMod M) / m) + (a + a.natAbs).toNat) =
        (k : ZMod M) * (2 : ZMod M) ^ a.natAbs }.Finite
```
*(Notice using `c : ℕ` — since `x^c` for `c : ℤ` equals `x^(c.natMod m)` when `orderOf x = m` — and `a⁺ = (a + a.natAbs).toNat`, `a⁻ = a.natAbs` keeps the entire statement in `ℕ`-powers over `ZMod M`, requiring no `zpow` or `Field` instance on `ZMod M`.)*

---

### 3.4 Obstruction 4: $\Omega(n^2 / \log|u|)$ Order Lower Bound (`Proposition 4.1`)

**Original claim (`informal_obstructions.md` L52–68):** Write $k = 2^a u$ with $a = v_2(k) \ge 0$ and $|u| \ge 3$ odd. For $n \in A(k)$ with $n > a$, define $M_n := (2^n - k)/2^a = 2^{n-a} - u$ (odd). As $n \to \infty$ ($2^{n-a-1} > |u| + 1$), $d_n := \operatorname{ord}_{M_n}(2) = \Omega(n^2 / \log |u|)$.

**Audit Findings (`[PROVED]`):**
1. **Unnecessary hypothesis $n \in A(k)$:** The proof in lines 57–68 never uses $n \in A(k)$! It holds for **every** integer $n > a$ satisfying $2^{n-a-1} > |u| + 1$.
2. **Tightening of Step 2 (`|t| < |u|^q` without asymptotic $2/3$):** Line 61 invokes "$2^{n-a} - |u| > \frac{2}{3} 2^{n-a}$ for large $n$". In fact, the standing assumption $2^{n-a-1} > |u| + 1$ already implies $2^{n-a} - |u| > 2^{n-a-1} + 1$, so since $|u|^q \ge 3$,
   $$|t|(2^{n-a} - |u|) \le |u^q 2^r - 1| \le |u|^q 2^{n-a-1} + 1 < |u|^q (2^{n-a-1} + 1) < |u|^q (2^{n-a} - |u|),$$
   giving $|t| < |u|^q$, hence $|t| \le |u|^q - 1$ directly for **all** $n$ with $2^{n-a-1} > |u| + 1$!
3. **Elimination of $O(1)$ error term in Step 4:** With $|t| \le |u|^q - 1$ and $|u| \ge 3$, $2^r \le |tu - 1| \le (|u|^q - 1)|u| + 1 \le |u|^{q+1} - 2$. Then
   $$2^{n-a} \le |t| 2^{n-a} \le |u|^q 2^r + |tu - 1| \le (|u|^q + 1)(|u|^{q+1} - 2) < 2 |u|^{2q+1},$$
   yielding the **explicit, error-free integer inequality**:
   $$2^{n - a - 1} < |u|^{2q + 1}, \qquad \text{with } d_n = q(n - a) + r,\; 1 \le q,\; r < n - a.$$
   Taking $\log_2$ gives $q > \frac{n - a - 1}{2 \log_2 |u|} - \frac{1}{2}$, hence $d_n \ge q(n-a) \ge \frac{(n-a)(n - a - 1 - \log_2 |u|)}{2 \log_2 |u|} = \Omega\!\left(\frac{n^2}{\log |u|}\right)$.
4. **Relationship to $n \in A(k)$:** For $n \in A(k)$ with $n > a$, $\operatorname{oddPart}(n) \mid M_n$, so $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid d_n$. Thus Prop 4.1 gives a lower bound on $\operatorname{ord}_{M_n}(2)$ (where $M_n$ is the target pool containing $\operatorname{oddPart}(n)$), **not** on $\operatorname{ord}_{\operatorname{oddPart}(n)}(2)$ itself.

**Exact Lean-4-formalizable statement for Proposition 4.1 (pure integer form, no `Real.log` required):**
```lean
theorem orderOf_two_pow_sub_lower_bound {a n : ℕ} {u : ℤ}
    (hu_odd : u % 2 ≠ 0) (hu_ge : 3 ≤ u.natAbs) (ha_lt : a < n)
    (hbig : u.natAbs + 1 < 2 ^ (n - a - 1)) :
    let M : ℕ := ((2 : ℤ) ^ (n - a) - u).natAbs
    let d : ℕ := orderOf (2 : ZMod M)
    let q : ℕ := d / (n - a)
    1 ≤ q ∧ 2 ^ (n - a - 1) < u.natAbs ^ (2 * q + 1) ∧ q * (n - a) ≤ d
```
*(Note: since $2^{n-a-1} > |u| + 1$, $(2 : \mathbb{Z})^{n-a} - u > 0$, so `M = ((2 : ℤ) ^ (n - a) - u).toNat = ((2 : ℤ) ^ (n - a) - u).natAbs > 1` is odd, and every step uses only `Int`, `Nat`, and `ZMod M` arithmetic.)*

---

## 4. Synthesis: Combining the Obstructions & Isolating the Minimal Missing Ingredient

### 4.1 Does Combining the Obstructions Yield a New Existence Theorem?

`[REFUTED]` **No.** Every obstruction in `StructuralBarriers.lean`, `TwoPrimeStructure.lean`, `informal_obstructions.md`, and Section 2 above is a *necessary condition* (exclusion of degenerate families) on infinite subsets $T \subseteq A(k)$ for $k \in K_{\mathrm{remaining}}$. Combining negative barriers cannot establish existence of elements in $A(k)$.

### 4.2 Exact Characterization of Any Hypothetical Infinite $T \subseteq A(k)$ ($k \in K_{\mathrm{remaining}}$)

`[PROVED]` Combining all verified and audited barriers, any infinite subset $T \subseteq A(k)$ for $k = 2^a u \in K_{\mathrm{remaining}}$ ($|u| \ge 3$ odd) **must simultaneously satisfy**:
1. $\forall B,\ \exists n \in T$ with $\ge 2$ distinct odd prime factors $> B$ (`two_primes_gt_of_infinite_subset_A`);
2. $\operatorname{ord}_{\operatorname{oddPart}(n)}(k) \to \infty$ along $T$ (`unbounded_orderOf_k_mod_oddPart_of_infinite`);
3. $\operatorname{lcm}_{p \mid \operatorname{oddPart}(n)} \operatorname{ord}_p(2) \to \infty$ (`finite_mem_A_of_bounded_order_exponent`);
4. For every fixed finite $S$, writing $n = M Q$ ($M = \operatorname{insideCofactor}(S, n) \le M_{\max}$), **every** outside prime $p \mid Q$ must have growing alignment index $c_p := \operatorname{ord}_p(2) / \gcd(\operatorname{ord}_p(2), Q - 1) = \Omega_{k, S}(\log p)$ (Theorem 2.1 — ruling out equal-order, Carmichael-aligned, and bounded-index prime tuples);
5. $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \nmid A n + B$ (`finite_mem_A_of_linear_order_dvd`), and $\operatorname{oddPart}(n)$ cannot satisfy bounded-fraction congruence $m \mid d_M$, $n \equiv c(d_M/m) + a \pmod{d_M}$ (Prop 3.1 strengthened);
6. No factor of $n$ can arise from a nontrivial polynomial factor $D(2^u)$ of $2^r (2^u)^d - k$ (Prop 1.1) or from $2^u \pm 1$ with $2^{u-1} > |k| + 1$ (Prop 2.1 strengthened);
7. The ambient modulus $M_n = 2^{n-a} - u$ satisfies $\operatorname{ord}_{M_n}(2) = \Omega(n^2 / \log|u|)$ (Prop 4.1).

### 4.3 The Minimal Missing Analytic / Cyclotomic Ingredient

`[OPEN/OBSTRUCTED]` Comparing these obstructions against the gap-free conditional reductions in `ClosingReductions.lean` (`H_adjoin_implies_infinite`, `H_pair_implies_infinite`, `erdos_479_reduced_to_remaining`) isolates the **exact minimal missing ingredient** for resolving $k \in K_{\mathrm{remaining}}$:

- **Via `H_adjoin(k)` (prime or composite step from $n \in A(k)$):**  
  Given $n \in A(k)$, one needs an odd $Q > 1$ with $\gcd(n, Q) = 1$, $Q \equiv 1 \pmod{\operatorname{ord}_{\operatorname{oddPart}(n)}(k)}$, and $Q \mid 2^{n Q} - k$. In the simplest case $Q = p$ prime, this requires **a prime divisor $p \mid 2^n - k$ lying in the arithmetic progression $p \equiv 1 \pmod{D_n}$** where $D_n = \operatorname{ord}_{\operatorname{oddPart}(n)}(k) \to \infty$ (and $D_n < n$). For $k = -2^i$, $\Phi_{2(n-i)}(2) \mid 2^n + 2^i$ algebraically supplies $p \equiv 1 \pmod{2(n-i)}$; for $k \in K_{\mathrm{remaining}}$, Prop 1.1 shows $2^n - k$ has no small-degree algebraic factors, so **no known algebraic/cyclotomic mechanism forces a prime factor of $2^n - k$ into $1 \pmod{D_n}$**.

- **Via `H_pair(k)` (two-prime coupled congruences $n = 2^a p q$):**  
  One needs arbitrarily large distinct odd primes $p, q$ solving $2^{2^a q} \equiv k \pmod p$ and $2^{2^a p} \equiv k \pmod q$. By Corollary 2.2, any such pair must have **unboundedly asymmetric orders** $d_p / \gcd(d_p, d_q) = \Omega_k(\log p)$ and $d_q / \gcd(d_p, d_q) = \Omega_k(\log q)$, so equal-order Aurifeuillean constructions are completely blocked. Solving $q \equiv q_0 \pmod{d_p}$ together with $q \mid 2^{2^a p} - k$ requires the exact same missing primitive: **existence of prime divisors $q \mid 2^m - k$ in prescribed congruence classes modulo growing moduli $d_p$** (or coupled Artin/Chebotarev-type prime-divisor distribution for shifted exponential sequences $2^m - k$).

`[HEURISTIC]` Probabilistically, since $2^n - k$ has $\approx n \log 2$ bits while $D_n < n$, $2^n - k$ should possess large prime factors distributed roughly uniformly over $(\mathbb{Z}/D_n \mathbb{Z})^\times$, so both `H_adjoin(k)` and `H_pair(k)` are heuristically true; however, proving prime divisors of $2^n - k$ in $1 \pmod{D_n}$ (with $k \notin \{0, \pm 2^i\}$ and $D_n \to \infty$) appears to be beyond current unconditional analytic number theory without either a new sieve/exponential-sum input on $2^m - k$ or a completely non-cyclotomic construction.
