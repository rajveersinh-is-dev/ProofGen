# Phase 4 Cycle 1 — Group H: Arithmetic Classification of $K_{\mathrm{remaining}}$

*(Saved from `research` subagent `8d6a0fdc-6781-4e15-a907-bb44e48f7ef0` output.)*

**Scope & Honesty Gate:**  
Let $K_{\mathrm{remaining}} := \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$, and $A(k) := \{n \in \mathbb{N}_{>0} : n \mid 2^n - k\}$ (`solutionSet k = A k` for $k \neq 1$, `[PROVED]` in `Statement.lean`).  
**Bottom-line verdict:** **NO** subclass of $K_{\mathrm{remaining}}$ (whether defined by sign, $v_2(k)$, residue mod $3, 4, 8, 12$, or algebraic form $2^r \pm 2^s$, $2^r \pm 1$, $\pm p$, $c^m$) closes unconditionally via any known or newly tested elementary, cyclotomic, covering-system, algebraic-factoring, recurrence, or fixed-seed adjoining construction. The **exact uncovered set remains $100\%$ of $K_{\mathrm{remaining}}$** `[OPEN/OBSTRUCTED]`.  
However, our systematic audit establishes several **new `[PROVED]` structural classification theorems** that sharply distinguish subclasses inside $K_{\mathrm{remaining}}$ (including an exact characterization of when $A(k) \cap \{\omega_o(n) = 1\} = \emptyset$, exact mod-$6$/$12$ and single-prime $2$-adic admissibility laws, universal Mersenne/Fermat-multiple exclusion, and an unconditional even-base $2^r$-power transfer $A(c) \text{ infinite} \implies A(c^{2^r}) \text{ infinite}$).

---

## 1. Systematic Arithmetic Partition of $K_{\mathrm{remaining}}$

Writing every $k \in \mathbb{Z} \setminus \{0\}$ uniquely as $k = 2^a u$ with $a = v_2(k) \ge 0$ and $u \in \mathbb{Z}_{\mathrm{odd}}$:
- **[PROVED]** $k \in K_{\mathrm{remaining}} \iff a \ge 0$ and $|u| \ge 3$ odd $\iff k_{\mathrm{odd}} := |u| \ge 3$ (equivalently, $k$ has at least one odd prime factor $p_0 \mid k_{\mathrm{odd}}$).

### 1.1 Partition by Sign ($k > 0$ vs $k < 0$)
- **$K_{\mathrm{rem}}^+ = \{2^a u : a \ge 0,\ u \ge 3 \text{ odd}\}$** ($3, 5, 6, 7, 9, 10, 11, 12, \dots$).
- **$K_{\mathrm{rem}}^- = \{-2^a u : a \ge 0,\ u \ge 3 \text{ odd}\}$** ($-3, -5, -6, -7, -9, -10, -11, -12, \dots$).
- **[PROVED]** There is no $k \leftrightarrow -k$ symmetry in $A(k)$: when $p$ is an odd prime with $2 \nmid \operatorname{ord}_p(2)$ (e.g., $p = 7, 23, 31$), $-1 \notin \langle 2 \rangle \bmod p$, so $k \in \langle 2 \rangle \bmod p \iff -k \notin \langle 2 \rangle \bmod p$. For example, $7 \nmid n$ for all $n \in A(3)$, whereas $917 = 7 \cdot 131 \in A(-3)$.

### 1.2 Partition by $2$-adic Valuation ($v_2(k)$)
$K_{\mathrm{remaining}} = V_0 \sqcup V_1 \sqcup V_{\ge 2}$:
- **$V_0$ ($v_2(k) = 0$, $k$ odd, $|k| \ge 3$):**
  - **[PROVED]** (`odd_of_mem_A_of_odd`, `LocalObstructions.lean`): Every $n \in A(k)$ is odd ($v_2(n) = 0$).
  - **[PROVED]** $2 \notin A(k)$, and for every prime $p \mid n$, $\left(\frac{2k}{p}\right) = 1$ (since $2^n \equiv k \pmod p$ with $n$ odd forces $\left(\frac{k}{p}\right) = \left(\frac{2}{p}\right)$).
- **$V_1$ ($v_2(k) = 1$, $k \equiv 2 \pmod 4$, $k = 2u$, $|u| \ge 3$):**
  - **[PROVED]** (`two_mem_A_of_even`, `two_pow_dvd_k_of_mem_A`, `LocalObstructions.lean`): $2 \in A(k)$ and $v_2(n) \in \{0, 1\}$ for all $n \in A(k)$ ($4 \nmid n$).
- **$V_{\ge 2}$ ($v_2(k) \ge 2$, $4 \mid k$, $k = 2^a u$, $a \ge 2$, $|u| \ge 3$):**
  - **[PROVED]** (`two_pow_dvd_k_of_mem_A`): $0 \le v_2(n) \le a$ for all $n \in A(k)$, and $2^b \in A(k)$ for every $0 \le b \le a$ (Section 3.1).

### 1.3 Partition by Residue Classes mod $3, 4, 8, 12$
- **Modulo $3$ (refined to $\bmod 6$ using $v_2(k)$):**
  - $k \equiv 0 \pmod 3$: **[PROVED]** (`not_dvd_of_mem_A_of_odd_prime_dvd_k`) $3 \nmid n$ for all $n \in A(k)$.
  - $k \equiv 1 \pmod 6$ ($k$ odd, $k \equiv 1 \pmod 3$, e.g. $7, -5, 13$): **[PROVED]** $3 \nmid n$ for ALL $n \in A(k)$ even though $3 \nmid k$ ($k$ odd forces $n$ odd, so $2^n \equiv 2 \not\equiv 1 \equiv k \pmod 3$).
  - $k \equiv 4 \pmod 6$ ($k$ even, $k \equiv 1 \pmod 3$, e.g. $10, -14, -20$): **[PROVED]** $3 \nmid n$ for odd $n \in A(k)$, while $6 \mid n$ is locally admissible (e.g. $6, 18 \in A(10)$).
  - $k \equiv 2 \pmod 3$: **[PROVED]** (`prime_mem_A_iff`) $3 \in A(k)$ unconditionally ($3 \mid 2 - k$). If $k \equiv 2 \pmod 6$ ($k$ even, e.g. $14, -10$), **[PROVED]** $6 \nmid n$ for all $n \in A(k)$ (only odd multiples of $3$ can have $3 \mid n$, since $6 \mid n \implies 2^n \equiv 1 \not\equiv 2 \equiv k \pmod 3$).
- **Modulo $4$, $8$, $12$:**
  - $k \equiv 0 \pmod{12}$: $2, 4 \in A(k)$, $3 \nmid n$, $6 \nmid n$.
  - $k \equiv 1, 7 \pmod{12}$: $\gcd(n, 6) = 1$ for all $n \in A(k)$.
  - $k \equiv 2 \pmod{12}$: $2, 3 \in A(k)$, $4 \nmid n$, $6 \nmid n$.
  - $k \equiv 3, 9 \pmod{12}$: $\gcd(n, 6) = 1$ for all $n \in A(k)$.
  - $k \equiv 4 \pmod{12}$: $2, 4 \in A(k)$, odd $3 \mid n$ impossible, $6 \mid n$ admissible.
  - $k \equiv 5, 11 \pmod{12}$: $2 \nmid n$, $3 \in A(k)$, odd $3 \mid n$ admissible.
  - $k \equiv 6 \pmod{12}$: $2 \in A(k)$, $4 \nmid n$, $3 \nmid n$.
  - $k \equiv 8 \pmod{12}$: $2, 3, 4 \in A(k)$, $6 \nmid n$.
  - $k \equiv 10 \pmod{12}$: $2 \in A(k)$, $4 \nmid n$, odd $3 \mid n$ impossible, $6 \mid n$ admissible.

### 1.4 Partition by Algebraic Forms
1. General form $k = 2^a u$ ($a \ge 0$, $|u| \ge 3$ odd).
2. Shifted powers of $2$: $k = 2^r \pm 1$.
3. Two-power sums/differences: $k = 2^r \pm 2^s$.
4. Odd prime signed values: $k = \pm p$ ($p \ge 3$ prime).
5. Perfect powers: $k = c^m$ ($m \ge 2$); **[PROVED]** $c^m \in K_{\mathrm{remaining}} \iff c \in K_{\mathrm{remaining}}$.

---

## 2. Rigorous Construction Testing Across Every Subclass

Every subclass in $K_{\mathrm{remaining}}$ is obstructed by all Phase 2–3 barriers (`A_le_one_infinite_iff`, `finite_fixed_cofactor_prime_of_not_two_pow`, `finite_mem_A_of_primeFactors_sdiff_card_le_one`, `finite_mem_A_of_linear_order_dvd`, `finite_mem_A_of_bounded_order_exponent`, `finite_mem_A_of_order_aligned_outside_support`, Capelli, exponential-factor, bounded-fraction cyclotomic, $\Omega(n^2/\log|u|)$), plus covering-system impossibility (finite covering systems only control a finite prime set $S$, leaving outside primes uncontrolled) and fixed-$(2-k)$ finiteness.

---

## 3. Provable Structural Properties Distinguishing Subclasses

### 3.1 Exact Characterization of $\omega_o(n) = 0$ `[PROVED]`
$$A(k) \cap \{n : \omega_o(n) = 0\} = \{2^b : 0 \le b \le v_2(k)\}.$$

### 3.2 Exact Characterization of Prime and Odd-Prime Solutions `[PROVED]`
- $k = 3$ is the unique $k \neq 1$ with no prime solutions at all.
- Within $K_{\mathrm{remaining}}$, $A(k)$ has no odd prime solutions iff $k \in \{3\} \cup \{2 + 2^s : s \ge 2\} \cup \{2 - 2^s : s \ge 3\}$.

### 3.3 Exact Classification of $\omega_o(n) = 1$ and the $\{3, 6\}$ Theorem `[PROVED]`
$$2^b p^e \in A(k) \iff b \le v_2(k) \;\wedge\; p \mid 2^{2^b} - k \;\wedge\; p^e \mid k^{p-1} - 1.$$
Across all $k \in K_{\mathrm{remaining}}$:
$$A(k) \cap \{n : \omega_o(n) = 1\} = \emptyset \iff k \in \{3, 6\}.$$

### 3.4 Exact Single-Prime Local Admissibility Filter & Mersenne/Fermat Exclusion `[PROVED]`
1. If $p \mid n \in A(k)$ ($p$ odd prime), then $p \nmid k$, $k \in \langle 2 \rangle \bmod p$ with discrete log $n_0(k, p) \in \{0, \dots, d_p - 1\}$, $v_2(\gcd(n_0(k, p), d_p)) \le v_2(k)$, and $\gcd(n_0(k, p), d_p, k_{\mathrm{odd}}) = 1$. Moreover, $\mathcal{P}_{\mathrm{adm}}(k) = \{p \nmid 2k : k \in \langle 2 \rangle \bmod p\}$ is unconditionally infinite.
2. **Mersenne/Fermat-Multiple Exclusion `[PROVED]`:** For every $k \in K_{\mathrm{remaining}}$, no $n \in A(k)$ is divisible by $2^m \pm 1$ for any $m$ with $2^{m-1} > |k| + 1$.

### 3.5 Even-Base $2^r$-Power Transfer `[PROVED]`
For every even $c \in \mathbb{Z} \setminus \{0\}$ ($v_2(c) \ge 1$) and $r \ge 0$, $t \in A(c) \implies 2^r t \in A(c^{2^r})$. Hence:
$$A(c)\text{ infinite} \implies A(c^{2^r})\text{ infinite}.$$
