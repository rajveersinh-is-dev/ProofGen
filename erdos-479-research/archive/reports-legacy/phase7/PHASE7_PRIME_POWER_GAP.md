# Phase 7 — Track B: Prime-Power Gap Classification & Generalized Power Transfers

## 1. Complete Case Classification of the Prime-Power Gap

Phase 6 proved `gap_iff_abs_two_sub_eq_prime_pow_ge_five`:
$$((k \bmod 6 = 1 \lor k \bmod 6 = 3) \land \operatorname{IsPrimePow}(|2 - k|)) \iff \exists p \ge 5\text{ prime},\; e \ge 1,\; |2 - k| = p^e.$$

### 1.1 Universal `gcd(n, 6) = 1` Law (`gap_coprime_six_mem_A`)
- **Classification**: **Proved mathematically and formally verified** ([Phase7PrimePowerGap.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7PrimePowerGap.lean))
- For **every** $k$ with $k \bmod 6 \in \{1, 3\}$ (covering the entire $p \ge 5$ prime-power gap, regardless of sign $\pm$ or exponent $e$), **every** $n \in A(k)$ satisfies `Nat.Coprime n 6` ($2 \nmid n$ and $3 \nmid n$).
  - When $k \equiv 1 \pmod 6$: `three_not_dvd_mem_A_of_mod_six_eq_one` excludes $3$.
  - When $k \equiv 3 \pmod 6$: $3 \mid k$, so `not_dvd_of_mem_A_of_odd_prime_dvd_k` excludes $3$.

### 1.2 Exact Four-Way Disjoint Classification (`gap_four_way_classification`)
- **Classification**: **Proved mathematically and formally verified** ([Phase7PrimePowerGap.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7PrimePowerGap.lean))
- Every parameter $k$ in the gap ($|2 - k| = p^e$, $p \ge 5$ prime, $e \ge 1$) lies in one of 4 exact cases:

| Case | Sign & Formula | Residue $k \bmod 6$ | Sign of $k$ | $(p \bmod 6, e)$ Condition | $p^2 \in A(k)$ Criterion (`prime_sq_mem_A_iff`) |
|---|---|---|---|---|---|
| **Ia** | $k = 2 - p^e$ | $1$ | $k \le -23 < 0$ | $p \equiv 1 \pmod 6$ or ($p \equiv 5 \pmod 6, 2 \mid e$) | $e \ge 2$: base-2 Wieferich prime; $e = 1$: shifted Wieferich quotient |
| **Ib** | $k = 2 + p^e$ | $1$ | $k \ge 7 > 0$ | $p \equiv 5 \pmod 6$ and $2 \nmid e$ | Same (`e ≥ 2` Wieferich; `e = 1` shifted) |
| **IIa** | $k = 2 + p^e$ | $3$ | $k \ge 9 > 0$ | $p \equiv 1 \pmod 6$ or ($p \equiv 5 \pmod 6, 2 \mid e$) | Same |
| **IIb** | $k = 2 - p^e$ | $3$ | $k \le -3 < 0$ | $p \equiv 5 \pmod 6$ and $2 \nmid e$ | Same |

### 1.3 Correction to Phase 6's Sporadic List
In [PHASE6_UNRESOLVED_OBLIGATIONS.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase6/PHASE6_UNRESOLVED_OBLIGATIONS.md), `k = 3` and `k = 11` were grouped with prime-power gap values `21, 73, 123`. In fact:
- $k = 3$ has $|2 - 3| = 1$ (not `IsPrimePow`; the unique $k \in K_{\mathrm{remaining}}$ with $|2 - k| = 1$; no $n \in (1, 300{,}000]$ in $A(3)$, smallest known nontrivial solution is $4700063497$).
- $k = 11$ has $|2 - 11| = 3^2$ and $11 \equiv 5 \pmod 6$ (outside the gap; $3, 262279 \in A(11)$).
- Among `21, 73, 123` (all inside the gap): $A(123)$ actually has solutions $\{11, 35, 1001, 2093, 104897\} \le 300{,}000$, while $k = 21 = 2 + 19$ and $k = 73 = 2 + 71$ each have only $p$ ($19$ and $71$) below $300{,}000$ (alongside 50 gap parameters in $[-300, 304]$ with $< 2$ solutions $\le 150{,}000$).

---

## 2. Three-Witness Arithmetic Progressions in Both Gap Residue Classes

- **Classification**: **Proved mathematically and formally verified** ([Phase7PrimePowerGap.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7PrimePowerGap.lean))
- **`three_sols_two_sub_five_pow_mod_144`**: For all $m \equiv 28 \pmod{144}$, $(2 - 5^m) \bmod 6 = 1$ and $\{5, 85, 185\} \subseteq A(2 - 5^m)$.
- **`three_sols_two_add_five_pow_mod_592`**: For all $m \equiv 36 \pmod{592}$, $(2 + 5^m) \bmod 6 = 3$ and $\{5, 85, 745\} \subseteq A(2 + 5^m)$.
- **Anti-Circularity Note**: These yield $\ge 3$ distinct solutions $> 1$ across infinite families of gap parameters $k$; they do **not** yield infinitude for any fixed $k$.

---

## 3. Generalized Power Transfers & Negative-Transfer Impossibility

### 3.1 Generalized `c ≡ 5 (mod 6)` Quadratic-Chain Transfer (Beyond `3^r`)
- **Classification**: **Proved mathematically and formally verified**
- **`mod_six_eq_five_pow_quad_chain_mem_A` & `mod_six_eq_five_pow_quad_chain_infinite`**:
  For $c \equiv 5 \pmod 6$ and **any** odd $m \ge 1$ such that every prime $q \mid m$ ($q \ne 3$) satisfies $q \nmid c$, $\frac{q - 1}{2} \mid m$, and $((2c : \mathbb{Z}) : \mathrm{ZMod}\; q)^{(q-1)/2} = 1$, every $t \in A(c)$ satisfies $m \cdot t \in A(c^m)$, and
  $$(solutionSet\; c).\mathrm{Infinite} \implies (solutionSet\; (c^m)).\mathrm{Infinite}.$$
- **Concrete instantiation (`mod_six_eq_five_pow_three_mul_seven_infinite`)**: Covers $m = 3^r \cdot 7^a$ ($r \ge 1, a \ge 0$) whenever $7 \nmid c$ and $(2c)^3 \equiv 1 \pmod 7$ (verified computationally for $c \in \{-13, 11, 23, 29\}$ and $m \in \{21, 63, 147, 903\}$).
- **Scope note**: Like `mod_six_eq_five_pow_three_pow_infinite`, this requires `(solutionSet c).Infinite` as input; among previously solved cases, $c = -1 \equiv 5 \pmod 6$ only maps $(-1)^m = -1$ to itself, so no new $k \in K_{\mathrm{remaining}}$ is unconditionally solved via $c = -1$.

### 3.2 Sharp Order-Based Even-Base Transfer (`even_order_power_transfer_infinite`)
- **Classification**: **Proved mathematically and formally verified**
- Strictly weakens `p - 1 ∣ m` in Phase 4's `even_or_odd_power_transfer_infinite` to `orderOf (2 : ZMod p) ∣ m ∧ orderOf (c : ZMod p) ∣ m` (verified on $m = 1314 = 2 \cdot 3^2 \cdot 73$ where $72 \nmid 1314$ for $c \in \{2, 4, 8, 16, 148\}$).

### 3.3 Impossibility of Direct Negative-Target Multiplicative Transfer (`finite_neg_power_transfer_domain`)
- **Classification**: **Proved mathematically and formally verified**
- **Statement**: For **every** $c \ne 0$ and **every** $m \ge 1$, $\{t \in A(c) \mid m \cdot t \in A(-(c^m))\}$ is **finite** (explicitly $\subseteq [1, |c|]$).
- **Resolution of Phase 6 Obligation 4**: Completely settles the negative-transfer question from [PHASE6_UNRESOLVED_OBLIGATIONS.md](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase6/PHASE6_UNRESOLVED_OBLIGATIONS.md): the map $t \mapsto m \cdot t$ can **never** transfer infinitude from $A(c)$ to $A(-c^m)$.

---

## 4. Weakest Missing Lemmas to Close the Gap

1. **For fixed $k = 2 \pm p^e$ ($p \ge 5$)**: Constructing an infinite sequence of primes $q_i \mid 2^{m_i} - k$ with $q_i \equiv 1 \pmod{\mathrm{ord}_{(m_i)_{\mathrm{odd}}}(k)}$, or proving $\exists n > 1$ outside $\{p\}$ unconditionally for sporadic parameters like $k = 21, 73$ and $k = 3$.
2. **For power transfers**: Establishing an unconditional infinite base case $c \in K_{\mathrm{remaining}}$ with $c \equiv 5 \pmod 6$ or even $c \notin \{\pm 2^i\}$.
