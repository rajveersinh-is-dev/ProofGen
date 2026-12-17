# Phase 4 Cycle 1 — Group A: Dissection of `H_adjoin` / `H_pair`, Weakened Sufficient Criteria, and Equivalent Reformulations

**Target:** Erdős Problem 479: for every $k \in \mathbb{Z} \setminus \{1\}$, prove $(A(k)).\mathrm{Infinite}$, where
$$A(k) := \{n \in \mathbb{N} \mid n > 0 \land (n : \mathbb{Z}) \mid 2^n - k\} = \mathrm{solutionSet}(k) \quad (k \neq 1).$$
**Scope & Conventions:** Every claim below is tagged `[PROVED]`, `[CONJECTURED]`, `[HEURISTIC]`, `[REFUTED]`, or `[OPEN/OBSTRUCTED]`. All Lean 4 identifiers refer to verified modules under `ProofGen/Erdos479/`.

---

## Executive Summary

1. **`H_adjoin(k)` is strictly stronger than `(A k).Infinite` and fails on solved cases — [REFUTED] as a universal property across $k \neq 1$:**
   - **[REFUTED]** `H_adjoin(0)` fails at $n = 2 \in A(0)$ (since $A(0) = \{2^a : a \ge 0\}$ admits no odd coprime multiplier $Q > 1$).
   - **[REFUTED]** `H_adjoin(-(2^{2^a}))` fails for **every** $a \ge 1$ (e.g. $k = -4$ at $n = 2$, $k = -16$ at $n = 4$). We prove the **General 2-Adic Descent Theorem** (`two_pow_mul_odd_gt_one_not_mem_neg_two_pow`): for every $a \ge 0$ and every odd $m > 1$ (of *arbitrary* $\omega_o(m) \ge 1$), $2^a \cdot m \notin A(-(2^{2^a}))$. Since $2^a \in A(-(2^{2^a}))$, coprime adjoining from $n = 2^a$ is impossible.
   - **[OPEN/OBSTRUCTED]** On $K_{\mathrm{remaining}}$, `H_adjoin(k)` has no known counterexample, yet single-prime adjoining fails on small seeds like $(k, n) = (5, 3), (6, 2), (-3, 5), (7, 5), (9, 7), (12, 2), (12, 4), (12, 5)$. Composite coprime extensions are verified for $(12, 2)$ ($Q = 239 \cdot 263$), $(12, 4)$ ($Q = 23 \cdot 1823$), $(12, 5)$ ($Q = 23 \cdot 35059$), and $(9, 7)$ ($Q = 17 \cdot 4768425569$), while $(5, 3), (6, 2), (-3, 5), (7, 5)$ remain unextended below $10^6$ (with no local modular obstruction).
2. **`H_pair(k)` is strictly stronger than `(A k).Infinite` (refuted at $k = 0$) — [PROVED]:**
   - `H_pair(0)` is **[REFUTED]** ($A(0) = \{2^a\}$).
   - Note: `two_primes_gt_of_infinite_subset_A` (`BoundedSupport.lean`) forces $\ge 2$ large odd prime factors for $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$, which does **not** refute `H_pair(k)` on $K_{\mathrm{remaining}}$, though `H_pair` artificially restricts to squarefree $\omega_o(n) = 2$ (missing $\omega_o \ge 3$ and $p^e$-boosted solutions).
3. **Four strictly weaker criteria / exact equivalences with complete proofs and Lean-ready signatures — [PROVED]:**
   - **(C1) 2-Adic Odd-Part Partition** (`A_infinite_iff_exists_two_pow_oddPart_infinite`): exact equivalence for all $k \neq 0$ (and sufficient for all $k \neq 1$; $k = 0$ is a sharp counterexample to $\implies$).
   - **(C2) Seeded Inductive Adjoining** (`H_seeded_coprime_adjoin`, `H_seeded_noncoprime_adjoin`): strictly weaker hierarchy `H_adjoin(k) ⟹ H_seeded_coprime_adjoin(k) ⟹ H_seeded_noncoprime_adjoin(k) ⟹ (solutionSet k).Infinite`, separated at $k = -4$ (and all $-2^{2^a}$, $a \ge 1$) and $k = 0$, accompanied by exact prime-power boosting iff lemmas (`adjoin_odd_prime_pow_boost_iff`, `adjoin_two_pow_boost_iff`).
   - **(C3) Arbitrary-Support Multi-Prime Existence** (`H_multi_pair` and `H_anchor_pair`): `H_pair(k) ⟹ H_multi_pair(k)`, and `H_multi_pair(k) ↔ (solutionSet k).Infinite` for **all** $k \neq 1$ (with `H_multi_pair_nonempty` equivalent for all $k \notin \{0, 1\}$).
   - **(C4) Exact Modular CRT Self-Consistency System** (`two_pow_mul_prod_prime_pow_mem_A_iff` and discrete-log `orderOf (2 : ZMod p)` form): reduces $2^a \prod_{p \in P} p^{e_p} \in A(k)$ to $2^a \mid k$, $p^{e_p} \mid k^{p-1} - 1$, and $2^{2^a Q_p} \equiv k \pmod p$ for all $p \in P$.
4. **Search for new unconditional constructions on $K_{\mathrm{remaining}}$ — [OPEN/OBSTRUCTED]:**
   - None of (C1)–(C4) currently yields an unconditional construction on $K_{\mathrm{remaining}}$ or a positive-density algebraic subclass (such as $k = c^2$, $k = c^3$, $k = -4c^4$, $k = 2^i \pm 1$). All known decoupling mechanisms (Tang fixed-cofactor, Bang linear-exponent cyclotomic, Aurifeuillean equal-order, bounded-order Carmichael pools) are provably blocked on $K_{\mathrm{remaining}}$ by `StructuralTheorems.lean`, `TwoPrimeStructure.lean`, and `StructuralBarriers.lean`.

---

## Part 1: Exact Dissection of `H_adjoin` and `H_pair`

### 1.1 Formal Definitions in the Codebase

In `MultiPrimeExtensions.lean` (`H_adjoin_implies_infinite`) and `ClosingReductions.lean` (`H_pair_implies_infinite`, `erdos_479_reduced_to_remaining`), the two hypotheses are:

$$\begin{aligned}
H_{\mathrm{adjoin}}(k) &:\equiv \forall n \in A(k),\ \exists Q \in \mathbb{N},\ 1 < Q \land \gcd(n, Q) = 1 \land k^Q \equiv k \pmod n \land Q \mid 2^{nQ} - k, \\
H_{\mathrm{pair}}(k) &:\equiv \forall B \in \mathbb{N},\ \exists a, p, q \in \mathbb{N},\ p, q\text{ distinct odd primes},\ B < p,\ B < q,\ 2^a \mid k,\ p \mid 2^{2^a q} - k,\ q \mid 2^{2^a p} - k.
\end{aligned}$$

By `adjoin_coprime_iff` (`MultiPrime.lean`) and `pow_modEq_self_mem_A_iff_orderOf` (`MultiPrimeExtensions.lean`), for $n \in A(k)$ and $Q \ge 1$ with $\gcd(n, Q) = 1$:
$$nQ \in A(k) \iff \mathrm{ord}_{\mathrm{oddPart}(n)}(k) \mid (Q - 1) \ \land\ Q \mid 2^{nQ} - k.$$

### 1.2 Sufficiency vs. Necessity Matrix

| Hypothesis | Sufficient for $(A(k)).\mathrm{Infinite}$ ($k \neq 1$)? | Necessary? | Status across $k \neq 1$ |
| :--- | :--- | :--- | :--- |
| $H_{\mathrm{adjoin}}(k)$ | **Yes** (`H_adjoin_implies_infinite`) **[PROVED]** | **No** **[PROVED]** | **[REFUTED]** at $k = 0$ and $k = -2^{2^a}$ ($a \ge 1$). **[OPEN/OBSTRUCTED]** on $K_{\mathrm{remaining}}$. |
| $H_{\mathrm{pair}}(k)$ | **Yes** (`H_pair_implies_infinite`) **[PROVED]** | **No** **[PROVED]** | **[REFUTED]** at $k = 0$. **[PROVED]** for $k = 2^{2^s}$ (`A_two_pow_two_pow_omegaO_eq_two`) and $k = 2$. **[OPEN/OBSTRUCTED]** on $K_{\mathrm{remaining}}$ (and $k = -1$). |

### 1.3 Five Ways `H_adjoin(k)` Is Unnecessarily Restrictive

1. **Universal quantification $\forall n \in A(k)$ — [PROVED]:**
   Requiring *every* $n \in A(k)$ to extend forces every isolated, 2-adically trapped, or small dead-end element of $A(k)$ to admit a coprime multiplier $Q > 1$. Even if $A(k)$ contains an infinite chain starting from *some* seed $n_0 \in A(k)$, failing at a single unrelated element (like $n = 2 \in A(-4)$) falsifies $H_{\mathrm{adjoin}}(k)$.
2. **Strict coprimality $\gcd(n, Q) = 1$ — [PROVED]:**
   Coprimality blocks **prime-power boosting** $n \mapsto n \cdot p^e$ ($p \mid n$), which is the *sole* extension mechanism in $A(0)$ ($2^a \mapsto 2^{a+1}$), the *only* way out of $2 \in A(-4)$ ($2 \mapsto 4$, before $4 \mapsto 4 \cdot 5$), the primary family in $A(-1)$ ($3^m \mapsto 3^{m+1}$), and a frequent mechanism on $K_{\mathrm{remaining}}$ (e.g. $5 \mapsto 25$ in $A(7)$, $15 \mapsto 75$ in $A(-7)$, $11 \mapsto 121$ in $A(-9)$, $6 \mapsto 18$ in $A(10)$, $3 \mapsto 9$ in $A(-10)$). It also blocks **hybrid boost + adjoin** steps such as $3 \mapsto 3 \cdot 57 = 9 \cdot 19 \in A(-1)$ (where $3 \cdot 19 \notin A(-1)$ because $2^3 \not\equiv -1 \pmod{19}$, whereas $2^9 \equiv -1 \pmod{19}$).
3. **Forced multiplicative divisibility chains $n_0 \mid n_1 \mid n_2 \mid \cdots$ — [PROVED]:**
   $(A(k)).\mathrm{Infinite}$ does not require divisibility chains at all. For $k = 2$, $\{p \text{ odd prime}\} \subseteq A(2)$ is pairwise coprime; for $k = 2^{2^s}$, $\{2^s p q\}$ has pairwise coprime odd parts; and in `cycle1_probes.json`, almost all small solutions in $K_{\mathrm{remaining}}$ (e.g. $A(5): 3, 41 \cdot 467$; $A(-3): 5, 7 \cdot 131, 11 \cdot 293, 53 \cdot 1187$; $A(6): 2, 47 \cdot 227$; $A(13): 11, 5 \cdot 19$) are non-nested.
4. **Accumulating modulus constraint $\mathrm{ord}_{\mathrm{oddPart}(n)}(k) \mid Q - 1$ — [PROVED]:**
   By `unbounded_orderOf_k_mod_oddPart_of_infinite` (`MultiPrimeExtensions.lean`), along any infinite subset $T \subseteq A(k)$ ($k \notin \{-1, 0, 1\}$), $\mathrm{ord}_{\mathrm{oddPart}(n)}(k) \to \infty$. Thus any multiplicative chain imposes ever-larger congruence constraints $Q \equiv 1 \pmod{L_t}$ on the next multiplier, whereas fresh-support constructions reset $\mathrm{oddPart}(n)$ at each element.
5. **Comparison with `H_pair(k)` — [PROVED]:**
   `H_pair(k)` avoids (1)–(4) by resetting the odd primes $(p, q)$ at each $B$, which eliminates the $\mathrm{ord}_{\mathrm{oddPart}(n)}(k)$ constraint. However, `H_pair(k)` introduces its own over-restrictions:
   - It forces $\omega_o(n) = 2$ (exactly two distinct odd primes) and squarefree exponents $e_p = e_q = 1$, plus $p, q > B$.
   - Note on `two_primes_gt_of_infinite_subset_A` (`BoundedSupport.lean`): this proved theorem states that for $k \notin \{0, -1\} \cup \{2^i : i \ge 1\}$ and any finite $S$, $\{n \in A(k) \mid |(\mathrm{primeFactors}(n) \setminus S)| \le 1\}$ is finite. That forces $\omega_o(n) \ge 2$ with the two largest prime factors going to $\infty$, which is **consistent** with `H_pair(k)` (unlike $\omega_o(n) \le 1$, which is refuted). Still, `H_pair(k)` excludes $\omega_o(n) \ge 3$ (e.g. $4700063497 = 19 \cdot 47 \cdot 5263229 \in A(3)$, $5727 = 3 \cdot 23 \cdot 83 \in A(-10)$, $61610 = 2 \cdot 5 \cdot 61 \cdot 101 \in A(14)$, $78295 = 5 \cdot 7 \cdot 2237 \in A(-12)$) and prime-power solutions ($261 = 3^2 \cdot 29 \in A(-10)$, $262134 = 2 \cdot 3^2 \cdot 14563 \in A(10)$), where heuristically multi-prime densities $\sum_{n \le X} \mathbb{P}(n \mid 2^n - k) \sim \log X$ are substantially larger than the $(\log\log X)^2$ two-prime heuristic.

### 1.4 Concrete Refutations and Seed Obstruction Audit

#### Theorem 1A (Refutation of $H_{\mathrm{adjoin}}(0)$ and $H_{\mathrm{pair}}(0)$) — `[PROVED / REFUTED]`
*Statement:* Neither $H_{\mathrm{adjoin}}(0)$ nor $H_{\mathrm{pair}}(0)$ holds.
*Proof:* If $n \in A(0)$, then $n \mid 2^n$, so every prime factor of $n$ is $2$, i.e., $A(0) = \{2^a : a \ge 0\}$. For $n = 2 \in A(0)$, any $Q > 1$ with $\gcd(2, Q) = 1$ is odd, hence $2Q \notin A(0)$ (contradicting $H_{\mathrm{adjoin}}(0)$). Likewise no odd primes $p, q$ divide $2^{2^a q}$ or $2^{2^a p}$, contradicting $H_{\mathrm{pair}}(0)$. $\square$

#### Theorem 1B (General 2-Adic Descent Obstruction & Refutation of $H_{\mathrm{adjoin}}(-2^{2^a})$ for all $a \ge 1$) — `[PROVED / REFUTED]`
*Statement:* For every $a \ge 0$ and every odd integer $m > 1$ (with any number $\omega_o(m) \ge 1$ of odd prime factors and arbitrary exponents),
$$2^a \cdot m \notin A\bigl(-(2^{2^a})\bigr).$$
Consequently:
1. For $a = 0$ ($k = -2$), $A(-2)$ contains **no** odd integer $m > 1$.
2. For every $a \ge 1$ ($k = -4, -16, -256, \dots$), $2^a \in A(-(2^{2^a}))$, yet **no** coprime $Q > 1$ satisfies $2^a \cdot Q \in A(-(2^{2^a}))$; hence **$H_{\mathrm{adjoin}}(-(2^{2^a}))$ is FALSE for all $a \ge 1$**.

*Proof:*
- First, $2^a \in A(-(2^{2^a}))$ holds because $a \le 2^a$, so $2^a \mid 2^{2^a} + 2^{2^a} = 2^{2^a} - (-(2^{2^a}))$.
- Suppose for contradiction that $n = 2^a m \in A(-(2^{2^a}))$ with $m > 1$ odd. Let $v := v_2(m - 1) \ge 1$ (finite since $m > 1$).
- For every odd prime $p \mid m$, write $m = p^e \cdot u$ ($e \ge 1, p \nmid u$). Since $p \mid 2^{2^a m} + 2^{2^a} = 2^{2^a}(2^{2^a(m - 1)} + 1)$ and $p$ is odd,
  $$2^{2^a (m - 1)} \equiv -1 \pmod p.$$
  Thus $d_p := \mathrm{ord}_p(2)$ divides $2 \cdot 2^a(m - 1)$ and does not divide $2^a(m - 1)$, forcing
  $$v_2(d_p) = a + v_2(m - 1) + 1 = a + v + 1 \ge v + 1.$$
- Since $d_p \mid p - 1 \mid p^{v_p(m)} - 1$, every prime-power factor $p^{v_p(m)}$ of $m$ satisfies $v_2(p^{v_p(m)} - 1) \ge v + 1$, i.e., $p^{v_p(m)} \equiv 1 \pmod{2^{v + 1}}$.
- Multiplying over all $p \mid m$ yields $m \equiv 1 \pmod{2^{v + 1}}$, contradicting $v_2(m - 1) = v$. $\square$

*(Remark: This strictly generalizes `two_adic_descent_neg_two_pow_empty` in `StructuralBarriers.lean` from $\omega_o(m) = 2$ to all $\omega_o(m) \ge 1$, and yields concrete refutations of $H_{\mathrm{adjoin}}(k)$ on an infinite family of solved cases.)*

#### Audit of $K_{\mathrm{remaining}}$ Seeds (`cycle1_probes.json` + Exact Verification)

| $(k, n)$ with $n \in A(k)$ | Single-Prime Adjoin $n p \in A(k)$ | Non-Coprime Prime-Power Boost $n p^e \in A(k)$ | Composite Coprime Adjoin $n Q \in A(k)$ | Local Obstruction to $n Q \in A(k)$? |
| :--- | :--- | :--- | :--- | :--- |
| $(5, 3)$ | **[PROVED]** None ($2^3 - 5 = 3 \mid n$) | **[PROVED]** None ($v_3(5^2-1) = 1$) | **[OPEN]** None for $Q \le 10^6$ or $np \le 100$ | **No** (e.g. $p=13$ compatible via $8^3 \equiv 5 \pmod{13}$) |
| $(6, 2)$ | **[PROVED]** None ($2^2 - 6 = -2$, only $2 \mid n$) | **[PROVED]** None ($v_2(6) = 1$) | **[OPEN]** None for $Q \le 10^6$ or $np \le 100$ | **No** (e.g. $p=19$ compatible via $4^7 \equiv 6 \pmod{19}$) |
| $(-3, 5)$ | **[PROVED]** None ($2^5+3=5\cdot 7$, $4 \nmid 7-1$) | **[PROVED]** None ($v_5((-3)^4-1) = 1$) | **[OPEN]** None for $Q \le 10^6$ or $np \le 100$ | **No** (`ord_5(-3) = 4`, compatible with $p q \equiv 1 \pmod 4$) |
| $(7, 5)$ | **[PROVED]** None ($2^5 - 7 = 5^2 \mid n^2$) | **[PROVED]** $25 = 5^2 \in A(7)$ ($v_5(7^4-1) = 2$) | **[OPEN]** None for $Q \le 10^6$ (for $n=5$ or $n=25$) | **No** (`ord_5(7)=4`, `ord_{25}(7)=4`) |
| $(9, 7)$ | **[PROVED]** None ($2^7-9=7\cdot 17$, $\mathrm{ord}_7(9)=3 \nmid 16$) | **[PROVED]** None ($v_7(9^6-1) = 1$) | **[PROVED]** $Q = 17 \cdot 4768425569$ ($7Q = 567442642711 \in A(9)$) | **No** (witnessed!) |
| $(12, 2)$ | **[PROVED]** None ($2^2 - 12 = -8$) | **[PROVED]** $4 = 2^2 \in A(12)$ ($4 \mid 12$) | **[PROVED]** $Q = 239 \cdot 263 = 62857$ ($2Q = 125714 \in A(12)$) | **No** (witnessed!) |
| $(12, 4)$ | **[PROVED]** None (`bypass_twelve_witness`) | **[PROVED]** None ($v_2(12) = 2$) | **[PROVED]** $Q = 23 \cdot 1823 = 41929$ ($4Q = 167716 \in A(12)$) | **No** (witnessed!) |
| $(12, 5)$ | **[PROVED]** None ($2^5-12=4\cdot 5$, $\mathrm{ord}_5(12)=4 \nmid 2-1$) | **[PROVED]** None ($v_5(12^4-1) = 1$) | **[PROVED]** $Q = 23 \cdot 35059 = 806357$ ($5Q = 4031785 \in A(12)$) | **No** (witnessed!) |

*(Exact Python verification: `pow(2, 4031785, 4031785) == 12` and `pow(2, 567442642711, 567442642711) == 9` both hold.)*

---

## Part 2: Weakened Sufficient Criteria and Equivalent Reformulations

All Lean signatures below are written in the namespace `ProofGen.Erdos479` using the exact types and lemmas of `ProofGen/Erdos479/`.

### Criterion 1: 2-Adic Odd-Part Partition Equivalence — `[PROVED]`

**Mathematical Statement:**
1. *(Unconditional Sufficiency, all $k \neq 1$)*: If there exists $a \in \mathbb{N}$ such that $2^a \mid k$ and $\{m \in \mathbb{N} \mid \mathrm{Odd}(m) \land m \mid 2^{2^a m} - k\}$ is infinite, then $\mathrm{solutionSet}(k)$ is infinite.
2. *(Exact Equivalence, all $k \neq 0$)*: For every $k \neq 0$,
   $$(A(k)).\mathrm{Infinite} \iff \exists a \in \mathbb{N},\ (2^a : \mathbb{Z}) \mid k \ \land\ \{m \in \mathbb{N} \mid \mathrm{Odd}(m) \land (m : \mathbb{Z}) \mid 2^{2^a m} - k\}.\mathrm{Infinite}.$$
   (Note: The hypothesis $k \neq 0$ is sharp; for $k = 0$, $(A(0)).\mathrm{Infinite}$ holds, while every $a$-fiber is $\{1\}$.)
3. *(Odd-$k$ Specialization)*: If $k \neq 1$ is odd ($k \equiv 1 \pmod 2$), then
   $$(\mathrm{solutionSet}(k)).\mathrm{Infinite} \iff \{m \in \mathbb{N} \mid \mathrm{Odd}(m) \land (m : \mathbb{Z}) \mid 2^m - k\}.\mathrm{Infinite}.$$

**Proof:**
- $(\Leftarrow)$ Suppose $2^a \mid k$ and $S_a := \{m \mid \mathrm{Odd}(m) \land (m : \mathbb{Z}) \mid 2^{2^a m} - k\}$ is infinite. For every $m \in S_a$, $m \ge 1$ (`Odd.pos`), so $2^a m > 0$ and $a \le 2^a \le 2^a m$. Hence $(2^a : \mathbb{Z}) \mid 2^{2^a m}$, and combined with $(2^a : \mathbb{Z}) \mid k$, $(2^a : \mathbb{Z}) \mid 2^{2^a m} - k$. Since $\gcd(2^a, m) = 1$, $2^a m \in A(k)$. Because $m \mapsto 2^a m$ is injective, its image in $A(k)$ is infinite, so $(A(k)).\mathrm{Infinite}$ (and $(\mathrm{solutionSet}(k)).\mathrm{Infinite}$ when $k \neq 1$ via `solutionSet_eq_A`).
- $(\Rightarrow$, assuming $k \neq 0)$ Suppose $(A(k)).\mathrm{Infinite}$. For any $n \in A(k)$, write $a = n.\mathrm{factorization}\ 2$ and $m = \mathrm{oddPart}(n)$, so $n = 2^a m$ (`two_pow_mul_oddPart`) and $\mathrm{Odd}(m)$ (`not_two_dvd_oddPart`, `oddPart_pos`). By `two_pow_dvd_k_of_mem_A`, $(2^a : \mathbb{Z}) \mid k$, which implies $2^a \le |k|$ (since $k \neq 0$), so $a \le |k|$. Also $(m : \mathbb{Z}) \mid (n : \mathbb{Z}) \mid 2^{2^a m} - k$, so $m \in S_a$. Thus
  $$A(k) \subseteq \bigcup_{a \in \mathrm{Iic}\,|k|} (m \mapsto 2^a m)'' S_a.$$
  Since $\mathrm{Iic}\,|k|$ is finite and $A(k)$ is infinite, at least one fiber $S_a$ with $a \le |k|$ (and hence $(2^a : \mathbb{Z}) \mid k$) must be infinite.
- For odd $k \neq 1$, $k \neq 0$ and $(2^a : \mathbb{Z}) \mid k$ forces $a = 0$. $\square$

**Lean-Ready Signatures:**
```lean
theorem two_pow_oddPart_infinite_implies_solutionSet_infinite {k : ℤ} (hk : k ≠ 1)
    (h : ∃ a : ℕ, ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k }.Infinite) :
    (solutionSet k).Infinite

theorem A_infinite_iff_exists_two_pow_oddPart_infinite {k : ℤ} (hk0 : k ≠ 0) :
    (A k).Infinite ↔ ∃ a : ℕ, ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * m) - k }.Infinite

theorem odd_k_solutionSet_infinite_iff {k : ℤ} (hk1 : k ≠ 1) (hkodd : k % 2 = 1) :
    (solutionSet k).Infinite ↔
      { m : ℕ | Odd m ∧ (m : ℤ) ∣ (2 : ℤ) ^ m - k }.Infinite
```

---

### Criterion 2: Seeded Inductive Adjoining (Coprime & Non-Coprime) — `[PROVED]`

We define two strictly nested relaxations of `H_adjoin(k)` using an invariant subset $P \subseteq A(k)$:
1. **Seeded Coprime Adjoining (`H_seeded_coprime_adjoin`):** drops $\forall n \in A(k)$, keeping coprimality.
2. **Seeded Non-Coprime Adjoining (`H_seeded_noncoprime_adjoin`):** drops both $\forall n \in A(k)$ and $\gcd(n, Q) = 1$.

**Mathematical Statements & Separation Hierarchy:**
- $H_{\mathrm{adjoin}}(k) \implies H_{\mathrm{seeded\_coprime\_adjoin}}(k) \implies H_{\mathrm{seeded\_noncoprime\_adjoin}}(k) \implies (\mathrm{solutionSet}(k)).\mathrm{Infinite}$ (for $k \neq 1$).
- **Strict Separation 1:** For $k = -2^{2^a}$ ($a \ge 1$, e.g. $k = -4$), $H_{\mathrm{adjoin}}(k)$ is **[REFUTED]** (Theorem 1B), while $H_{\mathrm{seeded\_coprime\_adjoin}}(k)$ is **[PROVED]** via $P = \{n \in A(-2^{2^a}) \mid 2 \cdot 2^a \le n \land n \neq 2^a + 3\}$ and `neg_two_pow_lift` (`NegTwoPow.lean`).
- **Strict Separation 2:** For $k = 0$, $H_{\mathrm{seeded\_coprime\_adjoin}}(0)$ is **[REFUTED]** (Theorem 1A), while $H_{\mathrm{seeded\_noncoprime\_adjoin}}(0)$ is **[PROVED]** via $P = \{2^a \mid a \ge 1\}$ and $Q = 2$.
- **Exact Prime-Power Non-Coprime Boosting Equivalences (`[PROVED]`):**
  - *(Odd prime $p \mid n$)*: Write $n = M \cdot p^a \in A(k)$ with $a \ge 1$, $p$ odd prime, $p \nmid M$. For any $e \ge 1$:
    $$n \cdot p^e \in A(k) \iff k^{p^e} \equiv k \pmod{M} \ \land\ (p^{a+e} : \mathbb{Z}) \mid k^{p-1} - 1.$$
  - *(Prime $2 \mid n$ or $2 \nmid n$)*: Write $n = 2^a \cdot m \in A(k)$ with $m$ odd. For any $e \ge 1$:
    $$n \cdot 2^e \in A(k) \iff (2^{a+e} : \mathbb{Z}) \mid k \ \land\ k^{2^e} \equiv k \pmod{m}.$$

**Proof:**
- `H_adjoin(k) ⟹ H_seeded_coprime_adjoin(k)`: Take $P = A(k)$ (nonempty by `exists_gt_one_mem_A` for $k \neq 1$); `adjoin_coprime_of_dvd` verifies $nQ \in A(k) = P$.
- `H_seeded_coprime_adjoin(k) ⟹ H_seeded_noncoprime_adjoin(k)`: Drop the extra conjuncts (`adjoin_coprime_of_dvd` is already unused once $nQ \in P$ is given).
- `H_seeded_noncoprime_adjoin(k) ⟹ (solutionSet k).Infinite`: By induction on $M \in \mathbb{N}$, there exists $n \in P$ with $M < n$ (base: take $n_0 \in P$, which has $n_0 \ge 1 > 0$ since $P \subseteq A(k)$; step: given $n \in P$ with $M < n$, pick $Q > 1$ with $nQ \in P$, so $M < n < nQ$). Thus $P \subseteq A(k)$ is infinite.
- *(Odd prime-power boost)*: Since $n = M p^a \in A(k)$ with $a \ge 1$, `odd_prime_pow_dvd_two_pow_mul_sub_iff` applied to $p^a \mid 2^{M p^a} - k$ gives $p \mid 2^M - k$. Applying the same theorem to $p^{a+e} \mid 2^{M p^{a+e}} - k$ gives $p \mid 2^M - k \land p^{a+e} \mid k^{p-1} - 1$, which simplifies to $p^{a+e} \mid k^{p-1} - 1$. Meanwhile, $2^n \equiv k \pmod M \implies 2^{n p^e} \equiv k^{p^e} \pmod M$, so $M \mid 2^{n p^e} - k \iff k^{p^e} \equiv k \pmod M$. Combine via $\gcd(M, p^{a+e}) = 1$.
- *(2-power boost)*: $n \cdot 2^e = 2^{a+e} m$ has $\gcd(2^{a+e}, m) = 1$, $a + e \le 2^{a+e} m$, so $2^{a+e} \mid 2^{2^{a+e} m} - k \iff 2^{a+e} \mid k$, and $m \mid 2^{n \cdot 2^e} - k \iff k^{2^e} \equiv k \pmod m$. $\square$

**Lean-Ready Signatures:**
```lean
def H_seeded_coprime_adjoin (k : ℤ) : Prop :=
  ∃ P : Set ℕ, P.Nonempty ∧ P ⊆ A k ∧
    ∀ n ∈ P, ∃ Q : ℕ, 1 < Q ∧ Nat.Coprime n Q ∧
      k ^ Q ≡ k [ZMOD (n : ℤ)] ∧ (Q : ℤ) ∣ (2 : ℤ) ^ (n * Q) - k ∧ n * Q ∈ P

def H_seeded_noncoprime_adjoin (k : ℤ) : Prop :=
  ∃ P : Set ℕ, P.Nonempty ∧ P ⊆ A k ∧
    ∀ n ∈ P, ∃ Q : ℕ, 1 < Q ∧ n * Q ∈ P

theorem H_seeded_coprime_adjoin_implies_infinite {k : ℤ} (hk : k ≠ 1)
    (h : H_seeded_coprime_adjoin k) : (solutionSet k).Infinite

theorem H_seeded_noncoprime_adjoin_implies_infinite {k : ℤ} (hk : k ≠ 1)
    (h : H_seeded_noncoprime_adjoin k) : (solutionSet k).Infinite

theorem adjoin_odd_prime_pow_boost_iff {k : ℤ} {M p a e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) (he : 1 ≤ e) (hpM : ¬ p ∣ M)
    (hn : M * p ^ a ∈ A k) :
    (M * p ^ a) * p ^ e ∈ A k ↔
      k ^ (p ^ e) ≡ k [ZMOD (M : ℤ)] ∧ ((p ^ (a + e) : ℕ) : ℤ) ∣ k ^ (p - 1) - 1

theorem adjoin_two_pow_boost_iff {k : ℤ} {a m e : ℕ}
    (hm : Odd m) (hn : 2 ^ a * m ∈ A k) :
    (2 ^ a * m) * 2 ^ e ∈ A k ↔
      ((2 ^ (a + e) : ℕ) : ℤ) ∣ k ∧ k ^ (2 ^ e) ≡ k [ZMOD (m : ℤ)]
```

---

### Criterion 3: Arbitrary-Support Multi-Prime Existence `H_multi_pair` & Fixed-Anchor `H_anchor_pair` — `[PROVED]`

Generalize `H_pair(k)` from $\{p, q\}$ with exponents $(1, 1)$ to any finite set $P$ of odd primes with arbitrary positive exponents $e : \mathbb{N} \to \mathbb{N}$:
$$H_{\mathrm{multi\_pair}}(k) :\equiv \forall B \in \mathbb{N},\ \exists (a \in \mathbb{N}) (P : \mathrm{Finset}\ \mathbb{N}) (e : \mathbb{N} \to \mathbb{N}),$$
$$(\forall p \in P,\ p\text{ odd prime} \land 1 \le e(p)) \ \land\ B < 2^a \prod_{p \in P} p^{e(p)} \ \land\ (2^a : \mathbb{Z}) \mid k \ \land\ \forall p \in P,\ \Bigl(p \mid 2^{2^a (\prod_{q \in P} q^{e(q)} / p^{e(p)})} - k \ \land\ p^{e(p)} \mid k^{p-1} - 1\Bigr).$$

Also define the nonempty-odd-support variant $H_{\mathrm{multi\_pair}}^{*}(k)$ (adding $P.\mathrm{Nonempty}$) and the fixed-anchor two-prime criterion:
$$H_{\mathrm{anchor\_pair}}(k) :\equiv \exists n_0 \in A(k),\ \forall B \in \mathbb{N},\ \exists p, q \text{ distinct primes},\ B < p,\ B < q,\ p \nmid n_0,\ q \nmid n_0,\ n_0 \cdot (pq) \in A(k).$$

**Mathematical Statements:**
1. **(Generalization of `H_pair`):** For every $k \in \mathbb{Z}$, $H_{\mathrm{pair}}(k) \implies H_{\mathrm{multi\_pair}}^{*}(k) \implies H_{\mathrm{multi\_pair}}(k)$.
2. **(Exact Equivalence for ALL $k \neq 1$):** For every $k \neq 1$,
   $$H_{\mathrm{multi\_pair}}(k) \iff (\mathrm{solutionSet}(k)).\mathrm{Infinite}.$$
   Similarly, for every $k \notin \{0, 1\}$, $H_{\mathrm{multi\_pair}}^{*}(k) \iff (\mathrm{solutionSet}(k)).\mathrm{Infinite}$, and $H_{\mathrm{multi\_pair}}^{*}(-1)$ holds (via $P = \{3\}, e(3) = m$), separating $H_{\mathrm{multi\_pair}}^{*}$ from `H_pair` (since $H_{\mathrm{pair}}(-1)$ is open and $3^m$ is single-prime).
3. **(Anchor Two-Prime Criterion):** For $k \neq 0$, $H_{\mathrm{pair}}(k) \implies H_{\mathrm{anchor\_pair}}(k)$ (by pigeonhole on $a \le v_2(k)$), and for $k \neq 1$, $H_{\mathrm{anchor\_pair}}(k) \implies (\mathrm{solutionSet}(k)).\mathrm{Infinite}$.

**Proof:**
- (`H_pair(k) ⟹ H_multi_pair*(k)`): Given $B$, apply `H_pair(k)` to $B$ to obtain $a, p, q > B$ ($p \neq q$ odd primes) with $2^a \mid k$, $p \mid 2^{2^a q} - k$, $q \mid 2^{2^a p} - k$. Set $P = \{p, q\}$ (nonempty) and $e \equiv 1$. Then $2^a p q \ge p > B$. Since $p$ is odd and $p \mid 2^{2^a q} - k$, we have $p \nmid k$ (else $p \mid 2^{2^a q}$), so by Fermat's Little Theorem $p^1 \mid k^{p-1} - 1$ (and similarly for $q$).
- (`H_multi_pair(k) ⟹ (solutionSet k).Infinite`, for $k \neq 1$): For any $B$, let $Q = \prod_{p \in P} p^{e(p)} \ge 1$ and $n = 2^a Q > B$. Since $a \le 2^a \le n$ and $(2^a : \mathbb{Z}) \mid k$, we get $(2^a : \mathbb{Z}) \mid 2^n - k$. For each $p \in P$, $n = (2^a (Q / p^{e(p)})) \cdot p^{e(p)}$, so `odd_prime_pow_dvd_two_pow_mul_sub_iff` gives $(p^{e(p)} : \mathbb{Z}) \mid 2^n - k$. Pairwise coprimality of $2^a$ and $\{p^{e(p)} : p \in P\}$ yields $n \in A(k)$, so $A(k)$ (and $\mathrm{solutionSet}(k)$) is infinite.
- (`(solutionSet k).Infinite ⟹ H_multi_pair(k)`, for $k \neq 1$): For any $B$, pick $n \in A(k)$ with $B < n$. Set $a = n.\mathrm{factorization}\ 2$, $P = \mathrm{oddPrimeSupport}(n)$, $e(p) = n.\mathrm{factorization}\ p$. Then $n = 2^a \prod_{p \in P} p^{e(p)} > B$, $(2^a : \mathbb{Z}) \mid k$ by `two_pow_dvd_k_of_mem_A`, and for each $p \in P$, $(p^{e(p)} : \mathbb{Z}) \mid 2^n - k$ gives the two divisibility conditions via `odd_prime_pow_dvd_two_pow_mul_sub_iff`. If $k \neq 0$ and we first replace $B$ by $\max(B, |k|)$, then $2^a \le |k| \le \max(B, |k|) < n$ forces $\prod_{p \in P} p^{e(p)} > 1$, so $P.\mathrm{Nonempty}$ holds as well.
- (`H_pair(k) ⟹ H_anchor_pair(k)` for $k \neq 0$): In `H_pair(k)`, every $a$ satisfies $2^a \le |k|$, so by pigeonhole on $a \in [0, |k|]$, some single $a$ works for arbitrarily large $B$; take $n_0 = 2^a \in A(k)$. $\square$

**Lean-Ready Signatures:**
```lean
def H_multi_pair (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ (a : ℕ) (P : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e p) ∧
    B < 2 ^ a * (∏ p ∈ P, p ^ e p) ∧
    ((2 ^ a : ℕ) : ℤ) ∣ k ∧
    ∀ p ∈ P,
      (p : ℤ) ∣ (2 : ℤ) ^ (2 ^ a * ((∏ q ∈ P, q ^ e q) / p ^ e p)) - k ∧
      ((p ^ e p : ℕ) : ℤ) ∣ k ^ (p - 1) - 1

theorem H_multi_pair_iff_solutionSet_infinite {k : ℤ} (hk : k ≠ 1) :
    H_multi_pair k ↔ (solutionSet k).Infinite

def H_anchor_pair (k : ℤ) : Prop :=
  ∃ n₀ ∈ A k, ∀ B : ℕ, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
    B < p ∧ B < q ∧ ¬ p ∣ n₀ ∧ ¬ q ∣ n₀ ∧ n₀ * (p * q) ∈ A k

theorem H_anchor_pair_implies_infinite {k : ℤ} (hk : k ≠ 1)
    (h : H_anchor_pair k) : (solutionSet k).Infinite
```

---

### Criterion 4: Exact Modular CRT Self-Consistency Equivalence — `[PROVED]`

Given $a \in \mathbb{N}$, a finite set $P$ of odd primes, and exponents $e(p) \ge 1$, set $Q = \prod_{p \in P} p^{e(p)}$ and $Q_p = Q / p^{e(p)} = \prod_{q \in P \setminus \{p\}} q^{e(q)}$.

**Theorem 4A (Exact `ZMod` CRT Equivalence):**
$$2^a \prod_{p \in P} p^{e(p)} \in A(k) \iff (2^a : \mathbb{Z}) \mid k \ \land\ \forall p \in P,\ \Bigl((p^{e(p)} : \mathbb{Z}) \mid k^{p-1} - 1 \ \land\ (2 : \mathrm{ZMod}\ p)^{2^a Q_p} = (k : \mathrm{ZMod}\ p)\Bigr).$$

**Theorem 4B (Discrete-Log / `orderOf` CRT Reformulation):**
In Theorem 4A, the condition $(2 : \mathrm{ZMod}\ p)^{2^a Q_p} = (k : \mathrm{ZMod}\ p)$ is equivalent to:
$$\exists t_p \in \mathbb{N},\ (2 : \mathrm{ZMod}\ p)^{t_p} = (k : \mathrm{ZMod}\ p) \ \land\ 2^a Q_p \equiv t_p \pmod{\mathrm{orderOf}(2 : \mathrm{ZMod}\ p)}.$$
Consequently, for every $k \neq 1$, $(\mathrm{solutionSet}(k)).\mathrm{Infinite}$ holds iff there exist $(a, P, e)$ of arbitrarily large product $2^a Q$ satisfying this coupled CRT system.

**Proof:**
- Let $Q = \prod_{p \in P} p^{e(p)}$ and $n = 2^a Q > 0$. Since $2^a$ and $\{p^{e(p)} : p \in P\}$ are pairwise coprime, $n \in A(k)$ holds iff $(2^a : \mathbb{Z}) \mid 2^n - k$ and $(p^{e(p)} : \mathbb{Z}) \mid 2^n - k$ for all $p \in P$.
- Because $a \le 2^a \le 2^a Q = n$, $(2^a : \mathbb{Z}) \mid 2^n$ unconditionally, so $(2^a : \mathbb{Z}) \mid 2^n - k \iff (2^a : \mathbb{Z}) \mid k$.
- For each $p \in P$, $n = (2^a Q_p) \cdot p^{e(p)}$ with $p$ odd and $e(p) \ge 1$, so `odd_prime_pow_dvd_two_pow_mul_sub_iff` gives $(p^{e(p)} : \mathbb{Z}) \mid 2^n - k \iff (p : \mathbb{Z}) \mid 2^{2^a Q_p} - k \land (p^{e(p)} : \mathbb{Z}) \mid k^{p-1} - 1$.
- Finally, $(p : \mathbb{Z}) \mid 2^{2^a Q_p} - k \iff (2 : \mathrm{ZMod}\ p)^{2^a Q_p} = (k : \mathrm{ZMod}\ p)$ by `ZMod.intCast_zmod_eq_zero_iff_dvd`.
- For Theorem 4B: $(\Rightarrow)$ take $t_p = 2^a Q_p$; $(\Leftarrow)$ write $2^a Q_p = d_p q + t_p$ or $t_p = d_p q + 2^a Q_p$ where $d_p = \mathrm{orderOf}(2 : \mathrm{ZMod}\ p)$ and use $(2 : \mathrm{ZMod}\ p)^{d_p} = 1$. $\square$

**Lean-Ready Signatures:**
```lean
theorem two_pow_mul_prod_prime_pow_mem_A_iff {k : ℤ} {a : ℕ} {P : Finset ℕ} {e : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e p) :
    2 ^ a * (∏ p ∈ P, p ^ e p) ∈ A k ↔
      ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      ∀ p ∈ P,
        ((p ^ e p : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 ∧
        (2 : ZMod p) ^ (2 ^ a * ((∏ q ∈ P, q ^ e q) / p ^ e p)) = (k : ZMod p)

theorem two_pow_mul_prod_prime_pow_mem_A_iff_orderOf {k : ℤ} {a : ℕ} {P : Finset ℕ} {e : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e p) :
    2 ^ a * (∏ p ∈ P, p ^ e p) ∈ A k ↔
      ((2 ^ a : ℕ) : ℤ) ∣ k ∧
      ∀ p ∈ P,
        ((p ^ e p : ℕ) : ℤ) ∣ k ^ (p - 1) - 1 ∧
        ∃ t : ℕ, (2 : ZMod p) ^ t = (k : ZMod p) ∧
          2 ^ a * ((∏ q ∈ P, q ^ e q) / p ^ e p) ≡ t [MOD orderOf (2 : ZMod p)]
```

---

## Part 3: Testing Formulations (C1)–(C4) for New Unconditional Constructions on $K_{\mathrm{remaining}}$

We systematically test whether any of (C1)–(C4) exposes a new unconditional construction for all $k \in K_{\mathrm{remaining}}$ or a special subclass (e.g. odd $k$, even $k = 2^i u$, squares $k = c^2$, cubes $k = c^3$, Aurifeuillean-like $k = -4c^4$, shifted powers $k = 2^i \pm 1$).

### 3.1 Systematic Evaluation Across Formulations

1. **Testing (C1) 2-Adic Odd-Part Partition — `[OPEN/OBSTRUCTED]`:**
   - For odd $k \in K_{\mathrm{remaining}}$, $a = 0$ is forced, leaving $m \mid 2^m - k$ ($m$ odd) unchanged.
   - For even $k = 2^i u \in K_{\mathrm{remaining}}$ ($u \notin \{-1, 0, 1\}$ odd), taking $a = i$ yields $m \mid 2^{2^i m - i} - u$. Unlike $u = 1$ (Tang) or $u = -1$ (`NegTwoPow.lean`), where $2^{2^i m - i} \mp 1$ is a pure binomial term with cyclotomic factors $\Phi_d(2)$, the non-unit shift $u \neq \pm 1$ destroys cyclotomic factorization.

2. **Testing (C2) Seeded Coprime / Non-Coprime Inductive Adjoining — `[OPEN/OBSTRUCTED]`:**
   - By `finite_mem_A_of_primeFactors_subset` (`StructuralTheorems.lean`) **[PROVED]**, for $k \in K_{\mathrm{remaining}}$, prime-power boosting on existing prime factors is finite, so any infinite chain must introduce infinitely many new odd primes.
   - By `finite_fixed_cofactor_prime_of_not_two_pow` **[PROVED]**, single-prime steps $n \mapsto np$ only check finitely many primes $p \mid 2^n - k$ at each $n$, and by `unbounded_orderOf_k_mod_oddPart_of_infinite` **[PROVED]**, $\mathrm{ord}_{\mathrm{oddPart}(n)}(k) \to \infty$, demanding $p \equiv 1 \pmod{\mathrm{ord}_{\mathrm{oddPart}(n)}(k)}$.
   - In `NegTwoPow.lean` ($k = -2^i$), $2^n - (-2^i) = 2^i(2^{n-i} + 1)$ supplies a Bang primitive divisor $p$ with $2(n-i) \mid p-1$, and automatically $\mathrm{ord}_{\mathrm{oddPart}(n)}(2) \mid 2(n-i)$ because $2^{n-i} \equiv -1 \pmod{\mathrm{oddPart}(n)}$. For $k \in K_{\mathrm{remaining}}$, `finite_mem_A_of_linear_order_dvd` (`StructuralBarriers.lean`) **[PROVED]** rules out $\mathrm{ord}_{\mathrm{oddPart}(n)}(2) \mid A n + B$ for any fixed linear form $An + B$. Thus Bang-style cyclotomic lifting cannot sustain an infinite chain on $K_{\mathrm{remaining}}$.

3. **Testing (C3)–(C4) Multi-Prime CRT Self-Consistency on Algebraic Subclasses — `[OPEN/OBSTRUCTED]`:**
   We test candidate subclasses of $K_{\mathrm{remaining}}$ where $2^n - k$ factors algebraically:
   - **Squares $k = c^2$ ($c \ge 3$):**
     - If $c$ is odd ($k = 9, 25, \dots$), `odd_of_mem_A_of_odd` **[PROVED]** forces every $n \in A(k)$ to be odd, so $2^n - c^2$ **never** factors as $(2^{n/2} - c)(2^{n/2} + c)$!
     - If $c$ is even ($k = 36, 100, \dots$), $2^1 \mid k$ allows $n = 2m$ ($m$ odd), giving $2^{2m} - c^2 = (2^m - c)(2^m + c)$. However, for $m = \prod p_j^{e_j}$, each prime $p \mid m$ must divide $2^{m} - c$ or $2^m + c$, so $2^{Q_p} \equiv \pm c \pmod p$ — the self-referential CRT coupling $2^{Q_p} \equiv \pm c \pmod p$ for all $p \in P$ persists unchanged!
   - **Odd powers $k = c^r$ ($r \ge 3$ odd, e.g. $k = 125$ with $r = 3$):**
     - If $r \mid k$ (e.g. $k = 27$), `not_dvd_of_mem_A_of_odd_prime_dvd_k` **[PROVED]** forbids $r \mid n$, blocking $2^{rm} - c^r$.
     - Even when $r \nmid k$ (e.g. $k = 125$, $n = 3m$), $2^{3m} - 5^3 = (2^m - 5)(2^{2m} + 5\cdot 2^m + 25)$ still leaves $p \mid 2^{Q_p} - 5$ (or the quadratic factor) coupled across $p \in P$.
   - **Aurifeuillean-like $k = -4c^4$ ($c \ge 3$ odd, e.g. $k = -324$):**
     - Here $4 \mid k$, so $n = 4m$ is allowed, factoring $2^{4m} + 4c^4 = (2^{2m} - 2^{m+1}c + 2c^2)(2^{2m} + 2^{m+1}c + 2c^2)$. Unlike $k = 2^{2^s}$ (`A_two_pow_two_pow_omegaO_eq_two`), where all outer primes come from a single $\Phi_{4\ell}(2)$ with $\mathrm{ord}_p(2) = 4\ell$ independent of $p, q$, here `finite_mem_A_of_equal_order_outside_support` (`TwoPrimeStructure.lean`) **[PROVED]** proves that equal-order outside-support sets are finite for all $k \in K_{\mathrm{remaining}}$, and `finite_mem_A_of_bounded_order_exponent` (`StructuralBarriers.lean`) **[PROVED]** rules out any fixed-modulus $L$ prime pool.
   - **Shifted powers $k = 2^i \pm 1$ (e.g. $k = 3, 5, 7, 9$):**
     - $2^n - (2^i \pm 1)$ is a trinomial with no infinite family of algebraic factorizations in $n$.

### 3.2 Diagnosis of the Exact Remaining Gap — `[OPEN/OBSTRUCTED]`

Formulations (C3) and (C4) isolate the precise obstruction separating $K_{\mathrm{remaining}}$ from the solved cases $\{0, -1\} \cup \{\pm 2^i\}$:
- In all solved cases, either $\mathrm{ord}_p(2)$ aligns with the exponent via a binomial factorization $2^E \pm 1$ ($k = -1, \pm 2^i, 2^{2^s}$) or $2^i - k = 0$ kills the outer prime condition ($k = 2^i$).
- On $K_{\mathrm{remaining}}$, the CRT system in Theorem 4B requires **simultaneously** for every $p \in P$:
  $$2^a \prod_{q \in P \setminus \{p\}} q^{e_q} \equiv t_p \pmod{\mathrm{ord}_p(2)}, \qquad\text{where } 2^{t_p} \equiv k \pmod p,$$
  with $t_p \not\equiv 0$ and $2 t_p \not\equiv 0$ in general. Choosing $P$ by pre-assigning $\mathrm{ord}_p(2)$ fixes the moduli $d_p$ before the residues $q \bmod d_p$ are constrained, while choosing $p$ as a prime factor of $2^{E} - k$ relinquishes control over $\mathrm{ord}_p(2)$ and the residue of $p$ modulo the orders of the other primes. Breaking this circularity for even a single $k \in K_{\mathrm{remaining}}$ (such as $k = 3$ or $k = 5$) remains open.
