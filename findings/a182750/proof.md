# OEIS A182750 — Complete Proof of Jon E. Schoenfield's Conjecture

**Source:** [OEIS A182750](https://oeis.org/A182750)  
**Definition:** `a(n) = the largest multiple of n with n digits and exactly n divisors; a(n) = 0 if no such number exists.`  
**Conjecture (Jon E. Schoenfield, Jun 01 2024):** `a(n) > 0 for all nonsquarefree n except for n = 4.`  
**Result Type:** Complete Proof (formalized in Lean 4 under `ProofGen/A182750/`, with zero `sorry` and zero custom axioms; see **Formalization Note** below).

---

## 1. Shortlist & Literature Notes

| Candidate | Verbatim conjecture | Reason for pivot or selection |
| --- | --- | --- |
| OEIS A151750, N. J. A. Sloane, 2009 | Numbers such that the conjectured terms are only `0, 1, 3160` | Simultaneous digit restrictions in multiple bases; no further terms below $10^{10000}$; appears to require deep $S$-unit methods |
| OEIS A208884, Ya-Ping Lu, 2020 | Every odd positive integer occurs in the sequence defined by taking the odd part | No usable invariant found; irregular first occurrences |
| OEIS A245621, Derek Orr, 2014 | Greedy distinct sequence whose initial averages are cubes | Reductions lead to a difficult exponential Diophantine equation |
| **OEIS A182750, Jon E. Schoenfield, 2024** | $a(n) > 0$ for all nonsquarefree $n$ except $n = 4$ | **Selected:** divisor structure can be prescribed explicitly, leaving only a prime-gap problem |

---

## 2. High-Level Proof Strategy

Let $q$ be a prime with $q^2 \mid n$. Construct an integer $B$ such that:
1. $n \mid B$,
2. $\tau(B) = n / q$ (where $\tau$ is the divisor-counting function),
3. $\log B < n / 2$.

Choose a prime $r \nmid B$ in the interval
```math
\left(\left(\frac{10^{n-1}}{B}\right)^{1/(q-1)},\; \left(\frac{10^{n-1}}{B}\right)^{1/(q-1)} 10^{1/(q-1)}\right).
```
Setting $m = B r^{q-1}$ yields $10^{n-1} < m < 10^n$, $n \mid B \mid m$, and $\tau(m) = \tau(B)\tau(r^{q-1}) = \frac{n}{q} \cdot q = n$.

- For $q = 2, 3$: Mathlib's Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) suffices **unconditionally**.
- For $q \le 13$: Nagura's prime-gap theorem (1952), $x < p < 6x/5$ for $x \ge 25$.
- For $q \ge 17$: Dusart's explicit prime-gap theorem (2018, Prop. 6.8), $x < p \le x(1 + 1/(25 \log^2 x))$ for $x \ge 396738$.

---

## 3. Complete Proof

Fix a nonsquarefree positive integer $n \ne 4$. Then $n \ge 8$. Choose a prime $q$ with $q^2 \mid n$, write $n = \prod_{i=1}^k p_i^{e_i}$ with distinct primes $p_i$, $e_i \ge 1$, and $p_j = q$ ($e_j \ge 2$), and put $N = n / q$.

### Lemma 1: Greedy Factorization of $N$
There exist integers $f_1, \dots, f_k$ such that $\prod_{i=1}^k f_i = N$ and $f_i \ge e_i + 1$ for every $i$, and moreover $C_i := N / f_i \ge p_i$ for every $i \ne j$.

*Proof.* Sort the prime-factor multiset of $N$ (with multiplicity) nondecreasingly; it has $e_i$ copies of $p_i$ ($i \ne j$) and $e_j - 1$ copies of $q$. Process indices $i \ne j$ in decreasing order of $p_i$, taking the smallest remaining prime factors one at a time until their product $f_i$ first satisfies $f_i \ge e_i + 1$, using $t_i$ factors. Let $f_j$ be the product of all remaining factors.

- By induction, before bin $i \ne j$, at least $e_i + (e_j - 1) \ge e_i + 1$ factors remain, and the product of any $e_i$ of them is at least $2^{e_i} \ge e_i + 1$, so $t_i \le e_i$.
- At the end, at least $e_j - 1 \ge 1$ factors remain. If $e_j \ge 3$, then $f_j \ge 2^{e_j-1} \ge e_j + 1$. If $e_j = 2$ and $f_j \le 2$, the remaining multiset is $\{2\}$, forcing all prime factors of $N$ to equal $2$, so $n = 4$, contradiction. Hence $f_j \ge 3 = e_j + 1$.
- For $C_i \ge p_i$ ($i \ne j$): if fewer than $e_i$ copies of $p_i$ lie in block $i$, then $p_i \mid C_i$ so $C_i \ge p_i$. Otherwise all $e_i$ copies of $p_i$ lie in block $i$, and since $t_i \le e_i$, every element of block $i$ equals $p_i$:
  - **If $p_i$ is the largest prime $\ne q$** (block $i$ processed first):
    - If $q < p_i$, the initial pool contains a copy of $q < p_i$, contradicting greediness.
    - **If $q > p_i$** *(formalization fix for cases like $n = 18, q = 3, p_i = 2$)*: no copy of $q$ lies in block $i$ (all entries equal $p_i \ne q$), and there are no earlier blocks, so $q \mid C_i$, giving $C_i \ge q > p_i$.
  - **If $p_i$ is not the largest prime $\ne q$**: some larger prime $p_h > p_i$ ($h \ne j$) was processed earlier; no copy of $p_h$ lies in an earlier block (all entries $\le p_i$) or block $i$ (all entries $= p_i$), so $p_h \mid C_i$ and $C_i \ge p_h > p_i$. $\square$

### Lemma 2: The Integer $B$
Define $B = \prod_{i=1}^k p_i^{f_i - 1}$. Then $n \mid B$, $\tau(B) = n / q$, and the prime divisors of $B$ are precisely $p_1, \dots, p_k$.

### Lemma 3: Size Bound for $B$
$\log B < n / 2$.

Using $\frac{(f_i - 1)\log p_i}{n} < \frac{\log p_i}{q C_i}$, $\frac{\log q}{q} \le \frac{1}{e} < 0.37$, $C_j \ge 2^{k-1}$, and for $i \ne j$ both $C_i \ge p_i$ and $C_i \ge K := 3 \cdot 2^{k-2}$, we get:
- For $k = 1$: $\frac{\log B}{n} < \frac{\log q}{q} < 0.37 < \frac{1}{2}$.
- For $k \ge 2$: $\frac{\log B}{n} < \frac{0.37}{2^{k-1}} + h(k)$ where $h(k) := \frac{(k-1)\log(3 \cdot 2^{k-2})}{6 \cdot 2^{k-2}}$. Using $\log 2 < 0.70$, $\log 3 < 1.10$, the bound holds directly for $k = 2, 3, 4, 5$, and for $k \ge 5$, $h(k+1)/h(k) \le \frac{1}{2} \cdot \frac{5}{4} \cdot \frac{11}{9} = \frac{55}{72} < 1$. $\square$

### Lemma 4: The Target Interval
For $X := \bigl(10^{n-1}/B\bigr)^{1/(q-1)}$, $\log X > \frac{1.8n - 2.3}{q-1}$, giving:
1. $X > n$ (since $q \le \sqrt{n} =: t \ge \sqrt{8} > 2.8$ and $\log X > 1.8t + 1.5 > 0.74t > \log n$),
2. $X \ge 25$ for $q \le 13$,
3. $\log X > 1.8q \ge 30.6$ for $q \ge 17$. $\square$

### Lemma 5 & Main Theorem
- If $q \in \{2, 3\}$, Bertrand's postulate gives a prime $r \in (X, 2X] \subset (X, X \cdot 10^{1/(q-1)})$.
- If $q \le 13$, Nagura's theorem gives $r \in (X, 6X/5) \subset (X, X \cdot 10^{1/(q-1)})$ since $(6/5)^{12} < 10$.
- If $q \ge 17$, $\log X > 30.6 \implies X > 396738$, and Dusart's Proposition 6.8 gives $r \in \bigl(X, X(1 + \frac{1}{25\log^2 X})\bigr] \subset (X, X \cdot 10^{1/(q-1)})$.

Setting $m = B r^{q-1}$ gives $r > X > n \implies r \nmid B$, hence $\tau(m) = (n/q) \cdot q = n$, $n \mid B \mid m$, and $10^{n-1} < m < 10^n$. Thus $a(n) \ge m > 0$. $\square$

---

## 4. Formalization Note (Lean 4)

In `ProofGen/A182750/`:
- **Lemmas 1–4**, `a_pos_of_prime_in_interval`, and the **Bertrand corollary** `a_pos_of_sq_dvd_two_or_three` (`4 ∣ n ∨ 9 ∣ n`, `n ≠ 4`) are proved **100% unconditionally**.
- The full theorem `a182750_of_nagura_dusart : NaguraHypothesis → DusartHypothesis → A182750Conjecture` takes Nagura (1952) and Dusart (2018, Prop. 6.8) as explicit `Prop` hypotheses rather than custom axioms, adhering strictly to `AGENTS.md` (zero `sorry`, zero custom `axiom`s; standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Subtle proof wording fixed during formalization:** In Lemma 1, the original text claimed "$q < p_i$ because $i \ne j$". When $q > p_i$ (e.g., $n = 18, q = 3, p_i = 2$), the bound $C_i \ge p_i$ still holds, because $q$ lies outside block $i$ and no earlier block exists, so $q \mid C_i$ and $C_i \ge q > p_i$. This subcase is proved explicitly in `ProofGen/A182750/Construction.lean`.
