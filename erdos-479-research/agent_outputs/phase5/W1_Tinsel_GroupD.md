# Phase 5, Group D — Boundary Counterexamples and New Obstructions

## 0. Logical scope

- For $k\in K_{\mathrm{remaining}}$, an explicit infinite subset of $A(k)$ would prove the corresponding case of Erdős Problem 479. Hence sharpness inside $K_{\mathrm{remaining}}$ cannot presently be shown by infinite families without solving the target; legitimate boundary witnesses are therefore: solved classes outside $K_{\mathrm{remaining}}$, finite witnesses inside it, contrapositives of Phase 4 finiteness theorems applied to solved infinite classes, and abstract order-theoretic chains. **[PROVED — logical consequence of the baseline equivalence for $k\ne1$]**
- Names from `SHARED_CONTEXT.md` are treated as baseline-verified. **[PROVED — baseline]**

Notation: $m=\operatorname{oddPart}(n)$, $\omega_O(n)=\#\{p\mid m:p\ne2\}$.

---

## 1. Boundary atlas: weakening one hypothesis at a time

| Family | Weakening | Extremal witness | Status |
|---|---|---|---|
| Fixed-cofactor prime theorem, hypothesis $k\ne2^i$ | Allow $k=2^i$ | For $k=2^{2^a}$, $M=2^a$, every odd prime $p$ gives $Mp\in A(k)$: modulo $p$, $Mp\equiv M\pmod{p-1}$, so $2^{Mp}\equiv2^M=k$; modulo $M$, both powers are $0$ for $a\ge1$. More generally for $k=2^i$, $M=i$ and primes $p\equiv1\pmod{\varphi(i_{\mathrm{odd}})}$ give $ip\in A(k)$, infinitely many by Dirichlet. | **[PROVED witness; REFUTED weakened universal statement]** |
| Support / inside-cofactor finiteness, $k\notin\{-1,0,1\}$ | Drop exclusion of $-1,0$ | $A(0)$ contains all $2^a$; $3^a\in A(-1)$ for all $a$, since $v_3(2^{3^a}+1)=a+1$ by LTE. | **[PROVED; REFUTED weakened statement]** |
| Same exclusion, value $k=1$ | Drop $k\ne1$ | For positive $n\in A(1)$, let $p$ be its least prime factor. Then $\operatorname{ord}_p(2)\mid\gcd(n,p-1)=1$, impossible. Thus no positive $n>1$ lies in $A(1)$, although $341$ lies in `solutionSet 1`. | **[PROVED; exclusion of $1$ is not sharp for $A$, only for the $A$/solutionSet translation]** |
| $\omega_O\le1$ classification | Remove $\omega_O\le1$ entirely | $k=8$ has infinite $A(8)$ by the solved $\pm2^i$ cases, but $A(8)\cap\{\omega_O\le1\}$ is finite because $8\ne0,-1,2^{2^a}$. | **[PROVED by baseline]** |
| $\omega_O\le1$ classification | Weaken bound to $\omega_O\le2$, same right-hand side | No solved $k$ outside $\{0,-1,2^{2^a}\}$ is supplied by Phase 4 with infinite $\omega_O\le2$ subset. | **[OPEN]** |
| $\omega_O\le1$ classification | Replace $2^{2^a}$ by all $2^i$ on RHS | $k=8$ is a counterexample by the baseline iff. | **[REFUTED]** |
| Two arbitrarily large prime factors in one element | Drop $k\notin\{0,-1\}\cup\{2^i\}$ | $k=0$: powers of $2$ have no odd prime factor. $k=-1$: $3^a$ has only prime $3$. $k=2$: primes in $A(2)$ have one prime factor. $k=2^i$: the family $ip$ above has, for $B=i$, at most one prime factor $>B$. | **[PROVED; REFUTED weakened statement]** |
| Bounded fraction order | Drop $k\ne-1$ | For $n=3^a\in A(-1)$, $\operatorname{ord}_n(2)=2\cdot3^{a-1}$, whose ratio to $\gcd(\operatorname{ord}_n(2),n)$ is $2$, bounded, on an infinite family. | **[PROVED; REFUTED]** |
| Linear order bridge $\operatorname{ord}_m(2)\mid An+B$ | Drop $k\ne-1$ | Same family: $\operatorname{ord}_{3^a}(2)=2\cdot3^{a-1}\mid2\cdot3^a$. | **[PROVED; REFUTED]** |
| Bounded-index / linear bridges | Drop constant bounds | The explicit infinite family $2^a p\in A(2^{2^a})$ must escape every fixed bounded-index and fixed linear condition; otherwise a baseline finiteness theorem would make it finite. | **[PROVED by contrapositive of baseline]** |
| Mersenne obstruction $|k|+1<2^{u-1}$ | Replace $<$ by $\le$ | Equality with divisibility: $k=-1,u=2$, $3\mid3\in A(-1)$. Equality without divisibility: $k=3,u=3$, $7=2^3-1$ divides no $n\in A(3)$, since $2^n\bmod7\in\{1,2,4\}\not\ni3$. | **[PROVED; strict inequality is sufficient but not necessary]** |
| `not_T3_of_two_pow_gt_natAbs` | Replace $|k|<2^n$ by $|k|\le2^n$ | $n=3$, $k=8$, $p=17$: $p\mid2^3-8=0$ and $\operatorname{ord}_{17}(2)=8=2^3$. | **[PROVED; REFUTED]** |
| Geometric-progression finiteness | Drop $k\notin\{-1,0\}$ | $1\cdot2^a\in A(0)$ and $1\cdot3^a\in A(-1)$ are infinite geometric families. | **[PROVED; REFUTED]** |
| Large-order primes for $|k|<2$ | Extend to $|k|\le2$ | For $k=2$, every prime lies in $A(2)$; primes with $\operatorname{ord}_p(2)\le D$ are among finitely many divisors of $\prod_{d\le D}(2^d-1)$, so orders are unbounded on $A(2)$. | **[PROVED for $k=2$; REFUTED universal extension]** |
| $\{\omega_O=1\}$-emptiness for $k\in\{0,1,3,6\}$ | Add neighbouring $k$ | $6\in A(4)$ has $\omega_O=1$; every odd prime lies in $A(2)$; $5\in A(7)$ since $5\mid32-7$. | **[PROVED finite witnesses]** |
| $2^a m\notin A(-2^{2^a})$, odd $m>1$ | Replace $2^{2^a}$ by arbitrary $2^b$, or allow $m=1$ | $6=2\cdot3\in A(-8)$ since $2^6+8=72$. Also $2^a\in A(-2^{2^a})$ for all $a$, because $2^{2^a}+2^{2^a}$ is divisible by $2^a$. | **[PROVED; REFUTED]** |

### 1.1 Adjoining hypotheses are individually isolable

- Alignment is necessary in the two-prime adjoin criterion as a sufficient-package hypothesis: $5\in A(-3)$, $Q=7$ satisfies $7\mid2^5+3=35$, but $\operatorname{ord}_5(-3)=4\nmid6=Q-1$, and $35\notin A(-3)$ because $2^{35}\equiv3\not\equiv-3\pmod5$. **[PROVED finite witness]**
- The prime-divisibility condition is likewise isolable: $Q=13$ satisfies $4\mid12$, but $13\nmid35$, and $65\notin A(-3)$ because $2^{65}\equiv6\not\equiv10\pmod{13}$. **[PROVED finite witness]**
- Coprimality is not necessary for a single adjoin step: $3\in A(17)$ and $9\in A(17)$, although $Q=3$ is not coprime to $n=3$. **[PROVED finite witness]**
- In the power-transfer theorem, parity is isolable: $3\in A(17)$, $m=2$ is even while $c=17$ is odd, and $6\notin A(17^2)$ by parity. **[PROVED finite witness]**
- The odd-prime alternative is isolable: $3\in A(17)$, $m=5$, $5\nmid3$ and $4\nmid5$, and $15\notin A(17^5)$ since $2^{15}\equiv3\not\equiv2\equiv17^5\pmod5$. **[PROVED finite witness]**

### 1.2 Monomial bridge: where $\omega_O\le R$ is used

Consider the pure order condition $\operatorname{ord}_m(2)\mid Cm^d$, ignoring membership in $A(k)$. Define recursively $p_1=3$ and $p_{r+1}$ any prime divisor of $2^{p_r}-1$. Then $\operatorname{ord}_{p_{r+1}}(2)=p_r$, the $p_r$ are distinct primes, and for $m_R=\prod_{r\le R}p_r$,
\[
\operatorname{ord}_{m_R}(2)=\operatorname{lcm}(2,3,7,\ldots,p_{R-1})\mid2m_R,
\]
while $\omega_O(m_R)=R$ is unbounded. Thus $\omega_O\le R$ cannot be removed from the pure order lemma. **[PROVED abstract counterexample]**

However, this Mersenne chain does not give elements of $A(k)$ for fixed $k\ne1$: for $r\ge2$, $p_{r-1}\mid m_R$ and $\operatorname{ord}_{p_r}(2)=p_{r-1}\mid m_R$, so membership would force $2^{m_R}\equiv1\equiv k\pmod{p_r}$, i.e. $p_r\mid k-1$, possible for only finitely many $r$. **[PROVED]**

Therefore dropping $\omega_O\le R$ from the $A(k)$ monomial finiteness theorem is **[OPEN]**, although the order-only analogue is **[REFUTED]** by the chain above.

### 1.3 $H$-pair and seeded-adjoin routes

Baseline gives $H_{\mathrm{multi\_pair}}(k)\leftrightarrow(\operatorname{solutionSet}k).\mathrm{Infinite}$ for $k\ne1$, and the three-route disjunction is equivalent to infinitude. **[PROVED — baseline]** Consequently, a counterexample showing that a particular route fails for some $k\in K_{\mathrm{remaining}}$ would not by itself solve Erdős 479; whether each route holds for each remaining $k$ remains **[OPEN]**. Computational absence of short divisibility chains up to a bound is evidence only. **[OPEN]**

---

## 2. New unconditional obstructions

Throughout this section, $k\notin\{-1,0,1\}$ unless otherwise stated, and $n\in A(k)$ is positive.

### N1. Two-adic cap — **[PROVED]**

If $2^a\mid n\in A(k)$ and $k\ne0$, then $2^a\mid k$ by the baseline `two_pow_dvd_k_of_mem_A`. Hence
\[
v_2(n)\le v_2(k).
\]
In particular, for odd $k$ every $n\in A(k)$ is odd; for every fixed $k\ne0$, infinitude of $A(k)$ is driven by unbounded odd part with only finitely many possible $2$-parts. This is sharp at the excluded boundary $k=0$, where $2^a\in A(0)$ for all $a$. **[PROVED]**

### N2. Odd-exponent cap in terms of $\operatorname{ord}_p(k)$ — **[PROVED]**

Let $p$ be an odd prime, $p^e\parallel n\in A(k)$, $e\ge1$. Baseline gives $p\nmid k$ and $p^e\mid k^{p-1}-1$. Put $d=\operatorname{ord}_p(k)$. By LTE,
\[
v_p(k^{p-1}-1)=v_p(k^d-1)+v_p\!\left(\frac{p-1}{d}\right)
=v_p(k^d-1),
\]
because $0<(p-1)/d<p$. Therefore
\[
e\le E_p^*(k):=v_p\!\left(k^{\operatorname{ord}_p(k)}-1\right)<\infty.
\]

Corollaries:

1. If $p^2\mid n$, then $p^2\mid k^{\operatorname{ord}_p(k)}-1$; equivalently $\operatorname{ord}_{p^2}(k)=\operatorname{ord}_p(k)$. **[PROVED]**
2. More generally, for $p^e\mid n$ with $e\ge1$,
   \[
   \operatorname{ord}_{p^e}(k)=\operatorname{ord}_p(k).
   \]
   **[PROVED]**
3. Squared odd prime divisors of elements of $A(k)$ lie in
   \[
   W_k^*=\{p\text{ odd prime}:p^2\mid k^{\operatorname{ord}_p(k)}-1\}.
   \]
   **[PROVED]**
4. Finiteness of $W_k^*$ in general is **[OPEN]**; it is a Wieferich-type problem relative to the order of $k$.

Sharpness examples: $3^2\mid9\in A(17)$ and $v_3(17^2-1)=2$; $7^3\mid343\in A(-19)$ and $v_7((-19)^3-1)=3$. **[PROVED finite checks]**

### N3. Prime-order versus prime-power lifting dichotomy — **[PROVED]**

Define
\[
\Lambda(n)=\operatorname{lcm}_{p\mid m}\operatorname{ord}_p(2),\qquad
U(n)=\frac{\operatorname{ord}_m(2)}{\Lambda(n)},\qquad
X(n)=\frac{\Lambda(n)}{\gcd(\Lambda(n),n)}.
\]
Standard lifting gives $\operatorname{ord}_{p^e}(2)=\operatorname{ord}_p(2)\,p^{t_{p,e}}$ with $0\le t_{p,e}\le e-1$, by induction from $\varphi(p^e)=p^{e-1}(p-1)$. Also $\Lambda(n)\mid\operatorname{ord}_m(2)$. Since
\[
\operatorname{ord}_m(k)=
\frac{\operatorname{ord}_m(2)}{\gcd(\operatorname{ord}_m(2),n)}
\le X(n)U(n),
\]
baseline unboundedness of $\operatorname{ord}_m(k)$ on infinite $A(k)$ implies $X(n)U(n)$ is unbounded. **[PROVED]**

If $v_\ell(U(n))>0$, then $\ell=p$ for some $p\mid m$ with $v_p(n)\ge2$, $t_{p,v_p(n)}\ge1$, and $p\in W_k^*$ by N2. **[PROVED]** Moreover $v_p(U(n))\le t_{p,e}\le E_p^*(k)-1$. **[PROVED]**

Consequently, if $A(k)$ is infinite, then at least one of the following holds:

- **(I)** $\Lambda(n)/\gcd(\Lambda(n),n)$ is unbounded along $A(k)$; or
- **(II)** infinitely many distinct excess lifting primes occur: primes $p\in W_k^*$ with $p^2\mid n$ for some $n\in A(k)$, $t_{p,v_p(n)}\ge1$, and $v_p(\operatorname{ord}_m(2))>v_p(\Lambda(n))$.

**[PROVED — new synthesis]** Indeed, if (I) fails then $X$ is bounded, so $U$ is unbounded; if only finitely many excess primes occurred, N2 would bound every exponent in $U$, hence bound $U$, contradiction. The excluded case $k=-1$ is genuinely different: $3^a\in A(-1)$ has $U(3^a)=3^{a-1}$ unbounded through the single fixed prime $3$. **[PROVED boundary example]**

### N4. Monomial triangularity, level-wise finiteness, and defects — **[PROVED]**

Assume $C\ne0$ and
\[
\operatorname{ord}_m(2)\mid Cm^d.
\]
Order the distinct odd prime factors $p_1<\cdots<p_R$ of $m$, and write $\delta_i=\operatorname{ord}_{p_i}(2)$.

1. **Triangularity.** Every prime divisor $\ell$ of $\delta_i$ satisfies $\ell\mid C$ or $\ell=p_j$ for some $j<i$. Indeed $\ell\mid Cm^d$; if $\ell\nmid C$ then $\ell\mid m$, and $\ell\le\delta_i<p_i$, so $\ell$ is an earlier prime factor. **[PROVED]**
2. **Exponent bounds.** $v_\ell(\delta_i)\le v_\ell(C)+de_j$ if $\ell=p_j$, and $v_\ell(\delta_i)\le v_\ell(C)$ otherwise. **[PROVED]**
3. **Smallest prime.** $\delta_1\mid |C|$, so $p_1\mid2^{|C|}-1$; in particular $p_1$ lies in a finite set depending only on $C$. For $C=\pm1$, the monomial condition is impossible for $m>1$. **[PROVED]**
4. **Level-wise finiteness.** For each fixed $i$, $p_i$ lies in a finite set depending only on $k,C,d,i$. Inductively, $\delta_i\mid |C|\prod_{j<i}p_j^{de_j}$, with $e_j\le E_{p_j}^*(k)$ by N2, so $p_i\mid2^{\delta_i}-1$ has finitely many possibilities at level $i$. **[PROVED]**
5. **Defects.** Locally, $\operatorname{ord}_{p_i}(k)=\delta_i/\gcd(\delta_i,n)$. If $\delta_i\mid n$ — the full-defect case — then $p_i\mid k-1$. Hence at most $\omega(|k-1|)$ indices $i$ in one $n$ can be full-defect; all others must satisfy $\gcd(\delta_i,n)<\delta_i$. **[PROVED]**

The baseline finiteness under $\omega_O\le R$ is recovered from (3)–(4) plus N2. **[PROVED]** Removing $\omega_O\le R$ for fixed $k,C,d$ remains **[OPEN]**.

### N5. Polynomial bridges — mixed status

- If $\operatorname{ord}_m(2)\mid Cn^d$ with $C\ne0$, $m>1$, and $p_1$ is the least odd prime factor of $n$, then
  \[
  \operatorname{ord}_{p_1}(2)\mid |C|\,2^{d v_2(k)},
  \]
  so $p_1$ lies in a finite set depending only on $C,d,k$. The proof uses $\gcd(\operatorname{ord}_{p_1}(2),m)=1$ and N1. **[PROVED]**
- For $k=2$ and $F(X)=X-1$, every prime $n=p$ satisfies $\operatorname{ord}_p(2)\mid F(p)$ with $p$ unbounded; thus a general polynomial smallest-prime bound is **[REFUTED]** without restricting $k$.
- For fixed $k\in K_{\mathrm{remaining}}$, finiteness of
  \[
  \{n\in A(k):\omega_O(n)\le R,\ \operatorname{ord}_m(2)\mid F(n)\}
  \]
  for every nonzero $F\in\mathbb Z[X]$ is **[CONJECTURED]**.
- Finiteness for monomial values $Cn^d$ without the bound $\omega_O\le R$ is **[CONJECTURED]**; N4 proves level-wise finiteness but not a uniform bound on chain length.

### N6. Simultaneous escape sequence — **[PROVED]**

Let $k\in K_{\mathrm{remaining}\,}$ and assume $A(k)$ is infinite. Then there is an injective sequence $n_t\in A(k)$ such that for every $t$:

1. $t<\operatorname{ord}_{m_t}(k)$, where $m_t=\operatorname{oddPart}(n_t)$;
2. $n_t$ has two distinct prime factors $>t$;
3. $X(n_t)U(n_t)>t$, hence $\max(X(n_t),U(n_t))>\sqrt t$;
4. $v_2(n_t)\le v_2(k)$ and $v_p(n_t)\le E_p^*(k)$ for odd $p\mid n_t$.

**[PROVED — synthesis]** For (1), the set $\{n\in A(k):\operatorname{ord}_m(k)>t\}$ must be infinite; applying the baseline two-large-primes theorem to that infinite subset gives (2). Remove previously chosen terms at each step to make the sequence injective.

### N7. Two non-necessities

- Unbounded $\omega_O$ is **not** necessary for infinitude in solved classes: every odd prime lies in $A(2)$, and $2^a p\in A(2^{2^a})$ has $\omega_O=1$. **[PROVED boundary examples]** For $k\in K_{\mathrm{remaining}}$, whether infinitude forces unbounded $\omega_O$ is **[OPEN]**; Phase 4 rules out infinite $\omega_O\le1$ subsets there, but not bounded $\omega_O$ in general.
- Boundedness of the least prime factor on an infinite subset is likewise **[REFUTED]** as a universal necessity by $A(2)$, and **[OPEN]** for $k\in K_{\mathrm{remaining}}\,$.

---

## 3. Clean theorem map

| ID | Claim | Tag |
|---|---|---|
| B1 | Fixed-cofactor finiteness fails for every $k=2^i$ with suitable fixed $M$; explicitly for $k=2^{2^a}$, $M=2^a$, all odd primes $p$ work. | **[PROVED; REFUTED weakening]** |
| B2 | Support/inside finiteness fails at $k=0$ via $2^a$ and at $k=-1$ via $3^a$; $k=1$ exclusion is an artefact of $A$ versus `solutionSet`. | **[PROVED]** |
| B3 | Removing the $\omega_O\le1$ bound breaks the classification ($k=8$); weakening it to $\omega_O\le2$ with same RHS is unresolved. | **[PROVED / OPEN]** |
| B4 | Mersenne size condition is strict but not necessary; equality cases occur both ways. | **[PROVED]** |
| B5 | Pure-order monomial condition $\operatorname{ord}_m(2)\mid2m$ holds with unbounded $\omega_O$ on Mersenne chains, but those chains do not lie in fixed $A(k)$, $k\ne1$. | **[PROVED abstract; OPEN for $A(k)$]** |
| N1 | $v_2(n)\le v_2(k)$ for $n\in A(k)$, $k\ne0$. | **[PROVED]** |
| N2 | $v_p(n)\le v_p(k^{\operatorname{ord}_p(k)}-1)$; hence $\operatorname{ord}_{p^e}(k)=\operatorname{ord}_p(k)$ for $p^e\mid n$. | **[PROVED]** |
| N3 | Infinite $A(k)$ forces either unbounded $\Lambda(n)/\gcd(\Lambda(n),n)$ or infinitely many excess lifting primes in $W_k^*$. | **[PROVED]** |
| N4 | Monomial condition implies triangular prime support, level-wise finiteness of $p_i$, and at most $\omega(|k-1|)$ full-defect indices per $n$. | **[PROVED]** |
| N5 | Monomial-in-$n$ polynomial condition bounds the least prime factor; general polynomial finiteness remains conjectural. | **[PROVED part / CONJECTURED part]** |
| N6 | Infinite $A(k)$ yields a sequence simultaneously having large $\operatorname{ord}_m(k)$, two prime factors $>t$, and large $X(n)U(n)$. | **[PROVED]** |
| O1 | Classification of infinite $A(k)\cap\{\omega_O\le2\}$ for $k\in K_{\mathrm{remaining}}$. | **[OPEN]** |
| O2 | Finiteness of $W_k^*$. | **[OPEN]** |
| O3 | Which of seeded noncoprime adjoin, multi-pair, or analytic anchored routes holds for each $k\in K_{\mathrm{remaining}}$. | **[OPEN]** |

---

## 4. Lean 4 statements

The following are proposed statement signatures, identified with the baseline $A$ by `Aset`; proof bodies are omitted and formalisation is **[OPEN]**.

```lean
def Aset (k : ℤ) : Set ℕ := {n | (n : ℤ) ∣ (2 : ℤ)^n - k}

noncomputable def Lam (n : ℕ) : ℕ :=
  n.oddPart.primeFactors.lcm fun p => orderOf (2 : ZMod p)

theorem prime_mem_Aset_two {p : ℕ} [Fact p.Prime] :
    p ∈ Aset 2

theorem three_pow_mem_Aset_neg_one (a : ℕ) :
    3^a ∈ Aset (-1)

theorem two_pow_mul_prime_mem_Aset_two_pow_two_pow
    {a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2^a * p ∈ Aset ((2 : ℤ)^(2^a))

theorem not_seven_dvd_of_mem_Aset_three {n : ℕ}
    (hn : n ∈ Aset 3) : ¬ (7 ∣ n)

-- N1: two-adic cap
theorem factorization_two_le_of_mem_Aset
    {k : ℤ} (hk : k ≠ 0) {n : ℕ} (hn : n ∈ Aset k) :
    n.factorization 2 ≤ k.natAbs.factorization 2

-- N2: odd-exponent cap via ord_p(k)
theorem exponent_le_factorization_orderOf
    {k : ℤ} (hk : k ∉ {-1, 0, 1}) {p e n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : n ∈ Aset k) (he : 0 < e) (hpe : p^e ∣ n) :
    e ≤ (k^(orderOf (k : ZMod p)) - 1).natAbs.factorization p

theorem orderOf_k_zmod_prime_pow_eq_of_mem_Aset
    {k : ℤ} (hk : k ∉ {-1, 0, 1}) {p e n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : n ∈ Aset k) (he : 0 < e) (hpe : p^e ∣ n) :
    orderOf (k : ZMod (p^e)) = orderOf (k : ZMod p)

-- N3: dichotomy, contrapositive finite-criterion form
theorem finite_Aset_of_bounded_Lam_and_lift
    {k : ℤ} (hk : k ∉ {-1, 0, 1}) {C U : ℕ}
    (hΛ : ∀ n ∈ Aset k, Lam n / Nat.gcd (Lam n) n ≤ C)
    (hU : ∀ n ∈ Aset k, orderOf (2 : ZMod n.oddPart) / Lam n ≤ U) :
    (Aset k).Finite

theorem infinite_imp_unbounded_Lam_or_infinite_excess
    {k : ℤ} (hk : k ∉ {-1, 0, 1}) (hinf : (Aset k).Infinite) :
    (∀ B : ℕ, ∃ n ∈ Aset k, B < Lam n / Nat.gcd (Lam n) n) ∨
    {p : ℕ | ∃ n ∈ Aset k, p^2 ∣ n ∧
      Nat.factorization (Lam n) p <
      Nat.factorization (orderOf (2 : ZMod n.oddPart)) p}.Infinite

-- N4: triangularity and defects
theorem monomial_prime_divisor_orderOf_two
    {C d n p q : ℕ} (hC : C ≠ 0)
    (hp : p ∈ n.oddPart.primeFactors)
    (hord : orderOf (2 : ZMod n.oddPart) ∣ C * n.oddPart^d)
    (hq : q.Prime) (hqdvd : q ∣ orderOf (2 : ZMod p)) :
    q ∣ C ∨ (q ∈ n.oddPart.primeFactors ∧ q < p)

theorem monomial_minFac_dvd
    {C d n : ℕ} (hC : C ≠ 0) (hm : n.oddPart ≠ 1)
    (hord : orderOf (2 : ZMod n.oddPart) ∣ C * n.oddPart^d) :
    n.oddPart.minFac ∣ 2^C - 1

theorem mem_Aset_prime_dvd_sub_one_of_orderOf_dvd
    {k : ℤ} {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hn : n ∈ Aset k) (hord : orderOf (2 : ZMod p) ∣ n) :
    (p : ℤ) ∣ k - 1

-- N6: simultaneous escape sequence
theorem exists_simultaneous_escape_seq
    {k : ℤ} (hk : k ∉ {-1, 0, 1})
    (hk2 : ∀ i : ℕ, 1 ≤ i → k ≠ (2 : ℤ)^i)
    (hinf : (Aset k).Infinite) :
    ∃ seq : ℕ → ℕ, Function.Injective seq ∧
      ∀ t : ℕ, seq t ∈ Aset k ∧
        t < orderOf (k : ZMod (seq t).oddPart) ∧
        ∃ p q : ℕ, p ≠ q ∧ t < p ∧ t < q ∧ p ∣ seq t ∧ q ∣ seq t
```

No Lean proof is claimed checked in this cycle; the mathematical statements above are tagged in the map as **[PROVED]** synthesis from the verified Phase 4 baseline, **[CONJECTURED]**, **[REFUTED]**, or **[OPEN]** as indicated.
