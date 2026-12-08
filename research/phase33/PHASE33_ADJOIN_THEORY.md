# Phase 33 (S2) — Adjoinability Theory Audit: When Does an Adjoinable Prime Provably Exist?

**Agent:** S2 (Adjoinability Theory Auditor), Phase 33, Erdős Problem 479
**Deliverable:** this report only (no Lean edits). Computations:
`research/phase33/computational/phase33_adjoin_theory.py` (+ `.json`),
standard library only.
**Companion:** S1 chain hunt `PHASE33_CHAINS.md`; Lean iteration skeleton
`ProofGen/Erdos479/Phase33Adjoin.lean` (`AdjoinableHyp`,
`AdjoinableAboveHyp`, infinitude implications — **not edited here**).

**Outcome.** The single-prime adjoinability condition has an *exact* order
reformulation (§1), so non-adjoinability at $n\in A(k)$ splits into exactly
two obstruction classes: support-closed (no new prime at all) and
order-blocked (new primes exist, all fail $D_n\mid p-1$). The global
hypothesis $\forall n\in A(k)$ is **false** for every primary case audited
($36,6,-3,27$ included) by explicit small dead witnesses. Eventual
adjoinability above a bound is **provable by Bang–Zsigmondy exactly for the
classes $k=-2^m$ ($m\ge0$) and $k=2^m$ ($m\ge2$)** (§3), with $k=2$ reducing
to a single-prime self-primitive subcase (a composite-only chain does work).
For general $k\notin\{0,\pm1,\pm2^m\}$ — in particular $36,6,-3,27$ — eventual
adjoinability is open and, conditional on $A(k)$ being infinite, **heuristically
false**: $D_n$ is typically polynomially large in $n$ for elements of $A(k)$,
so the expected number of qualifying prime divisors
$\omega(2^n-k)/\varphi(D_n)$ tends to $0$, and dead elements are expected
arbitrarily far out. The clean usable Lean shape is S1's
`AdjoinableAboveHyp` (paired with a seed $\ge B$), but its $k=27$ corollary
with $B=5$ has a **false premise** and must be repaired (§4.2). A strictly
weaker, more honest target is a reachable-chain hypothesis (§4.3); even that
is heuristic-doubtful for general $k$ and is *not* implied by anything known.

Tags: **[PROVED]** = complete mathematical proof (Lean name given where it
exists); **[COMPUTED]** = finite verified computation; **[HEURISTIC]** =
probabilistic model, not a proof; **[OPEN]** = no proof either way.

---

## 0. Notation and the exact reformulation

$A(k)=\{n\ge1 : n\mid 2^n-k\}$, $k\in\mathbb Z$. Write
$n=2^{a}m$ with $m=\texttt{oddPart}(n)$ odd, and

$$D_n \;:=\; \operatorname{orderOf}\bigl(k \bmod m\bigr)\in\mathbb N
\qquad(\text{with }D_n=1\text{ if }m=1).$$

`adjoin_prime_of_dvd` (`PrimeAdjoining.lean:44`): if $n\in A(k)$, $p$ prime,
$p\nmid n$, $(p:\mathbb Z)\mid 2^n-k$ and $k^p\equiv k\pmod n$, then $np\in A(k)$.

**Theorem 0.1 [PROVED].** Let $n\in A(k)$, $p$ prime, $p\nmid n$,
$p\mid 2^n-k$. Then
$$k^p\equiv k\pmod n \iff D_n\mid p-1.$$
Hence $n$ admits an adjoinable prime iff there exists a prime divisor
$p$ of $2^n-k$ with $p\nmid n$ and $D_n\mid p-1$.

This is `pow_modEq_self_mem_A_iff_orderOf` (`MultiPrimeExtensions.lean:266`,
for any $Q\ge1$: $k^Q\equiv k\pmod n \iff D_n\mid Q-1$), specialised to
$Q=p$. §1 proves the underlying prime-power formula from scratch and shows
where $p\mid 2^n-k$ and $p\nmid n$ are *not* needed (they are not part of the
congruence criterion). Edge cases $2^n-k\in\{0,\pm1\}$ are in §1.5; apart from
them Theorem 0.1 is the whole story, and §2's dichotomy is exhaustive.

---

## 1. The condition $k^p\equiv k\pmod n$: CRT and orders

### 1.1 General prime-power formula (no assumption on $n$)

**Theorem 1.1 [PROVED].** Let $p\ge2$ be prime, $n\ge1$, $k\in\mathbb Z$.
Then $k^p\equiv k\pmod n$ iff for every prime power $\ell^e\Vert n$:

- if $\ell\nmid k$: $\operatorname{ord}_{\ell^e}(k)\mid p-1$;
- if $\ell\mid k$ and $k\ne0$: $e\le v_\ell(k)$ (independent of $p$);
- if $k=0$: no condition ($0^p\equiv0$ always).

*Proof.* By CRT, $\mathbb Z/n\cong\prod \mathbb Z/\ell^e$, so check modulo
each $\ell^e$. If $\ell\nmid k$, $k$ is a unit mod $\ell^e$; cancel $k$:
$k^p\equiv k \iff k^{p-1}\equiv1 \iff \operatorname{ord}_{\ell^e}(k)\mid p-1$.
If $\ell\mid k$, $k\ne0$: $k^p-k=k\,(k^{p-1}-1)$ and $k^{p-1}-1\equiv-1\pmod\ell$
is an $\ell$-unit (here $p-1\ge1$), so $v_\ell(k^p-k)=v_\ell(k)$ exactly;
modulo $\ell^e$ this is $0$ iff $e\le v_\ell(k)$. ∎ **[COMPUTED]** brute-force
check: all $(k,n,p)$ with $k\in[-12,12]$, $n\le80$, primes $p\le97$
(50,000 triples): **0 mismatches** (`crt_prime_power_brute` in the JSON).

*Corollaries.*
(a) If $\gcd(k,n)=1$: $k^p\equiv k\pmod n \iff \operatorname{ord}_n(k)\mid p-1$,
since $\operatorname{ord}_n(k)=\operatorname{lcm}_\ell\operatorname{ord}_{\ell^e}(k)$
for a unit. (b) The implication $\operatorname{ord}_n(k)\mid p-1\Rightarrow
k^p\equiv k$ needs **no** coprimality hypothesis: it says
$k^{p-1}\equiv1$ in $\mathbb Z/n$, i.e. `pow_modEq_self_of_orderOf_dvd`
(`PrimeAdjoining.lean:74`); if $n>1$ this equality already forces $k$ to be a
unit mod $n$. The converse in the monoid $\mathbb Z/n$ fails without
coprimality — exactly the $\ell\mid k$ clauses above. (c) The task's hint
"if $\ell\mid k$ then $v_\ell(n)\le v_\ell(k)$" is precisely clause 2: such a
prime power can *never* be rescued by the choice of $p$; it is either
automatically satisfied for all $p$ or for none.

### 1.2 Specialisation to $n\in A(k)$: the $\ell\mid k$ case is automatic

**Theorem 1.2 [PROVED].** Let $n\in A(k)$. Then Theorem 1.1 collapses to the
single condition $D_n\mid p-1$ on the odd part:

1. *Odd $\ell\mid n\Rightarrow\ell\nmid k$.* (`not_dvd_of_mem_A_of_odd_prime_dvd_k`,
   `LocalObstructions.lean:57`: if odd $\ell\mid k$ and $\ell\mid n\mid2^n-k$
   then $\ell\mid2^n$, impossible.) Hence $\gcd(k,\operatorname{oddPart}n)=1$
   (`coprime_k_oddPart_of_mem_A`, `MultiPrimeExtensions.lean:243`), $k$ is a
   unit mod $\operatorname{oddPart}n$, and modulo each odd prime power the
   condition is $\operatorname{ord}_{\ell^e}(k)\mid p-1$.
2. *The 2-part is automatic for every exponent $Q\ge1$.* Modulo
   $2^{v_2(n)}$: $2^{v_2(n)}\mid k$ (`two_pow_dvd_k_of_mem_A`,
   `LocalObstructions.lean:43`; note the proof needs $2^{v_2(n)}\mid2^n$, via
   $v_2(n)\le n$). Writing $k^Q-k=k(k^{Q-1}-1)$ gives divisibility by
   $2^{v_2(n)}$ for free. In Theorem 1.1 language: the only prime that can
   divide both $k$ and $n$ is $\ell=2$, and there
   $e=v_2(n)\le v_2(k)$ is *forced by* $n\in A(k)$ — so clause 2 is satisfied
   a priori, for every $k\ne0$. ($k=0$: $\operatorname{oddPart}n=1$.)

Combining via CRT (the two parts are coprime) gives Theorem 0.1. ∎

So for $n\in A(k)$ the prompt's per-prime-power sufficient condition
"$\operatorname{ord}_{\ell^e}(k)\mid p-1$ for all $\ell^e\Vert n$,
$\ell\nmid k$" is in fact **necessary and sufficient on the odd part, and
vacuous on the 2-part**.

### 1.3 Three formulas for $D_n$

For $n\in A(k)$, $m=\operatorname{oddPart}n$:

$$D_n=\operatorname{ord}_m(k)
 =\frac{\operatorname{ord}_m(2)}{\gcd(\operatorname{ord}_m(2),\,n)}
 =\operatorname{lcm}_{\ell\ \mathrm{odd},\ \ell\mid n}\operatorname{ord}_{\ell}(k)
 =\texttt{outsideOrderIndex}\ n .$$

- Middle: $k\equiv2^n\pmod m$ (since $m\mid n\mid2^n-k$), so
  $\operatorname{ord}_m(k)=\operatorname{ord}_m(2^n)$
  (`orderOf_k_eq_orderOf_two_div_gcd_of_mem_A`, `SubclassClassification.lean:38`).
  In particular $D_n\mid\operatorname{ord}_m(2)$.
- Right-lcm: CRT for units mod $m$, plus the **prime-power collapse**
  $\operatorname{ord}_{\ell^e}(k)=\operatorname{ord}_\ell(k)$ for odd
  $\ell^e\mid n\in A(k)$
  (`orderOf_k_prime_pow_eq_of_mem_A`, `OrderLiftingAndShift.lean:40`; the
  mechanism is $\ell^e\mid k^{\operatorname{ord}_\ell(k)}-1$,
  `odd_prime_pow_dvd_k_pow_orderOf_sub_one`). Higher powers of $\ell$ in $n$
  therefore do **not** enlarge $D_n$ beyond $\operatorname{ord}_\ell(k)\mid\ell-1$.
- Rightmost: `orderOf_k_mod_oddPart_eq_outsideOrderIndex`
  (`Phase6LiftingDichotomy.lean:168`). Notation $X(n)$ in older notes is $D_n$.

Also $D_n\le\varphi(m)$ and, for $k\notin\{-1,0,1\}$,
$n\le|k|\,(|k|^{D_n}+1)$ (`mem_A_le_abs_mul_pow_outsideOrderIndex`,
`Phase10StructuralAndObstructions.lean:163`), i.e.

$$D_n\ \ge\ \log_{|k|} n-O(1)\qquad(n\in A(k)),$$

and $D_n$ is unbounded on every infinite subset of $A(k)$
(`unbounded_orderOf_k_mod_oddPart_of_infinite`). Typical $D_n$ is far above
the logarithmic floor — see the witness table in §2.3 — which drives the
heuristics of §4.5.

### 1.4 Relation to the nested-order criterion: exact $\supsetneq$ nested

`nested_order_adjoin_mem_A` (`Phase15NestedTower.lean:34`) adjoins a prime
$r\nmid2n$ with $r\mid2^n-k$ under
$\operatorname{ord}_m(2)\mid\operatorname{ord}_r(2)$.
Since $\operatorname{ord}_r(2)\mid r-1$ (Fermat, $r$ odd), nesting gives
$\operatorname{ord}_m(2)\mid r-1$, hence $D_n\mid\operatorname{ord}_m(2)\mid r-1$,
so Theorem 0.1 applies. **Nested is sufficient but strictly stronger than
exact**, for two independent reasons:

- **(gcd excision)** Exact needs only
  $D_n=\operatorname{ord}_m(2)/\gcd(\operatorname{ord}_m(2),n)$, not
  $\operatorname{ord}_m(2)$ itself.
- **(order vs $r-1$)** Exact needs $D_n\mid r-1$, not
  $D_n\mid\operatorname{ord}_r(2)$; $\operatorname{ord}_r(2)$ can be a proper
  divisor of $r-1$.

It also excludes $r=2$ (hypothesis $r\nmid2n$), which exact adjoinment allows
when $n$ is odd and $D_n=1$.

**[COMPUTED]** exact-but-not-nested examples found in the census (§5),
each with $D_n\mid p-1$ but $\operatorname{ord}_m(2)\nmid\operatorname{ord}_p(2)$:

| $k$ | $n$ | $D_n$ | $\operatorname{ord}_m(2)$ | adjoin prime $p$ | $\operatorname{ord}_p(2)$ |
|---|---|---|---|---|---|
| 36 | 17 | 8 | 8 | 41 | 20 ($8\nmid20$, $8\mid40$) |
| 2 | 11 | 10 | 10 | 31 | 5 ($10\nmid5$, $10\mid30$) |
| 2 | 19 | 18 | 18 | 73 | 9 |
| 8 | 9 | 2 | 6 | 7 | 3 ($6\nmid3$; gcd excision $6/\gcd(6,9)=2$) |
| 10 | 18 | 1 | 6 | 14563 | 1618 ($D_n=1$ excision) |

**[COMPUTED]** across the whole census the equivalence in Theorem 0.1 was
checked prime-by-prime against direct `pow(k,p,n)`: **0 mismatches**.

### 1.5 Edge cases

- **$n=1$:** $D_1=1$ (mod 1), criterion vacuous. Adjoinable iff $2-k$ has a
  prime divisor iff $|2-k|>1$ iff $k\notin\{1,3\}$. (For $k=3$, $A(3)\ni1$ is
  dead at $n=1$ via $|2^1-3|=1$; other seeds must be used.)
- **$2^n-k=0$:** forces $k=2^n$ ($n$ is pure). Every prime divides $0$, so
  adjoinable iff some prime $p\nmid n$ has $D_n\mid p-1$ — always yes
  (Dirichlet: infinitely many primes $\equiv1\pmod{D_n}$; e.g. $k=8,n=3$,
  $D_3=2$, $p=5$ gives $15\in A(8)$). **[COMPUTED]** census marks these
  `zero_value`.
- **$|2^n-k|=1$, $n>1$:** impossible for $n\in A(k)$ (a nonzero multiple of
  $n$ has absolute value $\ge n>1$).
- **$k=0$:** $A(0)=\{2^a\}$, $D_n=1$, $2^n-k=2^n$: adjoinable iff $2\nmid n$
  iff $n=1$. Every $n\ge2$ is support-closed dead (§2).

---

## 2. Existence obstructions: exactly two classes

For $n\in A(k)$ with $2^n-k\notin\{0,\pm1\}$, Theorem 0.1 gives an exhaustive
split of non-adjoinability:

- **(S) support-closed:** every prime divisor of $2^n-k$ already divides $n$.
  No new prime exists at all; the order condition is moot.
- **(O) order-blocked:** some prime divisor $p\nmid n$ exists, but
  $D_n\nmid p-1$ for every such $p$ (equivalently $k^p\not\equiv k\pmod n$ for
  all of them; by §1.2, for each such $p$ some odd $\ell\mid n$ has
  $\operatorname{ord}_\ell(k)\nmid p-1$).

### 2.1 (S) support-closed: the equation $2^n-k=\pm\prod_{\ell\mid n}\ell^{f_\ell}$

Here $f_\ell=v_\ell(2^n-k)\ge v_\ell(n)$ for odd $\ell\mid n$, and
$2^{v_2(n)}\mid k$ handles $\ell=2$.

**Examples [COMPUTED, complete factorisations]:**
$(k,n)=(27,5)$: $2^5-27=5$ (only prime $5\mid n$ — the seed in the task);
$(36,2)$: $-32$; $(6,2)$: $-2$; $(10,6)$: $54=2\cdot3^3$;
$(-8,6)$: $72=2^3\cdot3^2$; $(2,2)$: $2$; $(0,2^a)$: $2^n$ (whole class);
$(-1,3)$: $9=3^2$.

**What can be proved about (S)?**

- *Fixed support:* for **fixed** finite support $S$ and fixed $k$, the
  equation $2^n-\prod_{\ell\in S}\ell^{f_\ell}=k$ is an $S$-unit equation
  $X-Y=k$ and has only finitely many solutions (Mahler; standard, not in
  Lean). But in (S) the support is $\operatorname{supp}(n)$, which *grows
  with* $n$ — the fixed-$S$ theorem does not apply directly.
- *LTE analysis (why no elementary size bound):* fix odd $\ell\mid n$.
  Let $d=\operatorname{ord}_\ell(2)$ and $2^t\equiv k\pmod\ell$,
  $0\le t<d$ (so $\ell\mid2^n-k\iff n\equiv t\pmod d$). For $n>t$,
  $2^n-k=(2^n-2^t)+(2^t-k)$. LTE gives
  $v_\ell(2^n-2^t)=v_\ell(2^d-1)+v_\ell((n-t)/d)$ — a *logarithmic* term.
  The second summand is a fixed nonzero integer $2^t-k$ (unless $k=2^t$,
  the §3 classes), of valuation $c_{\ell,k,t}$. Unless the two valuations
  *coincide*, $f_\ell=\min(\cdot,c_{\ell,k,t})$ is bounded by
  $O(\log n)$. The coincidence case is precisely a higher Wieferich-type
  congruence $2^n\equiv k$ modulo a higher power of $\ell$ — $\ell$-adic
  approximation of the discrete logarithm — and cannot be bounded by LTE
  alone. In particular excess valuation $f_\ell-v_\ell(n)>0$ forces
  $k\in\langle2\rangle$ modulo $\ell^{v_\ell(n)+1}$, a condition that
  becomes *more* restrictive, not less, as $\ell$ grows.
- *Heuristic:* (S) says the $\approx2^n$-sized integer $2^n-k$ is
  $n$-smooth with primes restricted to the $\omega(n)$ primes dividing $n$.
  Dickman: $n$-smooth values up to $2^n$ have density
  $\rho(u)$, $u=n\log2/\log n\to\infty$ — superpolynomially small. Expected
  number of (S)-dead $n$ for fixed $k$: **finite** [HEURISTIC]. This is the
  *rare* obstruction; (O) below is the generic one. Ruling (S) out for all
  large $n$ unconditionally is a smooth-values-of-exponentials problem and
  is **[OPEN]** in general (solved only in the §3 classes via Bang).

### 2.2 (O) order-blocked: the $p$-side characterisation

Let $p\mid2^n-k$ be odd, $p\nmid n$. Then $p\nmid k$ automatically
($p\mid k$ and $p\mid2^n-k$ give $p\mid2^n$), $2^n\equiv k\pmod p$ in
$\mathbb F_p^\times$, and with $e_p=\operatorname{ord}_p(2)$:
$\operatorname{ord}_p(k)=e_p/\gcd(e_p,n)$; in particular
$\operatorname{ord}_p(k)\mid e_p\mid p-1$ *always*. Necessarily
$k\in\langle2\rangle\le\mathbb F_p^\times$ (equivalently
$\operatorname{ord}_p(k)\mid e_p$), and $n\equiv t_p\pmod{e_p}$ for the
discrete log $t_p$ of $k$ base $2$ mod $p$. **None of this involves $D_n$**:
qualifying is the independent condition $p\equiv1\pmod{D_n}$, i.e.
$p\equiv1\pmod{\operatorname{ord}_\ell(k)}$ for *every* odd $\ell\mid n$.
Two immediate consequences:

- If $D_n>1$ and $p\le D_n$, then $p$ automatically fails ($0<p-1<D_n$).
  Small prime divisors — the bulk of any bounded search — are blocked for
  free once $D_n$ is large. This is exactly S1's finding (§2.4).
- *Cyclotomic sufficient mechanism:* if $p\mid\Phi_{D_n}(k)$ (integer
  cyclotomic value) and $p\nmid D_n$, then $\operatorname{ord}_p(k)=D_n$,
  hence $D_n\mid p-1$ (standard prime-divisor-of-$\Phi_D(a)$ theorem;
  cf. the Bang proof machinery in `NegTwoPow.lean`). So a common prime
  divisor of $\gcd(2^n-k,\,\Phi_{D_n}(k))$ outside $nD_n$ would qualify —
  likewise $p\mid\Phi_{\operatorname{ord}_m(2)}(2)$ gives the nested
  criterion. **No theorem guarantees such a common divisor for general
  $k$**; heuristically the two integers behave like random integers of
  size $2^n$ and $|k|^{\varphi(D_n)}$, coprime with probability
  $\approx6/\pi^2$ before even excluding primes dividing $nD_n$.

**Examples [COMPUTED, complete factorisations]:**
$(-3,5)$: $2^5+3=35=5\cdot7$, $D_5=4\nmid6$ — new prime $7$ blocked;
$(2,13)$: $2^{13}-2=8190=2\cdot3^2\cdot5\cdot7\cdot13$, $D_{13}=12$,
new primes $2,3,5,7$ have $p-1\in\{1,2,4,6\}$, none divisible by $12$;
$(2,5)$: $30$, $D_5=4$; $(2,7)$: $126$, $D_7=3$; $(-8,5)$: $40$,
$D_5=4$, new prime $2$ only.

### 2.3 How large is $D_n$ at certified witnesses? (the practical obstruction)

**[COMPUTED]** ($D_n$, $\varphi(D_n)$ by `order_mod_unit` in the script;
membership re-verified by `pow(2,n,n)==k%n`):

| $k$ | $n$ | $D_n$ | $\varphi(D_n)$ | $D_n/n$ |
|---|---|---|---|---|
| 36 | 1738 | 195 | 96 | 0.11 |
| 36 | 21338 | 2599 | 2464 | 0.12 |
| 6 | 10669 | 5198 | 2464 | 0.49 |
| 6 | 6611474 | 39165 | 17856 | 0.006 |
| −3 | 917 | 390 | 96 | 0.43 |
| −3 | 3223 | 1460 | 576 | 0.45 |
| −3 | 62911 | 30836 | 14208 | 0.49 |
| −3 | 326329 | 22910 | 8736 | 0.07 |
| −3 | 395819 | 195900 | 52160 | 0.49 |
| 27 | 174934013 | 7287800 | 2689920 | 0.04 |

A qualifying prime must satisfy $p\equiv1\pmod{D_n}$ (in particular
$p>D_n$, and for the last row $p\ge7287801$ with $p-1$ a multiple of
$7287800$). A random prime satisfies this with probability
$1/\varphi(D_n)$; $2^n-k$ has $\approx\log n$ distinct prime factors
heuristically, so the expected number of qualifying prime divisors is
$\approx\omega(2^n-k)/\varphi(D_n)$ — for the last row
$\sim19/2689920\approx7\times10^{-6}$. These seeds are therefore
*almost certainly* (O)-dead, though this is not a proof (§2.4 caveat).

### 2.4 Bounded searches vs proved dead — read S1 correctly

S1 (`PHASE33_CHAINS.md`) scanned all primes $p\le10^7$ at 12 certified seeds
($36$: 1738, 21338; $6$: 10669, 6611474; $-3$: 5, 917, 3223, 62911, 326329,
395819; $27$: 5, 174934013): **no admissible prime $\le10^7$ at any seed**;
of 49 prime divisors $\le10^7$ found, 25 divide $n$ and **all 24 genuinely
new ones fail $k^p\equiv k$**. Two of those seeds are *proved* dead outright
by complete small factorisation: $(27,5)$ support-closed and $(-3,5)$
order-blocked. For the large seeds the correct statement is
"no qualifying prime $\le10^7$" — a prime $>10^7$ with
$p\equiv1\pmod{D_n}$ dividing $2^n-k$ is not excluded (for $(27,174934013)$
essentially all prime factors are $>10^7$). Our $D_n$ table explains *why*
the bounded search had to fail: qualifying primes are $\equiv1\pmod{D_n}$
with $D_n$ up to $7.3\times10^6$, and the small new prime divisors that
$2^n-k$ does have ($13,19,126859$ at $(36,1738)$; $677$ at
$(27,174934013)$; …) fail $D_n\mid p-1$ by size or residue.

---

## 3. Zsigmondy-type existence: the $\pm2^m$ classes, and only those

`exists_prime_orderOf_two_eq` (`NegTwoPow.lean:76`, already in Lean):
for $N\ge2$, $N\ne6$, some prime $q$ has $\operatorname{ord}_q(2)=N$
(Bang). Such a $q$ satisfies $N\mid q-1$, $q\mid2^N-1$, $q\ge N+1$.
The question is always whether $q\mid2^n-k$ *and* $D_n\mid q-1$ *and*
$q\nmid n$. For general $k$ the answer is no mechanism (§3.5); for
$k=\pm2^m$ the factorisation $2^n\mp2^m=2^m(2^{n-m}\mp1)$ plus a local
order computation makes all three hold.

**Key local computation [PROVED].** Let $n\in A(k)$, $\ell$ odd prime
dividing $n$, $d_\ell=\operatorname{ord}_\ell(2)$. Since
$k\equiv2^n\pmod\ell$, $\operatorname{ord}_\ell(k)\mid d_\ell$.
If $k=2^m$: $2^n\equiv2^m\pmod\ell$ gives $d_\ell\mid n-m$ (for $n>m$).
If $k=-2^m$: $2^n\equiv-2^m\pmod\ell$, squaring gives
$d_\ell\mid2(n-m)$ (for $n>m$). With the collapse
($D_n=\operatorname{lcm}_\ell\operatorname{ord}_\ell(k)$, §1.3):
$D_n\mid n-m$ resp. $D_n\mid2(n-m)$. ⟹ *This* is the non-automatic link:
$D_n$ divides the Bang exponent.

### 3.1 $k=-2^m$ ($m\ge0$): eventual adjoinability **provable**

**Theorem 3.1 [PROVED].** For $k=-2^m$, every $n\in A(k)$ with
$n\ge2m+4$ is adjoinable. I.e. `AdjoinableAboveHyp` holds with $B=2m+4$.

*Proof.* Put $d=n-m\;(>0)$, $N=2d\ge2m+8\ge8$, so $N\ne6$; Bang gives prime
$q$ with $\operatorname{ord}_q(2)=2d$. Then $2^d\equiv-1\pmod q$ (the
unique order-2 element), so $q\mid2^d+1\mid2^n+2^m=2^n-k$.
$D_n\mid2d\mid q-1$ (§3 preamble). $q\ge2d+1=2n-2m+1>n$ (as $n>2m-1$), so
$q\nmid n$. ∎ (Includes $k=-1$, $B=4$: dead only at $n=3$; there
$D_n\in\{1,2\}$ directly.)

### 3.2 $k=2^m$, $m\ge2$: eventual adjoinability **provable**

**Theorem 3.2 [PROVED].** For $k=2^m$, $m\ge2$, every $n\in A(k)$ with
$n\ge2m+7$ is adjoinable. I.e. `AdjoinableAboveHyp` holds with $B=2m+7$.

*Proof.* $d=n-m\ge m+7\ge9$, so $d\notin\{1,6\}$; Bang gives $q$ with
$\operatorname{ord}_q(2)=d$, hence $q\mid2^d-1\mid2^n-2^m$ and
$D_n\mid d\mid q-1$. Also $q\ge d+1=n-m+1>n/2$ (as $n>2m-2$); if $q\mid n$
then $q=n$, so $d\mid q-1=n-1=d+m-1$, i.e. $d\mid m-1$, forcing $d\le m-1$
($m\ge2$) — contradiction. ∎

**[COMPUTED]** census (§5): no dead $n$ in the ranges of Theorems 3.1–3.2
for $k\in\{-8,-2,-1,4,8\}$ up to $n\le150$ (`zsigmondy_unexpected_dead=[]`),
and small dead cases are exactly where the proofs need them to be
($k=8$: $n=2,4$ support-closed; $k=-8$: $n=5$ order-blocked, $n=6$
support-closed — all $<2m+4$ resp. $<2m+7$).

*Global* form for $\pm2^m$ is then a **finite check per fixed $m$**
($n<B$), with varying answers: $k=4$ and $k=-2$ pass
([COMPUTED] $A(4)\cap[1,11)=\{1,2,4,6,10\}$, all adjoinable — $n=2$ is the
zero-value case $2^2-4=0$, $p=3$ works; $A(-2)\cap[1,6)=\{1,2\}$), while
$k=8$ ($n=2,4$), $k=-8$ ($n=5,6$), $k=-1$ ($n=3$) fail globally. No uniform
global verdict exists within the class.

### 3.3 $k=2$ ($m=1$): the self-primitive prime anomaly

The proof of Theorem 3.2 breaks only at "$q\mid n\Rightarrow q=n$":
for $m=1$, $d=n-1$ and $q=n$ *does* satisfy $d\mid q-1$ automatically.
**[COMPUTED]** dead primes for $k=2$: $n=2$ (support), $3,5,7,13$
(order-blocked, complete factorisations e.g. $2^{13}-2=2\cdot3^2\cdot5\cdot7\cdot13$
with $D_{13}=12$). Precisely:

- If $n$ is composite (in $A(2)$ these are Poulet-type, first $341$):
  the Bang prime $q$ for $d=n-1$ has $q\ge n$ and $q\nmid n$
  ($q\mid n$ composite forces $q\le n/2$). **[PROVED]** every composite
  $n\in A(2)$ is adjoinable, and since adjoin steps preserve compositeness,
  **a single-prime adjoin chain exists for $k=2$** starting at
  $n_0=341\in A(2)$ [COMPUTED membership]. So the *chain* form (§4.3) holds
  for $k=2$ even though the *above-bound* form is obstructed at primes.
- If $n=\ell$ is prime: $D_\ell=\operatorname{ord}_\ell(2)=:e\mid\ell-1$.
  If $e<\ell-1$, the Bang prime for $d=\ell-1$ ($\ell\ne7$) has order
  $\ell-1\ne e$, so it is $\ne\ell$ and qualifies. If moreover
  $\ell\equiv3\pmod4$, $\ell>7$: with $e'=(\ell-1)/2$ odd, a Bang prime
  $r$ for $e'$ is odd with $e'\mid r-1$, hence $2e'=\ell-1\mid r-1$,
  and $r\ne\ell$ when $e=\ell-1$ (else $r=\ell$ possible only if
  $e=e'$) — in all subcases adjoinable. **[PROVED]**.
  The residual subcase: $\ell\equiv1\pmod4$, $2$ a primitive root mod
  $\ell$, and $\Phi_{\ell-1}(2)$ has **no** primitive prime divisor
  $\ne\ell$ (and no other prime divisor of $2^{\ell-1}-1$ is
  $\equiv1\pmod{\ell-1}$). **[COMPUTED]** $\Phi_{\ell-1}(2)=\ell$ for
  $\ell=3,5,11,13$ ($3,5,11,13$); $\ell=11$ is rescued by $31\mid2^{11}-2$
  ($31\equiv1\pmod{10}$, from $\Phi_5$), while $5,13$ are dead.
  Whether dead $\ell$ are finite / whether `AdjoinableAboveHyp 2 B`
  holds for some $B>13$: **[OPEN]** (heuristically finite exceptions,
  since $\Phi_{\ell-1}(2)$ with no primitive prime $\ne\ell$ forces
  $\Phi_{\ell-1}(2)=\ell^{a}\cdot(\text{exceptional part}\mid\ell-1)$,
  an exponentially unlikely coincidence; a proof would need a
  $\Phi_d(2)$ lower bound plus Fermat-quotient control — Wieferich-type).

So for $k=2$: global **false**; above-bound **open** ($B>13$ necessary);
chain **true** via composite seed $341$.

### 3.4 Negative cases and $k=\pm1$ as sanity checks

$k=-1$ is Theorem 3.1 with $m=0$. $k=1$: $A(1)=\{1\}$, $2^1-1=1$ has no
prime divisor — global false at $n=1$; above-bound vacuously true for
$B\ge2$ but with no seed $\ge B$ (§4.4 vacuity trap). $k=0$: §1.5.

### 3.5 Why general $k$ has no Zsigmondy mechanism

- $2^n-k$ is not a Lucas term for general $k$. A primitive prime divisor
  $q$ of $2^n-1$ (order $n$) divides $2^n-k$ iff $q\mid k-1$; for $k\ne1$
  such $q\le|k-1|$ — only finitely many, and they divide $n$ only
  accidentally. Bang primes for $2^n-1$ are therefore **irrelevant** to
  adjoining at $n$ unless $k\equiv1\pmod q$. (Toy refutation:
  $k=3$, $n$ a multiple of $5$, $q=31$ primitive for $2^5-1$:
  $2^n-3\equiv2^5-3\not\equiv0\pmod{31}$ in general.)
- Perfect powers don't save it: if $k=c^r$ and $r\mid n$, $n=rs$,
  then $2^n-k=(2^s)^r-c^r$ has homogeneous cyclotomic (Lucas-type)
  primitive divisors giving only $r\mid q-1$ — no relation to $D_n$,
  which for $n\in A(k)$ is unconstrained by $r$.
- Nested needs $\operatorname{ord}_m(2)\mid\operatorname{ord}_q(2)$;
  a primitive divisor of $2^N-1$ has $\operatorname{ord}_q(2)=N$, so
  nesting would need $\operatorname{ord}_m(2)\mid N$ with
  $N$ tied to $2^n-k$ — impossible to arrange for general $k$.
  In the $\pm2^m$ classes exactness ($D_n\mid N$) is what works, and
  $D_n\mid N$ came from the *local* congruences mod $\ell\mid n$, not
  from $q$.

---

## 4. Hypothesis shapes: exact formulations and truth verdicts

### 4.1 The two shapes (as in `Phase33Adjoin.lean`) and their $D$-forms

```lean
def AdjoinableHyp (k : ℤ) : Prop :=
  ∀ n ∈ A k, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧
    (p : ℤ) ∣ (2 : ℤ) ^ n - k ∧ k ^ p ≡ k [ZMOD (n : ℤ)]

def AdjoinableAboveHyp (k : ℤ) (B : ℕ) : Prop :=
  ∀ n ∈ A k, B ≤ n → ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧
    (p : ℤ) ∣ (2 : ℤ) ^ n - k ∧ k ^ p ≡ k [ZMOD (n : ℤ)]
```

By Theorem 0.1, for $n\in A(k)$ the last clause is equivalent to
$D_n\mid p-1$; the $D$-form
`∃ p, p.Prime ∧ ¬p∣n ∧ (p:ℤ)∣2^n-k ∧ orderOf (k : ZMod (oddPart n)) ∣ p-1`
is a faithful, often more usable reformulation (one-line proof from
`pow_modEq_self_mem_A_iff_orderOf` in both directions). The implication
"seed $\ge B$ + `AdjoinableAboveHyp k B` $\Rightarrow$
`(solutionSet k).Infinite`" (`solutionSet_infinite_of_adjoinableAboveHyp`)
is correct as formalised; all issues below are about **truth of the
hypotheses**, not the implication.

### 4.2 Audit warning: the $k=27$ corollary in `Phase33Adjoin.lean` is vacuous

`solutionSet_infinite_27_of_adjoinableAboveHyp` assumes
`AdjoinableAboveHyp 27 5` with seed $5$. But $5\in A(27)$, $5\ge5$, and
$2^5-27=5$ has no prime divisor outside $5\mid n$: **`AdjoinableAboveHyp 27 5`
is false** [PROVED, §2]. The stated implication is valid Lean, but its
hypothesis is unsatisfiable — it can never be applied, and the docstring
"eventual form (necessary: …)" needs $B>5$, not $B\ge5$ at the dead seed.
Repair (still conditional, same truth status): instantiate e.g.
`AdjoinableAboveHyp 27 174934013` with seed $174934013\in A(27)$
(`gap_twenty_seven_second_witness`), or drop the $k=27$ corollary and keep
only the generic implication. Note this is a *statement* repair; I have not
edited the Lean file per instructions.

### 4.3 Recommended weaker shape: reachable-chain hypothesis

`AdjoinableAboveHyp` quantifies over **all** large $n\in A(k)$, including
$n$ that no adjoin chain will ever visit. The weakest hypothesis that
prime-adjoining can actually use is existence of one unbounded reachable
chain:

```lean
def AdjoinStep (k : ℤ) (n m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧ (p : ℤ) ∣ (2 : ℤ) ^ n - k ∧
    k ^ p ≡ k [ZMOD (n : ℤ)] ∧ m = n * p

def ChainHyp (k : ℤ) : Prop :=
  ∃ n₀ ∈ A k, ∀ B : ℕ, ∃ n, Relation.ReflTransGen (AdjoinStep k) n₀ n ∧ B ≤ n
```

Then `(solutionSet k).Infinite` follows by induction along steps
(§4.1 machinery; no König lemma needed for this direction).
Logical relations: `AdjoinableHyp` $\Rightarrow$
($\exists B$: `AdjoinableAboveHyp k B` $\wedge$ seed $\ge B$)
$\Rightarrow$ `ChainHyp`. Both implications are strict in general:
above-bound adjoinability can fail at isolated dead $n$ (§2) while a chain
avoiding them exists (witness: $k=2$, §3.3), and a chain can exist with
dead elements elsewhere in $A(k)$ (witness: $k=-1$, dead $n=3$ but chain
from $9$).

**Vacuity trap (applies to any `∃B, AdjoinableAboveHyp k B` formulation):**
if $A(k)$ is finite, the above-bound hypothesis holds vacuously for large
$B$. It is only meaningful paired with a seed $\ge B$ — at which point it
*implies* infinitude. Truth assessment must therefore always be read as
"$\exists B\,(\text{Above}_B\wedge\exists\text{seed}\ge B)$", i.e. as a
statement conditional on there being large elements at all. For
$K_{\text{remaining}}$ this is currently **[OPEN]** either way
(unconditional falsity would require proving infinitude + dead elements).

### 4.4 Verdict table

Dead witnesses below **[COMPUTED]** with complete factorisations unless
stated. "Above" = $\exists B$ with seed $\ge B$ (see trap above).

| class | Global `AdjoinableHyp` | Above-bound (with seed) | Chain (reachable) |
|---|---|---|---|
| $k=36$ | **FALSE** — $n=2$ (S) | $B\le2$ false; $B\ge3$ **[OPEN]**, heuristic false (§4.5) | **[OPEN]**; $1\to17\to697$ exist ($17\cdot41$, $D_{17}=8\mid40$), then unexplored |
| $k=6$ | **FALSE** — $n=2$ (S) | $B\le2$ false; $B\ge3$ **[OPEN]**, heuristic false | **[OPEN]**; chain from $1$ forced $1\to2$ dead (proved) |
| $k=-3$ | **FALSE** — $n=5$ (O) | $B\le5$ false; $B\ge6$ **[OPEN]**, heuristic false | **[OPEN]**; chain from $1$ forced $1\to5$ dead (proved) |
| $k=27$ | **FALSE** — $n=5$ (S) | $B\le5$ false (incl. S1's $B=5$); $B\ge6$ **[OPEN]**, heuristic false | **[OPEN]**; chain from $1$ forced $1\to5$ dead (proved) |
| $k=-2^m$, $m\ge0$ | per-$m$ finite check ($-1$: false at $3$; $-2$: **true** [PROVED-math]; $-8$: false at $5,6$) | **TRUE**, $B=2m+4$ [PROVED, Thm 3.1] | **TRUE** |
| $k=2^m$, $m\ge2$ | per-$m$ finite check ($4$: **true**; $8$: false at $2,4$) | **TRUE**, $B=2m+7$ [PROVED, Thm 3.2] | **TRUE** |
| $k=2$ | **FALSE** — $2$(S), $3,5,7,13$(O) | $B\le13$ false; $B>13$ **[OPEN]** (self-primitive primes, §3.3) | **TRUE** via composite seed $341$ [PROVED] |
| $k=0$ | **FALSE** — all $2^a$, $a\ge1$ (S) | **FALSE for every $B$** [PROVED] | only $1\to2$; false |
| $k=1$ | **FALSE** — $n=1$, $\lvert2^1-1\rvert=1$ | vacuously true $B\ge2$, no seed | false |
| general $k\notin\{0,\pm1,\pm2^m\}$ | **[OPEN]** in general; refuted for $36,6,-3,27,10$ (dead at $2,2,5,5,6$) | **[OPEN]**; heuristic false conditional on infinitude | **[OPEN]**; heuristic doubtful |

Small-$n$ census detail supporting the table ($n\le150$, complete
factorisations except $(2,139)$, which is **[PROVED]** adjoinable by
§3.3's $\ell\equiv3\pmod4$ argument despite the incomplete factorisation):
$36$: adjoinable $\{1,4,17,20\}$, dead $\{2\}$;
$6$: $\{1\}$, dead $\{2\}$;
$-3$: $\{1\}$, dead $\{5\}$;
$27$: $\{1\}$, dead $\{5\}$;
$-1$: $\{1,9,27,81\}$, dead $\{3\}$;
$-2$: $\{1,2,6,66\}$, dead $\varnothing$;
$4$: 25 adjoinable + zero-value $n=2$, dead $\varnothing$;
$8$: 17 adjoinable, dead $\{2,4\}$;
$-8$: 10 adjoinable, dead $\{5,6\}$;
$2$: 29 adjoinable, dead $\{2,3,5,7,13\}$, unknown $\{139\}$;
$10$: adjoinable $\{1,2,18\}$, dead $\{6\}$;
$0$: adjoinable $\{1\}$, dead $\{2,4,8,\dots,128\}$;
$3,1$: dead $\{1\}$ each.

### 4.5 Heuristic assessment for general $k$ (why "above bound" is implausible)

[HEURISTIC] Model the distinct prime divisors of $2^n-k$ ($\approx2^n$) as
random primes conditioned on the forced divisors ($n\mid2^n-k$): expected
$\omega(2^n-k)\approx\log n$ (natural log of $\log 2^n$), each closing
$p\equiv1\pmod{D_n}$ with probability $\approx1/\varphi(D_n)$. Expected
qualifying count $\lambda_n\approx\omega/\varphi(D_n)$.

- Certified witnesses (§2.3) have $D_n/n\in[0.006,0.49]$ — polynomial, not
  logarithmic — so $\lambda_n$ is tiny ($10^{-2}$ down to $10^{-6}$) and
  all 12 S1 seeds are consistent with being dead at step 1.
- If $A(k)$ is infinite (the conjecture for these $k$), $D_n\to\infty$
  along it ([PROVED], §1.3) and typically $\varphi(D_n)$ outgrows
  $\omega\approx\log n$: dead elements are expected arbitrarily far out,
  i.e. `AdjoinableAboveHyp` (with seed) is **false for every $B$**.
- Caveats: prime divisors of $2^n-k$ are not random integers (discrete-log
  conditioning $n\equiv t_p\pmod{e_p}$); $D_n$ could in principle stay
  near its logarithmic floor $D_n\approx\log_{|k|}n$ along a subsequence,
  where $\lambda_n=O(1)$ and adjoinability survives with positive
  probability. Such $D_n$-minimal elements ($n\approx|k|^{D_n}$, extremal
  for the §1.3 bound) are exactly what a chain would need at every step;
  their infinite existence for general $k$ is itself unproved and strong.
  The same applies *a fortiori* to `ChainHyp`: survival needs
  $\prod_t(1-e^{-\lambda_{n_t}})$-type luck with $D_{n_t}\to\infty$
  ([PROVED] along any infinite chain for $k\notin\{-1,0,1\}$), plus control
  of the *next* $D$ via $\operatorname{ord}_p(k)$ at each chosen $p$.
  Verdict: **[HEURISTICALLY FALSE / OPEN]** for general $k$; do not spend
  formalisation effort trying to prove `AdjoinableAboveHyp` for
  $36,6,-3,27$. Note the conditional nature: if some such $A(k)$ were
  finite, above-bound would be vacuously true for large $B$ (§4.3).

### 4.6 Caveat: single-prime dead $\ne$ isolated

All obstructions above are for **single-prime** steps $n\to np$.
Composite steps $n\to nQ$ (`adjoin_coprime_of_dvd`; condition
$D_n\mid Q-1$ and $Q\mid2^{nQ}-k$) can succeed where every single prime
fails — **[PROVED]** in Lean: `bypass_twelve_witness`
(`MultiPrime.lean:163`): $4\in A(12)$ is single-prime dead
($2^4-12=4$) yet $4\cdot(23\cdot1823)\in A(12)$ with no $4p\in A(12)$.
So even a proof that all large $n\in A(k)$ are single-prime dead would
**not** prove $A(k)$ finite, and the older seeded/composite hypotheses
remain plausible where single-prime ones are not.

---

## 5. Computational evidence (this audit)

Script: `research/phase33/computational/phase33_adjoin_theory.py`
→ `phase33_adjoin_theory.json`. Reproduce:
`python research/phase33/computational/phase33_adjoin_theory.py`
(runtime $\approx$2 s recorded; standard library only).

- **CRT brute (§1.1):** 50,000 triples $(k,n,p)$, $k\in[-12,12]$,
  $n\le80$, $p\le97$: general prime-power formula vs direct
  `pow(k,p,n)==k%n`: **0 mismatches**.
- **Membership census:** $|A(k)\cap[1,10^5]|$:
  $36{:}10,\ 6{:}3,\ -3{:}5,\ 27{:}2,\ -1{:}25,\ -2{:}6,\ 2{:}9671,\
  4{:}5256,\ 8{:}3696,\ -8{:}26,\ 3{:}1,\ 10{:}5,\ 0{:}17,\ 1{:}1$.
  (Note how sparse $A(36),A(6),A(-3),A(27)$ are below $10^5$: the certified
  witnesses of §2.3 are essentially all the known elements.)
- **Adjoinability census $n\le150$:** bounded factorisation of $|2^n-k|$
  (trial division $\le2\times10^4$ + Pollard–Brent, MR bases $2..37$;
  deterministic $<3.3\times10^{24}$, flagged above). Classification per
  §2; the per-case equivalence check ($k^p\equiv k\iff D_n\mid p-1$ for
  every new prime divisor) had **0 mismatches**. One incomplete
  factorisation: $(k,n)=(2,139)$, classified `unknown` by the script and
  resolved theoretically in §3.3. Full per-$k$ lists in §4.4 / JSON
  `census_records`.
- **Nested-gap examples:** 5 cases (§1.4 table), all with adjoinable
  primes but no nested prime.
- **Zsigmondy cross-check:** `zsigmondy_unexpected_dead = []` — no dead
  case in the ranges where Theorems 3.1–3.2 predict adjoinability.
- **Witness table:** §2.3 (membership + $D_n$ + $\operatorname{ord}_m(2)$
  for all certified $36/6/-3/27$ witnesses; e.g. $D_{174934013}=7287800$
  for $k=27$).

Honesty limits: census negatives are claimed **only** where factorisation
is complete; S1's $\le10^7$ scans are bounded statements (§2.4); nothing
here is evidence about $n$ beyond the stated bounds except where a proof
is given.

## 6. Recommendations

1. **Repair** `Phase33Adjoin.lean`'s $k=27$ corollary: premise
   `AdjoinableAboveHyp 27 5` is false (§4.2). Use $B=174934013$ + that seed,
   or state the generic implication only. (No Lean edited by S2.)
2. **Keep** `AdjoinableAboveHyp` as the clean conditional shape, but do not
   target it for $k\in\{36,6,-3,27\}$ or general $K_{\text{remaining}}$:
   heuristic verdict is false-if-infinite (§4.5). Its *true* instances are
   $k=-2^m$ ($B=2m+4$) and $k=2^m$, $m\ge2$ ($B=2m+7$) — formalising those
   from `exists_prime_orderOf_two_eq` + the §3 local computation +
   `pow_modEq_self_mem_A_iff_orderOf` is feasible and would be a genuine
   (if not new-infinitude) theorem: *eventual adjoinability* for $\pm2^m$.
3. For general $k$, if a hypothesis must be named, use the reachable-chain
   form (§4.3) — strictly weaker than above-bound, avoids quantifying over
   irrelevant dead $n$ — while recording that it is heuristic-doubtful and
   essentially assumes a structured infinitude. Composite-step
   (seeded noncoprime) hypotheses remain the plausible route (§4.6).
4. $k=2$ special follow-up (optional, self-contained): prove
   `ChainHyp 2` via composite seed $341$ (§3.3) in Lean — the Bang prime
   step for composite $n$ is short; the prime-$n$ above-bound form should
   be left open with the $\ell\equiv1\pmod4$ self-primitive caveat.

## 7. What is NOT proved here

- Infinitude of $A(k)$ for any $k$ (no new unconditional case).
- `AdjoinableAboveHyp`/`ChainHyp` truth for $36,6,-3,27$ or any general
  $k\notin\{0,\pm1,\pm2^m\}$ — heuristic falsity only, conditional on
  infinitude (§4.5); unconditional falsity is **[OPEN]**.
- `AdjoinableAboveHyp 2 B` for $B>13$ (§3.3 prime subcase).
- Absence of support-closed (S) elements for large $n$, general $k$ (§2.1).
- Any Lean formalisation (deliverable restricted to this report + Python).
