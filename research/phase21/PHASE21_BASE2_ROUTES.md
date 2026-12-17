# Phase 21 (S2) — Base-2 Non-Smoothness Routes: Order, Bang–Zsigmondy, and S-Unit Analysis for $P^+(2^p-k)>p$

**Deliverable.** This audit only (`research/phase21/PHASE21_BASE2_ROUTES.md`).
No Lean files were edited. Python checks were run and saved under
`research/phase21/computational/` (§6).

**Question.** Fix $k\ne0$ and let $p$ range over large primes. Must
$2^p-k$ have a prime divisor $q>p$ — equivalently, is $P^+(2^p-k)>p$
eventually, where $P^+$ is the largest prime factor of $|2^p-k|$?
Phase 20 proved in Lean that the primorial+$abc$ route cannot do this at
base $2$: it would need $(11/10)c<\log2$ with $c\ge1$ forced by PNT
(`research/phase20/PHASE20_BASE2_PORT.md`, §4–§5; formalized obstructions in
`PHASE20_FINAL_REPORT.md` §2). This note searches for a non-primorial
argument, or identifies the $k$-classes where one exists.

**Method / limitation.** Local corpus read (Phases 17–20, `NegTwoPow.lean`,
Phase 15/16 definitions). Web search was unavailable (HTTP 402, as in
Phases 12/17), so literature statements are the standard classical forms
recalled by name, with no invented bibliographic details and no
novelty/priority claim. Every substantive claim is tagged
`[PROVED]`, `[REFUTED]`, `[CONDITIONAL]`, `[COMPUTED]`, `[HEURISTIC]`,
or `[OPEN]`.

## 0. Verdict

| Class of fixed $k\ne0$ | Eventual $P^+(2^p-k)>p$ (all large primes $p$) | Status |
|---|---|---|
| $k=-2^m$, $m\ge0$ (includes $k=-1$) | **Yes**, via Bang for $2^t+1$, $t=p-m$ | `[PROVED]` paper-level; short corollary of the Lean lemma `exists_prime_dvd_two_pow_add_one` (§3.3, §7) |
| $k=1$ ($=2^0$) | **Yes**, all odd primes $p$ | `[PROVED]` paper-level via Bang (§3.3) |
| $k=2^m$, $m\ge2$ **even** | **Yes** for $p>2m-1$, via Bang, since $t=p-m$ is odd | `[PROVED]` paper-level; short corollary of `exists_prime_orderOf_two_eq` (§3.3) |
| $k=2^m$, $m\ge1$ **odd** | Bang congruence alone gives only $q\ge t+1=p-m+1\le p$; hard case is every primitive divisor $=t+1$ | `[REFUTED]` as a Bang-congruence corollary; `[CONDITIONAL]` on a quoted Stewart-type Lucas greatest-prime-factor bound (§3.4). True in computation to $p\le2000$ beyond small exceptions `[COMPUTED]` |
| All other $k$: $k=\pm2^m u$ with $u$ odd $>1$; **perfect powers** $k=\pm c^r$ ($r\ge2$) not pure powers of $2$; squares $k=\pm c^2$ at base $2$; every other fixed $k$ | No homogeneous/Lucas identification in the exponent $p$; no order/LTE counting contradiction; no applicable $S$-unit/smooth-values theorem with growing $S_p$ | `[OPEN]` in general. $abc$ does **not** suffice (Phase 20) `[REFUTED]` as a route |

Headline: **the only non-primorial arguments found are the homogeneous
Bang cases $k=\pm2^m$ in the ranges above (with the $m$-odd positive sign
needing more than Bang). For general fixed $k$, eventual
$P^+(2^p-k)>p$ is `[OPEN]` unconditionally; it is `[HEURISTIC]` true
(Dickman, §5.4) and is not known here to follow from any named theorem.**

Downstream note `[PROVED]` (Phase 16, recalled): in the Lean base-2
$\mathrm{HD}'$ chain, `omegaTwo k p = 0` for admissible $p$
(`admissibleTwoPrimes`, `Phase16HDBridgeTwo.lean:580-597`) is exactly
$p$-smoothness of $2^p-k$, since $\mathrm{ord}_p(2)\mid p-1<p<q$. So the
table above is exactly about discharging eventual `0 < omegaTwo k p` —
and, except in the homogeneous rows, this audit finds no unconditional
discharge.

## 1. Setup and structural consequences

Fix $k\ne0$. For large prime $p$ put $N_p=2^p-k\ne0$ (for $k>0$ this holds
once $2^p>|k|$; for $k<0$, $N_p>0$ always). Write
$k=\pm2^m u$ with $m=v_2(k)\ge0$ and $u$ odd $\ge1$, and $t=p-m$ when
$p>m$.

**Lemma 1.1 (the 2-part is fixed) `[PROVED]`.**
For $p>m$, $v_2(N_p)=m$: indeed
$N_p=2^m(2^t-u)$ if $k>0$ and $2^m(2^t+u)$ if $k<0$, and the second factor
is odd ($t\ge1$, $u$ odd). In particular odd prime divisors $q\mid N_p$
satisfy $q\nmid k$ (else $q\mid2^p$) and $q\nmid2$.

**Lemma 1.2 (type dichotomy at base 2) `[PROVED]`.**
Let $q$ be an odd prime divisor of $N_p$, $e_q=\mathrm{ord}_q(2)$ in
$(\mathbb Z/q\mathbb Z)^\times$. Modulo $q$, $2^p\equiv k\not\equiv0$, so
by $\mathrm{ord}(g^p)=\mathrm{ord}(g)/\gcd(\mathrm{ord}(g),p)$
(Mathlib: `orderOf_pow'`):

$$\mathrm{ord}_q(k)=\frac{e_q}{\gcd(e_q,p)}.$$

Since $p$ is prime, exactly one of:

- **Type A:** $p\nmid e_q$, $\mathrm{ord}_q(k)=e_q$, i.e.
  $q\in\mathrm{admissibleTwoPrimes}\ k$ (for odd $q\nmid k$);
- **Type B:** $p\mid e_q$, $\mathrm{ord}_q(k)=e_q/p$,
  $p\mid e_q\mid q-1$, so $q\equiv1\pmod p$ and $q\ge pt+1>p$ where
  $e_q=pt$; in particular $q$ witnesses $P^+(N_p)>p$.

This is the base-2 analogue of Phase 17's Theorem 1.3
(`research/phase17/PHASE17_ZSIGMONDY_ROUTE.md` §1).

**Corollary 1.3 (smoothness forces type A only) `[PROVED]`.**
If $P^+(N_p)\le p$ then every odd prime divisor $q$ of $N_p$ is type A
and $q\le p$. Hence $e_q\mid q-1\le p-1<p$, so $p\nmid e_q$ automatically.
With $a_q\in[0,e_q)$ defined by $2^{a_q}\equiv k\pmod q$ (it exists since
$k\equiv2^p\in\langle2\rangle$), $\gcd(a_q,e_q)=1$ unless $e_q=1$, and

$$q\mid N_p\iff p\equiv a_q\pmod{e_q},\qquad q\mid 2^{a_q}-k
\ \text{with}\ a_q<e_q\le p-1<p. \quad\text{[PROVED]}$$

So a hypothetical large smooth value is $\approx2^p$ all of whose odd
prime factors are admissible primes $q\le p$ already dividing an earlier
term $2^a-k$, $a<p$, times the fixed factor $2^m$ from Lemma 1.1.

**Cheap exclusions `[PROVED]`, negligible size.**
(i) $q=p$: $N_p\equiv2-k\pmod p$, so $p\mid N_p$ iff $p\mid k-2$ — only
finitely many $p$ unless $k=2$ (the one case where $p\mid N_p$ always, by
Fermat; this is inside the homogeneous class §3). (ii) Odd $q\mid k$
never divides $N_p$ (Lemma 1.1). (iii) $q=2$ contributes only $2^m$.
Together these save $O_k(1)+\log p$ from $\log\mathrm{rad}(N_p)\le\theta(p)
\sim p$ — negligible against the fact that $\log|N_p|\sim(\log2)p<p$
already (§2).

## 2. Route 1: order + LTE counting — no contradiction `[REFUTED]` as a proof

This is the base-2 analogue of Phase 17 §2.4. Assume smoothness
($P^+(N_p)\le p$) for a large prime $p$ and write
$|N_p|=\prod_{q\le p}q^{e_q}$, $e_q=v_q(N_p)$.

### 2.1 The valuation dichotomy `[PROVED]`

Fix an odd $q\mid N_p$ (so $q$ is type A, Corollary 1.3), with
$d=e_q$, $a=a_q$, $p=a+dt$. Note $t\ge1$ here: $a<d\le q-1\le p-1<p$.
Assume $2^a-k\ne0$ (this fails only when $k=2^a$ is a positive power of
two and $a=m$ — the homogeneous case of §3, handled separately). Put

$$\mu=v_q(2^a-k)\ge1\ (\text{finite}),\qquad \nu=v_q(2^d-1)\ge1.$$

Then $2^p-k=2^a\bigl((2^d)^t-1\bigr)+(2^a-k)$, with the two summands of
valuations $\nu+v_q(t)$ (LTE: $q$ odd, $q\mid2^d-1$, $q\nmid2^d$;
Mathlib `Nat.multiplicity_pow_sub_pow`) and $\mu$. Hence `[PROVED]`:

- if $\nu+v_q(t)\ne\mu$, then $e_q=\min(\mu,\nu+v_q(t))\le\mu$;
- if $\nu+v_q(t)=\mu$ (so $v_q(t)=\mu-\nu$, forcing $\mu\ge\nu$),
  then $e_q\ge\mu$, and any excess $e_q>\mu$ is cancellation of the unit
  parts modulo $q$, then modulo higher powers of $q$ — i.e. congruence
  conditions on $t$ modulo powers of $q$.

### 2.2 Cancellation really occurs, with $e_q$ arbitrarily large `[PROVED]`

No uniform bound $e_q\le\mu_q$, let alone $e_q\le C$, holds over prime
$p$. Explicit family: $k=3$, $q=5$. Here $d=\mathrm{ord}_5(2)=4$,
$a=3$ ($2^3\equiv3$), $\mu=v_5(2^3-3)=1$, $\nu=v_5(2^4-1)=1$. For
$p=7$: $t=1$, $\nu+v_5(t)=\mu=1$ (equal case), and
$2^7-3=125=5^3$, so $e_5=3>\mu$. In general
$\mathrm{ord}_{5^E}(2)=4\cdot5^{E-1}$ for all $E$ (order $20$ modulo
$25$, then LTE lifting), so $2$ generates $(\mathbb Z/5^E\mathbb Z)^\times$
and $3\equiv2^{\alpha_E}$ with $\alpha_E$ unique modulo $4\cdot5^{E-1}$,
$\alpha_E\equiv7\pmod{20}$, hence $\gcd(\alpha_E,4\cdot5^{E-1})=1$.
Dirichlet gives a prime $p\equiv\alpha_E\pmod{4\cdot5^{E-1}}$, and then
$2^p\equiv3\pmod{5^E}$, i.e. $v_5(2^p-3)\ge E$. `[PROVED]` (Dirichlet
is a standard theorem; computational instances $E\le4$ in §6.4.)
So the equal case in §2.1 is not a pathology that can be bounded away:
for each fixed $q$ in this situation, arbitrarily large $e_q$ is
attainable at prime exponents.

### 2.3 Why the summed bounds do not contradict smoothness `[PROVED]` (arithmetic)

- **Radical/size.** Smoothness gives
  $\log\mathrm{rad}(N_p)\le\theta(p)=\sum_{q\le p}\log q=p+o(p)$ (PNT),
  while $\log|N_p|=(\log2)p+O_k(1)\approx0.693p$. The primorial bound
  is *weaker* than the trivial $\mathrm{rad}(N_p)\le|N_p|$; a squarefree
  smooth $N_p\approx2^p$ needs only a subset of primes $\le p$ whose
  logs sum to $\approx0.693p$ — a priori available. (This is exactly
  Phase 20's inequality-level consistency for $abc$.) `[PROVED]`
- **Grouped $\mu$-budget.** Outside cancellation $e_q\le\mu_q$, and for
  fixed $d$ all $q$ with $\mathrm{ord}_q(2)=d$ share the same
  $a\equiv p\pmod d$, so $\prod_{q:\mathrm{ord}=d}q^{\mu_q}\mid2^a-k$
  gives $\sum_{\mathrm{ord}=d}\mu_q\log q\le\log|2^a-k|\lesssim d\log2$.
  Summing over all $d<p$ gives $O(p^2)$ — useless against the needed
  $0.693p$. `[PROVED]`
- **Crude $v_q(t)$ bound.** Even the (false in general, by §2.2) bound
  $e_q\le1+v_q(t)$ summed over $q\le p$ gives
  $\theta(p)+\pi(p)\log p\approx2p>0.693p$. `[PROVED]`
- **Individual $\mu_q$.** $q^{\mu_q}\le|2^{a_q}-k|$ only gives
  $\mu_q\log q\lesssim q\log2$; summed over $q\le p$ this is
  $O(p^2/\log p)$. `[PROVED]`

**Verdict for Route 1.** `[REFUTED]` as a standalone counting/size proof:
order congruences $p\equiv a_q\pmod{e_q}$ ($e_q<p$) are compatible (the
given $p$ satisfies them), LTE controls each $e_q$ only outside a
cancellation case that provably allows $e_q$ arbitrarily large, and every
summed bound overshoots $\log|N_p|$. This does not construct smooth
values; it shows these inequalities cannot exclude them. Turning the
heuristics of §5.4 into a proof is a smooth-values theorem, not counting.

## 3. Route 2: Zsigmondy/Bang — exact homogeneous classification

### 3.1 What is available in the project

Mathlib has no Zsigmondy theorem (grep: only a wishlist entry,
`.lake/packages/mathlib/docs/1000.yaml:4028`). The project proves the
base-2 case it needs, in `ProofGen/Erdos479/NegTwoPow.lean`:

- `exists_prime_orderOf_two_eq` (line 76): for $N\ge2$, $N\ne6$, some
  prime $\ell$ has $\mathrm{orderOf}\ (2:\mathrm{ZMod}\,\ell)=N$
  (Bang's theorem for base 2, via $\Phi_N(2)$). `[PROVED in Lean]`
- `exists_prime_dvd_two_pow_add_one` (line 265): for $X\ge1$, $X\ne3$,
  some prime $\ell\mid2^X+1$ with $2X\mid\ell-1$. `[PROVED in Lean]`

From $\mathrm{ord}_\ell(2)=N$ one gets $N\mid\ell-1$
(`ZMod.orderOf_dvd_card_sub_one`, $\ell$ odd since $N\ge2$), hence
$\ell\ge N+1$, and $\ell\ge2N+1$ when $N$ is odd ($\ell-1$ even).
`[PROVED]` (short corollary; §7 F1).

### 3.2 Homogeneity criterion `[PROVED]`

Bang/Bilu–Hanrot–Voutier controls prime divisors of
$\alpha^n-\beta^n$ (homogeneous in the exponent $n$) that are primitive
for that $n$. For $2^p-k$ to be of this shape in the exponent $p$ itself:

- **Direct:** $2^p-k=\pm(2^p-1^p)$ or $\pm(2^p+1)$ up to the extracted
  power of two — precisely the cases $k=\pm2^m$ after factoring out
  $2^m$ (next bullet).
- **Reduced:** with $k=\pm2^m u$ ($u$ odd), $p>m$:
  $2^p-k=2^m(2^t-u)$ ($k>0$) or $2^m(2^t+u)$ ($k<0$), $t=p-m$.
  This is homogeneous in $t$ iff $u=1$.

That $u>1$ cannot be absorbed into a fixed homogeneous form in $p$:
equality of exponential sums $\alpha^n-\beta^n=C(2^n-k\cdot1^n)$ for all
$n$ forces $\{\alpha,\beta\}=\{2,1\}$ by uniqueness of exponential bases
(Vandermonde on consecutive $n$), giving $k=1$ (difference) or $k=-1$
(sum) (Phase 17 §1.2). At the level of factorisations of values: if
$2^p-k$ were a difference/sum of like $d$-th powers
$A^d\mp B^d$ with $A^d=2^p$, then $d\mid p$, so $d=p$ and
$|k|$ must be a $p$-th power — impossible for fixed $|k|>1$ and large
prime $p$. Equivalently, $X^p-k$ is irreducible over $\mathbb Q$ for
prime $p$ unless $k$ is a $p$-th power (Mathlib:
`irreducible_X_pow_sub_C_of_prime`,
`Mathlib/FieldTheory/KummerPolynomial.lean:98`). `[PROVED]`

**Perfect powers do not help (except pure powers of two). `[PROVED]`
Let $|k|=c^r$, $r\ge2$ maximal.**

- *In the exponent $p$:* by the criterion above there is no like-power
  factorisation for large prime $p$. In particular the base-4 square
  factorisation $4^p-c^2=(2^p-c)(2^p+c)$ (Phase 17 §3.2) **does not
  port to base 2**: for odd prime $p$, $2^p-c^2$ has coprime exponents
  $p$ and $2$.
- *In the reduced exponent $t$:* write $u=c_0^r$ ($u$ the odd part).
  A like-power factorisation of $2^t\mp u$ exists iff a prime
  $\ell\mid\gcd(t,r)$ exists ($\ell$ odd for the sum case): then
  $2^t-c_0^r=(2^{t/\ell}-c_0^{r/\ell})(\cdots)$. E.g. $u=9$, $m$ odd:
  $t$ even, $2^t-9=(2^{t/2}-3)(2^{t/2}+3)$ for **every** odd prime $p$.
  But the factors are still twisted sequences $2^{s}\mp c'$ with
  $c'=c_0^{r/\ell}$ fixed $>1$ unless $c_0=1$; a primitive divisor for
  the *fixed* exponent $\ell$ between bases $2^{t/\ell}$ and
  $c_0^{r/\ell}$ only satisfies $\ell\mid q-1$ — no $q>p$ conclusion.
  `[PROVED]` (gcd criterion + fixed-exponent bound).
- *Norm/Gaussian forms:* $2^p-k=(2^{p/2}-\sqrt k)(2^{p/2}+\sqrt k)$ in a
  quadratic field is automatic algebra for every square $k$, and for
  $k=-c^2$, $2^p+c^2$ is a norm from $\mathbb Q(i,\sqrt2)$ (since $p$ is
  odd, $2^p$ is not a square in $\mathbb Z$). The ratio of the two
  conjugates has no fixed multiplicative order as $p$ varies, so no
  order-$p$ (hence norm $>p$) conclusion follows. `[PROVED]` (no order
  available); smoothness in the number field is the same growing-$S_p$
  problem as §5. `[OPEN]`
- *Aurifeuillean factorisations* apply to $\Phi_n(2)$ values
  ($2^t\pm1$), i.e. only to the homogeneous cases $u=1$. `[PROVED]`

So among perfect powers, only $k=\pm2^m$ (where $c$ is a power of two,
already in §3.3) linearises.

### 3.3 The provable ranges `[PROVED]` (paper-level, from §3.1)

In each case $\ell$ denotes the Bang prime; $\ell$ is odd and divides
the reduced Mersenne/Fermat factor, hence $N_p$.

**(a) $k=-2^m$, $m\ge0$: eventual, threshold $p\ge2m$, $p\ne m+3$.**
Let $p>m$, $t=p-m\ge1$, $t\ne3$. By `exists_prime_dvd_two_pow_add_one`
applied to $X=t$: some prime $\ell\mid2^t+1$ with $2t\mid\ell-1$, so
$\ell\ge2t+1$. Now $\ell>p$ follows from $2t+1>t+m$, i.e. $t\ge m$,
i.e. $p\ge2m$. The excluded cases are finite for fixed $m$: $p\le m$
($N_p$ a power of two times small factor), $m<p<2m$, and the single
Bang exception $t=3$ ($p=m+3$, where $2^3+1=9$). Includes $k=-1$
($m=0$): every odd prime $p\ne3$ works, $\ell\ge2p+1>p$; $p=3$ gives
$2^3+1=9$ smooth. `[PROVED]`

**(b) $k=1$: all odd primes $p$.** Bang with $N=t=p$ ($p\ge3$, $p\ne6$):
$\ell$ with $\mathrm{ord}_\ell(2)=p$, $p\mid\ell-1$, $\ell$ odd,
$p$ odd $\Rightarrow2p\mid\ell-1\Rightarrow\ell\ge2p+1>p$,
$\ell\mid2^p-1$. `[PROVED]` ($p=2$: $3>2$ directly.)

**(c) $k=2^m$, $m$ even (including $m=0$, case (b)): eventual,
threshold $p>2m-1$.** Let $p$ be an odd prime, $p>2m-1$, $t=p-m$.
Then $t$ is odd (odd minus even); for $m\ge2$, $t\ge m\ge2$ hence
$t\ge3$, and for $m=0$, $t=p\ge3$; in both cases $t\ne6$ (odd). Bang: $\ell$ with $\mathrm{ord}_\ell(2)=t$; $t\mid\ell-1$ and
$t$ odd, $\ell$ odd $\Rightarrow2t\mid\ell-1\Rightarrow\ell\ge2t+1
=2p-2m+1>p$ iff $p>2m-1$. Also $\ell\mid2^t-1\mid2^m(2^t-1)=N_p$.
Finite exceptions only for $p\le2m-1$ (and $t\in\{1,6\}$ cases).
`[PROVED]`

These three are formalisable as short corollaries of the two Lean Bang
lemmas (§7, F2–F3). Note (a) is the $P^+$-statement for the already
solved $k=-2^i$ family (`erdos_479_neg_two_pow`, `NegTwoPow.lean:340`);
(a)–(c) say nothing new about $A(k)$ infinitude beyond $P^+>p$.

### 3.4 The gap: $k=2^m$, $m$ odd `[REFUTED]` for Bang-congruence alone

Let $m\ge1$ be odd, $p$ an odd prime, $t=p-m$ **even**. Bang gives
$\ell$ with $\mathrm{ord}_\ell(2)=t$, so $t\mid\ell-1$ and
$\ell\ge t+1=p-m+1\le p$: **insufficient**. The stronger bound
$\ell\ge2t+1$ is false in general (e.g. $t=4$, $\ell=5$;
$t=10$, $\ell=11$). `[PROVED]` whether $\ell>p$:

- if some primitive divisor satisfies $\ell\ge2t+1$, then $\ell>p$
  for $p>2m-1$ — done;
- the hard case is that *every* primitive divisor equals $t+1$
  (the only number $\equiv1\pmod t$ in $(t,\,t+m]$ for $t>m-1$),
  forcing $t+1$ prime with $\mathrm{ord}_{t+1}(2)=t$, together with
  all non-primitive prime factors $\le p$.

The hard case + full smoothness occurs: $k=2$ ($m=1$):
$p=5$ ($2^4-1=15=3\cdot5$), $p=7$ ($t=6$ Bang exception,
$2^6-1=63$), $p=13$ ($t=12$, $2^{12}-1=4095=3^2\cdot5\cdot7\cdot13$);
$k=8$ ($m=3$): $p=7$ ($2^7-8=120$); $k=32$ ($m=5$): $p=17$
($t=12$, $2^{17}-32=32\cdot4095$). `[COMPUTED]` (§6.3, exact
stripping). Hence **no argument using only Bang existence + the
congruence $\ell\equiv1\pmod t$ can prove eventual $P^+>p$ for
$m$ odd** — the implication is false at $(m,t)=(1,12)$. `[REFUTED]`

What would suffice `[CONDITIONAL]`: a homogeneous Lucas
greatest-prime-factor bound for the Mersenne sequence
$U_t(2,1)=2^t-1$ of Stewart type,
$P^+(2^t-1)>t^{1+\eta}$ eventually (some $\eta>0$, or any bound
$\gg t+m$), or the cyclotomic strengthening
$\exists T\,\forall t\ge T\ \exists\ell\mid\Phi_t(2),\ \ell>t+m$
(since $\Phi_t(2)\mid2^t-1$). These are statements about a *fixed*
Lucas sequence, where quantitative Stewart-type theorems are known
qualitatively in the literature (§5.3); this offline audit did not
verify an exact Stewart statement/threshold, so the $m$-odd subcase
is recorded as **conditional on quoting Stewart**, not as a Bang
corollary and not as formalizable here. Elementary attempts via
$\Phi_t(2)$ size run into the same wall: prime divisors of
$\Phi_t(2)$ are primitive ($\equiv1\pmod t$) or divide $t$, but
bounding the exponents of $\ell\mid t$ and of the possible primitive
prime $\ell=t+1$ (a Wieferich-type exponent
$v_\ell(2^t-1)$) uniformly in $t$ is exactly the hard input.
`[OPEN]` elementarily. Computation to $p\le2000$ finds no smooth
case with $p>17$ for $m\in\{1,3,5\}$ `[COMPUTED]`, consistent with
eventual truth.

### 3.5 Type-B primitive divisors for general $k$: fixed $t$ refuted, variable $t$ open

For completeness (this is the route one might try for $u>1$): seek a
prime divisor $q\mid N_p$ of **type B** (Lemma 1.2) with
$\mathrm{ord}_q(2)=pt$.

**Fixed $t$ `[REFUTED]`.** Let $t\ge1$ be fixed, $p>t$ prime ($p\nmid t$),
$\mathrm{ord}_q(2)=pt$, $q\mid2^p-k$. From
$\Phi_t(X^p)=\Phi_t(X)\Phi_{pt}(X)$ at $X=2$,
$q\mid\Phi_{pt}(2)\mid\Phi_t(2^p)$, and $2^p\equiv k\pmod q$ gives
$q\mid\Phi_t(k)$ in $\mathbb Z$. Also $\mathrm{ord}_q(k)=t$ (order of
$2^p$), so $t\mid q-1$ (for $t>1$ this also forces $q\nmid t$, so the
congruence $\Phi_t(k)\equiv0$ is legitimate; $t=1$ gives $q\mid k-1$
directly). For $k\notin\{0,\pm1\}$, $\Phi_t(k)\ne0$, so
$pt+1\le q\le|\Phi_t(k)|$, i.e. $p<|\Phi_t(k)|/t$: only finitely many
$p$ per fixed $t$. The cases $t=1,2$ are $q\mid k-1$, $q\mid k+1$.
`[PROVED]` (cf. Phase 17 Lemma 2.1 at base 4).

**Variable $t=t(p)$ `[OPEN]`.** Escaping the bound requires
$t\to\infty$. Then $\Phi_t(k)\equiv0\pmod q$, $\mathrm{ord}_q(k)=t$,
and with $x\equiv2^p\pmod q$ (order $t$), cyclicity of
$(\mathbb Z/q\mathbb Z)^\times$ gives $k\equiv x^j$,
$\gcd(j,t)=1$; divisibility $q\mid2^p-k$ needs $j=1$ **exactly**.
Zsigmondy controls orders (primitivity), never the discrete logarithm
$j$; forcing $j=1$ is a varying-field Kummer/Chebotarev condition.
Heuristically `[HEURISTIC]` $j$ is uniform mod $t$, so success
probability $\approx1/\varphi(t)\to0$; type-B witnesses are sparse
(Phase 17 base-4 computation: 1 of 5683 trial incidences). Applying
Bang to $A^t-B^t$ with $A=2^p$, $B=k$ gives primes with $A/B$ of order
exactly $t>1$ — the negation of $q\mid A-B$. `[PROVED]` (obstruction)

**Type-A pairs (the typical large prime factor).** A prime divisor
$q>p$ will usually be type A: $q$ admissible with
$p\equiv a_q\pmod{e_q}$; if $e_q>p$ this forces $a_q=p$ exactly.
Constructing such pairs (choose $q$, then an admissible prime
$p\equiv a_q\pmod{e_q}$ below $q$) needs a prime in an AP modulo
$e_q$ below $q$ (Linnik gives $\ll e_q^L$, $<q$ only if $e_q$ is
polylogarithmic in $q$ — infinitude `[OPEN]`) that is moreover
admissible (`[OPEN]`, HD-type). `[CONDITIONAL]` reduction, `[OPEN]`
ingredients (Phase 17 §2.3, base 2 verbatim).

## 5. Route 3: S-unit, Störmer, and smooth-values theory

### 5.1 Fixed smoothness bound: finiteness `[KNOWN-THEOREM]` (classical S-unit)

**Siegel–Mahler $S$-unit theorem (standard).** For fixed finite $S$,
$X+Y=1$ has finitely many solutions in $S$-units $X,Y\in\mathbb Q^\times$.

**Corollary `[PROVED]` modulo that theorem.** For fixed $k\ne0$ and
fixed finite $S$, $2^n-y=k$ with $y$ an $S$-unit has finitely many
solutions $(n,y)$ (divide by $k$; the degenerate case $2^n/y=\pm1$ is
impossible for $k\ne0$ with $y>0$ up to sign). Hence for each fixed
bound $B$, $P^+(2^n-k)\le B$ for only finitely many $n$:
$P^+(2^n-k)\to\infty$ as $n\to\infty$ through integers, in particular
through primes. This is the exponential analogue of Störmer/Siegel
finiteness for polynomial values ($f(x)$ $S$-unit, $S$ fixed, finitely
many $x$) and of Schur's argument ($P^+(f(n))\to\infty$ for
polynomials). `[PROVED]`

**Why it does not give $P^+>p$ `[REFUTED]` as a route.** The required
bound is $B=p$, growing with the exponent: $S=S_p=\{$primes $\le p\}$,
$|S_p|=\pi(p)\to\infty$, and every quantitative $S$-unit/subspace bound
deteriorates with $|S|$ and with the height ($\log|y|\approx p\log2$).
The gap is exactly diagonal: "$>B$ eventually for each fixed $B$" vs
"$>p$ for large $p$". `[PROVED]` (gap identified)

### 5.2 Perfect powers: wrong property `[REFUTED]` as a direct route

$p$-smoothness of $2^p-k$ does not assert it is a perfect power
(e.g. $2^3-5=3$; $2^{13}-2=8190=2\cdot3^2\cdot5\cdot7\cdot13$
`[COMPUTED]`). Hence Nagell–Ljunggren, Lebesgue–Ramamujan–Nagell type
equations $2^n-k=x^r$, and the classification of perfect powers in
Fibonacci/Lucas sequences (Bugeaud–Mignotte–Siksek) have no direct
implication. Those theorems are `[KNOWN]` for *fixed homogeneous*
Lucas sequences; $2^n-k$ with $u>1$ is not one (§3.2), and even in the
homogeneous cases they control perfect-power values, not smooth
values. `[PROVED]` (logical mismatch)

### 5.3 Quantitative greatest-prime-factor bounds (Stewart/Mahler type)

Qualitative `[KNOWN]` homogeneous facts: Bang–Zsigmondy (base 2 in
Lean, §3.1; general case classical) and Bilu–Hanrot–Voutier (2001:
Lucas/Lehmer $U_n(\alpha,\beta)$, $\alpha,\beta$ fixed, has a primitive
prime divisor for all $n>30$) give $P^+>n$ for homogeneous sequences.
Stewart-type quantitative bounds improve this to
$P^+(U_n)>n^{1+o(1)}$-type lower bounds for Lucas sequences, using
homogeneity in the index ($U_m\mid U_n$ for $m\mid n$, primitive-part
size vs. Bang-type gcd control).

**Transfer to $2^n-k$, $u>1$: `[OPEN]` / not established.**
$2^n-k$ has no index-homogeneity: $\gcd(2^p-k,2^a-k)$ has no reason to
be small/structured by $a\mid p$, and there is no primitive part.
General binary-recurrence greatest-prime-factor bounds (Mahler/
Stewart/Shorey–Tijdeman, via linear forms in logarithms) give
$P^+(u_n)\to\infty$ effectively, but with growth $n^{\theta}$,
$\theta<1$, in the non-homogeneous case — insufficient for
$P^+>p=n$. `[PROVED]` (that the homogeneous proof mechanism does not
transfer; Phase 17 §1.4 reached the same conclusion at base 4)

*Discrepancy note.* Some early internal agent notes in the corpus
assert that "Stewart (1952) implies $2^n-k$ has a prime factor $>n$
for large $n$" in one line. The detailed Phase 17 audit
(`PHASE17_SMOOTH_VALUES_THEORY.md` §1.2–1.4) refutes that transfer for
the reasons above; this report follows the detailed audit. No exact
Stewart statement for Lucas sequences was verified offline (web
unavailable), which is why §3.4 is labelled conditional-on-Stewart.

### 5.4 Smooth values of polynomials — different regime `[REFUTED]` transfer

Classical smooth-value results (Störmer/Siegel for fixed $S$;
Davenport–Lewis–Schinzel and Schur-type arguments; modern
$P^+(f(n))$ lower bounds for polynomials $f$) concern
$\log|f(n)|\asymp\log n$ with smoothness bound $y$ polynomial in $n$:
$u=\log|f(n)|/\log y$ is small. Here $\log|2^p-k|\asymp p$ and
$y=p$, so $u\asymp p\log2/\log p\to\infty$ — the Dickman regime for a
random integer of size $2^p$:
$\Pr[p\text{-smooth}]\approx\rho(u)$,
$\log\rho(u)\approx-u\log u$, and $\sum_p\rho(u_p)$ converges.
`[HEURISTIC]` This predicts only finitely many smooth values per
fixed $k$ (probably none beyond small $p$), consistent with §6. But
converting Dickman heuristics for a *specific* exponential sequence
into a pointwise theorem is precisely the missing smooth-values
input; polynomial-value theorems do not apply to the exponential
sequence. `[OPEN]`

### 5.5 Answer to "is $P^+(2^p-k)>p$ eventually known unconditionally?"

- For $k$ in the homogeneous rows of §0 (with §3.4's caveat):
  `[PROVED]` by Bang (§3.3), conditional-on-Stewart for $2^m$, $m$ odd.
- For any other fixed $k\ne0$ (i.e. $k\notin\{\pm1,\pm2^m\}$ reduced
  classes, and a fortiori for general $k$ with odd part $u>1$):
  **No unconditional theorem giving $P^+(2^p-k)>p$ eventually was
  identified** in the local corpus or in the standard statements
  recalled above. What is proved unconditionally is
  $P^+(2^n-k)\to\infty$ (fixed bound, §5.1), strictly weaker.
  `[OPEN]`
- $abc$ does not fill the gap at base 2: Phase 20 proved (Lean) that
  $abc$ + primorial inequalities are consistent with a squarefree
  $p$-smooth $N_p\approx2^p$ (needs $(1+\varepsilon)c<\log2$,
  impossible for $\varepsilon\ge0$, $c\ge1$). A hypothetical
  super-$abc$ exponent $\alpha<\log2/c$ would suffice but is stronger
  than $abc$ and near-circular (Phase 20 §5.4). `[REFUTED]` ($abc$ route)
- No equivalence with a named open problem is known here: eventual
  $P^+>p$ for this single exponential family is far weaker than $abc$,
  and no reduction of $abc$ (or of GRH/Artin-type statements) to it is
  known. `[OPEN]` (equivalence)

## 6. Computational sanity checks `[COMPUTED]`

Script: `research/phase21/computational/phase21_base2_routes.py`
(stdlib only, deterministic); output
`research/phase21/computational/phase21_base2_routes.json`.
Run: `python research/phase21/computational/phase21_base2_routes.py`,
exit code **0**, runtime 2.522 s (as recorded in the JSON), `all_checks_passed: true`.
Method for smoothness decisions: identify prime divisors $q\le p$ by
`pow(2,p,q) == k % q`, then strip them with multiplicity from the
exact integer $|2^p-k|$; remainder $1$ iff $p$-smooth. (No full
factorisation of the remainder is needed or attempted.)

### 6.1 Phase 18 data re-verified (no new large search)

Re-parsing `research/phase18/computational/phase18_smoothness_two.json`
(admissibleTwoPrimes, $p\le500000$, 8 odd $k$): 85465 admissible
records, **exactly 3 smooth**, 0 inconsistencies:

| $k$ | admissible | smooth $p$ | $|2^p-k|$ at smooth $p$ |
|---:|---:|---|---|
| $-3$ | 11706 | — | |
| $5$ | 11300 | $3$ | $3=p$ |
| $9$ | 9285 | — | |
| $27$ | 10310 | $5$ | $5=p$ |
| $-7$ | 11246 | — | |
| $11$ | 11074 | $3$ | $3=p$ |
| $21$ | 11128 | — | |
| $125$ | 9416 | — | |

All three smooth cases are degenerate: $|2^p-k|=p$ itself
($2^3-5=3$, $2^5-27=5$, $2^3-11=-3$), and each satisfies $p\mid k-2$
(cf. Lemma 1.2(i)) — i.e. the prime $p$ itself is the whole value.
There is no nontrivial smooth factorisation in the Phase 18 range.
`[COMPUTED]` (agrees with `PHASE18_SMOOTHNESS_TWO_SEARCH.md`.)

### 6.2 New $k$: $k=3$ admissible scan

$k=3$ is not among the Phase 18 eight. Enumerating
$\mathrm{admissibleTwoPrimes}\ 3$ ($\mathrm{ord}_p(3)=\mathrm{ord}_p(2)$,
$p\nmid3$) for $p\le50000$: **1441 admissible primes (first 5, last
49991), 0 smooth**. `[COMPUTED]`

### 6.3 Special-$k$ scan (unconstrained primes $p\le2000$)

Smooth $p$ for $k\in\{\pm1,\pm2,\pm4,\pm8,\pm16,\pm32\}$ (all primes
$p\le2000$; cases $2^p=k$ excluded and recorded separately in JSON):

| $k$ | smooth $p\le2000$ | comment |
|---:|---|---|
| $1$ | — | matches §3.3(b) |
| $-1$ | $3$ | $t=3$ Bang exception |
| $2$ | $2,3,5,7,13$ | $m=1$ odd; last is $t=12$ (§3.4) |
| $-2$ | — | matches §3.3(a) ($2m=2$) |
| $4$ | $3$ | $m=2$ even; $p>2m-1=6$ none |
| $-4$ | $2,3,5$ | $p<2m$ and $t=3$ ($p=5$) |
| $8$ | $2,5,7$ | $m=3$ odd; $p=3$ is $N_p=0$ (excluded) |
| $-8$ | $3,5$ | $p<2m=6$ |
| $16$ | $3,5,7$ | $m=4$ even; $p=7=2m-1$ boundary, none above |
| $-16$ | $3,5,7$ | $p=7$ is $t=3$ exception |
| $32$ | $3,7,11,17$ | $m=5$ odd; $p=11$ is $t=6$, $p=17$ is $t=12$; $p=5$ is $N_p=0$ |
| $-32$ | $5,7$ | $p<2m=10$ |

All smooth cases are at small $p$ relative to the thresholds in §3.3
(or the $t\in\{1,3,6,12\}$ exceptions of §3.4); no smooth case violates
any `[PROVED]` range above, and no smooth case with $p>17$ occurs for
$k\in\{2,8,32\}$ in range. `[COMPUTED]` (finite range only.)

### 6.4 LTE cancellation instance (§2.2)

$v_5(2^p-3)$: $p=7\Rightarrow3$ ($2^7-3=125$,
$\mu_5=1$); least prime in the class
$2^p\equiv3\pmod{5^E}$ is $3,7,7,107$ for $E=1,2,3,4$ with exact
$v_5=1,3,3,4\ge E$. `[COMPUTED]` (instances of the `[PROVED]`
$\forall E$ argument in §2.2.)

## 7. Formalizable lemmas (exact statements; none added to Lean here)

**Already in Lean** (`ProofGen/Erdos479/NegTwoPow.lean`):
F1. `exists_prime_orderOf_two_eq {N} (hN : 2 ≤ N) (h6 : N ≠ 6) :
    ∃ p, p.Prime ∧ orderOf (2 : ZMod p) = N` (line 76);
    `exists_prime_dvd_two_pow_add_one {X} (hX : 1 ≤ X) (h3 : X ≠ 3) :
    ∃ p, p.Prime ∧ (p:ℤ) ∣ 2^X+1 ∧ 2*X ∣ p-1` (line 265).
    Corollary (short): from F1, $N\mid\ell-1$ and
    $\ell\ge2N+1$ if $N$ odd. `[PROVED]` paper-level.

**Short corollaries of F1 (paper-proved in §3.3; formalization is
routine parity/divisibility glue, not done here — no Lean claim):**

F2. Negative powers of two:
```lean
theorem exists_prime_gt_dvd_two_pow_sub_neg_two_pow {m p : ℕ}
    (hp : p.Prime) (hm : m < p) (hpm : 2 * m ≤ p) (h3 : p ≠ m + 3) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (2 : ℤ) ^ p - (-(2 : ℤ) ^ m)
```
(Apply F1's add-one lemma with $X=p-m$; $\ell\ge2(p-m)+1>p$.)

F3. Positive even powers of two (includes $k=1$ at $m=0$):
```lean
theorem exists_prime_gt_dvd_two_pow_sub_two_pow_of_even {m p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hm : Even m) (hpm : 2 * m ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℤ) ∣ (2 : ℤ) ^ p - (2 : ℤ) ^ m
```
(Apply F1 with $N=p-m$ odd; $\ell\ge2(p-m)+1>p$. Need $p-m\ne1$,
which $2m\le p$, $m$ even, $p>2$ give except check $m=0$ separately
— there $N=p\ge3$.)

**Paper lemmas (proved in §1–§2, §3.5; formalizable with Mathlib
`orderOf_pow'`, `Nat.multiplicity_pow_sub_pow`, cyclotomic API):**

F4. Type dichotomy: for odd prime $q\mid2^p-k$,
`orderOf (k : ZMod q) = orderOf (2 : ZMod q) / Nat.gcd (orderOf (2 : ZMod q)) p`;
hence type A ($\Rightarrow q$ admissible) or type B
($\Rightarrow p\mid q-1$, $q>p$). `[PROVED]` (§1)

F5. LTE valuation dichotomy (§2.1): with $\mu,\nu$ as there,
$e_q=\min(\mu,\nu+v_q(t))$ unless $\nu+v_q(t)=\mu$, in which case
$e_q\ge\mu$ with excess equivalent to explicit congruences on $t$
modulo powers of $q$. `[PROVED]`; sharpness by §2.2.

F6. Fixed-$t$ type-B bound (§3.5):
$(\mathrm{ord}_q(2)=pt,\ q\mid2^p-k,\ p>t)\Rightarrow
p\le(|\Phi_t(k)|-1)/t$ for $k\notin\{0,\pm1\}$. `[PROVED]`
(Formalization needs $\Phi_t(X^p)=\Phi_t(X)\Phi_{pt}(X)$ for prime
$p\nmid t$ — plausible in Mathlib's cyclotomic API but not verified
here.)

F7. Irreducibility input (already Mathlib):
`irreducible_X_pow_sub_C_of_prime` — used in §3.2's criterion. `[PROVED]`

**The missing homogeneous input (conditional, §3.4):**

F8. `∀ m, ∃ T, ∀ t ≥ T, ∃ q, q.Prime ∧ t + m < q ∧ (q:ℤ) ∣ (2:ℤ)^t - 1`
for each fixed $m$ — this is $P^+(2^t-1)>t+m$ eventually. It would
close $k=2^m$ for $m$ odd (and re-derive $m$ even). It does **not**
follow from F1 (§3.4 counterexamples to the implication). Status:
`[CONDITIONAL]` on quoting a Stewart-type Lucas bound; `[OPEN]` as
an elementary/Bang corollary; not formalized.

No lemma is claimed here for general $k$ with odd part $u>1$: F4–F6
are structural, and §2/§5 show they do not yield eventual
$P^+>p$ for such $k$.

## 8. Bottom line

- `[PROVABLE]` (Bang, exact ranges): $k=-2^m$ for $p\ge2m$, $p\ne m+3$,
  $p>m$; $k=1$ for all odd primes $p$; $k=2^m$ ($m$ even) for
  $p>2m-1$. All are corollaries of the project's Lean Bang lemmas.
- `[CONDITIONAL]`: $k=2^m$ ($m$ odd) — Bang alone provably
  insufficient (counterexamples $t=4,12$); needs a Stewart-type
  homogeneous Lucas greatest-prime-factor theorem (F8), quoted
  precisely, or another deep input.
- `[OPEN]` in general: for every other fixed $k\ne0$ (odd part $u>1$
  in $k=\pm2^m u$, including all non-$2$-power perfect powers and
  base-2 squares), eventual $P^+(2^p-k)>p$ is unproved. Order/LTE
  counting is `[REFUTED]` as a proof (cancellation allows arbitrary
  $e_q$; summed bounds overshoot); fixed-$t$ primitive divisors are
  `[REFUTED]`; variable-$t$ needs discrete log $j=1$ `[OPEN]`;
  $S$-unit/Störmer finiteness is fixed-bound only, with growing
  $S_p$ exactly blocking the diagonal $B=p$; perfect-power theorems
  are the wrong property; $abc$ is `[REFUTED]` at base 2 (Phase 20).
- `[HEURISTIC]` The statement is nevertheless expected true for
  every fixed $k$ (Dickman: $\sum_p\rho(u_p)$ converges), and
  computation (§6: Phase 18's 85465 admissible cases with only the
  three degenerate $|N_p|=p$ smooth cases; $k=3$ to $p\le50000$ with
  none; special $k$ to $p\le2000$ with none beyond the explained
  small exceptions) finds no counterexample. **Evidence before
  synthesis:** the strongest local prior audit (Phase 17 §1.4) and
  the one-line contrary agent claims were compared; the detailed
  audit controls. A proof for general $k$ will need a genuinely new
  smooth-values theorem for $2^p-k$ (or an averaged HD-type input),
  not a primorial, order-counting, or primitive-divisor port.

**Files.** Script `research/phase21/computational/phase21_base2_routes.py`,
data `research/phase21/computational/phase21_base2_routes.json` (exit 0).
No Lean files changed; no `lake build` run (nothing to build — this is a
research audit, and no new Lean theorem is claimed).
