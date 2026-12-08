# Phase 43 (S1) — Split-Density Theory: the FinPass Inclusion–Exclusion Identity, the Degrees $[K_{m,n}:\mathbb Q]$, $\delta(y_0)$, and the Chebotarev-Identity Status

**Status.** Research theory note only. No Lean files were edited. Nothing
here proves `SplitDensityHyp`, `FinPassHypFour`, sector density, or Erdős
479 for any $k$. Tags: **[PROVED]** = proof given here (modulo the named
standard theorems explicitly flagged: Kummer correspondence, cyclotomic
conductor–discriminant for quadratic subfields); **[PROVED modulo
Chebotarev]** = conditional on the fixed-field splitting-density theorem
of §6; **[COMPUTED]** = script output (§7, Appendix B); **[OPEN in Lean]**
= mathematically standard but absent from Mathlib (§6.4).

**Deliverables.** This file;
`research/phase43/computational/phase43_s1_split_theory.py` (+`.json`,
stdlib only, $\approx$2 s). Empirical level counts are *not* recomputed
here: they are read from the S2 output
`research/phase43/computational/phase43_split.json` /
`PHASE43_SPLIT_DATA.md` (to $X=10^7$, $k\in\{36,18,10,6\}$), plus a small
own computation for $k=-30$ at $X=10^6$ (absent from S2).

**Scope.** Base $4$ throughout, $k\in\{36,18,10,6,-30\}$ fixed (the degree
formula of §3 is proved for these five; the inclusion–exclusion identity
of §2 holds for every integer $k$), odd primes $p$, $t_p=(p-1)/2$.
Definitions are exactly those of `ProofGen/Erdos479/Phase41UB.lean`:
`levelCountFour` (:135–138), `finPassFour` (:354–359).

## 0. Verdict

> **1. Identity [PROVED §2].** For every $k,X,y_0$ (exact finite identity,
> no tail):
> $$\#\mathrm{FinPass}_{y_0}(X)=\sum_{S_4,S_k\subseteq\{\text{primes }\le y_0\}}(-1)^{|S_4|+|S_k|}\,\mathrm{levelCountFour}(k,X,\mathrm{rad}(S_4),\mathrm{rad}(S_k)).$$
> The intersection $\bigcap_{\ell\in S}\mathrm{Bad}_{a,\ell}$ inside
> $\{a^{t_p}\equiv1\}$ is exactly $\{ \mathrm{rad}(S)\mid t_p,\ a^{t_p/\mathrm{rad}(S)}\equiv1\}$,
> via $J_a=t_p/\operatorname{ord}_p(a)$: bad at $\ell\iff\ell\mid J_a$.
> Corroborated exactly (integer diff 0, 100 combinations to $X=10^7$) by
> S2's independent computation.
>
> **2. Degrees [PROVED modulo standard Kummer/conductor lemmas §3;
> COMPUTED table].** For squarefree $m,n$, $l=\mathrm{lcm}(m,n)$,
> $K_{m,n}=\mathbb Q(\zeta_{2l},4^{1/2m},k^{1/2n})$:
> $$[K_{m,n}:\mathbb Q]=\varphi(2l)\cdot l_{\mathrm{odd}}\cdot\gcd(m,n)_{\mathrm{odd}}\cdot d_2(m,n,k),$$
> with $d_2$ the explicit 2-primary Kummer degree of Table 3.2
> (depending only on $v_2(m),v_2(n)$ and whether $3,5\mid l_{\mathrm{odd}}$).
> Hence $c_{m,n}=1/[K_{m,n}:\mathbb Q]$ (density form in §6). Full table
> for all squarefree $m,n\le30$, all five $k$, is in the JSON; selected
> degree matrices are in Appendix A. Predicted $c_{m,n}$ match S2's
> empirical densities at $10^7$ to $\le1.6\%$ relative (all pairs with
> $c_{m,n}\ge0.02$, all four S2 values of $k$).
>
> **3. $\delta(y_0)$ [PROVED modulo Chebotarev; COMPUTED].**
> $\delta(y_0)=\sum_{S_4,S_k}(-1)^{\cdot}c_{\mathrm{rad},\mathrm{rad}}$
> decreases in $y_0$ to
> $\delta_\infty=\delta(5)\prod_{q\ge7}L_q>0$ with
> $L_q=1-\frac{2q-1}{q^2(q-1)}$ and exact
> $\delta(5)=91/240,\ 1183/7200,\ 377/1800,\ 637/2880$ for
> $k=36,18,10,6$:
> $\delta_\infty\approx0.340037/0.147349/0.187830/0.198355$,
> agreeing with the Phase 40 values $0.34004/0.14735/0.18783/0.19836$ to
> $<6\times10^{-6}$. **Correction for $k=-30$:** exact degrees give
> $\delta(5)=587/2880$, $\delta_\infty\approx0.182786$, *not* the Phase 40
> quoted $0.18419$ (a naive product; §5.3 gives the $(2,15)$-joint
> mechanism and decisive level-count evidence). Uniform bound:
> $\delta(y_0)\ge\delta_\infty\ge\delta_\infty/2$ for **all** $y_0$, so
> $\delta_\infty/2$ is a valid uniform constant; first $y_0$ with
> $\delta(y_0)\le1.10\,\delta_\infty$ is $7$ (all $k$), $\le1.05$ at $11$,
> $\le1.01$ at $41$.
>
> **4. Chebotarev status [needs Dedekind-zeta/prime-ideal-theorem
> formalization; NOT class field theory].** `SplitDensityHyp` (squarefree
> form, §6.1) is exactly the *identity-class* Frobenius density theorem
> for the fixed Galois extensions $K_{m,n}/\mathbb Q$. Two corrections to
> the brief as posed: (i) $K_{m,n}/\mathbb Q$ is **not abelian in
> general** (counterexample $K_{3,3}$, $k=36$, §6.2) — it is metabelian
> (Kummer over the abelian cyclotomic subfield); (ii) abelian-ness is
> irrelevant: the identity class is handled for *arbitrary* finite Galois
> extensions by the Dedekind zeta function + Wiener–Ikehara via the prime
> ideal theorem (§6.3), with no Artin $L$-functions and no CFT. In the
> pinned Mathlib the analytic ingredients exist only in pieces
> (Dedekind zeta residue along the real axis, Wiener–Ikehara, Dirichlet
> $L$ nonvanishing, PNT in arithmetic progressions); the continuation and
> nonvanishing of $\zeta_K$ on $\Re s\ge1$, its Euler product, and the
> prime ideal theorem are absent. Discharging `SplitDensityHyp` in Lean
> is a major analytic formalization (effort estimate §6.5); as a named
> hypothesis it is the correct interface, exactly as `FinPassHypFour`
> was in Phase 41.

## 1. Notation and exact definitions

Fix an integer $k$ (in §3, $k\in\{36,18,10,6,-30\}$) and an odd prime
$p\nmid k$ (the predicates below exclude $p\mid k$ automatically whenever
an exponent $\ge1$ occurs). Write $t=t_p=(p-1)/2\ge1$,
$\operatorname{ord}_p(a)$ for the multiplicative order of $a\bmod p$, and
when $a^t\equiv1$ (so $\operatorname{ord}_p(a)\mid t$)

$$
J_a(p):=t/\operatorname{ord}_p(a)\ \in\mathbb Z_{\ge1}
\qquad(a\in\{4,k\}).
$$

This is the Phase 41 "$J$" (index relative to $t$). Phase 40's index
relative to $p-1$ is $2J_a$; nothing below uses that convention.

$$
\mathrm{levelCountFour}(k,X,m,n)=\#\{p\le X:\ m\mid t,\ n\mid t,\
4^{t/m}\equiv k^{t/n}\equiv1\pmod p\},
$$

$$
\mathrm{Bad4}_\ell=\{p:\ell\mid t,\ 4^{t/\ell}\equiv1\},\qquad
\mathrm{Badk}_\ell=\{p:\ell\mid t,\ k^{t/\ell}\equiv1\}
$$

(odd primes $p\le X$ understood throughout), $R_a=\{p:a^t\equiv1\}$,
$R=R_4\cap R_k$, and

$$
\mathrm{FinPass}_{y_0}=R\setminus\bigcup_{\ell\le y_0}
(\mathrm{Bad4}_\ell\cup\mathrm{Badk}_\ell),
$$

which is literally `finPassFour` at Phase41UB:354–359. Note
$R_4$ is automatic for odd $p$ ($4$ is a square in $\mathbb Z$, so
$4^t=2^{p-1}\equiv1$), but we keep it in the notation: the proof of §2
does not need it. For $S$ a finite set of primes,
$\mathrm{rad}(S)=\prod_{\ell\in S}\ell$ ($\mathrm{rad}(\varnothing)=1$).

## 2. The inclusion–exclusion identity **[PROVED]**

### 2.1 One base at a time: $\bigcap_{\ell\in S}\mathrm{Bad}_{a,\ell}\cap R_a
=\{\mathrm{rad}(S)\mid t,\ a^{t/\mathrm{rad}(S)}\equiv1\}$

**Lemma 2.1.** Let $p$ be an odd prime, $a\in\{4,k\}$, $p\in R_a$ (hence
$p\nmid a$ and $J_a$ is defined), $\ell$ prime, $r\ge1$ an integer. Then

1. $\ell\mid t\ \wedge\ a^{t/\ell}\equiv1 \iff \ell\mid J_a$;
2. $r\mid t\ \wedge\ a^{t/r}\equiv1 \iff r\mid J_a$  (in particular
   $a^{t/r}\equiv1$ under $r\mid t$ iff $\operatorname{ord}_p(a)\mid t/r$).

*Proof.* Write $d=\operatorname{ord}_p(a)$, so $t=dJ_a$ and
$a^e\equiv1\iff d\mid e$ for every $e\ge1$.

(1) Assume $\ell\mid t$. Then $a^{t/\ell}\equiv1\iff d\mid t/\ell
\iff d\ell\mid t\iff \ell\mid t/d=J_a$ (using $t=dJ_a$ and cancelling
the positive integer $d$). Conversely $\ell\mid J_a\Rightarrow\ell\mid t$
(since $J_a\mid t$) and $t/\ell=d\,(J_a/\ell)$ is divisible by $d$.
Note the conjunction "$\ell\mid t$" is essential: without it $t/\ell$ is
junk natural division. (This is exactly the brief's $j=t/\mathrm{ord}$
criterion, with $J_a$ in place of $j$.)

(2) Same computation with $r$ in place of $\ell$: under $r\mid t$,
$a^{t/r}\equiv1\iff d\mid t/r\iff dr\mid t\iff r\mid J_a$. ∎

**Corollary 2.2.** For any finite set $S$ of distinct primes and
$r=\mathrm{rad}(S)$,

$$
R_a\cap\bigcap_{\ell\in S}\mathrm{Bad}_{a,\ell}
=\{p\in R_a:\ r\mid t,\ a^{t/r}\equiv1\}.
$$

*Proof.* Inside $R_a$, Lemma 2.1(1) gives
$\bigcap_{\ell\in S}\mathrm{Bad}_{a,\ell}
=\{p\in R_a:\forall\ell\in S,\ \ell\mid J_a\}$.
Distinct primes divide $J_a$ iff their product does, so this is
$\{p\in R_a:r\mid J_a\}$, and Lemma 2.1(2) identifies that with
$\{p\in R_a:r\mid t,\ a^{t/r}\equiv1\}$ — indeed with
$\{p:r\mid t,\ a^{t/r}\equiv1\}$ outright, since $a^{t/r}\equiv1$
implies $a^t=(a^{t/r})^r\equiv1$. For $S=\varnothing$, $r=1$, neither
side imposes anything ($1\mid J_a$ always; $1\mid t\wedge a^t\equiv1$
is $R_a$). ∎

Pairs with $p\mid a$ need no separate case in the *sets*: if $p\mid k$
then $k^{t/\ell}\equiv0\not\equiv1$ and $k^{t/n}\equiv0\not\equiv1$ for
every exponent $\ge1$, so $p$ is in no $\mathrm{Badk}_\ell$, in no level
set with $n\ge1$, and not in $R_k$; the identity below is an identity of
indicators evaluated prime by prime.

### 2.2 Assembly

$\mathrm{levelCountFour}(k,X,m,n)$ counts odd primes $p\le X$ in
$\{m\mid t,\ 4^{t/m}\equiv1\}\cap\{n\mid t,\ k^{t/n}\equiv1\}$. Applying
Corollary 2.2 to both bases (the two conditions are independent
conjunctions),

$$
\{p:\mathrm{level}(r_4,r_k)\}
=R\cap\bigcap_{\ell\in S_4}\mathrm{Bad4}_\ell\cap
\bigcap_{\ell\in S_k}\mathrm{Badk}_\ell,
\qquad r_4=\mathrm{rad}(S_4),\ r_k=\mathrm{rad}(S_k).
$$

Now expand the indicator of $\mathrm{FinPass}_{y_0}$ over the bad events
$\ell\le y_0$ (a finite set of $2\pi(y_0)$ events):

$$
\mathbf 1_{\mathrm{FinPass}_{y_0}}(p)
=\mathbf 1_R(p)\prod_{\ell\le y_0}
\bigl(1-\mathbf 1_{\mathrm{Bad4}_\ell}(p)\bigr)
\bigl(1-\mathbf 1_{\mathrm{Badk}_\ell}(p)\bigr)
=\sum_{S_4,S_k}(-1)^{|S_4|+|S_k|}
\mathbf 1_{\mathrm{level}(\mathrm{rad}S_4,\mathrm{rad}S_k)}(p),
$$

where on the right $\mathrm{Bad4}_\ell$ is read inside $R$ (the factor
$\mathbf 1_R$ is already present; outside $R$ both sides are $0$ since
level conditions imply $R$). Summing over odd primes $p\le X$ gives the
boxed identity of §0.1. It is exact for every $X$ and $y_0$; no tail,
no error term, no hypothesis on $k$ (any integer $k$, including
$k=\pm1,0$: then $R_k$ resp. the level sets are what they are and the
indicator algebra is unchanged). The only junk-division hazards are
excluded by the divisibility conjuncts $m\mid t$, $\ell\mid t$ that are
part of every predicate. **Computational corroboration:** S2 counted
$\mathrm{FinPass}$ by an independent literal pass and the full radical
sum from level counters, with integer diff $0$ at all 100 combinations
($k\in\{36,18,10,6\}$, $X\in\{10^3,\dots,10^7\}$, $y_0\in\{3,5,7,11,13\}$)
(`PHASE43_SPLIT_DATA.md` §3). Their load-bearing caveat is worth
repeating: the sum *truncated to a preassigned list of levels* is not
exact (already $\mathrm{rad}=30$ at $y_0=5$ is needed); the identity is
the full sum over all subset radicals.

*Remark (relation to Phase 41).* `sectorCard_eq_moebius`
(Phase41UB:277) is the $y_0=\infty$ (all $m,n\le X$) double Möbius sum
$\sum\mu(m)\mu(n)\,\mathrm{levelCountFour}$, obtained from the per-prime
indicator there. The present identity is its finite-$y_0$ FinPass
analogue with $\mu$ replaced by the subset expansion over primes
$\le y_0$; both are exact and neither involves densities.

## 3. The degrees $[K_{m,n}:\mathbb Q]$ and $c_{m,n}=1/[K_{m,n}:\mathbb Q]$

Throughout §3, $m,n$ are **squarefree** $\ge1$ (every $\mu(m)\mu(n)\ne0$
term, and every radical in §2, has this form), $k\in\{36,18,10,6,-30\}$,
$l=\mathrm{lcm}(m,n)$, $N=2l$, $F=\mathbb Q(\zeta_N)$, and

$$
K_{m,n}=F\bigl(4^{1/2m},\,k^{1/2n}\bigr)
$$

(complex roots chosen arbitrarily; $F$ contains $\mu_N\supseteq
\mu_{2m}\cup\mu_{2n}$ since $2m,2n\mid N$).

### 3.1 Splitting completely = the level condition

**Lemma 3.1.** For an odd prime $p\nmid 2lk$: $p$ splits completely in
$K_{m,n}$ iff $m\mid t$, $n\mid t$, $4^{t/m}\equiv1$,
$k^{t/n}\equiv1\pmod p$.

*Proof sketch.* $p$ splits completely in the cyclotomic field $F$ iff
$2l\mid p-1$ (Frobenius $=\!p\bmod 2l$), i.e. $l\mid t$; the residue field
at a prime above $p$ is then $\mathbb F_p$. Over $F$, $K_{m,n}$ is the
splitting field of $(X^{2m}-4)(X^{2n}-k)$ (roots are
$\alpha\zeta$, $\zeta\in\mu_{2m}\subseteq F$). Reduce mod a prime above
$p$: if $2m\mid p-1$, the polynomial $X^{2m}-4$ splits over
$\mathbb F_p$ iff it has one root there (all roots differ by factors in
$\mu_{2m}\subseteq\mathbb F_p^\times$) iff $4$ is a $2m$-th power in the
cyclic group $\mathbb F_p^\times$ iff $4^{(p-1)/2m}\equiv1$, i.e.
$4^{t/m}\equiv1$. Similarly for $k$. Ramified $p$ ($p\mid2lk$) are
$O_{m,n,k}(1)$ in number and do not affect densities. ∎

Hence, *conditional on Chebotarev for identity class (§6)*,
$\mathrm{levelCountFour}(k,X,m,n)/\pi(X)\to1/[K_{m,n}:\mathbb Q]$.
The rest of §3 computes the degree.

### 3.2 Kummer reduction and prime-power decomposition

Write $e_1=l/m$, $e_2=l/n$, $a_1=4^{e_1}$, $a_2=k^{e_2}$. An $N$-th root
of $a_1$ in $\mathbb C$ is $4^{1/2m}$ up to $\mu_N\subseteq F$, and
similarly for $a_2$; hence

$$
K_{m,n}=F\bigl(a_1^{1/N},a_2^{1/N}\bigr),
$$

a Kummer extension of $F$ of exponent dividing $N$, generated by the
classes $[a_1],[a_2]\in F^\times/(F^\times)^N$. By the Kummer
correspondence (standard; flagged as a named input) $[K_{m,n}:F]$ is the
order of the subgroup they generate. Decomposing $N=\prod_q q^{s_q}$
into coprime prime powers, $K_{m,n}$ is the compositum of the
subextensions $K^{(q)}=F(a_1^{1/q^{s_q}},a_2^{1/q^{s_q}})$ (each contained
in $K_{m,n}$; the compositum is $K_{m,n}$ by Bézout for the coprime
exponents, using $\mu_N\subseteq F$), the degrees $[K^{(q)}:F]$ are
pairwise coprime $q$-powers, hence the subextensions are linearly
disjoint over $F$ and

$$
[K_{m,n}:F]=\prod_q d_q,\qquad
d_q=\bigl|\langle[a_1],[a_2]\rangle\bigr|
\ \text{in }F^\times/(F^\times)^{q^{s_q}}.
$$

For squarefree $m,n$: $s_q=1$ for odd $q\mid l$, $s_q=0$ otherwise;
$s_2=v_2(2l)\in\{1,2\}$ (§3.4). Also $[F:\mathbb Q]=\varphi(N)$.

### 3.3 Odd primes $q\mid l$: $d_q=q^{\dim\mathrm{span}}$

**Lemma 3.2 (rational injectivity at odd $q$).** Let $q$ be an odd prime
and $a\in\mathbb Q^\times$. If $a$ is a $q$-th power in a cyclotomic
field $F=\mathbb Q(\zeta_N)$ (any $N$), then $a$ is a $q$-th power in
$\mathbb Q$.

*Proof.* Suppose $x\in F$, $x^q=a\in\mathbb Q^\times$, but
$a\notin(\mathbb Q^\times)^q$, so $x\notin\mathbb Q$ and some rational
prime $r$ has $q\nmid v_r(a)$. Over $\mathbb Q_r$, $v_r(x)=v_r(a)/q\notin
\mathbb Z$; the value group of $\mathbb Q_r(x)$ therefore contains
$\frac1q\mathbb Z$, its ramification index is divisible by $q$, so
$q\le[\mathbb Q_r(x):\mathbb Q_r]\le q$ (degree of $X^q-a$); and
$[\mathbb Q(x):\mathbb Q]\ge[\mathbb Q_r(x):\mathbb Q_r]$ (the
$\mathbb Q$-minimal polynomial maps to a multiple of the
$\mathbb Q_r$-minimal polynomial), forcing
$[\mathbb Q(x):\mathbb Q]=q$ with minimal polynomial $X^q-a$. Now
$\mathbb Q(x)/\mathbb Q$ is a subextension of the *abelian* Galois
extension $F/\mathbb Q$, hence Galois; its minimal polynomial splits in
$\mathbb Q(x)$, so $\zeta_q x\in\mathbb Q(x)$ and therefore
$\zeta_q\in\mathbb Q(x)$. But $q-1=[\mathbb Q(\zeta_q):\mathbb Q]\mid
[\mathbb Q(x):\mathbb Q]=q$, impossible for odd $q$ ($q-1\mid q\Rightarrow
q-1\mid1$). ∎

Consequently, for odd $q$, the subgroup generated by $[a_1],[a_2]$ in
$F^\times/(F^\times)^q$ has the same order as in
$\mathbb Q^\times/(\mathbb Q^\times)^q$:
$d_q=q^{r_q}$, $r_q=\dim_{\mathbb F_q}\mathrm{span}\{[a_1],[a_2]\}$,
classes read off valuations mod $q$ (the sign is trivial mod $q$-th
powers since $-1=(-1)^q$).

**Computation for the five $k$.** $[4]=2[\![2]\!]\ne0$ in
$\mathbb Q^\times/(\mathbb Q^\times)^q$ ($q$ odd). Pick an odd prime
$r\mid k$ with $v_r(k)\in\{1,2\}\not\equiv0\pmod q$: $r=3$ for
$k=36,18,6,-30$ ($v=2,2,1,1$), $r=5$ for $k=10$ ($v=1$); hence
$[k]\ne0$ and $[4],[k]$ are linearly independent: if
$\alpha[4]+\beta[k]=0$, the $r$-coordinate gives $\beta v_r(k)\equiv0$,
so $\beta=0$ ($v_r(k)$ invertible mod odd $q$), then the
$2$-coordinate gives $2\alpha\equiv0$, so $\alpha=0$. Now, with
$e_1=l/m$, $e_2=l/n$:

- $q\mid m$, $q\nmid n$: $q\mid e_2$, so $[a_2]=e_2[k]=0$; $q\nmid e_1$,
  $[a_1]=e_1[4]\ne0$. $r_q=1$.
- $q\nmid m$, $q\mid n$: symmetric. $r_q=1$.
- $q\mid m$ and $q\mid n$: $q\nmid e_1e_2$, $[a_1],[a_2]$ are nonzero
  scalar multiples of the independent $[4],[k]$. $r_q=2$.

Therefore

$$
\prod_{q\ \mathrm{odd}}d_q
=\prod_{\substack{q\mid l\\ q\ \mathrm{odd}}}q^{\,1+\mathbf 1[q\mid\gcd(m,n)]}
=l_{\mathrm{odd}}\cdot\gcd(m,n)_{\mathrm{odd}}.
$$

(The script asserts this simplification against the raw rank computation
for all 1805 pairs $(k,m,n)$ squarefree $\le30$, and against all
$68\times68$ S2 union-level pairs for $k\in\{36,18,10,6\}$.)

### 3.4 The 2-part $d_2$

Recall the standard quadratic-subfield criterion for cyclotomic fields
(named input, via Kronecker–Weber/conductor–discriminant): for squarefree
$d\ne0$ and $F=\mathbb Q(\zeta_N)$,

$$
\mathbb Q(\sqrt d)\subseteq F\iff |\mathrm{disc}\mathbb Q(\sqrt d)|\mid N,
$$

so $a\in\mathbb Q^\times$ is a square in $F$ iff
$|\mathrm{disc}(\mathrm{sqf}(a))|\mid N$, where $\mathrm{sqf}(a)$ is the
squarefree kernel of $a$ (disc $=d$ if $d\equiv1\ (4)$, else $4d$).

**Case $s_2=1$ ($m,n$ both odd).** Here $e_1,e_2$ are odd,
$[a_1]=[4^{e_1}]=1$ in $F^\times/(F^\times)^2$ ($4^{e_1}$ is a square in
$\mathbb Q$), and $d_2=1$ iff $k^{e_2}$ is a square in $F$ iff
$\mathrm{sqf}(k)$ has discriminant dividing $2l$ ($l$ odd). The
discriminants are $1$ ($k=36$), $8$ ($18$), $40$ ($10$), $24$ ($6$),
$-120$ ($-30$); only $1$ divides $2l$. Hence
$d_2=1$ for $k=36$ and $d_2=2$ otherwise (e.g. $K_{1,1}=\mathbb Q(\sqrt k)$:
$c_{1,1}=1$ resp. $1/2$, matching $k^t\equiv1$ densities).

**Case $s_2=2$ (at least one of $m,n$ even).** Write $l=2l_0$, $l_0$ odd,
$N=4l_0$, so $i\in F$. In $F^\times/(F^\times)^4$:
$A_1=[a_1]$ has order dividing $2$ ($A_1^2=[4^{2e_1}]=[(2^{e_1})^4]$) and
$A_2=[a_2]$ has order dividing $4$. Thus
$\phi:\mathbb Z/2\times\mathbb Z/4\to\langle A_1,A_2\rangle$,
$(\alpha,\beta)\mapsto A_1^\alpha A_2^\beta$ is a well-defined surjection
and $d_2=8/|\ker\phi|$. A pair $(\alpha,\beta)$ is in
$\ker\phi$ iff $a:=a_1^\alpha a_2^\beta=4^{\alpha e_1}k^{\beta e_2}$ is a
4th power in $F$.

**Fourth-power criterion for rational $a$.** (i) If $a$ is not a square
in $\mathbb Q$ and not a square in $F$, it is not a 4th power in $F$.
(ii) If $a=c^2$ with $c\in\mathbb Q^\times$, then
$a\in(F^\times)^4\iff c\in(F^\times)^2$ or $-c\in(F^\times)^2$
(proof: $x^4=c^2\Rightarrow x^2=\pm c$; conversely $c=x^2$ or $-c=x^2$
gives $a=x^4$), decidable by the quadratic criterion applied to
$\mathrm{sqf}(c)$ and $\mathrm{sqf}(-c)$.

For the five $k$ the case (i) is always decisive: $a$ fails to be a
$\mathbb Q$-square iff $\beta e_2$ is odd and $k\ne36$ (if $\beta e_2$ is
even every exponent is even and the sign is $+$; for $k=36$ every
$a$ is a $\mathbb Q$-square since $4,36$ are). When $\beta e_2$ is odd,
$\mathrm{sqf}(a)=\mathrm{sqf}(k)$ (the factor $4^{\alpha e_1}$ contributes
only even exponents), whose discriminant ($8,40,24,-120$ for
$18,10,6,-30$) has $2$-adic valuation $\ge3$ and never divides $4l_0$
($l_0$ odd). So relations with $\beta e_2$ odd are **false** for
$k\ne36$, through the **square** test alone — no quartic-subfield
analysis is needed. Remaining relations have $a=c^2$; writing
$D=|\mathrm{sqf}(c)|$: if $D$ is even both discriminants have $v_2\ge3$
and the relation is false; if $D=1$ it is true ($c$ or $-c$ is a rational
square); if $D$ is odd $>1$ it holds iff $D\mid l_0$ (both
$\mathrm{disc}(\pm\mathrm{sqf}(c))$ divide $4l_0$ iff $D\mid l_0$).
Since $c$'s prime factors lie in $\{2,3,5\}$ for all five $k$, only
$D\in\{1,3,5,15\}$ can occur in the "true-possible" cases, and a short
parity check (using $v_2(e_i)\in\{0,1\}$, i.e. the parities of $m,n$,
and $e_i/2$ odd when $v_2(e_i)=1$) shows $\mathrm{sqf}(c)$ depends only
on $(v_2(m),v_2(n))$ and $(3\mid l_0,\ 5\mid l_0)$. Enumerating the
$8$ pairs $(\alpha,\beta)$ per pattern gives Table 3.2 (the script
implements the criterion directly from $e_1,e_2$ and asserts agreement
with the table on all squarefree pairs $\le30$ and all S2 union pairs;
0 mismatches).

**Table 3.2 — $d_2(m,n,k)$ for squarefree $m,n$.**
($v_m=v_2(m),v_n=v_2(n)$; $h_3=\mathbf1[3\mid l_{\mathrm{odd}}]$,
$h_5=\mathbf1[5\mid l_{\mathrm{odd}}]$.)

| $(v_m,v_n)$ | $k=36$ | $k=18$ | $k=10$ | $k=6$ | $k=-30$ |
|---|---|---|---|---|---|
| $(0,0)$ | 1 | 2 | 2 | 2 | 2 |
| $(0,1)$ | 2 | 4 | 4 | 4 | 4 |
| $(1,0)$ | 2 | 2 | $4$ if $h_5{=}0$, $2$ if $h_5{=}1$ | $4$ if $h_3{=}0$, $2$ if $h_3{=}1$ | $4$ unless $h_3{=}h_5{=}1$, then $2$ |
| $(1,1)$ | $4$ if $h_3{=}0$, $2$ if $h_3{=}1$ | 4 | $8$ if $h_5{=}0$, $4$ if $h_5{=}1$ | $8$ if $h_3{=}0$, $4$ if $h_3{=}1$ | $8$ unless $h_3{=}h_5{=}1$, then $4$ |

The $h_3,h_5$ drops are exactly the Phase 40 §3.3 $(2,3)$/$(2,5)$ joint
corrections (e.g. $k=36$, $(1,1)$: relation $(\alpha,\beta)=(1,1)$ with
$c=2^{e_1}6^{e_2}$, $\mathrm{sqf}(c)=3$, true iff $3\mid l_0$,
i.e. $\sqrt3\in F$), plus one more for $k=-30$ (§5.3).

### 3.5 Assembled formula and table

$$
\boxed{\ [K_{m,n}:\mathbb Q]=\varphi(2l)\cdot l_{\mathrm{odd}}\cdot
\gcd(m,n)_{\mathrm{odd}}\cdot d_2(m,n,k),\qquad
c_{m,n}=1/[K_{m,n}:\mathbb Q]\ }
$$

with $d_2$ from Table 3.2. Examples: $c_{1,1}=1,\tfrac12,\tfrac12,
\tfrac12,\tfrac12$; $c_{2,1}=\tfrac14$ ($k=36,18$: $p\equiv1\ (8)$),
$\tfrac18$ ($k=10,6,-30$); $c_{30,1}=1/480$ for **all five** $k$
($\varphi(60)=16$, $l_{\mathrm{odd}}=15$, $d_2=2$). The full table for
all squarefree $m,n\le30$ ($19\times19$ pairs) $\times$ five $k$ is in
`phase43_s1_split_theory.json` (`degree_table_squarefree_le_30`:
degree, $d_2$, odd part, $\varphi(2l)$, $l$, $c$); Appendix A reproduces
the degree matrices on $\{1,2,3,5,6,10,15,30\}^2$.

**Empirical validation [COMPUTED].** Against S2's counts at $X=10^7$
($\pi_{\mathrm{odd}}=664578$) over all $68\times68$ union-level pairs
per $k\in\{36,18,10,6\}$: for pairs with predicted $c_{m,n}\ge0.02$ the
maximum relative deviation $|c^{\mathrm{emp}}-c|/c$ is
$0.72\%$ ($36$), $1.57\%$ ($18$), $1.51\%$ ($10$), $1.49\%$ ($6$), with
means $0.32$–$0.65\%$ — consistent with finite-$X$ fluctuations
($\pi(10^7)\approx6.6\times10^5$) and confirming in particular every
$h_3/h_5$ drop in Table 3.2 that occurs at levels $\le30030$. For
$k=-30$, own counts at $X=10^6$ (§5.3): max relative deviation $3.4\%$
over $c\ge0.02$ pairs.

## 4. From `SplitDensityHyp` to the FinPass density (conditional)

Fix $y_0$. The identity of §2 expresses
$\mathrm{FinPass}_{y_0}(X)$ as a *finite* signed sum of level counts
$r_4,r_k$ squarefree (subset radicals). **Conditional** on
$\mathrm{levelCountFour}(k,X,m,n)/\pi(X)\to c_{m,n}$ for each fixed
squarefree $(m,n)$ (§6.1), termwise limits give

$$
\frac{\#\mathrm{FinPass}_{y_0}(X)}{\pi(X)}\longrightarrow
\delta(y_0):=\sum_{S_4,S_k\subseteq\{\ell\le y_0\}}
(-1)^{|S_4|+|S_k|}c_{\mathrm{rad}(S_4),\mathrm{rad}(S_k)}.
$$

No uniformity in $y_0$ or in $(m,n)$ is used (fixed $y_0$, finitely many
terms). In Lean terms (§6.1 form) this discharges the *shape* of
`FinPassHypFour` (Phase41UB:598) with any $\delta<\delta(5)$ at $y_0=5$,
e.g. $\delta=\delta_\infty/2$ of §5 — the intermediate-$\ell$ upper bound
remains the separate open input (Phase 40 §4.5, Phase 41), untouched here.

## 5. The densities $\delta(y_0)$: factorisation, limit, positivity

### 5.1 Factorisation over odd primes

From §3.5,
$c_{m,n}=G\cdot\Bigl(\prod_{q\ \mathrm{odd},\,q\mid l}
\frac1{(q-1)q^{1+\mathbf1[q\mid\gcd(m,n)]}}\Bigr)\cdot d_2^{-1}$,
where $G=1$ if $m,n$ odd and $G=1/2$ if $l$ is even (the 2-part of
$1/\varphi(2l)$: $\varphi(2l)=\prod_{q\mid l,\mathrm{odd}}(q-1)$ if $l$ odd,
$=2\prod_{q\mid l_0}(q-1)$ if $l$ even). In the sum defining
$\delta(y_0)$, fix the parities $(\varepsilon_4,\varepsilon_k)=
(\mathbf1[2\in S_4],\mathbf1[2\in S_k])$. The remaining sum over odd
$S_4,S_k\subseteq\{\ell\le y_0\}$ is a product over odd primes $q\le y_0$
of local factors — for $q$ in neither set: $1$; in exactly one:
$-\frac1{(q-1)q}$; in both: $+\frac1{(q-1)q^2}$ — *except* that $d_2$
depends on the state $(h_3,h_5)=(3\mid l_{\mathrm{odd}},5\mid l_{\mathrm{odd}})$
(Table 3.2). This is a 4-state DP over odd primes (implemented both as
exact `Fraction` arithmetic, cross-checked against the direct subset
sum for $y_0\le13$, and as float DP). Crucially, choices at $q\ge7$ do
not change the state and multiply every state by the same local sum

$$
L_q=1-\frac{2}{(q-1)q}+\frac1{(q-1)q^2}
=1-\frac{2q-1}{q^2(q-1)}.
$$

Hence, for every $y_0\ge5$ and every $k$,

$$
\boxed{\ \delta(y_0)=\delta(5)\prod_{7\le q\le y_0}L_q\ }
\qquad\text{and}\qquad
\delta_\infty=\delta(5)\prod_{q\ge7}L_q .
$$

The script asserts this identity against the DP for
$y_0\in\{7,11,13,29,97\}$ (agreement $<10^{-12}$).

### 5.2 Values, limit, positivity, thresholds

Exact $\delta(5)$ from the direct subset sum over
$\ell\in\{2,3,5\}$ (64 terms, exact `Fraction`s in the JSON):

| $k$ | 36 | 18 | 10 | 6 | $-30$ |
|---|---|---|---|---|---|
| $\delta(5)$ | $91/240=0.379167$ | $1183/7200=0.164306$ | $377/1800=0.209444$ | $637/2880=0.221181$ | $587/2880=0.203819$ |

with $\prod_{7\le q\le10^6}L_q=0.8968012$ and
$\prod_{q>10^6}L_q\in[1-3\times10^{-6},\allowbreak1]$ (since
$0\le1-L_q=\frac{2q-1}{q^2(q-1)}\le\frac3{q^2}$ for $q\ge2$ and
$\sum_{n>Y}n^{-2}\le\sum_{n>Y}\frac1{n(n-1)}=\frac1Y$):

| $k$ | $\delta_\infty$ (estimate) | Phase 40 $\delta_{k,2}$ | difference |
|---|---|---|---|
| 36 | $0.340037$ | 0.34004 | $-2.9\times10^{-6}$ |
| 18 | $0.147349$ | 0.14735 | $-0.6\times10^{-6}$ |
| 10 | $0.187830$ | 0.18783 | $+0.03\times10^{-6}$ |
| 6 | $0.198355$ | 0.19836 | $-5.0\times10^{-6}$ |
| $-30$ | $0.182786$ | 0.18419 | $-1.40\times10^{-3}$ (**correction**, §5.3) |

For $k\in\{36,18,10,6\}$ this is an independent exact-degree
recomputation of the Phase 40 corrected model values: the agreement to
rounding proves (in the tower-model sense) that Phase 40's $(2,3)$ and
$(2,5)$ joint corrections are precisely the $h_3,h_5$ drops of Table 3.2.

**Positivity and monotonicity.** Each $L_q\in(0,1)$ and
$\sum_q(1-L_q)<\infty$, so $\prod_{q\ge7}L_q$ converges to a positive
limit ($\approx0.89680$); with $\delta(5)>0$ explicit above,
$\delta_\infty>0$ for all five $k$ (intervals in the JSON have width
$\approx10^{-6}$). For $y_0\ge5$, $\delta(y_0)$ is decreasing by the
product formula; including $y_0=0,2,3$ the computed values are strictly
decreasing in $y_0$ (also forced by
$\mathrm{FinPass}_{y_0}\supseteq\mathrm{FinPass}_{y_0'}$ for
$y_0\le y_0'$). Hence

$$
\delta(y_0)\ \ge\ \delta_\infty\ \ge\ \delta_\infty/2
\qquad\text{for every }y_0,
$$

giving the uniform constant required by the hypothesis form with
$\delta=\delta_\infty(k)/2$ (worst case $k=18$: $0.0737$). Note the
logic: positivity of the *limit* is proved by the factorisation and the
explicit $\delta(5)>0$, not assumed from set inclusion (inclusion alone
only gives monotonicity of the limits, bounded below by $0$).

**Thresholds.** The condition $\delta(y_0)\ge0.9\,\delta_\infty$ holds
already at $y_0=0$ (and at the first nontrivial threshold $y_0=2$):
since $\delta(y_0)\downarrow\delta_\infty$ from above, it holds for
*every* $y_0$ — the "minimal $y_0$" for this inequality is trivial and
should not be quoted as content. The meaningful closeness thresholds
(first $y_0$ with $\delta(y_0)/\delta_\infty\le\rho$; for $y_0\ge5$ the
ratio is $k$-independent, $(\prod_{q>y_0}L_q)^{-1}$) are:

| $\rho$ | 1.10 | 1.05 | 1.01 |
|---|---|---|---|
| first $y_0$ (all five $k$) | **7** | **11** | **41** |

Selected $\delta(y_0)$ values (full table to $y_0=97$ in the JSON):

| $y_0$ | 36 | 18 | 10 | 6 | $-30$ |
|---|---|---|---|---|---|
| 0 | 1.00000 | 0.50000 | 0.50000 | 0.50000 | 0.50000 |
| 2 | 0.62500 | 0.25000 | 0.31250 | 0.31250 | 0.31250 |
| 3 | 0.41667 | 0.18056 | 0.22569 | 0.24306 | 0.22569 |
| 5 | 0.37917 | 0.16431 | 0.20944 | 0.22118 | 0.20382 |
| 7 | 0.36240 | 0.15704 | 0.20018 | 0.21140 | 0.19481 |
| 11 | 0.35611 | 0.15431 | 0.19671 | 0.20773 | 0.19143 |
| 13 | 0.35172 | 0.15241 | 0.19428 | 0.20517 | 0.18907 |
| 29 | 0.34504 | 0.14952 | 0.19060 | 0.20128 | 0.18548 |
| 97 | 0.34128 | 0.14789 | 0.18852 | 0.19908 | 0.18345 |
| $\infty$ | 0.34004 | 0.14735 | 0.18783 | 0.19836 | 0.18279 |

($\infty$ row rounded to 5 dp from the precise estimates above; for
$k=-30$ it is the corrected value, §5.3.) Empirical check against S2:
$\delta^{\mathrm{emp}}(y_0)$ at $X=10^7$ differs from the table for
$y_0\in\{3,5,7,11,13\}$ by at most $0.00065$ in absolute value over the
four S2 values of $k$ (finite-$X$ error; see JSON).

### 5.3 The $k=-30$ correction (discrepancy with Phase 40, flagged)

Phase 40 §3.3 quotes $\delta_{-30,2}\approx0.18419$ with correction
factor $\times1$: $0.18419=(5/16)\cdot0.58940$ is the *naive* product
$\delta(2)\cdot L_3\cdot L_5\cdots$ with no $(2,3)$/$(2,5)$ joint
correction, based on pairwise empirical ratios
$\mathbb P(C_2\wedge\mathrm{pass}_3)$ and
$\mathbb P(C_2\wedge\mathrm{pass}_5)$ being $\approx1$ at $2\times10^6$.
The exact degrees say otherwise. In Table 3.2, for $k=-30$ and
$v_m=1$ (i.e. $2\in S_4$: $m$ even), the relation
$(\alpha,\beta)=(1,1)$ resp. $(1,2)$ has $a=c^2$ with
$\mathrm{sqf}(c)=15$; it is a true relation iff $15\mid l_{\mathrm{odd}}$
($\sqrt{15}\in\mathbb Q(\zeta_{4l_0})$ iff $15\mid l_0$), dropping
$d_2$ from $4$ to $2$ (resp. $8$ to $4$). E.g. $m=30,n=1$:
$a_1=4$, $a_2=(-30)^{30}$, relation $(1,1)$: $c=2\cdot30^{15}$,
$\mathrm{sqf}(c)=15\mid l$, so $d_2=2$ and
$c_{30,1}=1/(\varphi(60)\cdot15\cdot2)=1/480\approx0.002083$ — twice
the naive $1/960$. This is a **triple** $(2,3,5)$ joint effect: it
requires $15\mid l_{\mathrm{odd}}$, so neither the $(2,3)$ joint
($\delta(3)=0.22569$ agrees with naive exactly) nor the $(2,5)$ joint
alone sees it; Phase 40's pairwise test could not detect it. Evidence:
own literal counts at $X=10^6$ for $k=-30$ give
$c_{30,1}^{\mathrm{emp}}=161/78498=0.002051$ (naive prediction:
$\approx82$ counts) and $c_{30,2}^{\mathrm{emp}}=84/78498=0.001070$ vs
predicted $1/960=0.001042$ (naive $1/1920$); and
$\delta^{\mathrm{emp}}(5)=0.20352$ by inclusion–exclusion from those
counts vs corrected $0.203819$ (naive $0.205347$). Phase 40 S2's sector
ratio at $10^7$ for $k=-30$ is $0.183190$, between the corrected
$0.182786$ (diff $+0.00040$) and the naive $0.18419$ (diff $-0.00100$),
consistent with the corrected value. **Replacement value:**
$\delta_{-30,2}=0.18279$ (to 5 dp), $\delta(5)=587/2880$. Downstream
consequence: none qualitative (positivity and worst-case $k=18$ are
unchanged; any Lean/theory constant quoted from Phase 40 for $k=-30$
should use $0.18279$ or the safe bound $\delta_\infty/2$).

### 5.4 Absolute convergence of the full Möbius sum

For completeness: $\sum_{m,n\ \mathrm{sqf}}c_{m,n}<\infty$ for the five
$k$, since $d_2\ge1$ and
$c_{m,n}\le\prod_{q\ \mathrm{odd},q\mid l}[(q-1)q^{1+\mathbf1[q\mid\gcd]}]^{-1}$,
whose sum over squarefree pairs factorises over odd $q$ (times 4 choices
of 2-parts) as $4\prod_q\bigl(1+\frac{2}{(q-1)q}+\frac1{(q-1)q^2}\bigr)
<\infty$ (local factor $1+O(q^{-2})$). Hence
$\sum_{m,n}\mu(m)\mu(n)c_{m,n}$ is absolutely convergent, its
support-truncated sums are the $\delta(y_0)$, and
$\delta(y_0)\to\sum_{m,n}\mu(m)\mu(n)c_{m,n}=\delta_\infty$ with tail
$O(1/y_0)$ by the product bound of §5.2 (sharper than needed here).

## 6. Chebotarev-identity status: what theorem gives `SplitDensityHyp`?

### 6.1 The precise statement needed

**`SplitDensityHyp` (squarefree form, proposed).** For fixed
$k\in\{36,18,10,6,-30\}$ and every fixed squarefree $m,n\ge1$:

$$
\frac{\mathrm{levelCountFour}(k,X,m,n)}{\pi(X)}
\longrightarrow \frac1{[K_{m,n}:\mathbb Q]}
\qquad(X\to\infty),
$$

with $K_{m,n}$ as in §3 and the degree as in §3.5. (The all-$(m,n)$
form would need the prime-power Kummer degrees for $v_q>1$; the
squarefree form is exactly what §2+§4 consume, since
$\mu(m)\mu(n)=0$ off squarefree pairs and radicals are squarefree.)
By Lemma 3.1 this is, for each fixed $(m,n)$, the statement that
rational primes splitting completely in $K_{m,n}$ have density
$1/[K_{m,n}:\mathbb Q]$ — the **identity conjugacy class** in
$\mathrm{Gal}(K_{m,n}/\mathbb Q)$ (recall $K_{m,n}/\mathbb Q$ is Galois:
splitting field of $\Phi_{2l}(X)(X^{2m}-4)(X^{2n}-k)$).

### 6.2 Correction: $K_{m,n}/\mathbb Q$ need not be abelian

The brief describes $K_{m,n}/\mathbb Q$ as abelian. That is false in
general. Example: $m=n=3$, $k=36$:
$K_{3,3}=\mathbb Q(\zeta_6,\sqrt[3]2,\sqrt[3]6)$ of degree $18$
($\varphi(6)=2$, $[K:\mathbb Q(\zeta_6)]=9$).
$\mathrm{Gal}(K/F)\cong C_3\times C_3$ ($F=\mathbb Q(\zeta_6)$), and
complex conjugation — nontrivial on $F$, fixing the real cube roots —
acts on $\mathrm{Gal}(K/F)$ by inversion on $\mu_3$-components:
$c\tau c^{-1}=\tau^{-1}\ne\tau$ for $\tau$ sending $\sqrt[3]2\mapsto
\zeta_3\sqrt[3]2$. So $\mathrm{Gal}(K_{3,3}/\mathbb Q)$ is the
nonabelian semidirect product $(C_3\times C_3)\rtimes C_2$. In general
$K_{m,n}$ is **metabelian**: Kummer (hence abelian) over the abelian
cyclotomic field $F$, with $\mathrm{Gal}(F/\mathbb Q)\cong(\mathbb Z/2l)^\times$
acting on the Kummer generators through cyclotomic characters.
Consequences: (a) Kronecker–Weber does **not** apply to $K_{m,n}$ over
$\mathbb Q$ (it is not an abelian extension of $\mathbb Q$); an
"abelian Chebotarev via Hecke characters over $\mathbb Q$" argument is
therefore the wrong shape. (b) It does not matter: the identity class
has a proof for arbitrary finite Galois extensions using only the
Dedekind zeta function (§6.3). Full Chebotarev for other classes in
such metabelian extensions would need Artin $L$-functions — not needed
here, and not claimed.

### 6.3 The theorem that gives it: Frobenius density (identity class) via $\zeta_K$ + prime ideal theorem

**Theorem needed (Frobenius density theorem, identity class).** *Let
$K/\mathbb Q$ be a finite Galois extension. Then*
$\#\{p\le X:p\text{ unramified, splits completely in }K\}\sim
\pi(X)/[K:\mathbb Q]$.

*Standard proof route (all inputs classical).* (1) The Dedekind zeta
function $\zeta_K(s)$ has an Euler product over prime ideals of $K$,
extends meromorphically to $\Re s>0$ with a simple pole of positive
residue at $s=1$, and is holomorphic and **nonzero** for
$\Re s\ge1$, $s\ne1$. (2) Wiener–Ikehara applied to
$-\zeta_K'/\zeta_K$ (Dirichlet series
$\sum_{\mathfrak p}\sum_{e\ge1}(\log N\mathfrak p)N\mathfrak p^{-es}$,
nonnegative coefficients, boundary singularity exactly $1/(s-1)$ by
(1)) gives the prime ideal theorem
$\psi_K(x):=\sum_{N\mathfrak p\le x}\log N\mathfrak p\sim x$.
(3) Group $\psi_K(x)$ by the underlying rational prime $p$ with
Frobenius order/residue degree $f$: primes above $p$ contribute
$[K:\mathbb Q]\log p$ at $e=1$ when $f=1$ (split completely), while if
$f\ge2$ every contribution has $N\mathfrak p^e=p^{fe}\ge p^2$, forcing
$p\le\sqrt x$; prime powers $e\ge2$ likewise force $p\le\sqrt x$.
Each $p\le\sqrt x$ contributes $O_K(\log x)$, so the non-split and
higher-power parts are $O_K(\sqrt{x}\log x)=o(x)$. Hence
$[K:\mathbb Q]\sum_{p\le x,\ \mathrm{split}}\log p\sim x$.
(4) Partial summation ($\theta\Rightarrow\pi$, as in the usual PNT
deduction) gives $\pi_{\mathrm{split}}(x)\sim\mathrm{li}(x)/[K:\mathbb
Q]\sim\pi(x)/[K:\mathbb Q]$. $\square$

Applied with $K=K_{m,n}$ (fixed field for fixed $(m,n)$; no uniformity
in $(m,n)$ is needed anywhere in this section) plus Lemma 3.1, this is
exactly `SplitDensityHyp`. Note step (3) is why *only* the identity
class is accessible this way: $\zeta_K$ sees the total weight
$[K:\mathbb Q]\log p$ per rational prime regardless of Frobenius, and
the split primes are isolated purely by norm size ($f=1$ vs $f\ge2$).
No class field theory, no reciprocity laws, and no Artin/Hecke
$L$-functions enter. (For contrast, densities of other Frobenius
classes in $K_{m,n}$ would require twisted prime ideal theorems for
characters of $\mathrm{Gal}(K_{m,n}/F)$ — Hecke characters over the
cyclotomic base — a strictly harder package that this project does
not need.)

### 6.4 Mathlib inventory (checked in this checkout, Mathlib v4.36.0)

Grep/`read` evidence in `.lake/packages/mathlib`:

| Ingredient | Status in Mathlib | Evidence |
|---|---|---|
| Chebotarev density theorem (any class) | **Absent.** Only a wishlist entry | `grep Chebotarev`: sole hit `docs/1000.yaml:1683` (Q1425529 wish list), no declaration |
| Kronecker–Weber / class field theory | **Absent** | `grep Kronecker`: only Kronecker product/delta and Kronecker's theorem on algebraic integers; no abelian-extension classification |
| Dedekind zeta $\zeta_K$ | Defined; residue at $s=1$ **along the real axis only** | `NumberTheory/NumberField/DedekindZeta.lean:50` def; `:78` `tendsto_sub_one_mul_dedekindZeta_nhdsGT` ($\mathcal N[>]1$, real $s$). No other file uses `dedekindZeta` (grep: 13 hits, all in this file) |
| $\zeta_K$ Euler product, continuation to $\Re s\ge1$, nonvanishing on $\Re s\ge1$ | **Absent** | No hits for Euler product over ideals / nonvanishing for `dedekindZeta`; `NumberField/Ideal/Asymptotics.lean` gives ideal *counting* $\sim Cx$ only (used for the residue) |
| Prime ideal theorem $\psi_K(x)\sim x$ | **Absent** | No prime-ideal counting asymptotic found (grep) |
| Wiener–Ikehara Tauberian theorem | **Present** | `NumberTheory/LSeries/WienerIkehara.lean`: `WienerIkehara.tendsto_sum_div` etc. |
| Dirichlet $L$-functions: continuation, nonvanishing on $\Re s\ge1$ | **Present** (over $\mathbb Q$ only) | `LSeries/Nonvanishing.lean`: `DirichletCharacter.LFunction_ne_zero_of_one_le_re`; `LSeries/DirichletContinuation.lean` |
| PNT in arithmetic progressions | **Present** | `LSeries/WeakPNT.lean:157,166`: `Nat.tendsto_card_prime_modEq_mul_log_div_atTop`, `Nat.isEquivalent_card_prime_modEq` (this corrects Phase 40 S3, which audited only `PrimesInAP` infinitude) |
| Hecke characters / $L$-functions over a number field | **Definitions only** | `NumberTheory/NumberField/HeckeLFunction.lean` (134 lines): `HeckeCharacter`, local factors, `LFunction`/`LSeries` defined; no continuation, nonvanishing, or factorisation theorems |
| Cyclotomic fields over $\mathbb Q$ | **Present** | `NumberTheory/Cyclotomic/{Basic,Gal,PrimitiveRoots,CyclotomicCharacter}.lean`: `IsCyclotomicExtension.finrank` $=\varphi(n)$ (:177 PrimitiveRoots), `Polynomial.cyclotomic.irreducible_rat`, Gal abelian / `autEquivPow` |
| Kummer theory | **Single generator only** | `FieldTheory/KummerExtension.lean`: $X^n-a$ irreducibility for odd $n$/odd prime powers (`irreducible_X_pow_sub_C_iff_of_prime_pow_of_ne_two` :172), $\mathrm{Gal}\cong\mu_n$ (`autEquivZmod` :450). Explicit TODOs: even $n$ criteria (:48, :118, :156). No multi-generator correspondence $\Delta\subseteq F^\times/(F^\times)^N$ |
| Frobenius elements | Defined | `AlgHom.IsArithFrobAt`, `arithFrobAt` (`RingTheory/Frobenius.lean`) — existence/uniqueness only, no density |
| Quadratic reciprocity | **Present** | `NumberTheory/LegendreSymbol/QuadraticReciprocity.lean` (`legendreSym.quadratic_reciprocity` :107) |
| Power reciprocity (cubic etc. in cyclotomic fields) | **Absent** | No hits |

### 6.5 Verdict and effort estimate

> **[`SplitDensityHyp` is exactly identity-class Frobenius density
> (for the generally nonabelian, metabelian fields $K_{m,n}$);
> formalizable via the Dedekind-zeta route — prime ideal theorem for
> $K_{m,n}$ + norm-size isolation + partial summation — with no CFT
> input. The abelian/Hecke-character route suggested in the brief is
> both inapplicable ($K_{m,n}/\mathbb Q$ nonabelian in general) and
> unnecessary.]**

Effort estimate for discharging it in Lean (judgment, not a theorem):
the algebraic half — constructing $K_{m,n}$ in Lean, the splitting
criterion (Lemma 3.1), and the degree computation of §3 — needs the
multi-generator Kummer correspondence and even-exponent criteria that
`KummerExtension.lean` explicitly lacks, plus the odd-$q$ injectivity
lemma and quadratic-subfield criteria of §3.3–3.4: a substantial but
bounded algebraic formalization (order $10^3$ lines). The analytic half
— Euler product for `dedekindZeta` as defined, continuation of
$\zeta_K$ to $\Re s\ge1$, nonvanishing there (3-4-1 argument), and the
Wiener–Ikehara deduction of the prime ideal theorem — is the main
cost: a self-contained analytic number theory project for general
number fields (order several $10^3$ lines; Mathlib currently supplies
only the real-axis residue, the Tauberian theorem, ideal counting, and
the $\mathbb Q$-base Dirichlet theory). No step requires class field
theory. Recommendation for the Lean chain: keep `SplitDensityHyp`
(squarefree form) as a named hypothesis sibling to `FinPassHypFour`,
with $c_{m,n}$ *defined* by the degree formula of §3.5 once the fields
exist in Lean; §2+§4 then give `FinPassHypFour` with $\delta=\delta_\infty/2$
at $y_0=5$ as a proved conditional implication. The remaining open
analytic input for Erdős 479 is still the intermediate-$\ell$ upper
bound (Phase 40 §4.5 / Phase 41 UB), which this note does not address.

## 7. Computational evidence **[COMPUTED]**

Script: `research/phase43/computational/phase43_s1_split_theory.py`
(stdlib only; rerun `python research\phase43\computational\phase43_s1_split_theory.py`;
runtime $\approx$2 s). It (i) computes $[K_{m,n}:\mathbb Q]$ by the
rank/kernel criteria of §3 directly from prime-exponent vectors
(odd-$q$ ranks over $\mathbb F_q$; 2-part kernel over
$\mathbb Z/2\times\mathbb Z/4$ via the fourth-power criterion),
(ii) asserts the Table 3.2 simplification and the §3.3 odd-part
simplification on all tested pairs, (iii) evaluates $\delta(y_0)$ by
direct exact subset sums ($y_0\le13$) and by the §5.1 DP (asserted
equal; asserted equal to $\delta(5)\prod_{7\le q\le y_0}L_q$),
(iv) computes $\delta_\infty$ via $\delta(5)\cdot\prod_{7\le q\le10^6}L_q$
with the interval of §5.2, and (v) validates against S2's
`phase43_split.json` (identity exactness flag, $10^7$ level counts)
and an own $k=-30$ count pass at $10^6$. Headline outputs are quoted
in §0, §3.5, §5.2–5.3. Finite computations are evidence for the
formulas, not substitutes for the proofs in §2–§3 and §5.1–5.2.

## Appendix A. Degree matrices $d(m,n)=[K_{m,n}:\mathbb Q]$ **[COMPUTED]**

Rows $m$, columns $n$, for $(m,n)\in\{1,2,3,5,6,10,15,30\}^2$
($c_{m,n}=1/d(m,n)$; full squarefree-$\le30$ table in the JSON).

$k=36$:
```
m\n  1    2    3    5    6    10   15   30
1    1    4    6    20   24   80   120  480
2    4    8    24   80   24   160  480  480
3    6    24   18   120  72   480  360  1440
5    20   80   120  100  480  400  600  2400
6    24   24   72   480  72   480  1440 1440
10   80   160  480  400  480  800  2400 2400
15   120  480  360  600  1440 2400 1800 7200
30   480  480  1440 2400 1440 2400 7200 7200
```

$k=18$:
```
1    2    8    12   40   48   160  240  960
2    4    8    24   80   48   160  480  960
3    12   48   36   240  144  960  720  2880
5    40   160  240  200  960  800  1200 4800
6    24   48   72   480  144  960  1440 2880
10   80   160  480  400  960  800  2400 4800
15   240  960  720  1200 2880 4800 3600 14400
30   480  960  1440 2400 2880 4800 7200 14400
```

$k=10$:
```
1    2    8    12   40   48   160  240  960
2    8    16   48   80   96   160  480  960
3    12   48   36   240  144  960  720  2880
5    40   160  240  200  960  800  1200 4800
6    48   96   144  480  288  960  1440 2880
10   80   160  480  400  960  800  2400 4800
15   240  960  720  1200 2880 4800 3600 14400
30   480  960  1440 2400 2880 4800 7200 14400
```

$k=6$:
```
1    2    8    12   40   48   160  240  960
2    8    16   24   160  48   320  480  960
3    12   48   36   240  144  960  720  2880
5    40   160  240  200  960  800  1200 4800
6    24   48   72   480  144  960  1440 2880
10   160  320  480  800  960  1600 2400 4800
15   240  960  720  1200 2880 4800 3600 14400
30   480  960  1440 2400 2880 4800 7200 14400
```

$k=-30$:
```
1    2    8    12   40   48   160  240  960
2    8    16   48   160  96   320  480  960
3    12   48   36   240  144  960  720  2880
5    40   160  240  200  960  800  1200 4800
6    48   96   144  480  288  960  1440 2880
10   160  320  480  800  960  1600 2400 4800
15   240  960  720  1200 2880 4800 3600 14400
30   480  960  1440 2400 2880 4800 7200 14400
```

## Appendix B. Reproducibility and references

- S1 script/output: `research/phase43/computational/phase43_s1_split_theory.py`,
  `phase43_s1_split_theory.json` (degree tables, $d_2$ table,
  $\delta(y_0)$ exact + DP, $\delta_\infty$ intervals, thresholds,
  S2-validation and $k=-30$ empirical summaries). Python 3.15.2,
  stdlib only, $\approx$2 s.
- S2 data used for validation: `research/phase43/computational/phase43_split.py`
  /`.json`, `research/phase43/PHASE43_SPLIT_DATA.md` (exact identity at
  100 combinations; empirical $c_{m,n}$ to $10^7$).
- Phase 40 S1: `research/phase40/PHASE40_SECTOR_THEORY.md` (§§1–3:
  $j=2$ sector, double Möbius sum, $\delta_{k,2}$ local factors with
  $(2,3)$/$(2,5)$ corrections, GRH audit); S2 sector census
  `PHASE40_SECTOR_DATA.md` (ratio at $10^7$ for $k=-30$: $0.183190$);
  S3 red team `PHASE40_SECTOR_REDTEAM.md` §3 (Mathlib Chebotarev absent
  — still true; its PNT-in-AP remark is superseded by
  `WeakPNT.lean` in this checkout, §6.4).
- Phase 41: `research/phase41/PHASE41_UB_THEORY.md` (§6: FinMain via
  fixed-field Chebotarev, $c_{m,n}=1/[K_{m,n}:\mathbb Q]$ quoted there
  without the degree computation supplied here);
  `ProofGen/Erdos479/Phase41UB.lean` (`levelCountFour` :135,
  `finPassFour` :354, `FinPassHypFour` :598).
- Standard theorems used by name: Kummer correspondence (exponent $N$
  over a field containing $\mu_N$, prime-power decomposition §3.2);
  Kronecker–Weber/conductor–discriminant for quadratic subfields of
  cyclotomic fields (§3.4); Chebotarev density theorem, identity class
  (Frobenius), via Dedekind zeta + Wiener–Ikehara + prime ideal theorem
  (§6.3, route only — not proved here, and absent from Mathlib).
- Mathlib files cited in §6.4 are in `.lake/packages/mathlib/Mathlib/`
  (v4.36.0 pin) with line numbers as read in this session.
