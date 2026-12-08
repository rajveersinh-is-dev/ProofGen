# Phase 18 (S5) — Primitive-Divisor Attempts (New Routes) for $k=18,36$

**Scope.** No Lean files were edited. This note makes new attempts to prove
$\omega(p)\ge1$ for infinitely many admissible primes $p$ for the specific even
values $k=18$ (primary) and $k=36$, by (a) auxiliary-sequence/Dirichlet forcing
with prescribed primitive divisors of $\Phi_{pt}(4)$, (b) size/order counting
under the assumption $\omega(p)=0$, and (c) a computational census. Phase 17 S5
(`PHASE17_ZSIGMONDY_ROUTE.md`) is taken as proved background: its fixed-$t$
refutation is re-derived here only where $t$ grows or $p$ is prescribed in a
new way. Every substantive claim is labelled
`[PROVED]` / `[CONDITIONAL]` / `[COMPUTED]` / `[HEURISTIC]` / `[REFUTED]` /
`[OPEN]`. No web search was used.

**Verdict (up front).** `[OPEN]` No unconditional route to
$\omega(p)\ge1$ infinitely often was found for $k=18$ or $k=36$.
`[REFUTED]` as unconditional routes: fixed $t$ (any fixed $t$, explicit bounds
§1.3); fixing $q$ and choosing $p$ by Dirichlet in $p\equiv\alpha_q\pmod{e_q}$
with extra congruences (§1.2: admissibility-in-AP and the bound $p<q$ are both
missing); the bootstrapped Phase 9 construction with exponent $=p$ and
$B_1\ge p$ (§1.5: the Phase 9 modulus satisfies $M(B_1)>B_1+1\ge p+1$, so
$p\equiv-1\pmod{M(B_1)}$ is impossible). `[CONDITIONAL]` Sufficient inputs are
isolated exactly in §4: infinitely many type-A pairs (HD-type), or infinitely
many variable-$t$ type-B triples, or a uniform budget bound
$\sum(\mu_q-1)_+\log q+\text{(cancellation excess)}<0.386\,p$ (§2.3), or
$abc$ (Phase 17 S4, recalled in §4).

Deliverables:

- `research/phase18/PHASE18_PRIMITIVE_ROUTE.md` (this file)
- `research/phase18/computational/phase18_primitive.py`
- `research/phase18/computational/phase18_primitive.json`

## 0. Notation and the exact dictionary

Fix $k\in\{18,36\}$. For an odd prime $p\nmid k$ put
$d_p=\operatorname{ord}_p(4)$,
$P_k=\{p:\operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}$ (admissible),
$a_p$ the value in $[0,d_p)$ with $4^{a_p}\equiv k\pmod p$,
$N_p=4^p-k$, $\omega(p)=\#\{q\text{ prime}:q\mid N_p,\ q>p\}$.
For an odd prime $q\nmid4$ put $e_q=\operatorname{ord}_q(4)$; if
$k\in\langle4\rangle\pmod q$ let $\alpha_q\in[0,e_q)$ be defined by
$4^{\alpha_q}\equiv k\pmod q$. Then `[PROVED]` (Phase 12 dictionary, restated)

$$q\nmid k\ \text{and}\ q\mid 4^p-k \iff k\in\langle4\rangle\pmod q\ \text{and}\ p\equiv\alpha_q\pmod{e_q}. \tag{0.1}$$

Facts used throughout `[PROVED]`:
$d_p\mid(p-1)/2<p$ (since $4^{(p-1)/2}=2^{p-1}\equiv1\pmod p$), so the condition
$q\nmid d_p$ in some definitions of $\omega$ is redundant for $q>p$;
$v_2(N_p)=v_2(k)$, i.e. $1$ for $k=18$ and $2$ for $k=36$, for $2p>v_2(k)$;
$N_p\equiv4-k\pmod p$ (Fermat), so $p\nmid N_p$ for $p>|k-4|$ ($p>14$ for
$k=18$, $p>32$ for $k=36$); every odd $q\mid N_p$ satisfies $q\nmid k$ and the
order formula $\operatorname{ord}_q(k)=e_q/\gcd(e_q,p)$, giving the Phase 17
partition: **type A** ($p\nmid e_q$, $\operatorname{ord}_q(k)=e_q$, $q\in P_k$)
vs **type B** ($p\mid e_q$, $\operatorname{ord}_q(k)=e_q/p$, $p\mid q-1$,
$q\ge2p+1>p$). Also $e_q\mid(q-1)/2$ for every odd $q$ (same $2$-power reason).

## 1. (a) Auxiliary-sequence primitive divisors with $p$ prescribed by congruences

### 1.1 The exact forcing conditions `[PROVED]`

**Theorem F.** Let $k\in\{18,36\}$, $p$ an odd prime, $p\nmid k$, $t\ge1$,
$p\nmid t$, and $q$ an odd prime with $q\nmid pt$ and
$\operatorname{ord}_q(4)=pt$ (e.g. $q\mid\Phi_{pt}(4)$, $q\nmid pt$, by the
standard lemma that $q\mid\Phi_n(4)$ and $q\nmid n$ imply
$\operatorname{ord}_q(4)=n$). Then:

- $q>p$ is automatic: $pt\mid q-1$, so $q\ge pt+1>p$ `[PROVED]`;
- $q\mid4^p-k$ holds **iff all of** the following hold `[PROVED]`:
  - (F1) $\Phi_t(k)\equiv0\pmod q$, equivalently $\operatorname{ord}_q(k)=t$
    ($q\nmid t$ here, so no ramification exception);
  - (F2) $\log_{4^p}(k)=1$ in the unique subgroup of order $t$ of
    $(\mathbf Z/q\mathbf Z)^\times$, i.e. $k\equiv4^p\pmod q$ (not merely
    $k\equiv(4^p)^j$ for some $j\in(\mathbf Z/t\mathbf Z)^\times$);
  - concisely, for $t>1$: **$\alpha_q=p$ exactly**, since
    $\alpha_q<pt$ and $\alpha_q\equiv p\pmod{pt}$ by (0.1);
    for $t=1$: $\alpha_q=0$ (i.e. $q\mid k-1$).

*Proof.* $x:=4^p\bmod q$ has order exactly $t$ (as $4$ has order $pt$ and
$p\nmid t$), and $4^p\equiv k$ iff $k\equiv x$. If $k\equiv x$ then
$\operatorname{ord}_q(k)=t$, i.e. (F1). Conversely (F1) says $k$ lies in the
unique subgroup $H_t$ of order $t$ in the cyclic group
$(\mathbf Z/q\mathbf Z)^\times$; $x$ generates $H_t$, so
$k\equiv x^j$ for a unique $j\in(\mathbf Z/t\mathbf Z)^\times$, and
$q\mid4^p-k$ iff $j=1$, which is (F2). The $\alpha_q$ form is (0.1) with
$e_q=pt$. $\square$

So a prescribed primitive divisor $q\mid\Phi_{pt}(4)$ is forced to divide
$4^p-k$ exactly under (F1)+(F2) plus $p\in P_k$. Everything below is an attempt
to arrange (F1), (F2), $p\in P_k$, $q>p$ by choosing $p$ through congruences
(Dirichlet) and $t=t(p)$ from $p$-dependent data. The recurring break is that
(F2)/$\alpha_q=p$ is an equality of integers $<pt$ depending on the discrete
logarithm modulo $q$, whereas a congruence on $p$ modulo a chosen modulus $M$
only restricts $p\bmod M$.

### 1.2 Attempt A: fix $q$ (type A), choose $p$ by Dirichlet with extra congruences — `[REFUTED]` as stated, `[OPEN]` ingredients

Fix an odd prime $q\nmid k$ with $k\in\langle4\rangle\pmod q$,
$\gcd(\alpha_q,e_q)=1$ (so $q\in P_k$, type A when $\gcd(e_q,p)=1$).
Exact conditions for this $q$ to witness $\omega(p)\ge1$ `[PROVED]` by (0.1):

- (A1) $p$ odd prime, $p\nmid k$;
- (A2) $p\equiv\alpha_q\pmod{e_q}$ — this alone gives $q\mid4^p-k$;
- (A3) $p<q$ — needed for $q$ to be counted by $\omega(p)$;
- (A4) $p\in P_k$ (admissibility; a condition modulo $p$ itself).

Extra congruences *can* be imposed compatibly: for any modulus $M_2$ coprime
to $e_q$ and coprime residue $r\bmod M_2$, CRT gives a residue class modulo
$e_qM_2$ satisfying (A2) and $p\equiv r\pmod{M_2}$, and Dirichlet gives
infinitely many primes in it `[PROVED]` (classical Dirichlet; the combined
residue is coprime to $e_qM_2$ because $\gcd(\alpha_q,e_q)=1$ and
$\gcd(r,M_2)=1$). **Where it breaks, exactly:**

1. **(A3) fails for Dirichlet output.** Dirichlet primes in the AP are
   unbounded; Linnik's theorem (classical `[PROVED]`) gives a prime
   $\ll (e_qM_2)^L$ for an absolute $L$, which is $<q$ only if
   $e_q^L\ll q$. Since $e_q\mid(q-1)/2$, this needs $e_q<q^{1/L}$ up to
   constants. Bounded $e_q$ gives only finitely many $q$ (`[PROVED]`:
   $q\mid4^{e_q}-1$); infinitely many $q\in P_k$ with $e_q$ polylogarithmic
   (or $<q^{1/L}$) in $q$ is `[OPEN]`. For fixed $q$ there are only
   $\approx q/e_q$ integers $<q$ in the class (A2), none guaranteed prime,
   let alone admissible.
2. **(A4) is not forced by any congruence on $p$.** In particular the
   Phase 9 condition $p\equiv-1\pmod{M}$ does **not** make $p$ admissible:
   in the Phase 9 proof (audited in Phase 10, `w1_progF_phase9_audit.md` §3.3)
   $\equiv-1\pmod M$ is imposed on the *exponent* prime $Q$, and admissibility
   is concluded for a prime *divisor* $p$ of $4^Q-k$ via
   $\gcd(Q,\operatorname{ord}_p(4))=1$ — a relation between $Q$ and $p$, not a
   property of $Q$ `[PROVED]` (logical form of that proof). Illustrative
   `[COMPUTED]` counterexamples for a Phase-9-shaped modulus
   $120=\prod_{r\in\{3,5\}}r^{v_r(c)+1}(r-1)$ ($c=1-4k$, $v_3(c)=v_5(c)=0$ for
   both $k$): $599\equiv-1\pmod{120}$ is prime with
   $\operatorname{ord}_{599}(4)=299\ne23=\operatorname{ord}_{599}(18)$;
   $239\equiv-1\pmod{120}$ is prime with
   $\operatorname{ord}_{239}(4)=119\ne17=\operatorname{ord}_{239}(36)$.
   (This modulus is truncated at $5$ for illustration; no claim is made about
   the full Phase 9 modulus $M(B_1)$, $B_1\ge|c|$.) Admissible primes in a
   prescribed AP modulo $e_q$, below $q$, is an HD-type equidistribution
   statement: `[OPEN]`.

### 1.3 Attempt B: fixed $t$ primitive divisors of $\Phi_{pt}(4)$ — `[REFUTED]` (infinite route)

By Theorem F, (F1) gives $q\mid\Phi_t(k)$, so $pt<q\le|\Phi_t(k)|$ and
$p\le(|\Phi_t(k)|-1)/t$ `[PROVED]` (Phase 17 Lemma 2.1, re-derived for
$k=18,36$). Explicit finite bounds `[COMPUTED]` (exact $\Phi_t(k)$):

| $t$ | $k=18$: $\Phi_t(18)$ (bound on $p$) | $k=36$: $\Phi_t(36)$ (bound on $p$) |
|---:|---:|---:|
| 1 | 17 (16) | 35 (34) |
| 2 | 19 (9) | 37 (18) |
| 3 | 343 (114) | 1333 (444) |
| 4 | 325 (81) | 1297 (324) |
| 5 | 111151 (22230) | 1727605 (345520) |
| 6 | 307 (51) | 1261 (210) |

Remarks `[PROVED]`: $j=1$ in (F2) is automatic iff $\varphi(t)=1$, i.e.
$t\in\{1,2\}$ (unique subgroup element); $\varphi(t)=2$ ($t=3,4,6$) leaves
$j=\pm1$. All are fixed $t$, hence refuted for an infinite route by the table
(formula above for every fixed $t$). The $t=5$ bound for $k=36$ exceeds the
computational range but is still a finite bound per fixed $t$.

### 1.4 Attempt C: variable $t=t(p)$ from $p$-dependent data — `[OPEN]`; candidate set is finite per $t$ `[PROVED]`

Let $t=t(p)$ be any function of $p$-dependent data (e.g. $t=d_p$, $t=a_p$,
$t=p$). Necessary conditions `[PROVED]`:

- $t\to\infty$ along any infinite subfamily: if $t$ is bounded, §1.3 bounds
  $p$ for each value, so only finitely many $p$ occur. Quantitatively,
  $(p-1)^{\varphi(t)}\le|\Phi_t(k)|\le(k+1)^{\varphi(t)}$ (each
  $|k-\zeta|\in[k-1,k+1]$) and $pt<|\Phi_t(k)|$ force
  $\log p+\log t<\varphi(t)\log(k+1)$, so $\varphi(t)\to\infty$, hence
  $t\to\infty$.
- **Finite candidate reformulation.** For fixed $t$ there are only finitely
  many pairs $(p,q)$ satisfying Theorem F: $q$ must divide the fixed nonzero
  integer $\Phi_t(k)$ (so $(k-1)^{\varphi(t)}\le|\Phi_t(k)|$ is finite per
  $t$) with $\operatorname{ord}_q(k)=t$ and $t\mid e_q$, and then
  $p=e_q/t$ is *determined* by $(t,q)$. Hence the set of possible $p$ for
  this $t$ is the finite set $\{e_q/t:q\mid\Phi_t(k),\
  \operatorname{ord}_q(k)=t,\ t\mid e_q,\ \alpha_q=e_q/t\}$. `[PROVED]`
  Choosing $p$ by Dirichlet first therefore does not create a pair: $p$ is a
  coordinate of a pre-existing candidate triple $(t,q,p)$. An infinite route
  needs infinitely many triples with $p=e_q/t$ prime, admissible, and
  $\alpha_q=p$ (the $j=1$ condition (F2)): `[OPEN]`.
- No congruence on $p$ modulo a chosen $M$ can force (F2): prescribed
  $q\mid\Phi_{pt}(4)$ with $t=t(p)$ means $q$ itself depends on $p$, and
  $\alpha_q=p$ is an integer equality $<pt$, not a congruence class of $p$.
  Bang–Zsigmondy supplies $q$ with $\operatorname{ord}_q(4)=pt$ (primitivity)
  but never the discrete logarithm $j$ `[PROVED]` (statement of what
  Zsigmondy controls). Heuristically `[HEURISTIC]` $j$ is uniform in
  $(\mathbf Z/t\mathbf Z)^\times$, so $\Pr[j=1]=1/\varphi(t)\to0$; e.g. for
  $t=p$ ($e_q=p^2$) the probability is $\approx1/(p-1)$. Uniformity/`$j=1$ infinitely often' is `[OPEN]` (varying-field Kummer/Chebotarev).

### 1.5 Attempt D: bootstrapped Phase 9 (exponent $=p$ itself, $p\equiv-1\pmod{M(B_1)}$) — `[REFUTED]` for $B_1\ge p$

Phase 9 (`admissibleFourPrimes_infinite`, Lean-audited Phase 10): with
$c=1-4k$, $B_1=\max(B,|c|,2)$,
$M(B_1)=\prod_{3\le r\le B_1,\ r\ \text{prime}}r^{v_r(c)+1}(r-1)$ and a prime
exponent $Q\equiv-1\pmod{M(B_1)}$, every prime divisor of
$N_Q=(4^Q-k)/(2^{v_2(k)}|c|)$ exceeds $B_1$, and some prime divisor
$q\mid N_Q$ has $q\not\equiv1\pmod Q$, hence
$\gcd(Q,\operatorname{ord}_q(4))=1$ and $q\in P_k$ `[PROVED]` (Phase 9 proof).
New self-application attempt: take $Q=p$ admissible and $B\ge p$ (so
$B_1\ge p$), hoping the produced $q$ satisfies $q>B_1\ge p$ and
$q\mid4^p-k$, i.e. $q$ witnesses $\omega(p)\ge1$ (type A, since
$p\nmid\operatorname{ord}_q(4)$). It needs in addition $p\equiv-1\pmod{M(B_1)}$.

**Lemma D1.** `[PROVED]` For $k\in\{18,36\}$ ($|c|=71,143$) and $B_1\ge|c|$,
$M(B_1)>B_1+1$.

*Proof.* Let $r$ be the largest prime $\le B_1$; $r\ge71$ since $71\le B_1$.
$M(B_1)$ is a product of positive integers including the $r$-factor
$r^{v_r(c)+1}(r-1)\ge r(r-1)$, so $M(B_1)\ge r(r-1)$.
By Bertrand's postulate (classical) there is a prime between $r$ and $2r$,
so the next prime after $r$ is $<2r$ and $B_1<2r$.
For $r\ge71$, $r(r-1)>2r+1>B_1+1$. $\square$

Hence $M(B_1)\mid p+1$ with $0<p+1\le B_1+1<M(B_1)$ is impossible:
`[REFUTED]` for $B_1\ge p$. The variant $B_1<p$ (so $M(B_1)\mid p+1$ is
arithmetically possible) only forces prime divisors $>B_1$, and the produced
admissible $q$ may lie in $(B_1,p]$, which does not count for $\omega(p)$;
excluding $q\le p$ is exactly the smoothness problem of §2: `[OPEN]`.
Additionally $p$ admissible *and* $p\equiv-1\pmod{M(B_1)}$ is
admissible-in-AP: `[OPEN]` (§1.2(2)).

### 1.6 Attempt E: fix $q$, type-B seed $p=\alpha_q$ — characterization `[PROVED]`, existence `[OPEN]`

**Lemma E1.** `[PROVED]` Fix $q\nmid k$ with $\alpha_q$ defined. If prime $p$
gives a type-B divisor ($p\mid e_q$ and $p\equiv\alpha_q\pmod{e_q}$), then
either ($\alpha_q=0$ and $p=e_q$ is prime), or ($p=\alpha_q<e_q$ and
$\alpha_q\mid e_q$). In particular at most one type-B $p$ per $q$ (for
$\alpha_q>0$).

*Proof.* $p\mid e_q$ gives $p\le e_q$. If $p<e_q$, then
$\alpha_q\equiv p\pmod{e_q}$ with $0\le\alpha_q<e_q$ forces $\alpha_q=p$.
If $p=e_q$ then $\alpha_q\equiv0$, so $\alpha_q=0$. $\square$

The $\alpha_q=0$ case means $q\mid k-1$: $k=18$: $q=17$, $e_{17}=4$ not prime,
no case; $k=36$: $q\in\{5,7\}$, $e_5=2$, $e_7=3$ (the $p=3$ case has $3\mid k$,
so $p\notin P_k$; $p=2$ is excluded) — finitely many, no infinite route
`[PROVED]`. For $\alpha_q>0$ an infinite type-B route needs infinitely many
$q$ with $\alpha_q$ prime, $\alpha_q\mid e_q$, and $\alpha_q\in P_k$
(`[OPEN]`). Computed seeds ($q\le10^6$) are in §3.4: none admissible for
either $k$ `[COMPUTED]`, matching the zero type-B trial incidences.

| Attempt | Forcing imposed | Exact break |
|---|---|---|
| A fix $q$ type A + Dirichlet (§1.2) | $p\equiv\alpha_q\ (e_q)$ (+ extra AP) | (A3) $p<q$: Linnik needs $e_q\ll q^{1/L}$; (A4) admissible-in-AP `[OPEN]` |
| B fixed $t$ (§1.3) | $q\mid\Phi_{pt}(4)$ primitive | (F1) $\Rightarrow q\mid\Phi_t(k)$, $p$ bounded `[REFUTED]` |
| C $t=t(p)$ variable (§1.4) | primitivity $\operatorname{ord}_q(4)=pt$ | (F2) $j=1$/$\alpha_q=p$ never supplied; candidates finite per $t$, $p=e_q/t$ pinned `[OPEN]` |
| D bootstrap Phase 9 (§1.5) | $p\equiv-1\ (M(B_1))$, $B_1\ge p$ | $M(B_1)>B_1+1\ge p+1$ `[REFUTED]`; $B_1<p$ leaves $q\le p$ `[OPEN]` |
| E fix $q$ type B (§1.6) | $p\mid e_q$, $p\equiv\alpha_q\ (e_q)$ | forces $p=\alpha_q$; infinitely many admissible seeds `[OPEN]` |

## 2. (b) Size/order counting under $\omega(p)=0$

Fix admissible $p\in P_k$ large ($p>32$ suffices for both $k$ below) and assume
$\omega(p)=0$. Write $d_i,e_i$ carefully: for distinct odd prime
$q_i\mid N_p$ let $d_i:=e_{q_i}=\operatorname{ord}_{q_i}(4)$,
$\alpha_i:=\alpha_{q_i}$, $\beta_i:=v_{q_i}(N_p)$ (exponent in $N_p$).

### 2.1 Structural package `[PROVED]`

1. **Factorisation.** $4^p-k=2^{v_2(k)}\prod_iq_i^{\beta_i}$ with
   $v_2(k)=1$ ($k=18$) / $2$ ($k=36$); every $q_i<p$ (since $q_i\le p$ by
   $\omega(p)=0$ and $p\nmid N_p$ for $p>|k-4|$), $q_i\nmid k$, $q_i\in P_k$
   (type A: if $p\mid d_i$ then $q_i\ge2p+1>p$, contradiction), and
   $\gcd(\alpha_i,d_i)=1$.
2. **Congruences / modulus $L$.** $p\equiv\alpha_i\pmod{d_i}$ for all $i$
   (by (0.1)); hence $\alpha_i\equiv\alpha_j\pmod{\gcd(d_i,d_j)}$ for all
   $i,j$ `[PROVED]` (both $\equiv p$). With $L=\operatorname{lcm}_i d_i$ the
   system is a single residue class $p\equiv A\pmod L$ (generalised CRT;
   pairwise compatibility is necessary and sufficient) `[PROVED]` (classical
   CRT). Also $\gcd(p,L)=1$ (each $d_i<p$ and $\gcd(\alpha_i,d_i)=1$ gives
   $\gcd(p,d_i)=1$) — automatic, no new restriction. If $L>p$ the class
   representative may be $p$ itself, so $L$ imposes no size contradiction;
   $L$ can a priori be as large as $\operatorname{lcm}(1,\dots,(p-1)/2)$.
   Each $d_i\mid(q_i-1)/2$.
3. **Residue of $p$ in the exponent.** Write $p=\alpha_i+d_i t_i$,
   $t_i\in\mathbf Z_{\ge1}$ ($t_i=0$ would give $p=\alpha_i<d_i\le q_i-1<p$,
   impossible). Modulo $p$: $2^{v_2(k)}\prod_iq_i^{\beta_i}\equiv4-k\pmod p$
   `[PROVED]` (Fermat) — one satisfiable congruence in the $\beta_i$.
4. **$t_i$ are determined by $p$:** $\alpha_i\equiv p\pmod{d_i}$ is the
   remainder of $p$ on division by $d_i$; smoothness says
   $\log_4(k)\bmod q_i$ equals that remainder, with $\gcd(\alpha_i,d_i)=1$.

### 2.2 LTE valuations: the strongest per-prime bound `[PROVED]` (modulo classical LTE)

**Lemma L.** Let $q=q_i$, $d=d_i$, $\alpha=\alpha_i$, $p=\alpha+dt$, $t\ge1$,
$\mu=v_q(4^\alpha-k)$ (finite: $4^\alpha\ne k\in\{18,36\}$),
$\nu=v_q(4^d-1)\ge1$, $\beta=v_q(N_p)$. Then
$4^p-k=4^\alpha((4^d)^t-1)+(4^\alpha-k)$ with the two summands of valuations
$\nu+v_q(t)$ (LTE, $q$ odd, $q\mid4^d-1$) and $\mu$. Hence `[PROVED]`

- if $\mu\ne\nu+v_q(t)$: $\beta=\min(\mu,\nu+v_q(t))\le\mu$;
- if $\mu=\nu+v_q(t)$: $\beta\ge\mu$, and $\beta>\mu$ only via cancellation,
  which forces $v_q(t)=\mu-\nu$ and a specific congruence on the unit part
  of $t$ modulo $q^{\beta-\mu+1}$ (expansion of $(4^d)^t-1$);
- in all cases $\beta\le\mu+\text{excess}$ with $\text{excess}:=(\beta-\mu)_+\ge0$
  zero unless cancellation occurs.

Also $q^\mu\le|4^\alpha-k|<4^d+|k|$ and $q^\nu\le4^d$, so
$\mu\log q,\nu\log q<d\log4+O(1)$ `[PROVED]` (each $q$-power divides a nonzero
integer of that size) — but $d$ can be $\approx p/2$, so this is useless
uniformly without an average bound.

### 2.3 The budget inequality and the exact missing bound `[PROVED]` implication; bounds `[OPEN]`

From §2.1(1) and Lemma L, $\omega(p)=0$ implies `[PROVED]`

$$\log|N_p|=(2\log2)p+o(1)\approx1.386\,p
\ \le\ v_2(k)\log2+\sum_i\log q_i+\sum_i(\mu_i-1)_+\log q_i
+\sum_i\text{excess}_i\log q_i,$$

with $\sum_i\log q_i\le\theta(p)=\sum_{q\le p}\log q=(1+o(1))p$ (prime number
theorem, classical `[PROVED]`). Therefore smoothness **requires**

$$\sum_i(\mu_i-1)_+\log q_i+\sum_i\text{excess}_i\log q_i
\ \ge\ (2\log2-1)p-o(p)\approx0.386\,p. \tag{2.1}$$

`[CONDITIONAL]` theorem (proved implication): *if* for a given admissible $p$
the $\mu$-excess plus cancellation-excess total is $<0.386\,p-o(p)$ (in
particular if all $\mu_i\le1$ and no cancellation excess), then
$\omega(p)\ge1$. The optimistic per-prime bound $\beta_i\le1+v_{q_i}(t_i)$
summed over *all* $q\le p$ gives only $\theta(p)+\pi(p)\log p\approx2p>1.386p$:
no contradiction `[PROVED]` (arithmetic). Even $\beta_i\le\mu_i$ (no
cancellation) does not close the gap without controlling $\mu_i\ge2$.

**Split attempt (partial `[PROVED]`, gap `[OPEN]`).** For $d_i\le y$: $q_i$ is a
prime divisor of $\Phi_{d_i}(4)$ of exact order $d_i$, so the count of such
$q_i$ is $\le\sum_{d\le y}\log_3|\Phi_d(4)|\le\sum_d\varphi(d)\log5/\log3=O(y^2)$,
and each contributes $\mu_i\log q_i<d_i\log4+O(1)\le y\log4+O(1)$: total
$O(y^3)$, negligible for $y=o(p^{1/3})$ `[PROVED]`. For $d_i>y$ the same bound
allows $\approx p\log4$ per prime: no improvement `[OPEN]` (this is where
Wieferich-type primes $q^2\mid4^{\alpha_q}-k$ with $\alpha_q$ large would enter).

**Uniform $\mu_i\le1$ is false as stated** `[COMPUTED]` counterexamples
(§3.3): $k=36$, $q=71$ has $\mu=2$ ($4^{17}\equiv36\pmod{71^2}$,
$\not\equiv\pmod{71^3}$) and $q=1093$ has $\nu=2$
($4^{182}\equiv1\pmod{1093^2}$, $\not\equiv\pmod{1093^3}$); both are hit primes
in §3. Cancellation excess also occurs in range (§3.3, e.g. $k=36$, $p=983$,
$q=13$, $\beta=3>\min(\mu,\nu+v_q(t))=1$). But (2.1) needs a *total* of
$0.386p$ from such exceptions; in range they are rare/small (§3.3). Whether
$\sum_{q\le p}(\mu_q-1)_+\log q=o(p)$ (and similarly for cancellation excess,
which needs $t_i$ in specific classes mod $q_i^{s}$) is `[OPEN]` — this is
precisely a Wieferich-prime distribution bound, not known.

### 2.4 Order lifting modulo $q_i^{\beta_i}$ `[PROVED]` structure, `[OPEN]` bound

Let $D_i=\operatorname{ord}_{q_i^{\beta_i}}(4)$ and
$A_i=\log_4(k)\bmod q_i^{\beta_i}$ (exists because $q_i^{\beta_i}\mid4^p-k$).
Then $p\equiv A_i\pmod{D_i}$, $d_i\mid D_i\mid q_i^{\beta_i-1}(q_i-1)$, and
$D_i/d_i$ is a power of $q_i$ `[PROVED]` (standard lifting for odd prime
powers; if $\nu_i=1$ then $D_i=d_iq_i^{\beta_i-1}$ or a divisor with one fewer
$q_i$-factor in the exceptional initial step — in all cases the $q_i$-part
growth is controlled by $\nu_i$). If $D_i>p$ then $A_i=p$ exactly: a large
exponent $\beta_i$ forces the discrete log modulo $q_i^{\beta_i}$ to be the
small integer $p$, a Hensel-type coincidence. No unconditional bound excluding
this (it is the same cancellation/Wieferich gap as §2.3) `[OPEN]`.

**Conclusion of (b).** `[PROVED]` smoothness forces the package §2.1–2.2 and
the budget requirement (2.1); `[OPEN]` no congruence ($L$, mod $p$, lifting)
and no size/LTE bound derivable here contradicts smoothness for large $p$.
The gap is exactly $0.386p$ of $\mu$-excess/cancellation-excess that must be
excluded uniformly.

## 3. (c) Computational experiment `[COMPUTED]`

Script: `research/phase18/computational/phase18_primitive.py`
(output `phase18_primitive.json`). Command (default run):
`python -u research\phase18\computational\phase18_primitive.py`, exit code
`0`, runtime `11.5s`, `0` inconsistencies. Method `[COMPUTED]`: admissible
$p\le200000$ by factoring $p-1$ and comparing orders (with $a_p$,
$\gcd(a_p,d_p)=1$ verified); trial divisors $q\le10^6$ by the Phase 17/16 DLP
sieve (direct $\langle4\rangle$ enumeration for $e_q\le4096$, else BSGS with
membership certificate), every hit re-verified by `pow(4,p,q)==k%q`, every
$q>p$ classified A/B by $e_q\bmod p$ and re-verified by an independent
$\operatorname{ord}_q(k)$ computation; cross-check by direct powmod for the
26 admissible pairs with $p\le200$, 0 mismatches. Totals reproduce Phase 17 S5
exactly (script-checked `phase17_agreement: true`). $2$ and all trial hits are
divided out of $N_p$ exactly with exponents $\beta_q$ recorded;
$\omega_{lb}=\#\{\text{trial }q>p\}+\mathbf1_{\rm rem>1}\le\omega(p)$ is a
rigorous lower bound (type of a $>10^6$ cofactor factor undetermined).

### 3.1 Headline census (trial window $p<q\le10^6$)

| $k$ | adm. $p\le200000$ | $p$ with trial A | $p$ with trial B | $p$ with neither trial | A incid. | B incid. | A with $q\equiv1\!(p)$ | $\omega_{lb}=0$ | true $\omega=0$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 18 | 3532 | 720 (20.4%) | 0 | 2812 | 804 | 0 | 0 | none | none |
| 36 | 7190 | 2445 (34.0%) | 0 | 4745 | 3128 | 0 | 0 | none | none |

`[COMPUTED]` True $\omega(p)\ge1$ for every admissible $p\le200000$ for both
$k$ (via $\omega_{lb}\ge1$: trial divisor or cofactor $>1$). Bucket decay of
"$p$ with trial A" (k=18: 62.9% for $p\le1000$ to 13.9% for
$100000<p\le200000$; k=36: 77.1% to 25.2%) is the shrinking trial window
$(p,10^6]$, as in Phase 17 `[COMPUTED]`; per-bucket tables are in the JSON.

### 3.2 Near-smooth (trial) stress cases

Definition `[COMPUTED]` (script): admissible $p$ with **no** trial divisor
$q\in(p,10^6]$ — types A and B both absent *at trial level* — but at least one
odd small divisor $q\le p$. Every such case in range still has
$\mathrm{rem}>1$ (true-smooth count $0$), so a prime factor $>10^6$ is
guaranteed; these are stress tests for §2, not candidates for $\omega(p)=0$.

| $k$ | near-smooth (trial) | smallest $\mathrm{rem}$ bits | min $\mathrm{rem\_bits}/2p$ (all) | min ratio, $p>1000$ | max #small odd (exponents) |
|---:|---:|---:|---:|---|---|
| 18 | 2099 / 3532 | $p=439$, 866 bits, ratio 0.986333 (small $\{7^1,401^1\}$) | 0.986333 ($p=439$) | 0.994514 ($p=1367$) | $p=93239$: 8 primes, all $\beta=1$, ratio 0.999555 |
| 36 | 4613 / 7190 | $p=59$, 105 bits, ratio 0.889831 (small $\{11^1,13^1,19^1\}$) | 0.889831 ($p=59$) | 0.990786 ($p=1031$) | $p=154619$: 10 primes, all $\beta=1$, ratio 0.999657 |

`[COMPUTED]` Reading: trial-absence of large divisors is common (59–64% of
admissible $p$, a window effect since $\mathrm{rem}>10^6$ always remains), but
the *smooth part is negligible in size*: for $p>1000$ the cofactor retains
$\ge99.0\%$ of the bits in every near-smooth case. Even the extreme cases
(8 resp. 10 distinct small odd prime factors, all exponent 1) leave ratio
$>0.9995$. No near-smooth case is close to smooth in the budget sense of §2.3;
the 713 ($k=18$) / 132 ($k=36$) further admissible $p$ with neither trial large
nor any odd small divisor are likewise $\mathrm{rem}>1$ (only the factor $2$).

### 3.3 LTE diagnostics ($\mu,\nu,\beta$) `[COMPUTED]`

Exact $\mu=v_q(4^{\alpha_q}-k)$, $\nu=v_q(4^{e_q}-1)$ for distinct hit primes
$q$ (powmod modulo $q^s$, cap 12, no capped cases):

| $k$ | distinct hit $q$ | $\mu$ distribution | $\nu$ distribution | $t=0$ | generic $\beta=\min$ | cancellation $\beta>\min$ | $\beta<\min$ |
|---:|---:|---|---|---:|---:|---:|---:|
| 18 | 1292 | $\mu=1$: 1292 | $\nu=1$: 1292 | 370 | 4984 | 34 | 0 |
| 36 | 4368 | $\mu=1$: 4367, $\mu=2$: 1 | $\nu=1$: 4367, $\nu=2$: 1 | 1599 | 21367 | 642 | 0 |

Incidence counts are over all hit pairs $(p,q)$ (5388 for $k=18$, 23608 for
$k=36$). `[COMPUTED]` The unique $\mu=2$ hit prime for $k=36$ is $q=71$
($\alpha=17$, $e=35$; $4^{17}\equiv36\pmod{71^2}$ not mod $71^3$) and the
unique $\nu=2$ hit prime is $q=1093$ ($\alpha=79$, $e=182$;
$4^{182}\equiv1\pmod{1093^2}$ not mod $1093^3$) — concrete counterexamples to
uniform $\mu\le1$/$\nu\le1$ (§2.3). Cancellation examples (first stored):
$k=18$, $(p,q,t,\beta)=(7,7,2,2)$ with $\mu=\nu=1$, $v_q(t)=0$;
$k=36$, $(983,13,163,3)$ with $\mu=\nu=1$, $v_q(t)=0$ (excess 2 over
$\min=1$). `[COMPUTED]` Interpretation `[HEURISTIC]`/`[OPEN]`: in range,
$\mu=\nu=1$ for $>99.9\%$ of hit primes and cancellation is a small minority
of incidences, consistent with the budget being provable *if* such control
were uniform — but uniformity over all $q\le p$ is exactly the open
Wieferich-type bound of §2.3, and the counterexamples above show the naive
uniform statement is false already at $q=71,1093$ (their budget contribution
$\log71\approx4.3$ is negligible; the open point is the *total*
$\sum(\mu_q-1)_+\log q$).

### 3.4 Type-B seed scan (Lemma E1) `[COMPUTED]`

Over all odd primes $q\le10^6$ with $\alpha_q$ defined:

| $k$ | $q$ with $\alpha_q$ | $\alpha_q=0$, $e_q$ prime | $\alpha_q$ prime, $\alpha_q\mid e_q$ | of which $\alpha_q\in P_k$, $\le200000$ |
|---:|---:|---:|---:|---:|
| 18 | 21808 | 0 | 1 | 0 |
| 36 | 52383 | 2 ($q=5,7$) | 0 | 0 |

`[COMPUTED]` The sole $k=18$ seed is $q=34327$, $e_q=17163=9\cdot1907$,
$\alpha_q=1907$ (prime, divides $e_q$, but
$\operatorname{ord}_{1907}(18)=1906\ne953=\operatorname{ord}_{1907}(4)$, so
$1907\notin P_{18}$): no type-B pair. Admissible-seed count $0$ equals the
type-B trial incidence count $0$ for both $k$ (script-checked), as Lemma E1
requires. `[HEURISTIC]` Seeds are heuristically sparse ($\alpha_q$ prime and
$\mid e_q$ is already rare: 1 in 21808 / 0 in 52383 trial $q$); infinitely
many admissible seeds remains `[OPEN]`.

## 4. Verdict

**Unconditional route found? No.** `[OPEN]` for $k=18$ and $k=36$:
$\omega(p)\ge1$ infinitely often (indeed $\omega(p)\ge1$ eventually) is not
proved here. Finite-range truth is `[COMPUTED]` (§3.1: all admissible
$p\le200000$, via $\omega_{lb}$).

**Refuted** (exact breaking points):

- Fixed $t$ primitive divisors of $\Phi_{pt}(4)$, including the
  $\varphi(t)\in\{1,2\}$ cases where $j=1$ is automatic: $q\mid\Phi_t(k)$
  bounds $p$ (§1.3) `[REFUTED]`.
- Fixing $q$ and prescribing $p$ by Dirichlet $+$ extra congruences:
  congruence forcing gives (A2) but neither (A3) $p<q$ (Linnik needs
  $e_q\ll q^{1/L}$) nor (A4) admissibility in AP `[REFUTED]` as a forcing
  argument; the two ingredients are `[OPEN]`.
- Bootstrapped Phase 9 with $B_1\ge p$: $M(B_1)>B_1+1$ (Lemma D1) `[REFUTED]`.
- Uniform $\mu_q\le1$, $\nu_q\le1$, or "no cancellation" as hypotheses:
  false already in range ($q=71,1093$ for $k=36$; cancellation e.g.
  $p=983,q=13$) `[COMPUTED]` — only their *totals* in (2.1) matter.

**Conditional** on precisely one of the following `[CONDITIONAL]` (each
currently `[OPEN]` unless noted):

- (X1) **Type-A pairs / admissible-in-AP:** infinitely many pairs
  $p<q$ in $P_k$ with $p\equiv\alpha_q\pmod{e_q}$ (e.g. infinitely many
  admissible $q$ with $e_q<q^{1/L}$ and an admissible prime in the AP below
  $q$). This is HD-type equidistribution.
- (X2) **Variable-$t$ type-B triples:** infinitely many
  $(t,q)$ with $q\mid\Phi_t(k)$, $\operatorname{ord}_q(4)\equiv0\pmod t$,
  $p:=e_q/t$ prime admissible and $\alpha_q=p$ ($j=1$ in Theorem F).
  Heuristically sparse `[HEURISTIC]`; zero admissible seeds with
  $q\le10^6$ `[COMPUTED]`.
- (X3) **Smoothness budget bound:** $\sum_i(\mu_i-1)_+\log q_i+
  \sum_i\text{excess}_i\log q_i<0.386\,p-o(p)$ uniformly over the primes
  that can divide $N_p$ (equivalently a Wieferich-type average bound), which
  by §2.3 `[PROVED]` implies $\omega(p)=0$ is impossible for large $p$.
- (X4) **$abc$** (named conjecture): Phase 17 S4 §2.5 proves
  `[CONDITIONAL]` on $abc$ that $P^+(4^p-k)>p$ eventually for fixed $k$;
  not known to be necessary.

The primitive-divisor route in every form tried reduces $\omega(p)\ge1$
infinitely often to (X1), (X2), or (X3)/(X4): primitivity controls orders
$e_q=pt$, never the discrete logarithm $\alpha_q=p$ nor admissibility of a
prescribed prime in an AP below its witness.
