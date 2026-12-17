# Phase 17 (S5) — Primitive-Divisor (Zsigmondy) Route to $\omega(p)\ge 1$

**Scope.** No Lean files were edited. This note studies, for fixed even
$k\in\{18,36,10,-30\}$, whether a primitive-divisor/Zsigmondy argument can prove
$\omega(p)\ge1$ for infinitely many admissible primes $p$. Every substantive
claim is labelled `[PROVED]`, `[CONDITIONAL]`, `[COMPUTED]`, `[HEURISTIC]`,
`[REFUTED]`, or `[OPEN]`. Web search was unavailable in this environment
(HTTP 402, as in Phase 12), so no literature-novelty claim is made.

**Verdict (up front).** `[OPEN]` No unconditional route to
$\omega(p)\ge1$ infinitely often was found for any of the four target $k$, and
the natural primitive-divisor route through divisors with $p\mid\operatorname{ord}_q(4)$
(type B below) is provably the wrong end of the problem: it is impossible with
$t$ fixed (`[REFUTED]`, §2.1) and, in the trial range, essentially never occurs
(`[COMPUTED]`: exactly 1 type-B trial incidence out of 5683). An unconditional
proof would need a quantitative largest-prime-factor theorem for the
non-homogeneous sequence $4^n-k$, or Chebotarev/HD-type equidistribution of the
discrete logs $\alpha_q$ (`[CONDITIONAL]`, §4).

Deliverables:

- `research/phase17/PHASE17_ZSIGMONDY_ROUTE.md` (this file)
- `research/phase17/computational/phase17_zsigmondy.py`
- `research/phase17/computational/phase17_zsigmondy.json`

## 0. Definitions and type partition

For fixed integer $k$ (the targets are $18,36,10,-30$):

- $P_k=\{p\text{ prime}:2<p,\ p\nmid k,\ \operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}$
  (admissible primes; $d_p:=\operatorname{ord}_p(4)$,
  $a_p\in[0,d_p)$ the unique value with $4^{a_p}\equiv k\pmod p$);
- $N_p=4^p-k$;
- $\omega(p)=\#\{q\text{ prime}:q\mid N_p,\ q>p\}$. The extra condition
  $q\nmid d_p$ sometimes imposed is redundant for admissible $p$, since
  $d_p\mid(p-1)/2<p<q$ `[PROVED]`;
- for an odd prime $q\nmid4$, $e_q=\operatorname{ord}_q(4)$ and, when
  $k\in\langle4\rangle\pmod q$, $\alpha_q\in[0,e_q)$ is defined by
  $4^{\alpha_q}\equiv k\pmod q$. The Phase 12 dictionary (kernel-checked)
  says, for such $q$,
  $$q\mid 4^p-k\iff p\equiv\alpha_q\pmod{e_q}.$$

For an odd prime $q\mid N_p$ exactly one of the following holds
(`[PROVED]`, §1):

- **Type A (admissible-type):** $p\nmid e_q$ (equivalently
  $\gcd(e_q,p)=1$), $\operatorname{ord}_q(k)=e_q$, i.e. $q\in P_k$.
- **Type B ($\equiv1\pmod p$ type):** $p\mid e_q$,
  $\operatorname{ord}_q(k)=e_q/p$, and $p\mid q-1$, so $q\equiv1\pmod p$ and
  $q\ge2p+1>p$; in particular $q$ is counted by $\omega(p)$.

Terminology warning `[PROVED]`: the Phase 12 dichotomy is stated as
"$q\in P_k$ or $p\mid q-1$". These two alternatives are *not* disjoint as
bare statements: a type-A prime can accidentally satisfy $q\equiv1\pmod p$.
The disjoint partition is by $p\mid e_q$ versus $p\nmid e_q$; type B is the
case $p\mid e_q$, which *implies* $q\equiv1\pmod p$ but is strictly stronger.
A concrete type-A example with $q\equiv1\pmod p$ outside the targets is
$k=2$, $p=7$, $q=8191$: $4^7-2=16382=2\cdot8191$, $e_q=13$,
$\operatorname{ord}_q(2)=13=e_q$, $7\nmid13$, yet $7\mid8190=q-1$
`[COMPUTED]`. All counts below use the $p\mid e_q$ partition and record
$q\equiv1\pmod p$ as a secondary flag.

## 1. Structural characterisation of $\omega(p)=0$ `[PROVED]`

Fix an admissible prime $p$ (odd, $p\nmid k$,
$\operatorname{ord}_p(k)=\operatorname{ord}_p(4)=d_p$) and assume $N_p=4^p-k\ne0$.

**Lemma 1.1 (odd divisors are prime to $k$).** `[PROVED]`
If $q$ is an odd prime with $q\mid N_p$, then $q\nmid k$ and $q\nmid4$.

*Proof.* If $q\mid k$ and $q\mid4^p-k$ then $q\mid4^p$, so $q=2$, contrary to
$q$ odd. Also $q\nmid4$ since $q$ is an odd prime. $\square$

**Lemma 1.2 (order formula).** `[PROVED]`
For every odd prime $q\mid N_p$, with $e_q=\operatorname{ord}_q(4)$ in
$(\mathbb Z/q\mathbb Z)^\times$,
$$\operatorname{ord}_q(k)=\frac{e_q}{\gcd(e_q,p)}.$$

*Proof.* Modulo $q$, $4^p\equiv k$, and $k\not\equiv0$ by Lemma 1.1.
The standard formula $\operatorname{ord}(g^p)=\operatorname{ord}(g)/\gcd(\operatorname{ord}(g),p)$
applied to $g=4$ gives the claim. $\square$

**Theorem 1.3 (A/B partition).** `[PROVED]`
Let $q$ be an odd prime divisor of $N_p$.

1. If $\gcd(e_q,p)=1$ (i.e. $p\nmid e_q$), then
   $\operatorname{ord}_q(k)=e_q$, so $q\in P_k$: type A.
2. If $p\mid e_q$, then $\operatorname{ord}_q(k)=e_q/p$, $q\notin P_k$,
   $p\mid e_q\mid q-1$ (Fermat, since $q\nmid4$), hence
   $q\equiv1\pmod p$. Since $p$ and $q$ are both odd, $q=1+mp$ with $m$ even,
   so $q\ge2p+1>p$: type B, and $q$ contributes to $\omega(p)$.

These exhaust all possibilities because $\gcd(e_q,p)\in\{1,p\}$. This includes
$q=p$ (which can only be type A: $e_p=d_p\mid(p-1)/2<p$ is prime to $p$, and
indeed $\operatorname{ord}_p(k)=d_p$ by admissibility).

**Corollary 1.4 ($\omega(p)=0$ structurally).** `[PROVED]`
$\omega(p)=0$ implies that every odd prime divisor $q$ of $N_p$ satisfies
$$p\nmid e_q=\operatorname{ord}_q(4),\qquad \gcd(p,e_q)=1,\qquad
\operatorname{ord}_q(k)=\operatorname{ord}_q(4),$$
i.e. every odd prime divisor is type A (belongs to $P_k$), and moreover every
prime divisor (odd part) is $\le p$: $N_p$ is $p$-smooth up to the power of $2$.

*Proof.* If some odd $q\mid N_p$ had $p\mid e_q$, Theorem 1.3(2) gives
$q\ge2p+1>p$, so $q$ would be counted by $\omega(p)$, contradiction.
Hence all odd $q\mid N_p$ are type A. If some prime $q\mid N_p$ had $q>p$ it
would be counted in $\omega(p)$ by definition, so all prime divisors are
$\le p$. $\square$

Remarks on sharpness `[PROVED]`:

- The converse of "all odd divisors type A" is **false**: type-A divisors can
  satisfy $q>p$ and then do contribute to $\omega(p)$. Example:
  $k=18$, $p=7$ (admissible, $d_7=3$), $q=167$: $167\mid4^7-18$,
  $e_{167}=83$, $7\nmid83$, $\operatorname{ord}_{167}(18)=83$, and $167>7$
  `[COMPUTED]`. So $\omega(p)=0$ is equivalent to the conjunction
  "every odd prime divisor is type A **and** $\le p$", and the second clause
  already implies the first (for $q\le p$, $e_q\mid q-1\le p-1<p$).
- The hypothesis $4^p\ne k$ only excludes the degenerate case $N_p=0$ (every
  prime "divides" $0$). If $|N_p|=1$ there are no odd prime divisors and
  Corollary 1.4 is vacuous. For the four targets and $p\ge3$, $N_p$ is even
  and nonzero.
- $\alpha_q$ form: for odd $q\mid N_p$, $p\equiv\alpha_q\pmod{e_q}$ with
  $\alpha_q<e_q$. If $e_q>p$ this forces $\alpha_q=p$ exactly (when
  $e_q>p$ and $\alpha_q\equiv p\pmod{e_q}$ with $0\le\alpha_q<e_q$, one gets
  $\alpha_q=p$ unless $e_q=p$, in which case $\alpha_q=0$, i.e. $q\mid k-1$).
  `[PROVED]` This innocent-looking point drives §3: for a large prime divisor
  $q$ with $e_q>p$, having $q\mid4^p-k$ is the same as having discrete log
  exactly $\alpha_q=p$.

**Lemma 1.5 (bounded data are finite).** `[PROVED]`
For any of the targets, an infinite family of admissible primes has
$d_p\to\infty$ and $a_p\to\infty$ along any unbounded subfamily.

*Proof.* If $d_p\le D$ then $p\mid\prod_{d\le D}(4^d-1)$, a fixed nonzero
integer. If $a_p\le A$ then $p\mid\prod_{a\le A}(4^a-k)$; each factor is
nonzero for $k\in\{18,36,10,-30\}$ since $k$ is not a power of $4$
($4^a>0$ rules out $-30$; $16<18,36$ and $64>36$; $4<10<16$). Hence only
finitely many such $p$. $\square$

## 2. Primitive-divisor attempts

### 2.1 Fixed $t$: primitive divisors of $\Phi_{pt}(4)$ — `[REFUTED]` as an infinite route

Idea: let $q$ be a primitive prime divisor of $4^{pt}-1$, i.e.
$\operatorname{ord}_q(4)=pt$ (Bang–Zsigmondy supplies such $q$ for base $4$).
Then $q\equiv1\pmod{pt}$, so $q>p$ automatically, and $4^p$ has order exactly
$t$ modulo $q$. If in addition $q\mid4^p-k$, then $q$ is a type-B witness for
$\omega(p)\ge1$. Fix $t$ and let $p\to\infty$ through admissible primes.

**Lemma 2.1 (fixed-$t$ obstruction).** `[PROVED]`
Let $t\ge1$ be fixed, $p\nmid t$ prime, and $q$ a prime with
$\operatorname{ord}_q(4)=pt$ and $q\mid4^p-k$. Then $q\mid\Phi_t(k)$ in
$\mathbb Z$. Consequently $q\le|\Phi_t(k)|$ (note $\Phi_t(k)\ne0$ for
$|k|>1$), while $pt\mid q-1$ gives $q\ge pt+1$; hence
$p\le(|\Phi_t(k)|-1)/t$: only finitely many $p$ can occur for this $t$.

*Proof.* For prime $p\nmid t$ the standard cyclotomic identity
$\Phi_t(X^p)=\Phi_t(X)\Phi_{pt}(X)$ holds (both sides monic of degree
$p\varphi(t)$; the roots of $\Phi_t(X^p)$ are the $p$-th roots of primitive
$t$-th roots of unity, which split into primitive $t$-th roots and primitive
$pt$-th roots, separably since the characteristic is $0$). Evaluating at
$X=4$: $\Phi_t(4^p)=\Phi_t(4)\Phi_{pt}(4)$, so $\Phi_{pt}(4)\mid\Phi_t(4^p)$
in $\mathbb Z$. Since $\operatorname{ord}_q(4)=pt$, $q\mid\Phi_{pt}(4)$,
hence $q\mid\Phi_t(4^p)$. Modulo $q$, $4^p\equiv k$, and $\Phi_t$ has integer
coefficients, so $\Phi_t(k)\equiv\Phi_t(4^p)\equiv0\pmod q$. $\square$

Explicit bounds $p\le(|\Phi_t(k)|-1)/t$ `[COMPUTED]` (exact integer values):

| $k$ | $t=1$: $\Phi_1(k)=k-1$ | $t=2$: $k+1$ | $t=3$: $k^2+k+1$ | $t=4$: $k^2+1$ |
|---:|---:|---:|---:|---:|
| 18 | 17 (16) | 19 (9) | 343 (114) | 325 (81) |
| 36 | 35 (34) | 37 (18) | 1333 (444) | 1297 (324) |
| 10 | 9 (8) | 11 (5) | 111 (36) | 101 (25) |
| −30 | −31 (30) | −29 (14) | 871 (290) | 901 (225) |

(parenthesis: bound on $p$). Even for $t$ up to $6$ the bounds stay in the
hundreds: e.g. $t=6$ gives $|\Phi_6(k)|=307,1261,91,931$ for
$k=18,36,10,-30$ `[COMPUTED]`. The mechanism is transparent for $t=1,2$:
$\operatorname{ord}_q(4)=p$ forces $4^p\equiv1$, so $4^p\equiv k$ gives
$q\mid k-1$; $\operatorname{ord}_q(4)=2p$ gives $(4^p)^2\equiv1$ with
$4^p\equiv k$, so $q\mid k+1$.

**Where it breaks, exactly:** the congruence $4^p\equiv k\pmod q$ collapses
the cyclotomic condition at $X=4^p$ to the *fixed* integer condition
$\Phi_t(k)\equiv0\pmod q$. Fixed $t$ is therefore `[REFUTED]` for an infinite
route, for every target $k$, no exceptions needed.

### 2.2 Variable $t$, including $t=p$ ($e_q=p^2$): the discrete-log obstruction — `[OPEN]`

Letting $t$ grow with $p$ escapes Lemma 2.1 because $|\Phi_t(k)|$ grows.
The cleanest subcase is $e_q=p^2$: $q\mid\Phi_{p^2}(4)=\Phi_p(4^p)$ with
$q\mid4^p-k$ forces (same argument, using $\Phi_{p^2}(X)=\Phi_p(X^p)$)
$\Phi_p(k)\equiv0\pmod q$, i.e. $\operatorname{ord}_q(k)=p$, and
$x:=4^p\bmod q$ also has order $p$. `[PROVED]` In the cyclic group
$(\mathbb Z/q\mathbb Z)^\times$ the subgroup of order $p$ is unique, so
$k\equiv x^j\pmod q$ for some $j\in\{1,\dots,p-1\}$. The *order* conditions
only give $j$ coprime to $p$; the divisibility $q\mid4^p-k$ needs
$$\log_{4^p}(k)=1\quad\text{in the subgroup of order }p,$$
i.e. $j=1$ exactly. The same statement holds for general variable $t$
($p\nmid t$): primitive $q$ with $q\mid4^p-k$ forces $\Phi_t(k)\equiv0$,
$\operatorname{ord}_q(k)=t$, and $k=(4^p)^j$ with
$j\in(\mathbb Z/t\mathbb Z)^\times$; one needs $j=1$. `[PROVED]`

**Where it breaks:** Zsigmondy/Bang controls *orders* (primitivity), never
the discrete logarithm $j$. Forcing $j=1$ is a Chebotarev condition in the
Kummer extension obtained by adjoining $pt$-th roots of $4$ and $t$-th roots
of $k$ (with $p$ itself varying), which is not a fixed extension and is not
supplied by any primitive-divisor theorem. Heuristically `[HEURISTIC]`
$j$ is uniform in $(\mathbb Z/t\mathbb Z)^\times$, so $j=1$ has probability
$1/\varphi(t)\to0$; §3 shows type-B incidences are correspondingly rare.
Existence of infinitely many admissible $p$ with a type-B divisor of order
$p^2$ (or $pt$ for any prescribed variable $t=t(p)$) is `[OPEN]`.

Related homogenisation `[REFUTED]`: applying Bang to $A^t-B^t$ with
$A=4^p$, $B=k$ produces primitive primes with $A/B$ of order exactly $t>1$
modulo $q$ — precisely the negation of $q\mid A-B=4^p-k$. Primitive
divisors of $A^t-B^t$ for $t>1$ divide $\Phi_t(A,B)$, not $A-B$.

### 2.3 Swap roles: construct a pair $(p,q)$ by Dirichlet/Linnik — `[CONDITIONAL]` reduction, `[OPEN]` ingredients

Since a type-A witness is just an admissible prime $q>p$ with
$p\equiv\alpha_q\pmod{e_q}$ (§1, remark), one can try to *construct* pairs:
choose a large prime $\ell\nmid k$ with $k\in\langle4\rangle\pmod\ell$ and
$\gcd(\alpha_\ell,e_\ell)=1$ (i.e. $\ell$ type-A/admissible when paired), then
find an admissible prime $p<\ell$ with $p\equiv\alpha_\ell\pmod{e_\ell}$.
Then $\ell\mid4^p-k$ and $\ell>p$, so $\omega(p)\ge1$. `[CONDITIONAL]` This
reduction is valid; its two ingredients are both unavailable:

1. **A prime in the AP below $\ell$.** Dirichlet gives infinitely many
   primes $\equiv\alpha_\ell\pmod{e_\ell}$ (coprime residue), but unbounded.
   Linnik's theorem gives one $\ll e_\ell^{L}$ ($L\le5$ known); this is
   $<\ell$ only if $e_\ell^{L}<\ell$. Generically $e_\ell\approx\ell/2$
   (since $e_\ell\mid(\ell-1)/2$), so $e_\ell^{L}\gg\ell$ and the AP has only
   $O(\ell/e_\ell)=O(1)$ terms below $\ell$, none guaranteed prime.
   Siegel–Walfisz would need $e_\ell=O((\log\ell)^A)$; but
   $\ell\mid4^{e_\ell}-1$ gives $e_\ell\ge\log_4(\ell+1)$, and
   $e_\ell$ bounded forces $\ell$ to divide the fixed number $4^{e}-1$
   (finite $\ell$). `[PROVED]` finiteness; existence of infinitely many
   suitable $\ell$ with $e_\ell$ polylogarithmic in $\ell$ **and**
   $k\in\langle4\rangle\pmod\ell$ is `[OPEN]`.
2. **An admissible prime in the AP.** Even a prime $p\equiv\alpha_\ell
   \pmod{e_\ell}$ below $\ell$ must lie in $P_k$. Admissibility is not an
   arithmetic-progression condition modulo $e_\ell$. The kernel-checked
   Phase 9 infinitude proof produces admissible primes
   $\equiv-1\pmod{M(B)}$ with $M(B)=\prod_{r\le B_1}r^{v_r(1-4k)+1}(r-1)$,
   $B_1\ge B$ a *lower* bound one wants to exceed; $M(B)$ grows roughly like
   $e^{B}$ and Dirichlet provides no upper bound $<\ell$ for the produced
   prime. So Phase 9 infinitude cannot be upgraded, as it stands, to
   "admissible prime in a prescribed AP modulo $e_\ell$, below $\ell$".
   `[PROVED]` (this is a statement about what that proof gives);
   equidistribution of $P_k$ in APs with varying modulus is `[OPEN]`
   (HD-type).

### 2.4 Smoothness/LTE/S-unit: $\omega(p)=0$ for all large admissible $p$ — `[CONDITIONAL]` on a quantitative largest-prime-factor bound

Suppose $\omega(p)=0$ for all large admissible $p$. By Corollary 1.4,
$N_p$ is $p$-smooth (odd part). The exact $2$-adic valuation is easy:
for $k=2^s\cdot(\text{odd})$ with $s=1$ ($k=18,10,-30$) or $s=2$ ($k=36$)
and $2p>s$, $v_2(N_p)=s$ `[PROVED]`
($2^{2p}-k=2^s(2^{2p-s}-\text{odd})$, second factor odd). The odd part is an
$S_p$-unit equation $4^p-k=2^s y$ with $S_p=\{$primes $\le p\}$ *growing* with
$p$. Classical S-unit finiteness (fixed $S$) therefore does not apply.
`[PROVED]` (logical gap).

An LTE lemma does constrain individual valuations `[PROVED]`:

**Lemma 2.4.** Let $q$ be an odd prime divisor of $N_p$, $a=\alpha_q$,
$e=e_q$, $p=a+et$ with $t\ge0$ (so $t=0$ iff $p=a$), $\mu=v_q(4^a-k)$
(finite: $4^a\ne k$ for the targets), $\nu=v_q(4^e-1)$. For $t>0$,
$$4^p-k=4^a\bigl((4^e)^t-1\bigr)+(4^a-k),$$
the two summands have valuations $\nu+v_q(t)$ (LTE, $q$ odd, $q\mid4^e-1$)
and $\mu$. Hence $v_q(N_p)=\min(\mu,\nu+v_q(t))$ if these differ; if they
are equal, $v_q(N_p)\ge\mu$ and any excess comes from cancellation in the
bracket, which forces $v_q(t)=\mu-\nu$ exactly and a congruence condition
on $t/q^{\mu-\nu}$ modulo $q^{v_q(N_p)-\mu}$.

**Where it breaks:** $\mu$ and $\nu$ are not uniformly bounded over
$q\le p$: $q^\mu\mid4^a-k$ with $a<e_q\le q-1$ only gives
$\mu=O(q/\log q)$ in the worst case, and the equality-case cancellation is a
congruence condition that *some* integer $t\lesssim p$ can satisfy without
contradiction. Even the optimistic bound $v_q(N_p)\le1+v_q(t)$ summed over
$q\mid N_p$, $q\le p$, gives $\sum(\log q+\log p)\approx\theta(p)+\pi(p)\log p
\approx2p$, which exceeds $\log N_p\approx(2\log2)p\approx1.386\,p$: no
contradiction. (Pure size is already inconclusive: the primorial
$\prod_{q\le p}q=e^{\theta(p)}\approx e^{p}<4^p\approx e^{1.386p}$, so a
$p$-smooth $N_p$ needs only average valuation $\approx1.386$.) `[PROVED]`
(arithmetic comparisons); a uniform bound strong enough to contradict
smoothness is `[OPEN]`.

What *would* suffice `[CONDITIONAL]`: a quantitative largest-prime-factor
theorem of Stewart type for this sequence, e.g.
$P^+(4^n-k)>n^{1+\eta}$ for all large $n$ and some $\eta>0$ (then
$\omega(p)\ge1$ for every large admissible $p$). The homogeneous Lucas
results behind such bounds do not literally apply: $U_n(\alpha,\beta)=
(\alpha^n-\beta^n)/(\alpha-\beta)$ has exponential coefficients in ratio
$-1$, whereas $4^n-k$ has ratio $-k$ between the $4^n$ and $1^n$ terms
(matching for all $n$ forces $\{\alpha,\beta\}=\{4,1\}$, giving
$(4^n-1)/3\ne4^n-k$ for $k\ne1$). `[PROVED]` mismatch. Whether an analogous
unconditional bound is known for the non-homogeneous binary sequence
$4^n-k$ is `[OPEN]` in this report (no literature claim made; web
unavailable).

### 2.5 Specific factorisations for the targets — `[PROVED]` algebra, `[OPEN]` conclusion

- $k=36=6^2$: $4^p-36=(2^p-6)(2^p+6)=4(2^{p-1}-3)(2^{p-1}+3)$, and
  $\gcd(2^{p-1}-3,2^{p-1}+3)\mid6$ `[PROVED]`. So $\omega_{36}(p)=0$ would
  force *both* $2^{p-1}\pm3$ to be $p$-smooth: two S-unit equations with the
  same growing $S_p$. The gcd being $\le6$ only saves a constant factor;
  §2.4 applies verbatim to each factor. (Writing $4^m-9$ with $m=p-1$ is
  $X^m-9$, not $X^m-Y^m$, since $9$ is not an $m$-th power; Bang does not
  apply.)
- Norm forms `[PROVED]`: $4^p-18=(2^p+3\sqrt2)(2^p-3\sqrt2)$ in
  $\mathbb Z[\sqrt2]$; $4^p-10=(2^p+\sqrt{10})(2^p-\sqrt{10})$;
  $4^p+30=(2^p+\sqrt{-30})(2^p-\sqrt{-30})$. Algebraic factorisation into
  conjugates is automatic for $4^p-k$; turning it into "one conjugate has a
  prime ideal factor of norm $>p$" is again smoothness of an algebraic
  integer with $S_p$ growing — the same break as §2.4, now in a number
  field. No target-specific miracle was found.
- $k=18,10,-30$ have $v_2(N_p)=1$, $k=36$ has $v_2=2$ (§2.4), which removes
  any possible contribution from powers of $2$ to a hypothetical smooth
  value, but is far from sufficient.

### 2.6 Fixed congruences / small $a_p,d_p$ — `[REFUTED]`

Any strategy that fixes a modulus, $d_p$, $a_p$, $\alpha_q$, or $e_q$ and
varies only the other variable hits Lemma 1.5 or the $t=1$ case of
Lemma 2.1: bounded $d_p$ (resp. $a_p$) forces $p$ to divide a fixed nonzero
integer (resp. $\prod_{a\le A}(4^a-k)$); bounded $e_q$ forces
$q\mid4^{e_q}-1$; $\alpha_q$ fixed forces $q\mid4^{\alpha_q}-k$, a fixed
integer. A fixed modulus $M$ imposed on admissible $p$ (even if available
in prescribed classes, cf. §2.3(2)) only forces divisibility by the finitely
many primes $\ell\le M$ with $p\equiv\alpha_\ell\pmod{e_\ell}$, all
$<p$ for large $p$ and hence invisible to $\omega(p)$. `[PROVED]`

## 3. Computational experiment `[COMPUTED]`

Script: `research/phase17/computational/phase17_zsigmondy.py`
(output `phase17_zsigmondy.json`). Command (default run):
`python -u research\phase17\computational\phase17_zsigmondy.py`,
exit code `0`, runtime `21.6s`, `0` inconsistencies.

**Method.** For $k\in\{18,36,10,-30\}$: admissible $p\le200\,000$ are found by
factoring $p-1$ and comparing $\operatorname{ord}_p(k)$ with
$\operatorname{ord}_p(4)$ (and verifying $a_p$, $\gcd(a_p,d_p)=1$). Trial prime
divisors $q\le10^6$ of every $N_p$ are found by the DLP sieve of Phase 16:
per odd prime $q\le10^6$ solve $4^\alpha\equiv k\pmod q$ once per $k$ (direct
enumeration of $\langle4\rangle$ if $e_q\le4096$, else BSGS with membership
certificate $k^{e_q}\equiv1$), then mark admissible $p\equiv\alpha\pmod{e_q}$.
Each hit is re-verified by `pow(4,p,q)==k%q`; each trial divisor $q>p$ is
classified A/B by $e_q\bmod p$ and independently re-verified by computing
$\operatorname{ord}_q(k)$ (must equal $e_q$ resp. $e_q/p$). Cross-check:
direct powmod trial division for the 48 admissible pairs with $p\le200$,
0 mismatches. Finally $2$ and all trial hits are divided out of $N_p$
exactly, giving cofactor $\mathrm{rem}$; $\omega_{lb}=\omega_{\rm trial}+
\mathbf 1_{\mathrm{rem}>1}$ is a rigorous lower bound for true $\omega(p)$
(a prime factor of $\mathrm{rem}$ exceeds $10^6\ge p$), of **undetermined
type**.

**Headline table `[COMPUTED]`** (trial window $p<q\le10^6$):

| $k$ | adm. $p\le200000$ | $p$ with trial A | $p$ with trial B | $p$ with neither trial | A incid. | B incid. | A incid. with $q\equiv1\!(p)$ | $\omega_{lb}=0$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 18 | 3532 | 720 (20.4%) | 0 | 2812 | 804 | 0 | 0 | none |
| 36 | 7190 | 2445 (34.0%) | 0 | 4745 | 3128 | 0 | 0 | none |
| 10 | 3903 | 785 (20.1%) | 0 | 3118 | 897 | 0 | 0 | $p=3$ only |
| −30 | 3816 | 738 (19.3%) | 1 | 3078 | 853 | 1 | 0 | none |

Total trial incidences $5683$: $5682$ type A, $1$ type B. Admissible counts
and total trial incidences agree exactly with Phase 16
(`phase16_hd_divergence.json`) for these four $k$ `[COMPUTED]`
(cross-validation of both sieves).

**The unique type-B trial incidence `[COMPUTED]`:**
$k=-30$, $p=11$, $q=67$, $e_q=33=3\cdot11$, $\alpha_q=11$,
$\operatorname{ord}_{67}(-30)=3=e_q/p$, $67\equiv1\pmod{11}$.
(Also $p=11$ has type-A divisors $113,277$ for $k=-30$.)

**$\omega_{lb}$ reading `[COMPUTED]`:** $\omega_{lb}(p)\ge1$ for every
admissible $p\le200\,000$ except $k=10$, $p=3$ (where $N_3=54=2\cdot3^3$,
$\omega(3)=0$ exactly, $\mathrm{rem}=1$). Hence true $\omega(p)\ge1$ on this
whole finite range bar that one case — reproducing Phase 16. For
$2812+4745+3117+3078=13\,752$ values of $p$ there is *no* trial divisor
$q>p$ but $\mathrm{rem}>1$: the guaranteed witness has $q>10^6$ and unknown
type. "Neither trial" must not be read as $\omega(p)=0$.

**Bucket decay is a window artefact `[COMPUTED]`:** the proportion of
admissible $p$ with a trial-A divisor falls from
$63\%/77\%/56\%/51\%$ ($p\le1000$, $k=18/36/10/-30$) to
$14\%/25\%/15\%/13\%$ ($100000<p\le200000$), because the trial window
$(p,10^6]$ shrinks. Full per-bucket tables are in the JSON.

**Why type B is so rare `[HEURISTIC]`:** model $e_q\bmod p$ as uniform;
given a trial hit $(p,q)$, $\Pr[\text{type B}]\approx1/p$. Summing $1/p$
over the Phase 16 trial-hit lists gives expected B counts
$0.35,1.15,0.33,0.47$ per $k$ (total $\approx2.3$); observed total $1$.
The same model predicts $\approx2.3$ type-A hits with $q\equiv1\pmod p$;
observed $0$ (probability $\approx e^{-2.3}\approx10\%$ under a Poisson
model; and §0 shows such hits exist in general). Extrapolating the model,
large prime factors $>10^6$ should also be overwhelmingly type A — but that
extrapolation is `[HEURISTIC]`, not computed: this script does not factor
$\mathrm{rem}$.

**Examples of type-A pairs `[COMPUTED]`** (first per $k$; note
$\alpha_q=p$ whenever $e_q>p$, §1): $(k,p,q,e_q,\alpha_q)=$
$(18,7,167,83,7)$, $(36,11,79,39,11)$, $(10,13,641,32,13)$,
$(-30,11,113,14,11)$. Fifteen examples of each type per $k$ are stored in
the JSON.

## 4. Verdict

**Is there an unconditional route to $\omega(p)\ge1$ infinitely often on
this primitive-divisor/Zsigmondy line? No — `[OPEN]` for each of
$k=18,36,10,-30$, and `[REFUTED]` for its most natural form.**

What is proved:

- `[PROVED]` $\omega(p)=0$ forces every odd prime divisor of $4^p-k$ to be
  type A (admissible) and $\le p$ (Corollary 1.4). Type-B divisors are
  sufficient but far from necessary for $\omega(p)\ge1$; trial-visible
  witnesses are essentially always type A (`[COMPUTED]`, §3).
- `[PROVED]`/`[REFUTED]` Fixed-$t$ primitive divisors of $\Phi_{pt}(4)$
  (including $e_q=p$ and $e_q=2p$) can divide $4^p-k$ for only finitely many
  $p$, with explicit bounds (Lemma 2.1 and table).
- `[PROVED]` Bounded $d_p$, $a_p$, $e_q$, $\alpha_q$, or a fixed modulus can
  only force finitely many / small prime divisors (Lemma 1.5, §2.6).

What would suffice, conditionally `[CONDITIONAL]` (each is currently
`[OPEN]`):

1. **Quantitative largest prime factor:** $P^+(4^n-k)>n^{1+\eta}$ for all
   large $n$ (some $\eta>0$), or just $>p$ for infinitely many admissible
   primes $p$. This is not a consequence of Bang–Zsigmondy or of Lucas-sequence
   primitive-divisor bounds as stated, because $4^n-k$ is non-homogeneous
   (§2.4). Even then, $\omega(p)\ge1$ infinitely often alone would not give
   $\sum_{p\in P_k}\omega(p)/\varphi(d_p)=\infty$; the HD divergence needs
   averaged control, not mere infinitude.
2. **Discrete-log equidistribution (type-A pairs):** infinitely many
   admissible primes $q$ with $\alpha_q$ (or $\alpha_q+e_q$, …) an admissible
   prime $<q$ — equivalently infinitely many pairs
   $p<q$, $p,q\in P_k$, $p\equiv\alpha_q\pmod{e_q}$. Heuristically plentiful
   (`[HEURISTIC]`, §3), but this is a Chebotarev/Kummer equidistribution
   statement of HD difficulty, not a consequence of admissible infinitude.
3. **Variable-$t$ type-B Chebotarev:** infinitely many admissible $p$ with a
   primitive divisor of $\Phi_{pt}(4)$ (some $t=t(p)\to\infty$) satisfying
   the exact discrete-log condition $j=1$ of §2.2. Fixed $t$ is impossible;
   variable $t$ is open and heuristically very sparse.

**Finite-range evidence `[COMPUTED]`:** true $\omega(p)\ge1$ for every
admissible $p\le200\,000$ for $k\in\{18,36,-30\}$ and for every admissible
$p\le200\,000$ except $p=3$ for $k=10$, via the rigorous cofactor bound
$\omega_{lb}\le\omega$. This supports — but does not prove — the stronger
statement "$\omega(p)\ge1$ for all large admissible $p$", let alone the
infinitude needed here. The primitive-divisor route, in every form tried,
reduces that statement to one of the three conditional inputs above.
