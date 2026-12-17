# Phase 17 (S4) — Smooth-Values Theory for $4^p-k$

**Scope.** No Lean files were edited. This note studies the smooth-values
question behind the degeneracy case of `HDPrimeHalf`: for fixed even $k$ and
admissible primes $p\in P_k$, can $4^p-k$ be $p$-smooth (equivalently
$\omega(p)=0$) for infinitely many, or arbitrarily large, $p$?
Every substantive claim is labelled `[PROVED]`, `[CONDITIONAL]`,
`[HEURISTIC]`, `[OPEN]`, or `[REFUTED]`. No web search was available (HTTP 402)
and no MathSciNet access exists, so literature statements below are the
standard classical statements recalled from knowledge, with no invented
bibliographic details and no novelty/priority claim. Local Phase 12/17
results are referred to by file name.

**Verdict (up front).**

- `[OPEN]` Eventual $\omega(p)\ge1$ on $P_k$ is **not proved** unconditionally
  for any fixed even $k\in K_{\rm remaining}$, and no applicable unconditional
  largest-prime-factor theorem for the non-homogeneous sequence $4^n-k$ was
  identified.
- `[CONDITIONAL]` The $abc$ conjecture **does** imply it, in fact for all large
  prime exponents $p$: $P^+(4^p-k)>p$ eventually (§2.5, proof given). So the
  statement is implied by a named open conjecture, but is not known to be
  equivalent to $abc$ or to any other named problem.
- `[HEURISTIC]` The statement is very likely **true**: the Dickman heuristic
  makes $p$-smoothness probability $\approx\rho(u)$,
  $u=(\log 4^p)/(\log p)$, with $\sum_p\rho(u_p)$ convergent; computationally
  (Phase 17 S1) the only smooth admissible case with $p\le500000$ over seven
  even $k$ is $k=10,p=3$. It is not `[REFUTED]` and no parametric infinite
  smooth family for fixed $k$ is known.
- `[PROVED]` Elementary size and modular arguments do **not** contradict
  smoothness: the primorial $\prod_{q\le p}q=e^{\theta(p)}\approx e^p<4^p$,
  so a $p$-smooth value needs only average prime exponent $\approx\log4$,
  and the congruence conditions imposed by each prime factor are mutually
  compatible (§2.2–2.4).

## 0. Notation

Fix an even integer $k\ne0$, $k\notin\{\pm 2^i\}$ in the remaining cases
(the argument in §1.1–2.5 works for any fixed $k$ with $4^p\ne k$).
For an odd prime $p\nmid k$ put

$$
d_p=\operatorname{ord}_p(4),\qquad
P_k=\{p\ \text{odd prime},\ p\nmid k:\ \operatorname{ord}_p(k)=d_p\},
\qquad N_p=4^p-k,
$$

$$
\omega(p)=\#\{q\ \text{prime}:q\mid N_p,\ q>p\},\qquad
P^+(m)=\text{largest prime factor of }|m|.
$$

For $p\in P_k$, $d_p\mid(p-1)/2$ (since $4^{(p-1)/2}=2^{p-1}\equiv1\pmod p$)
`[PROVED]`, hence $0<d_p<p<q$ for every $q$ counted by $\omega(p)$, so the
extra condition $q\nmid d_p$ sometimes imposed in the definition of $\omega$
is vacuous on $P_k$ `[PROVED]` (Phase 17 Lean lemma
`not_dvd_ordFour_of_gt`). Also $\omega(p)=0\iff N_p$ is $p$-smooth
`[PROVED]` (Phase 17 Lean lemma `omegaFour_eq_zero_iff_smooth`, under the
load-bearing hypothesis $N_p\ne0$; see `PHASE17_RECURSION_LEDGER.md`).

## 1. Largest prime factors of $4^p-k$: what is known unconditionally

### 1.1 Fixed smoothness bound: finiteness `[PROVED]` (classical $S$-unit)

**Theorem schema `[PROVED]` (Siegel–Mahler $S$-unit finiteness, standard).**
Let $S$ be a fixed finite set of primes and $k\ne0$ fixed. The equation
$4^n-y=k$ with $n\ge1$ an integer and $y$ an $S$-unit (all prime factors of
$y$ in $S$) has only finitely many solutions $(n,y)$.

*Sketch.* $4^n$ and $y$ are $S'$-units in $\mathbf Q$ for
$S'=S\cup\{2\}\cup\{\text{primes dividing }k\}$, and $4^n-y=k$ is an
$S'$-unit equation $X+Y=1$ after dividing by $k$. The classical finiteness
theorem for $S$-unit equations gives finitely many non-degenerate solutions;
the degenerate case $4^n/y=\pm1$ gives $4^n=\pm y$, whence $k=0$ or a sign
impossibility for $4^n-y=k$ with $y>0$, so no extra infinite family arises.
$\square$

**Corollary `[PROVED]` (modulo the classical theorem above).**
For fixed $k$ and fixed bound $B$, $P^+(4^n-k)\le B$ holds for only finitely
many integers $n$. Hence $P^+(4^n-k)\to\infty$ as $n\to\infty$ through
integers, in particular through primes.

This is the exponential analogue of Størmer-type finiteness: for a fixed
finite prime set $S$ and a nonconstant integer polynomial $f$, $f(x)$ being
an $S$-unit has finitely many integer solutions $x$ `[PROVED]` (classical
Siegel/Størmer theory). The polynomial Schur argument ($P^+(f(n))\to\infty$
by shifting $n\mapsto n+tf(n_0)$ to force new prime divisors) is
`[PROVED]` in the polynomial case. **Neither statement applies with a growing
bound $B=p$:** in the $p$-smooth regime $S=S_p=\{q\le p\}$ has
$\pi(p)\to\infty$ elements, and every quantitative form of $S$-unit
finiteness (effective bounds, subspace-theorem bounds) deteriorates with
$|S|$. `[REFUTED]` as a direct route to $P^+(4^p-k)>p$; the logical gap is
exactly the growth of $S_p$. `[PROVED]` (gap identified)

A weaker unconditional statement in this direction is available by a
Dirichlet argument: for each fixed $B$ there are infinitely many integers
$n$ (indeed $n$ prime in suitable arithmetic progressions
$p\equiv\alpha_\ell\pmod{e_\ell}$ for a suitable auxiliary prime $\ell>B$
with $\ell\mid4^{\alpha_\ell}-k$, $\gcd(\alpha_\ell,e_\ell)=1$) with
$P^+(4^n-k)>B$ `[PROVED]` modulo the existence of such an auxiliary $\ell$,
which follows from the Corollary applied to earlier terms. This gives
*infinitely many* $p$ with large $P^+$, **not** all large $p$, and is in any
case weaker than the Corollary. It does not prove $\omega(p)\ge1$ eventually.

### 1.2 Bang–Zsigmondy and Bilu–Hanrot–Voutier: homogeneous only `[REFUTED]` transfer

Bang–Zsigmondy `[PROVED]` (classical): for integers $a>b>0$ coprime and
$n\ge1$, $a^n-b^n$ has a primitive prime divisor (a prime dividing $a^n-b^n$
and no $a^m-b^m$ for $m<n$), with the single classical exception type
$(a,b,n)=(2,1,6)$ and the $n=2$, $a+b$ a power of $2$ caveat; such a prime
satisfies $q\equiv1\pmod n$. Bilu–Hanrot–Voutier `[PROVED]` (classical):
the Lucas/Lehmer sequence $U_n(\alpha,\beta)=(\alpha^n-\beta^n)/(\alpha-\beta)$
($\alpha,\beta$ fixed algebraic integers, non-degenerate) has a primitive
prime divisor for all $n>30$, with all exceptions classified for $n\le30$.

**Mismatch `[PROVED]`.** No such homogeneous identification exists for
$4^n-k$ with $k\ne\pm1$: equality of exponential sums
$\alpha^n-\beta^n=C4^n-Ck\cdot1^n$ for all $n$ forces
$\{\alpha,\beta\}=\{4,1\}$ (uniqueness of exponential bases, Vandermonde),
giving $(4^n-1)/3$, i.e. the case $k=1$; and
$\alpha^n+\beta^n=C4^n-Ck\cdot1^n$ similarly forces $k=-1$. Hence
Bang/BHV applied to $4^n-1$ or $4^n+1$ controls prime divisors of those
numbers, not of $4^n-k$. Concretely, a primitive prime divisor $q$ of
$4^p-1$ ($\operatorname{ord}_q(4)=p$) dividing also $4^p-k$ satisfies
$q\mid k-1$ `[PROVED]`, so $q\le|k-1|$ is bounded and invisible to
$\omega(p)$ for large $p$; likewise for $4^p+1$, $q\mid k+1$ `[PROVED]`.
This is the $t=1,2$ case of the fixed-$t$ obstruction proved in
`PHASE17_ZSIGMONDY_ROUTE.md` §2.1 (see §3.6 below). `[REFUTED]` as a route
for $k\in K_{\rm remaining}$.

The cases $k=1$ and $k=-1$ *do* work by this mechanism and are outside the
even remaining problem: for $k=1$, a primitive divisor of $4^p-1$ has
$q\equiv1\pmod p$, so $q\ge2p+1>p$ `[PROVED]` (Bang, $p$ prime $\ge3$);
for $k=-1$, a primitive divisor of $4^{2p}-1$ dividing $4^p+1$ has
$\operatorname{ord}_q(4)=2p$, so $q\ge4p+1>p$ `[PROVED]` (Bang). These are
the $k=\pm1$ solved cases, stated only to mark where homogeneity helps.

### 1.3 Nagell–Ljunggren and perfect powers `[REFUTED]` as a direct route

The Nagell–Ljunggren equation $(x^n-1)/(x-1)=y^q$ and the classification of
perfect powers in (fixed) Lucas sequences are `[OPEN]` in full generality
(many cases proved), but the point here is structural: $p$-smoothness of
$4^p-k$ does **not** assert that $4^p-k$ is a perfect power. A smooth value
such as $2^a3^b$ (e.g. the smooth case $4^3-10=54=2\cdot3^3$,
`[COMPUTED]`) need not be a proper power. Perfect-power theorems therefore
have no direct implication for $\omega(p)=0$ `[REFUTED]` (logical mismatch,
not a claim about those theorems). They would become relevant only under an
extra hypothesis (e.g. all exponents in the smooth factorisation divisible
by a fixed $q\ge2$), which smoothness does not supply.

### 1.4 Quantitative Stewart/subspace bounds `[OPEN]` transfer

Quantitative greatest-prime-factor bounds of Stewart type, and
subspace-theorem methods, are known in the homogeneous Lucas setting and
for polynomial values `[PROVED]` (classical literature, qualitative form:
primitive parts are large because the $n$-th cyclotomic/Lucas factor has
size exponential in $n$ while its non-primitive part is controlled by a
gcd lemma of Bang type). Their proofs use homogeneity in the index $n$
(the factorisation $U_{mn}$ over $U_n$, order exactly $n$ modulo a prime).
For $4^n-k$ there is no such index-homogeneity: $\gcd(4^p-k,4^a-k)$ has no
reason to be small or structured by $a\mid p$, and the "primitive part" of
$4^p-k$ relative to earlier terms $4^a-k$ ($a<p$) is exactly the unknown
large-prime part. Whether an unconditional bound
$P^+(4^n-k)>n^{1+\eta}$ (some $\eta>0$), or even $>n$ eventually, is known
for the non-homogeneous binary sequence $4^n-k$ is `[OPEN]` in this note:
no applicable theorem was found in the local corpus or in the standard
homogeneous statements recalled above, and web verification was unavailable.
This is the precise missing input, also recorded in
`PHASE17_ZSIGMONDY_ROUTE.md` §2.4 and §4.

**Answer to (1).** `[OPEN]` No known unconditional theorem identified here
forces $P^+(a^n-k)>n$ eventually for fixed $a=4$ and fixed $k$ not a power
of $a$ (up to sign). What is proved unconditionally is $P^+(4^n-k)\to\infty$
(fixed-bound finiteness, §1.1), which is strictly weaker since the bound
needed is $B=n$ itself, growing with the exponent.

## 2. The $p$-smooth regime: structure and (non-)contradictions

Assume $p\in P_k$ is large, $N_p=4^p-k\ne0$, and $\omega(p)=0$.

### 2.1 Structural consequences `[PROVED]`

1. **$2$-part is fixed.** If $2p>v_2(k)$ then $v_2(N_p)=v_2(k)$.
   *Proof.* $v_2(4^p)=2p>v_2(k)$, so the valuation of the difference is the
   minimum, $v_2(k)$. $\square$ In particular odd prime divisors $q\mid N_p$
   satisfy $q\nmid k$ (else $q\mid4^p$), and $\gcd(N_p,k)=2^{v_2(k)}$.
2. **$p\nmid N_p$ for large $p$.** $N_p\equiv4-k\pmod p$ by Fermat
   ($4^p\equiv4$). Hence if $p>|k-4|$ and $k\ne4$, then $p\nmid N_p$.
   So for large admissible $p$, $p$-smoothness means every prime factor is
   $<p$ (strict), not merely $\le p$. Small cases with $p\mid k-4$ are the
   known sporadic smooth examples, e.g. $k=10,p=3$ ($54=2\cdot3^3$) and
   $k=24,p=5$ ($4^5-24=1000=2^3\cdot5^3$, $5\mid24-4$) `[COMPUTED]`
   (direct arithmetic). The threshold $p>|k-4|$ removes this mechanism.
3. **Dichotomy (Phase 12, kernel-checked).** For odd $q\mid N_p$, $q\ne p$,
   $q\nmid k$: either $q\in P_k$ or $p\mid q-1$ `[PROVED]`. Disjoint form
   (Phase 17 S5): with $e_q=\operatorname{ord}_q(4)$,
   $\operatorname{ord}_q(k)=e_q/\gcd(e_q,p)$; if $p\nmid e_q$ then
   $q\in P_k$ (**type A**), and if $p\mid e_q$ then $q\equiv1\pmod p$,
   $q\ge2p+1>p$ (**type B**) `[PROVED]`.
4. **Smoothness forces type A only.** If $\omega(p)=0$, no type-B divisor
   can occur (it would exceed $p$), so every odd prime divisor $q$ of $N_p$
   is type A: $q\in P_k$, $p\nmid e_q$, and $q\le p$ (hence $q<p$ for large
   $p$ by (2)) `[PROVED]` (`PHASE17_ZSIGMONDY_ROUTE.md` Thm 1.3/Cor 1.4).
5. **Congruence form.** For each type-A $q\mid N_p$, with
   $\alpha_q\in[0,e_q)$, $4^{\alpha_q}\equiv k\pmod q$,
   $\gcd(\alpha_q,e_q)=1$ (with the convention $\alpha_q=0,e_q=1$ allowed):
   $$q\mid4^p-k\iff p\equiv\alpha_q\pmod{e_q}\qquad\text{[PROVED]}$$
   (Phase 12 dictionary). In particular $q\mid4^{\alpha_q}-k$ with
   $\alpha_q<e_q\le q-1<p$: **every smooth prime factor already divides an
   earlier term** $4^a-k$, $a<p$. (For $q=3$, $e_q=1$, $\alpha_q=0$, this
   reads $q\mid k-1$, consistent unless $k\equiv1$ is excluded by
   $q\mid N_p$ itself.) If $e_q>p$ (possible only for $q>p$, so absent in
   the smooth regime) the congruence would force $\alpha_q=p$ exactly
   `[PROVED]`; in the smooth regime $e_q<p$ always since $e_q\mid q-1$.

So a large smooth value would be an integer $\approx4^p$ all of whose prime
factors are admissible primes $q<p$ with $p\equiv\alpha_q\pmod{e_q}$,
$2$-part bounded by $2^{v_2(k)}$, and $p$ itself absent.

### 2.2 Size does not contradict smoothness `[PROVED]`

The product of all primes $\le p$ is $e^{\theta(p)}$ with
$\theta(p)=\sum_{q\le p}\log q=p+o(p)$ (prime number theorem) `[PROVED]`
(classical; Chebyshev's elementary upper bound $\theta(p)<Cp$ with
$C<\log4$ already suffices for what follows). Since
$\log N_p=2p\log2+o(1)\approx1.386\,p$, a $p$-smooth $N_p$ needs only
average exponent $\approx1.386$ across the primes $\le p$; the primorial
itself is smaller than $N_p$ by a factor $e^{0.386p}$, so a few squared
primes (or one prime with a moderate exponent) close the gap. There is no
size contradiction, and no counting contradiction: the count
$\psi(4^p,p)$ of $p$-smooth integers $\le4^p$ tends to infinity
subexponentially (Dickman function with
$u=\log(4^p)/\log p\to\infty$ still gives
$\log\psi(4^p,p)\approx p\log\log p/\log p\to\infty$ in the usual estimates,
and elementarily the $2^a3^b\le4^p$ alone give $\gg p^2$ smooth numbers).
Counting smooth numbers in $[1,4^p]$ says nothing about the specific
exponential sequence $4^p-k$. `[PROVED]` (comparisons); smoothness of the
sequence values themselves remains `[OPEN]`.

### 2.3 $LTE$ valuations: constraints without contradiction `[PROVED]` obstacle

For type-A $q\mid N_p$ write $p=\alpha_q+e_qt$, $\mu=v_q(4^{\alpha_q}-k)$
(finite unless $4^{\alpha_q}=k$), $\nu=v_q(4^{e_q}-1)$. Then
$4^p-k=4^{\alpha_q}\bigl((4^{e_q})^t-1\bigr)+(4^{\alpha_q}-k)$ with the two
summands of valuations $\nu+v_q(t)$ (LTE, $q$ odd, $q\mid4^{e_q}-1$) and
$\mu$; hence $v_q(N_p)=\min(\mu,\nu+v_q(t))$ if these differ, and excess
valuation in the equal case forces $v_q(t)=\mu-\nu$ plus a congruence on
$t/q^{\mu-\nu}$ modulo a power of $q$ `[PROVED]`
(`PHASE17_ZSIGMONDY_ROUTE.md` Lemma 2.4). This is a genuine restriction —
high $q$-adic valuation forces $p$ into specific residue classes modulo
$e_q q^{s}$ — but it is satisfiable: such classes are non-empty arithmetic
progressions, and $t<p$ can meet them (Wieferich-type congruences do occur
for individual $q$). Summing even the optimistic bound
$\log q^{v_q(N_p)}\lesssim\log q+\log p$ over all $q\le p$ gives
$\approx\theta(p)+\pi(p)\log p\approx2p>1.386p\approx\log N_p$: no
contradiction `[PROVED]` (arithmetic). A uniform valuation bound strong
enough to beat $\log4$ would prove eventual non-smoothness; none is known
because $\mu,\nu$ are not uniformly bounded over $q\le p$
($\mu=O(q/\log q)$ worst case from $q^\mu\mid4^{\alpha_q}-k$, $\alpha_q<q$).
`[OPEN]`

### 2.4 Modular compatibility: no elementary contradiction `[PROVED]`

The conditions in §2.1(5) for distinct $q\mid N_p$ are congruences
$p\equiv\alpha_q\pmod{e_q}$; they are compatible by construction (the given
$p$ satisfies them), and CRT imposes no size obstruction since
$e_q<p$ individually but $\operatorname{lcm}$ of the $e_q$ may exceed $p$.
Modulo $p$ itself, smoothness gives $\prod q^{v_q(N_p)}\equiv4-k\pmod p$,
one equation in the exponents $v_q$, easily satisfiable a priori.
Quadratic-character and higher power-residue conditions coming from
$q\in P_k$ ($\langle4\rangle=\langle k\rangle$ in
$(\mathbf Z/q\mathbf Z)^\times$) constrain each $q$ separately and are
already encoded in $\alpha_q,e_q$. No fixed modulus, character, or
Chebotarev condition in a fixed field contradicts smoothness for large $p$:
exact-order conditions are not Frobenius conditions in fixed fields, and
the varying-field conductor already exceeds the available range
(Phase 11/12 obstruction analysis). `[PROVED]` (no such elementary
contradiction follows from the stated conditions); whether the full system
has solutions for infinitely many $p$ is `[OPEN]` — there is no known
construction of infinitely many smooth values for fixed $k$, and no known
proof that only finitely many occur. "Genuinely possible a priori" therefore
means: **not excluded by any known theorem**, not that examples are known
to exist infinitely often. `[HEURISTIC]` (Dickman, §4) the truth is that
smooth values are finite in number (probably none beyond small $p$).

### 2.5 Conditional finiteness from $abc$ `[CONDITIONAL]`

A named conjecture *does* rule smoothness out eventually. This is a proved
implication from $abc$, not a proof of smoothness finiteness.

**Proposition `[CONDITIONAL]` (on $abc$).** Fix $k\ne0$. Assuming the $abc$
conjecture, $P^+(4^p-k)>p$ for all sufficiently large primes $p$; in
particular $\omega(p)\ge1$ for all large admissible $p\in P_k$.

*Proof sketch.* Let $p$ be large prime, $g=2^{v_2(k)}$, and divide the
additive triple ($k+N_p=4^p$ if $k>0$; $|k|+4^p=N_p$ if $k<0$) by $g$.
For large $p$ the three terms are pairwise coprime positive integers
$a+b=c$ with $c\approx4^p/g$ the largest term up to the fixed factor $g$,
and $\operatorname{rad}(abc)\le2|k|\cdot\operatorname{rad}(N_p)$:
the odd part of $k/g$ is coprime to $N_p/g$ (odd primes dividing $k$ do
not divide $N_p$), and the power-of-2 term is coprime to the odd terms
($v_2(N_p)=v_2(k)=v_2(g)$). If $N_p$ were $p$-smooth then
$\operatorname{rad}(N_p)\mid\prod_{q\le p}q$, so
$\operatorname{rad}(abc)\le2|k|e^{\theta(p)}$ with $\theta(p)=p+o(p)$.
The $abc$ conjecture with a fixed $\varepsilon>0$ gives
$c\le C_\varepsilon\operatorname{rad}(abc)^{1+\varepsilon}$, i.e.
$(\log4)p+O_k(1)\le(1+\varepsilon)(p+o(p))+O_{k,\varepsilon}(1)$.
Choosing e.g. $\varepsilon=1/10< \log4-1\approx0.386$ contradicts this for
large $p$. Hence $P^+(N_p)>p$ eventually. $\square$

Remarks. (i) The argument uses only $\theta(p)\le(1+o(1))p$ (even a
Chebyshev upper bound with constant $<\log4$ suffices) and base $4$
($\log4>1$); for base $2$ the primorial bound $e^p$ exceeds $2^p$ and the
same argument gives nothing. `[PROVED]` (comparison). (ii) $abc$ is
sufficient but **not known necessary**: eventual $P^+>p$ for this single
family is far weaker than $abc$ for all triples, and no reduction of $abc$
to this statement is known `[OPEN]` (equivalence). (iii) The same proof
shows, conditionally on $abc$, that the square-factorable subfamily (§3.2)
and every other subfamily below are eventually non-smooth; $abc$ is the
uniform sufficient input, not a subfamily-specific one. `[CONDITIONAL]`

## 3. Subfamilies: where is $\omega(p)\ge1$ provable?

Short answer: `[OPEN]` — no nontrivial infinite subfamily inside
$K_{\rm remaining}$ is proved unconditionally here. The candidates named
in the task are assessed one by one; two are refuted as routes, the rest
reduce exactly to the missing largest-prime-factor/equidistribution input.

### 3.1 Homogeneous cases $k=\pm1$ (outside scope) `[PROVED]`

See §1.2: $k=1$ via primitive divisors of $4^p-1$, $k=-1$ via order-$2p$
divisors of $4^{2p}-1$. Both $k$ are in the solved set and odd, so this
proves nothing for even $k\in K_{\rm remaining}$. It does show the
mechanism that *would* be needed: a homogeneous sequence in the index $p$
itself.

### 3.2 Square-factorable even $k=c^2$ ($c$ even): algebra `[PROVED]`, conclusion `[OPEN]`

Let $k=c^2$ with $c$ even (so $k$ even; $c$ a power of $2$ gives the solved
$k=4^s$). Then
$$4^p-k=(2^p-c)(2^p+c),\qquad \gcd(2^p-c,\,2^p+c)\mid2c. \quad\text{[PROVED]}$$
Hence $\omega(p)=0$ forces **both** $2^p\pm c$ to be $p$-smooth, essentially
coprime, differing by $2c$ and summing to $2^{p+1}$. This is two coupled
smooth-neighbour $S_p$-unit equations with the *same growing* set $S_p$;
§1.1 (fixed $S$ finiteness) and §2.3 (LTE) apply verbatim to each factor and
fail for the same reason (bound grows with $p$). The bounded gcd saves only
a constant factor. Writing a factor as $X^m-Y^m$ would require $c$ to be an
$m$-th power with $m=p$, impossible for large $p$ unless $c$ is a
$p$-th power (finite). `[REFUTED]` Bang applied to $2^{2p}-c^2$ as a
homogeneous sequence in the exponent: $c^2$ is not a $(2p)$-th power.
Conclusion $\omega(p)\ge1$ eventually for square $k$ is `[OPEN]`
unconditionally, `[CONDITIONAL]` on $abc$ by §2.5. The algebraic
factorisation in $\mathbf Z[\sqrt{k}]$ (or $\mathbf Z[i]$ for $k=-c^2$,
§3.4) has the same status: it replaces integer smoothness by smoothness of
an algebraic integer with growing $S_p$ `[PROVED]` (algebra), `[OPEN]`
(conclusion).

### 3.3 General perfect powers $k=\varepsilon c^m$: factorisation criterion `[PROVED]`, route `[REFUTED]`

Let $|k|=c^m$ with $m\ge2$ maximal, sign $\varepsilon=\pm1$.
$4^p-k=2^{2p}-\varepsilon c^m$ factorises over $\mathbf Z$ as a difference
(resp. sum) of like powers only if $d=\gcd(2p,m)>1$ (resp. $d$ odd $>1$).
For prime $p>m$: if $\varepsilon=+1$, $d=\gcd(2,m)\in\{1,2\}$ — nontrivial
only for $m$ even, which is §3.2 with $c$ replaced by $c^{m/2}$; if
$\varepsilon=-1$ and $m$ odd, $d=1$ since $p\nmid m$; if $m$ even, a sum of
even powers has no integer factorisation. The remaining possibility
$p\mid m$ occurs only for $p\le m$, finitely many $p$ for fixed $k$.
`[PROVED]` (gcd criterion). Hence the perfect-power factorisation route
for large $p$ is **exactly** the square case §3.2, plus finitely many
small-$p$ exceptions; for odd $m$ (cubes etc.) it is `[REFUTED]`. (This
matches the Phase 12 square-power closure: perfect-power transfers never
leave the solved set from a solved base, and here the factorisation does
not leave the twisted sequence $2^p\pm c$.) `[PROVED]` (closure, Phase 12)

### 3.4 Negative squares $k=-c^2$ `[PROVED]` algebra, `[OPEN]` conclusion

$4^p+c^2=(2^p)^2+c^2=\mathrm{N}_{\mathbf Z[i]/\mathbf Z}(2^p+ic)$.
In $\mathbf Z[i]$, a prime ideal $\mathfrak p\mid2^p+ic$ gives
$2^p\equiv-ic\pmod{\mathfrak p}$; unlike the homogeneous case, the ratio
$2^p/(ic)$ has no fixed multiplicative order as $p$ varies ($ic$ is not a
$p$-th power in the residue field in any usable fixed sense), so no
order-$p$ (hence norm $>p$) conclusion follows. `[PROVED]` (no order
available); turning algebraic factorisation into a large norm prime factor
is again smoothness with growing $S_p$. `[OPEN]`

### 3.5 Primes $p$ with $d_p$ prime `[OPEN]` — no implication found

Suppose $d_p=\ell$ is prime. Then $\ell\mid(p-1)/2$, $p\mid4^\ell-1$, and
$\ell\ge\log_4(p+1)$ (since $4^\ell-1\ge p$); fixed $\ell$ gives finitely
many $p$ `[PROVED]`, so $\ell\to\infty$ on any infinite subfamily.
Primality of $d_p$ makes $\varphi(d_p)=\ell-1$ and the target class
$a_p\bmod\ell$ a single unit class, but:

- it imposes **no condition on prime divisors $q\mid N_p$**: $d_p$ is an
  order modulo $p$, the conditions on $q$ are orders modulo $q$ (§2.1(5));
  a hypothetical all-type-A smooth factorisation (§2.1) is compatible with
  $d_p$ prime, since the two systems of congruences involve different
  moduli. `[PROVED]` (compatibility; no derivation of $\omega(p)\ge1$ from
  $d_p$ prime alone). Hence "$d_p$ prime $\Rightarrow$ $\omega(p)\ge1$"
  is unproved and has no known proof mechanism; the statement itself for
  this subfamily is `[OPEN]`, not disproved.
- If moreover $\ell$ is polylogarithmic in $p$, the *averaged* supply
  heuristic $\omega(p)/\varphi(d_p)$ improves, but (a) infinitely many such
  admissible $p$ with small prime order is itself `[OPEN]` (least prime
  with given order $\ell$; primitive prime divisors of $\Phi_\ell(4)$ can
  be as large as $\Phi_\ell(4)$ a priori, and small ones are a
  Linnik-type problem), and (b) even then one needs a divisor in the class
  $a_p$, i.e. $\nu(p)\ge1$, which is stronger than $\omega(p)\ge1$ and is
  the HD-type content (Phase 11/12), not a consequence of $d_p$ prime.

### 3.6 Primitive divisors of auxiliary sequences

(a) **Fixed $t$, type B `[REFUTED]`.** A prime $q$ with
$\operatorname{ord}_q(4)=pt$ ($t$ fixed) and $q\mid4^p-k$ satisfies
$q\mid\Phi_t(4^p)$ (as $\Phi_{pt}(4)\mid\Phi_t(4^p)$ for $p\nmid t$), hence
$q\mid\Phi_t(k)$ after substituting $4^p\equiv k$, so $q\le|\Phi_t(k)|$
while $pt\mid q-1$: only $p\le(|\Phi_t(k)|-1)/t$ can occur `[PROVED]`
(`PHASE17_ZSIGMONDY_ROUTE.md` Lemma 2.1, with explicit tables; $t=1$: $q\mid k-1$,
$t=2$: $q\mid k+1$).

(b) **Variable $t=t(p)$ `[OPEN]`.** Escaping (a) requires $t\to\infty$.
Then $\Phi_t(k)\equiv0\pmod q$ gives $\operatorname{ord}_q(k)=t$ and
$k=(4^p)^j$ in the subgroup of order $t$ modulo $q$ with $\gcd(j,t)=1$;
divisibility $q\mid4^p-k$ needs $j=1$ exactly `[PROVED]` (cyclic-group
uniqueness). Order conditions (what Zsigmondy supplies) never give the
discrete logarithm $j=1$; forcing it is a varying-field Kummer/Chebotarev
condition with $p$ varying. `[OPEN]`, heuristically sparse
(probability $\approx1/\varphi(t)$) `[HEURISTIC]`. Computationally type-B
divisors are essentially absent (1 of 5683 trial incidences, Phase 17 S5)
`[COMPUTED]`.

(c) **Type-A pairs via auxiliary $\Phi_e(4)$. `[CONDITIONAL]` reduction,
`[OPEN]` ingredients.** A type-A witness is a pair $p<q$, $q\in P_k$,
$p\equiv\alpha_q\pmod{e_q}$ `[PROVED]`. If $e_q>p$ this is $\alpha_q=p$
exactly: a primitive prime divisor $q$ of $\Phi_{e_q}(4)$ (Bang gives some
$q$ for each $e$, with $q\equiv1\pmod e$, hence $q>p$ automatically) **and**
$\log_4k\equiv p\pmod q$ with $p$ admissible. Bang controls $e_q$ and $q$,
never $\alpha_q$; as $e$ varies, $\alpha_q$ is a Chebotarev-type variable.
Reversing the construction (choose $q$, then find admissible prime
$p\equiv\alpha_q\pmod{e_q}$ below $q$) needs a prime in an AP modulo
$e_q$ below $q$ (Linnik gives $\ll e_q^L$; $<q$ only if $e_q$ is
polylogarithmic in $q$, whose infinitude with $k\in\langle4\rangle$ is
`[OPEN]`) that is moreover admissible (`[OPEN]`, HD-type). See
`PHASE17_ZSIGMONDY_ROUTE.md` §2.3 for the full obstruction. No unconditional
infinite subfamily arises.

(d) **Fixed auxiliary Lucas sequence `[REFUTED]` unless §3.1.** If
$q\mid U_p(\alpha,\beta)$ primitively and $q\mid4^p-k$ with
$\alpha/\beta=4$, then $q\mid4^p-1$ and $q\mid4^p-k$ give $q\mid k-1$,
bounded `[PROVED]`; other fixed $(\alpha,\beta)$ give an order-$p$
condition on the unrelated element $\alpha/\beta$ modulo $q$ plus
$4^p\equiv k$, with no elimination available. `[OPEN]` in general,
`[REFUTED]` for the only ratio that matches base $4$.

(e) **Fixed modulus on $p$ `[REFUTED]` for $\omega$.** Imposing
$p\equiv r\pmod M$ ($M$ fixed) can force divisibility of $N_p$ only by the
finitely many primes $\ell\le M$ with $r\equiv\alpha_\ell\pmod{e_\ell}$,
all $<p$ for large $p$ and hence invisible to $\omega(p)$ `[PROVED]`.
Bounded $d_p,a_p,e_q,\alpha_q$ similarly force $p$ or $q$ to divide a fixed
nonzero integer `[PROVED]` (`PHASE17_ZSIGMONDY_ROUTE.md` Lemma 1.5, §2.6).

**Summary of §3.** Unconditional $\omega(p)\ge1$ is proved only in the
homogeneous solved cases $k=\pm1$ (outside scope) and on finite ranges
`[COMPUTED]` (Phase 17 S1: all admissible $p\le500000$ for
$k\in\{18,36,10,-30,-6,50,2\}$ except $k=10,p=3$; Phase 17 S2: $p\le10^6$
for five $k$). For square $k=c^2$, for $d_p$ prime, and for every
auxiliary-primitive-divisor formulation, the statement is `[OPEN]`
unconditionally and `[CONDITIONAL]` on $abc$ (§2.5) or on HD-type
equidistribution (for $\nu(p)\ge1$, strictly stronger).

## 4. Bottom line: (i), (ii), or (iii)?

**Sharpest defensible claim.** For fixed even $k\in K_{\rm remaining}$:

> $\omega(p)\ge1$ for all large admissible $p\in P_k$ is `[OPEN]`
> unconditionally, `[CONDITIONAL]` on the $abc$ conjecture (proved
> implication, §2.5), and `[HEURISTIC]` true. It is **not** known to be
> equivalent to $abc$ or any other named problem, and it is not likely
> false.

Classification against the three options:

- **(i) Provable now?** `[OPEN]` — No. The unconditional inputs are:
  $P^+(4^n-k)\to\infty$ (fixed-bound $S$-unit finiteness, §1.1), the
  structural dichotomy (§2.1), and finite-range computation. The gap
  between $P^+>B$ for each fixed $B$ and $P^+>p$ is exactly the growing
  smoothness bound, where $S$-unit, Bang/BHV, Nagell–Ljunggren, and
  Stewart-type homogeneous results all fail for identified reasons
  (§1.2–1.4). No proof of impossibility is claimed either: "not provable
  by any known theorem identified here" is the accurate statement, given
  unavailable web verification.
- **(ii) Equivalent to a named open problem?** Not as an equivalence:
  `[OPEN]` whether any named conjecture is equivalent to it. It **is**
  a consequence of the named $abc$ conjecture `[CONDITIONAL]` (§2.5),
  and it is a special case of the general open largest-prime-factor
  problem for non-homogeneous exponential sequences $a^n-k$ (a
  Pillai/$abc$-type problem). $abc$ is strictly stronger in scope; no
  converse reduction is known. For the $HD'$ programme only the weaker
  averaged form "$\omega(p)\ge1$ often enough that
  $\sum_{p\in P_k}\omega(p)/\varphi(d_p)=\infty$" is needed, and even
  that is `[OPEN]` (see `PHASE16/PHASE17` unresolved obligations);
  pointwise eventual $\omega(p)\ge1$ would still require
  $\sum_{p\in P_k}1/\varphi(d_p)=\infty$ over the non-smooth $p$ to feed
  divergence, and would **not** by itself give $\nu(p)\ge1$ (the class
  $a_p\bmod d_p$), hence would not alone solve Erdős 479. `[PROVED]`
  (logical relations, Phase 11 Bridge 2.6 / Phase 17 ledger)
- **(iii) Likely false?** `[HEURISTIC]` No. Modelling $N_p$ as a random
  integer of size $4^p$, $\Pr[N_p\ p\text{-smooth}]\approx\rho(u)$,
  $u=(2p\log2)/\log p$, $\log\rho(u)\approx-u\log u\approx-1.386\,p\,(1-o(1))$,
  so $\sum_{p}\rho(u_p)$ converges like $\sum_p4^{-p}$: expected finitely
  many smooth values, consistent with computation (one case, $k=10,p=3$,
  $p\le500000$ over seven $k$ `[COMPUTED]`; the extra local-conditions
  $q\in P_k$, $p\equiv\alpha_q\pmod{e_q}$ only make smoothness more
  special). There is no parametric identity producing infinitely many
  $p$-smooth values for fixed $k$ (identities for $k$ depending on $p$
  are useless here), and no candidate infinite family is known. The
  statement is therefore likely **true but open**, with $abc$ sufficient
  and no known necessary named conjecture.

**Consequence for Phase 17.** The degeneracy alternative "$\omega(p)=0$
for all large $p\in P_k$" in the $HD'$ bridge cannot be excluded
unconditionally by smooth-values theory as it stands; excluding it for
the divergence clause needs either $abc$ (sufficient, §2.5), a
Stewart-type bound for $4^n-k$ (`[OPEN]`, §1.4), or the averaged HD input
itself. Finite evidence is strong but is `[COMPUTED]`, not a proof.
