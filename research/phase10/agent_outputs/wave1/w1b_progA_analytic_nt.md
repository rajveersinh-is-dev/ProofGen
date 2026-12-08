## 1. Exact goal, reduction, and conventions

Fix even $k$ in the remaining case, $k\ne 4$, and work under the given
hypothesis that
\[
\mathcal P_k=\{p>2\text{ prime}:p\nmid k,\ \operatorname{ord}_p(k)
=\operatorname{ord}_p(4)=:d_p\}
\]
is infinite, with $p\le 2^{d_p}+1$.

Since $\mathbf F_p^\times$ is cyclic, the common order condition says
$\langle k\rangle=\langle4\rangle$ in $\mathbf F_p^\times$. Hence there is a
unique $a_p\bmod d_p$ such that
\[
4^{a_p}\equiv k\pmod p,\qquad 0\le a_p<d_p .
\]
Moreover
\[
d_p=\operatorname{ord}_p(4^{a_p})=\frac{d_p}{\gcd(a_p,d_p)},
\]
so $\gcd(a_p,d_p)=1$ (with the usual convention if $d_p=1$).

The required reciprocal-pair input is: for infinitely many $p\in\mathcal P_k$,
there is a prime
\[
q\mid 4^p-k,\qquad q\equiv a_p\pmod{d_p},
\]
with $q$ odd and $q\ne p$ (as needed for a factor $2pq$). The excluded
possibilities are degenerate for large $p$: $q=p$ would give
$p\mid4^p-k$, i.e. $p\mid4-k$ by Fermat; $q=2$ gives, for $d_p>2$,
$a_p\equiv2\pmod{d_p}$, hence $p\mid16-k$, apart from the already special
power-of-$4$ cases discussed below.

No GRH, Artin's conjecture, or Bateman--Horn input is invoked. Heuristic
expected counts are labelled as heuristics and are not used as proof steps.

## 2. Elementary constraints: fixed parameters capture only finitely many pairs

The following are unconditional and elementary.

1. **$d_p\to\infty$ along $\mathcal P_k$.** From $p\le2^{d_p}+1$,
   $d_p\ge\log_2(p-1)$. Equivalently, for fixed $d$, $\operatorname{ord}_p(4)=d$
   implies $p\mid\Phi_d(4)$, hence only finitely many such $p$.

2. **Fixed $a_p$ is finite unless $k$ is a power of $4$.**
   If $a_p=A$ is fixed and $d_p>A$, then $p\mid4^A-k$. Thus, if $k$ is not a
   power of $4$, $a_p$ is unbounded; in fact $p\le |4^{a_p}-k|$ for large $p$,
   so $a_p\gg\log p$. If instead $k=4^m$, then
   $\operatorname{ord}_p(k)=d_p/\gcd(d_p,m)$, so $p\in\mathcal P_k$ forces
   $\gcd(d_p,m)=1$ and $a_p\equiv m\pmod{d_p}$; for $d_p>m$ this is the fixed
   residue $m$. This special case still has $d_p\to\infty$.

3. **Fixed $q$ is almost always impossible.** Fix a prime $q$. For all large
   $p\in\mathcal P_k$, $d_p>q$. If $q\equiv a_p\pmod{d_p}$ with
   $0\le a_p<d_p$ and $0<q<d_p$, then $a_p=q$. Hence
   $4^q\equiv4^{a_p}\equiv k\pmod p$, i.e. $p\mid4^q-k$. For fixed $q$ this
   bounds $p$, unless $4^q-k=0$. So, apart from the case $k=4^q$ with that
   specific $q$, any sequence of witnesses $q$ must be unbounded as
   $p\to\infty$ in $\mathcal P_k$.

4. **The natural class $\equiv1\pmod{d_p}$ is the wrong class.**
   Primitive prime divisors of $\Phi_{d_p}(4)$ satisfy $q\equiv1\pmod{d_p}$
   (or $q\mid d_p$). This matches the requirement only if $a_p\equiv1\pmod{d_p}$,
   i.e. $4\equiv k\pmod p$, i.e. $p\mid k-4$. For $k\ne4$ that is finite.
   This is why the case $k=4$, where $a_p=1$, is aligned with
   Zsigmondy-type constructions, while the remaining case is not.

5. **Ranges.** Always
   \[
   \log_2(p-1)\le d_p\le p-1,\qquad \gcd(a_p,d_p)=1,\qquad q\mid4^p-k\le4^p .
   \]
   Also $\phi(d_p)\gg d_p/\log\log d_p$, so even in the minimal range
   $d_p\asymp\log p$ one has $\phi(d_p)\to\infty$ at least like
   $(\log p)/\log\log p$.

Consequence: any successful proof must be genuinely uniform as
$(d_p,a_p)$ vary. Fixed modulus, fixed field, fixed $q$, fixed $a$, or fixed
$d$ arguments can only produce finitely many $p\in\mathcal P_k$.

## 3. Brun and Selberg sieves: hypothesis check

**Standard hypotheses.** A sieve in the exponent variable $n\le x$ needs:
(i) a fixed sifting set of primes; (ii) periodic local densities for
$\ell\mid4^n-k$ modulo $\ell$; (iii) a level of distribution $D$ with
remainder $\sum_{m\le D}|A_m-\frac{\omega(m)}mA|=o(\text{main})$; and, for a
lower bound giving a genuine prime (rather than an almost-prime), a
fundamental lemma with dimension not tending to $0$. For fixed prime $\ell$,
$\ell\mid4^n-k$ is periodic in $n$ modulo $\operatorname{ord}_\ell(4)$ if
$k\in\langle4\rangle\bmod\ell$, and empty otherwise.

**Check against the problem.**

- The desired sifting set $\{q:q\equiv a_p\pmod{d_p}\}$ depends on the
  sieved index $p$ itself, through $(a_p,d_p)$. There is no fixed sifting
  set and no fixed $\omega(q)/q$ density.

- The ambient sequence is not all integers $n\le x$, nor all primes $\le x$,
  but primes $p\in\mathcal P_k\le x$. Membership in $\mathcal P_k$ is not a
  periodic condition modulo a fixed integer. It is an exact order condition:
  for each fixed $d$, $\{p:d_p=d\}$ is finite. Hence the needed distribution
  of $\mathcal P_k$ in residue classes modulo $m\le D$ is unavailable.

- Periods modulo sifting primes $q$ are $\operatorname{ord}_q(4)$, which can be
  as large as $q$. To sift prime divisors $q$ of $4^p-k$ one would need
  $q$ up to a positive power of $4^p$ in the values, while the exponent range
  is only $p\le x$. The remainder moduli are far beyond any known level of
  distribution for $\mathcal P_k$.

- **Parity barrier.** Brun/Selberg lower bounds for thin sequences detect
  almost-prime values or prime factors $>z$ in a weak sense; they do not
  prove a prime value, nor a prime divisor in a prescribed thin residue
  system. Formally, for maximal $z\asymp4^p$,
  \[
  \sum_{\substack{q\le z\\ q\equiv a_p\;(d_p)}}\frac1q
  \sim \frac{\log\log z}{\phi(d_p)}\sim\frac{\log p}{\phi(d_p)} .
  \]
  This is the usual heuristic expected number of prime divisors in the
  class. If $\phi(d_p)\gg\log p$ it tends to $0$; the formal sieve dimension
  tends to $0$ and the fundamental lemma gives no uniform positive lower
  bound. Selberg weights optimize upper bounds; they do not remove the
  parity problem or supply the missing level of distribution.

Verdict: Brun and Selberg fail on fixed sifting set, periodicity of
$\mathcal P_k$, level of distribution, and parity/dimension.

## 4. Large sieve and character sums: hypothesis check

**Large sieve.** For $a_n$ supported on $n\le N$,
\[
\sum_{m\le Q}\frac{m}{\phi(m)}\sideset{}{^*}\sum_{\chi\bmod m}
\Bigl|\sum_n a_n\chi(n)\Bigr|^2\le (N+Q^2)\sum_n|a_n|^2 .
\]
Hypotheses in applications: moduli $m\le Q$ independent of the summand index;
a usable range $Q^2\lesssim N$ for nontriviality; and multiplicative/character
structure in $n$ to extract a main term.

**Check.** Take $N=x$ for $p\in\mathcal P_k\le x$.

- To encode $q\mid4^p-k$ by characters modulo $q$ one needs
  \[
  \mathbf 1_{4^p\equiv k\;(q)}=\frac1{q-1}\sum_{\chi\bmod q}\bar\chi(k)\chi(4)^p ,
  \]
  so $Q$ must reach the sifting primes $q$. But witnesses $q$ may exceed
  $x^{1/2}$ (they divide numbers up to $4^x$), at which point $Q^2$ dominates
  $N$ and the large sieve is worse than trivial. It also gives upper bounds
  for character sums, not a lower bound for existence of one divisor.

- To encode $q\equiv a_p\pmod{d_p}$ one needs characters $\psi\bmod d_p$ and
  the factor $\bar\psi(a_p)$. But $a_p$ is a discrete logarithm modulo $p$,
  not the integer $p$ and not a Dirichlet character value $\chi(p)$ of fixed
  conductor. Rewriting $\psi(a_p)$ through characters modulo $p$ makes the
  modulus depend on the summand $p$ itself, outside the large-sieve setup.

**Character sums (P\'olya--Vinogradov, Burgess, Weil).** These require either
complete sums over a finite field, or incomplete sums over intervals long
relative to the modulus (Burgess range $H\gg m^{1/4+\varepsilon}$), or sums
over a fixed algebraic variety/finite field.

Here the relevant sums are of two disjoint types: for fixed $p$, Fourier
expansion in $\mathbf F_q^\times$ is exactly the projector onto the discrete
log condition $4^p\equiv k\pmod q$; estimating its individual character terms
is equivalent to the original discrete-log divisor problem. For fixed $q$,
summing over $p\in\mathcal P_k\le x$ involves $\chi(4)^p$ with
$\operatorname{ord}(\chi(4))$ up to $q-1$, while $q$ can be as large as $4^p$;
the interval length $x$ is far below the Burgess range, and $\mathcal P_k$ has
no known Fourier decay. Weil bounds do not apply because the sums are over
thin sets of primes, not over field elements.

Verdict: the moduli are either too large for the interval, depend on the
summand, or are Fourier-dual to the discrete logarithm itself.

## 5. Bombieri--Vinogradov and Barban--Davenport--Halberstam: hypothesis check

**Bombieri--Vinogradov.** In standard form, for $B$ large,
\[
\sum_{m\le X^{1/2}(\log X)^{-B}}\max_{(a,m)=1}
\bigl|\pi(X;m,a)-\operatorname{Li}(X)/\phi(m)\bigr|
\ll X(\log X)^{-A}.
\]
Hypotheses: average over moduli $m\le X^{1/2-\varepsilon}$; counted primes
$\le X$ independent of the modulus; residue $a$ fixed for each $m$ in the max.

**Barban--Davenport--Halberstam.** This controls the variance of
$\psi(X;m,a)-X/\phi(m)$ averaged over all moduli $m\le Q$ and all residue
classes $a\bmod m$, in ranges up to $Q\le X(\log X)^{-A}$ in the usual
formulations. It is an average equidistribution statement over all classes;
exceptional classes are allowed.

**Check.** There are two tempting instantiations, and both fail for a
different reason.

- **$q$-aspect:** $X=4^p$, modulus $m=d_p$, class $a_p$. The range is excellent:
  $d_p\le p\ll X^{1/2}$, and Siegel--Walfisz even applies since
  $d_p\le(\log X)^A$ for fixed $A=2$ and large $p$. This proves many abstract
  primes $q\equiv a_p\pmod{d_p}$ exist. But BV/BDH count all such primes;
  the problem needs one such $q$ dividing the *specific* integer $4^p-k$.
  The divisor primes are an astronomically thin subset of
  $\pi(X;d_p,a_p)$ primes. BV/BDH say nothing about that subset.

- **$p$-aspect:** $X=x$, moduli $m=\operatorname{ord}_q(4)$ or $q$ itself,
  counted objects $p\in\mathcal P_k\le x$ with $p\equiv b_q\pmod{\operatorname{ord}_q(4)}$
  (where $4^{b_q}\equiv k\pmod q$) and $q\equiv a_p\pmod{d_p}$. BV would need
  $m\le x^{1/2-\varepsilon}$ and $p$ ranging over primes in APs. But
  $p\in\mathcal P_k$ is not an AP condition, $\operatorname{ord}_q(4)$ can be
  $\gg x^{1/2}$, and the extra condition $q\equiv a_p\pmod{d_p}$ ties the
  modulus $d_p$ to $p$.

- **BDH exceptional classes.** The pairs $(d_p,a_p)$ are one sequence of
  classes. A variance bound averaged over all $(m,a)$ permits a thin sequence
  of bad classes; it cannot guarantee the specific class $a_p\bmod d_p$ for
  the specific $p$, and again it concerns primes in APs, not prime divisors
  of $4^p-k$.

Verdict: BV/BDH hypotheses are either satisfied in an aspect that does not
encode divisibility, or violated in the aspect that would encode it.

## 6. Unconditional Chebotarev: fixed field versus tower

**Standard unconditional forms.** For a fixed Galois extension $L/\mathbf Q$,
effective Chebotarev (Lagarias--Odlyzko; uniform versions by
Thorner--Zaman and others) counts prime ideals $\le x$ with prescribed
Frobenius, with error $o(\text{main})$ only when $x$ is large relative to the
degree $n_L$ and discriminant $\Delta_L$; in the usual zero-free-region
arguments one needs $\log x$ to dominate a positive power of
$n_L\log\Delta_L$. Bombieri--Vinogradov-type Chebotarev averages over
families with fixed Galois group and controlled conductor. All are
unconditional, but uniformity in the field is severely limited.

**Trap 1: Frobenius is not exact order.** Let
$L_d=\mathbf Q(\zeta_d,4^{1/d},k^{1/d})$. Frobenius conditions in $L_d$ encode
power-residue symbols such as $4^{(p-1)/d}$ and $k^{(p-1)/d}$ in
$\mathbf F_p^\times$, together with $d\mid p-1$. They do **not** encode
$\operatorname{ord}_p(4)=d$. Example: $d=3$, $p=13$ has
$4^{(p-1)/3}=4^4\equiv9\pmod{13}$, a primitive cube root of unity, yet
$\operatorname{ord}_{13}(4)=6\ne3$. Exact order $d$ is equivalent to
$p\mid\Phi_d(4)$ (for $p\nmid d$, automatic here since $d\mid p-1$), hence
finite for fixed $d$. Thus fixed-field Chebotarev counts a different set;
its intersection with $\{p:d_p=d\}$ is finite.

**Trap 2: varying $d$ leaves the unconditional range.** For
$L_d$ as above, $n_{L_d}\ge\phi(d)$ since $L_d\supset\mathbf Q(\zeta_d)$, and
standard discriminant lower bounds give
$\log\Delta_{L_d}\gg n_{L_d}\log n_{L_d}$. Hence
\[
n_{L_d}\log\Delta_{L_d}\gg \phi(d)^2\log\phi(d).
\]
In the $p$-aspect, with prime bound $x$ and $d=d_p\ge\log_2(p-1)$, even the
minimal possible $\phi(d_p)\gg(\log x)/\log\log x$ gives
\[
\phi(d_p)^2\log\phi(d_p)\gg \frac{(\log x)^2}{\log\log x}\gg\log x .
\]
So the fields encoding $(d_p,a_p)$ are outside every standard unconditional
effective Chebotarev range already at the minimal growth
$d_p\asymp\log x$. Averaging (Bombieri--Vinogradov for Chebotarev) does not
help: the Galois group and conductor change with $d$, and the conductor
exponent is already $\gg\log x$ in the $p$-aspect.

**Trap 3: the $q$-divisor condition is not a finite-field Frobenius condition.**
For fixed $p$, $q\mid4^p-k$ means that the discrete logarithm
$\log_4 k\bmod q$ equals $p\bmod\operatorname{ord}_q(4)$. The order
$\operatorname{ord}_q(4)$ is unbounded as $q$ varies. Encoding this in
Kummer fields $\mathbf Q(\zeta_e,4^{1/e},k^{1/e})$ requires $e$ to vary over
divisors of $q-1$; any fixed $e$ gives $q\mid4^e-1$, finite. Using exponent
$p$ Kummer fields $\mathbf Q(\zeta_p,4^{1/p},k^{1/p})$ has degree at least
$p-1$ and $n\log\Delta\gg p^2\log p$, while $\log(4^p)\asymp p$ (outside the
range), and in any case Frobenius there encodes $p$-th power residue symbols,
not the discrete-log equation $4^p\equiv k\pmod q$.

Verdict: fixed Chebotarev counts the wrong set; tower Chebotarev is outside
the unconditional uniformity range; the divisor condition is not Frobenius in
any single finite extension.

## 7. The exact analytic barrier

The obstruction is the conjunction of three uniformity failures. This is a
statement about the hypotheses of the available theorems, not a disproof of
the desired conclusion.

**(U1) Unbounded joint parameters.** As proved in §2, fixed $d$, fixed $a$,
or fixed $q$ (outside the power-of-$4$ exception) give only finitely many
$p\in\mathcal P_k$. Since $d_p\ge\log_2(p-1)$ and, unless $k=4^m$,
$a_p\gg\log p$, a proof must handle fields of degree at least $\phi(d_p)\to\infty$
with $\log\Delta\gg\phi(d_p)\log\phi(d_p)$.

**(U2) Level/conductor thresholds are crossed at minimal growth.**
In the $p$-aspect the relevant conductor exponent is
$\gg\phi(d_p)^2\log\phi(d_p)\gg(\log x)^2/\log\log x\gg\log x$ already when
$d_p$ is minimal. In the exponent-sieve aspect the sifting primes $q$ and
periods $\operatorname{ord}_q(4)$ exceed the Bombieri--Vinogradov/large-sieve
level $Q^2\lesssim x$. In the $q$-aspect the cyclotomic part
$\mathbf Q(\zeta_{d_p})$ is in range for abstract primes when $d_p$ is small,
but the discrete-log/divisor part is not a Frobenius condition in that field.

**(U3) Prime divisor in a thin class: dimension and parity.**
Heuristically (not a proof), $\omega(4^p-k)\sim\log p$ and equidistribution
mod $d_p$ would give expected hits
$\lambda_p\sim(\log p)/\phi(d_p)$. If $\phi(d_p)\gg\log p$, then
$\lambda_p\to0$. Even in the best case $d_p=O(\log p)$, the number of such
$p\le x$ in $\mathcal P_k$ is at most
\[
\sum_{d\le C\log x}\omega(\Phi_d(4))
\le\sum_{d\le C\log x} O(d)=O((\log x)^2),
\]
using $|\Phi_d(4)|\le5^{\phi(d)}$. Thus an aggregate proof would need error
terms $<1$ in absolute pair counts over a polylog-sized set of $p$'s, or a
per-$p$ divisor theorem with $\lambda_p=O(1)$. Sieve methods instead lose a
prime factor through parity and require dimension $\gg1$, i.e.
$\log\log z\gg\phi(d_p)$ with $z\le4^p$, i.e. $\phi(d_p)\ll\log p$ at best.

Algebraically, the core is a correlation between discrete logs in two
different finite fields:
\[
4^{a_p}\equiv k\pmod p,\qquad
4^p\equiv k\pmod q,\qquad
q\equiv a_p\pmod{\operatorname{ord}_p(4)} .
\]
No fixed Dirichlet character, finite Chebotarev field, or complete finite-field
character sum encodes this joint condition with the required uniformity.

## 8. Verdict and genuinely sufficient replacement

**Verdict.** From the stated hypothesis "$\mathcal P_k$ is infinite" alone,
neither Brun/Selberg sieves, nor the large sieve, nor character sums, nor
Bombieri--Vinogradov, nor Barban--Davenport--Halberstam, nor unconditional
Chebotarev in fixed or tower form proves infinitely many $p\in\mathcal P_k$
admitting a prime divisor $q\mid4^p-k$ with $q\equiv a_p\pmod{d_p}$. Each
method fails a specific hypothesis: fixed sifting set/periodicity, level of
distribution, modulus independent of summand, range
$Q\le X^{1/2-\varepsilon}$ or variance over all classes, exact-order versus
Frobenius, or conductor/degree uniformity in the tower. The two easy
projections — abstract primes $q\equiv a_p\pmod{d_p}$ by Dirichlet/
Siegel--Walfisz/Linnik, and infinitely many prime exponents $p$ with
$q_0\mid4^p-k$ for one fixed good $q_0$ by Dirichlet in APs — do not combine:
the second loses $p\in\mathcal P_k$ and the congruence
$q_0\equiv a_p\pmod{d_p}$ (which for $d_p>q_0$ forces $p\mid4^{q_0}-k$).

**What would suffice.** A genuinely sufficient new input would need all of
the following, in quantitative form:

- **(R1) A controlled subfamily.** Infinitely many $p\in\mathcal P_k$ with
  $\phi(d_p)\ll(\log p)(\log\log p)^{O(1)}$ (near the minimum permitted by
  $d_p\ge\log_2(p-1)$) and nontrivial character sums over $a_p\bmod d_p$
  cancelling on average over the subfamily. Infinitude of $\mathcal P_k$
  alone does not give this; if $d_p\asymp p$ typically, the heuristic
  $\sum_p(\log p)/\phi(d_p)$ need not diverge on a sparse subsequence.

- **(R2) Uniform tower equidistribution.** A Bombieri--Vinogradov/Chebotarev
  theorem for the Kummer tower $L_d=\mathbf Q(\zeta_d,4^{1/d},k^{1/d})$ with
  error $o(\text{main})$ uniformly for $d$ in the range from (R1) in the
  $p$-aspect. Since $n_{L_d}\log\Delta_{L_d}\gg\phi(d)^2\log\phi(d)$ and
  $\phi(d)\gg(\log x)/\log\log x$ minimally, this requires a zero-free/large-sieve
  uniformity beyond the Lagarias--Odlyzko/Thorner--Zaman type ranges.

- **(R3) A prime-divisor level theorem.** A fundamental-lemma/switching
  principle for the sequence $4^p-k$ over the subfamily from (R1), sifted by
  primes $q\equiv a_p\pmod{d_p}$, with dimension bounded below (equivalently
  $\phi(d_p)=O(\log p)$ at $z\asymp4^p$) and remainder $o(\text{main})$,
  strong enough to overcome parity and produce a genuine prime divisor $q$,
  not merely an almost-prime divisor.

With (R1)--(R3), a weighted sieve/switching argument counting pairs
$(p,q)$ could in principle yield the result. Without them, the barrier in
§7 is exact at the level of current unconditional technology: unbounded
varying modulus/field, conductor exponent already $\gg\log x$ at minimal
parameter growth, and a parity-thin prime-divisor problem coupled to
discrete logarithms in two fields.
