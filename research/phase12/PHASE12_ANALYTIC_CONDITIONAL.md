# Phase 12 --- Analytic / Conditional Theory for Erdős 479 (Agent S4)

**Status.** Research note, not a proof. Nothing here proves Erdős 479, `ReciprocalFourPrimeSupply k`,
or `(A k).Infinite` for any $k \in K_{\rm remaining}$. Every claim is labelled
**[PROVED]**, **[CONDITIONAL]**, **[COMPUTED]**, **[HEURISTIC]** or **[OPEN]**. Conditional
statements are never presented as unconditional, and the open problem is never assumed.

## 1. Setup and the one unconditional supply step

Fix even $k \in K_{\rm remaining}$, so $k \neq 4^c$ for every $c \ge 0$. For $p \in P_k$
\[
  d_p = \operatorname{ord}_p(4) = \operatorname{ord}_p(k), \qquad
  a_p \in [0,d_p), \quad 4^{a_p}\equiv k \pmod p, \qquad \gcd(a_p,d_p)=1,
\]
and $d_p \mid (p-1)/2$ (F1--F3 of `PHASE11_AVERAGE_SUPPLY.md`). Write $N_p = 4^p-k$ and
\[
  \nu(p) := \#\{q \text{ prime}: q \mid N_p,\ q>p,\ q\nmid d_p,\ q\equiv a_p \!\!\pmod{d_p}\}.
\]

**Lemma 1 (supply step). [PROVED]** If $q$ is prime with $q \mid 4^p-k$ and $q \equiv a_p \pmod{d_p}$,
then $p \mid 4^q-k$, hence $2pq \in A(k)$.

*Proof.* $q \equiv a_p \pmod{d_p}$ and $d_p=\operatorname{ord}_p(4)$ give
$4^q \equiv 4^{a_p} \equiv k \pmod p$, so $p \mid 4^q-k$; also $q \mid 4^p-k$. For even $k$ and odd
primes $p \ne q$, `reciprocalTwo_mem_A` yields $2pq \mid 2^{2pq}-k$. $\square$

Thus `ReciprocalFourPrimeSupply k` is exactly the statement $\nu(p)>0$ for infinitely many $p$,
with the witnesses unbounded. Everything below concerns producing such a $q$.

## 2. Candidate hypotheses, evaluated honestly

### (i) Bateman--Horn / Schinzel for $2^p-k$ and $4^p-k$

**Precise form.** The literal Bateman--Horn conjecture concerns irreducible *polynomial* forms;
$4^p-k$ is exponential, so the honest analogue is a Schinzel/Bunyakovsky-type hypothesis for the
exponential sequence: $\#\{p\le X : 4^p-k \text{ prime}\} \sim c\,X/\log X$ **[HEURISTIC]**. The same
for $2^p-k$.

**Derivation attempt. [PROVED negative]** Even if $4^p-k$ is prime infinitely often, it gives no
supply. If $q = 4^p-k$ is prime, then $p\equiv 1 \pmod{d_p}$ (as $d_p\mid p-1$) and $4^p\equiv 4 \pmod{d_p}$,
so $q \equiv 4-k \pmod{d_p}$. The condition $q \equiv a_p$ then forces $a_p \equiv 4-k \pmod{d_p}$, hence
$p \mid 4^{4-k}-k$ for infinitely many $p$, hence $k = 4^{4-k}$ --- impossible on $K_{\rm remaining}$.
Likewise $q=2^p-k$ forces $a_p\equiv 2-k$, hence $k=4^{2-k}$, impossible.

**Verdict.** (i) is *not sufficient even in its strongest form*. It controls primality, not the
congruence class of the divisor, and the class of a prime value is pinned to $4-k$ (or $2-k$).

### (ii) Hooley-style divisor equidistribution for the prime divisors of $4^p-k$ mod $d_p$

**Precise form.** For $\chi$ a character mod $d_p$ put
$T_p(\chi) := \sum_{q\mid N_p,\ q>p,\ q\nmid d_p}\chi(q)$ and $T_p(\chi_0)=\omega(p)$.
The Hooley-type hypothesis is a uniform discrepancy statement
\[
  \mathbf{HD}(\eta):\qquad
  |T_p(\chi)| \le \eta(p)\,\omega(p)\quad \text{for every } \chi\ne\chi_0,
  \qquad \eta(p)\,\varphi(d_p) \to 0 ,
\]
for $p$ in an infinite set $S\subseteq P_k$. **[CONDITIONAL]**

**Derivation. [PROVED implication, given HD]** Orthogonality gives the count in the class
\[
  \nu(p) = \frac1{\varphi(d_p)}\sum_{\chi \bmod d_p}\overline{\chi(a_p)}\,T_p(\chi)
        = \frac{\omega(p)}{\varphi(d_p)} + O\!\big(\eta(p)\,\omega(p)\big).
\]
Since $\gcd(a_p,d_p)=1$, the principal term is the equidistributed one. If
$\omega(p) \ge 2\varphi(d_p)$ and $\eta(p)\varphi(d_p)\le \tfrac12$ then $\nu(p)\ge 1$.

**What extra uniformity is needed.** Two things beyond HD: (a) a non-degeneracy
$\omega(p)\to\infty$ --- not known, only $\omega(N_p)\ge 1$ is trivial; (b) a subsequence with
$\varphi(d_p)\ll \omega(p)$, i.e. near-minimal order $\varphi(d_p)\ll \log p/\log\log p$, since
$d_p\ge \log_2(p-1)$ always. Requirement (b) is exactly R1 of `w1b_progA_analytic_nt.md` §8.

**Verdict.** This is the closest genuine route, but HD alone is insufficient without the small-order
subsequence.

### (iii) GRH + Artin's primitive root conjecture

**Precise form.** GRH for the Dedekind zeta functions of the Kummer tower
$L_d=\mathbb{Q}(\zeta_d,4^{1/d},k^{1/d})$, together with Artin's conjecture ($d_p=(p-1)/2$ for a
positive proportion of $p$). **[CONDITIONAL]**

**Does it help? [PROVED range failure, under Artin]** Artin forces $\varphi(d_p)\sim p/2$, so the
expected number of divisors in class $a_p$ is $\asymp \log p/\varphi(d_p)\to 0$: the problem becomes
*worse*, not better. GRH gives effective Chebotarev with least-prime bound $O(\log^2\Delta_{L_d})$, but
$\log\Delta_{L_d}\gg \varphi(d_p)^2\log\varphi(d_p)\sim p^2\log p$ while $\log(4^p)\asymp p$; even GRH
cannot bridge $p$ versus $p^4$. GRH supplies no average over the varying field.

**Verdict.** GRH + Artin does *not* help; under Artin the density of witnesses collapses fastest.

### (iv) Infinitely many primes in a specific set with Chebotarev density

**Precise form.** A set $\mathcal{Q}$ of primes, defined independently of the answer, with a
positive Chebotarev density in a fixed number field, such that every $q\in\mathcal{Q}$ is a witness.

**Derivation / obstruction. [OPEN / negative]** The only Chebotarev-detectable set attached to $p$
is $\{q : q\equiv a_p \pmod{d_p}\}$, whose density is $1/\varphi(d_p)\to 0$ and whose modulus
$d_p$ *depends on $p$*. The condition $q \mid 4^p-k$ is a discrete-log condition mod $q$
($\log_4 k \equiv p \bmod \operatorname{ord}_q(4)$), not a Frobenius condition in any fixed field
(`PHASE10_PRIME_SUPPLY_ATTACKS.md` §2, `w1b_progA_analytic_nt.md` §6). Defining
$\mathcal{Q}=\{q:\exists p\in P_k,\ q\mid 4^p-k,\ q\equiv a_p\}$ makes the statement circular.

**Verdict.** No non-circular Chebotarev set exists; (iv) as usually phrased is either vacuous or
the original problem.

## 3. The weakest sufficient hypothesis found

None of (i)--(iv) is literally sufficient. The weakest *standard* hypothesis that does give the
supply is an averaged Hooley equidistribution together with a divergence input:

> **HD$'$. [CONDITIONAL]** For $X\to\infty$,
> \[
> \sum_{\substack{p\in P_k\\ p\le X}}\frac1{\varphi(d_p)}\sum_{\chi\ne\chi_0}|T_p(\chi)|
>   = o\!\left(\sum_{\substack{p\in P_k\\ p\le X}}\frac{\omega(p)}{\varphi(d_p)}\right),
> \qquad\text{and}\qquad
> \sum_{p\in P_k}\frac1{\varphi(d_p)}=\infty .
> \]

**Proof sketch that HD$'$ implies `ReciprocalFourPrimeSupply k`. [PROVED implication]**
By orthogonality, $\nu(p) = \omega(p)/\varphi(d_p) + R_p$ with
$|R_p| \le \frac1{\varphi(d_p)}\sum_{\chi\ne\chi_0}|T_p(\chi)|$. Summing,
$\sum_{p\le X}\nu(p) = (1+o(1))\sum_{p\le X}\omega(p)/\varphi(d_p)$.
Since $\omega(p)\ge 1$, the main term is $\ge \sum_{p\le X}1/\varphi(d_p)\to\infty$. If $\nu(p)>0$
for only finitely many $p$, then $\sum_{p\le X}\nu(p)$ stays bounded (each $\nu(p)\le \log_2 N_p\le 2p$),
a contradiction. Hence $\nu(p)>0$ for infinitely many $p$, and witnesses are unbounded because
$p<q$. $\square$

This is H3 + divergence of `PHASE11_AVERAGE_SUPPLY.md` §2.3. It is strictly weaker than assuming a
witness, but strictly stronger than any theorem available.

## 4. Exact obstruction audit

**Brun / Selberg sieve.** The sifting set $\{q:q\equiv a_p\pmod{d_p}\}$ depends on the sieved index
$p$; $P_k$ is not periodic mod any fixed $m$ (exact-order condition: for fixed $d$, $\{p:d_p=d\}$ is
finite); the sifting modulus $d_p\to\infty$ with $\varphi(d_p)\gg(\log p)/\log\log p$, so the sieve
dimension $\sum_{q\le z,\ q\equiv a_p}1/q \sim \log\log z/\varphi(d_p)$ tends to $0$; and the parity
barrier forbids detecting a prime divisor rather than an almost-prime. *Precise failing hypothesis:*
fixed sifting set and positive sieve dimension. See `PHASE10_PRIME_SUPPLY_ATTACKS.md` §3 and
`w1b_progA_analytic_nt.md` §3.

**Large sieve.** To detect $q\mid 4^p-k$ by characters mod $q$ one needs moduli $Q$ up to the
witnesses $q\le 4^p$, so $Q^2\gg N$ ($N=p$ in the exponent range) and the inequality is worse than
trivial. To detect $q\equiv a_p\pmod{d_p}$ one needs $\overline{\psi(a_p)}$ with $\psi$ mod $d_p$, but
$a_p$ is a discrete logarithm mod $p$, not a fixed-conductor Dirichlet character value $\chi(p)$; the
modulus depends on the summand. *Precise failing hypothesis:* moduli independent of the summand and
$Q^2\lesssim N$. See `w1b_progA_analytic_nt.md` §4.

**Pólya--Vinogradov / Burgess / Weil.** PV and Burgess need the interval length $H\gg m^{1/4+\varepsilon}$
relative to the character modulus $m$; here the interval in $p$ has length $\asymp p$ while the
relevant modulus can be $q\asymp 4^p$. Weil bounds control complete sums over a finite field or a
fixed variety, whereas the sums here run over the thin set $P_k$, which has no known Fourier decay.
*Precise failing hypothesis:* interval length relative to modulus, and a complete algebraic family.

**Bombieri--Vinogradov / Barban--Davenport--Halberstam.** In the $q$-aspect ($X=4^p$, modulus $d_p$)
the range is comfortable, but BV/BDH count *all* primes $q\equiv a_p\pmod{d_p}$, not the astronomically
thin subset dividing the specific integer $4^p-k$. In the $p$-aspect the relevant moduli
$\operatorname{ord}_q(4)$ can exceed $x^{1/2}$, and $P_k$ is not an arithmetic progression. BDH averages
over all classes and permits exceptional ones, whereas $(d_p,a_p)$ is a single specific sequence.
*Precise failing hypothesis:* controlling the specific residue class of a specific divisor set, not an
average over all classes.

**Fixed / varying-field Chebotarev.** Fixed field: Frobenius encodes power-residue symbols, not exact
order ($d=3$, $p=13$ has $4^{(p-1)/3}\equiv 9$ yet $\operatorname{ord}_{13}(4)=6\ne 3$); exact order $d$
is $p\mid\Phi_d(4)$, finite for fixed $d$. Varying field $L_d$: $\log\Delta_{L_d}\gg\varphi(d)^2\log\varphi(d)$
already exceeds $\log x$ at the minimal $d_p\asymp\log x$. *Precise failing hypothesis:* exact order
versus Frobenius, and conductor uniformity in the tower. See `w1b_progA_analytic_nt.md` §6.

**Kloosterman / bilinear forms.** Kloosterman sums $K(a,b;q)=\sum_x e((ax+b\bar x)/q)$ control
equations with a modular inverse $x\bar x\equiv 1$; the condition $4^p\equiv k\pmod q$ is purely
multiplicative (detected by $\sum_\chi\bar\chi(k)\chi(4)^p$), so no inversion appears. Bilinear methods
(dispersion, Deshouillers--Iwaniec) need the counting function to separate as $\sum_{m,n}\alpha_m\beta_n$
over a product range; $q\mid 4^p-k$ is not of the form $\alpha_p\beta_q$, and the "modulus" $q$ ranges up
to $4^x$ while the $p$-variable has length only $x$, so the dispersion range $Q\le x^{2/3}$ is empty.
*Precise failing hypothesis:* an algebraic (inverse) structure and a usable bilinear range.

## 5. What would a proof need

The single analytic estimate whose truth would close the supply is the following sharp form of
character cancellation on an averaged set:

> **Estimate E. [OPEN]** There is $\delta>0$ such that for all large $X$,
> \[
> \sum_{\substack{p\in P_k\\ p\le X}}
>   \frac1{\varphi(d_p)}\sum_{\chi\ne\chi_0}\overline{\chi(a_p)}\,T_p(\chi)
>   \;\le\; -\delta \sum_{\substack{p\in P_k\\ p\le X}}\frac{\omega(p)}{\varphi(d_p)},
> \qquad\text{with}\qquad \sum_{p\in P_k}\frac1{\varphi(d_p)}=\infty .
> \]

Equivalently, in non-negative form: $\sum_{p\le X}\nu(p) \ge \delta\sum_{p\le X}\omega(p)/\varphi(d_p)$
with the latter divergent. This is exactly HD$'$ rearranged. The sharpest *sufficient* structural
input is a uniform Hooley theorem for the divisor residues of $4^p-k$ modulo $d_p$ on the
subsequence where $\varphi(d_p)\ll\log p$, together with $\sum_{p\in P_k}1/p=\infty$ (which implies
the divergence by $\varphi(d_p)\le d_p$).

## 6. Ranked formalizable Lean lemmas (pure algebra / order theory)

Each is independent of the open problem and provable from Mathlib's `ZMod` / `orderOf` API.

1. **`pow_congr_discreteLog`** --- *[PROVED, math]* For $p\in P_k$, $q$ prime, $q\equiv a_p\pmod{d_p}$
   implies $4^q\equiv k\pmod p$. *Sketch:* $q=a_p+t\,d_p$ and $4^{d_p}=1$; reduce mod the period.
   *(High value: it is Lemma 1's engine; immediate in Lean.)*
2. **`selfLog_iff`** --- *[PROVED, math]* For odd primes $p\ne q$, $p\nmid k$:
   $(q\mid 4^p-k \wedge q\equiv a_p \pmod{d_p}) \iff (q\mid 4^p-k \wedge p\mid 4^q-k)$.
   *Sketch:* apply `four_pow_sub_dvd_iff_discreteLog` at $p$ to $p\mid 4^q-k$ and conversely.
   *(Turns supply into mutual divisibility.)*
3. **`divisor_dichotomy`** --- *[PROVED, math]* If $q\mid 4^p-k$, $q\ne p$, $q\nmid k$ odd, then
   $q\in P_k$ or $q\equiv 1\pmod p$. *Sketch:* with $e=\operatorname{ord}_q(4)$, $f=\operatorname{ord}_q(k)$,
   $f\mid e$ and $e/\gcd(e,p)=f$; if $p\nmid e$ then $f=e$, else $p\mid e\mid q-1$.
   *(Explains why the target class is neither $1$ nor a fixed class.)*
4. **`gcd_discreteLog_orderOf`** --- *[PROVED, math]* For $p\in P_k$, $\gcd(a_p,d_p)=1$.
   *Sketch:* $d_p=\operatorname{ord}_p(k)=\operatorname{ord}_p(4^{a_p})=d_p/\gcd(a_p,d_p)$.
   *(Makes $a_p$ a unit, so every $q\equiv a_p$ is coprime to $d_p$.)*
5. **`class_indicator_orthogonality`** --- *[PROVED, math]* For $(q,d)=1$,
   $\mathbf 1_{q\equiv a\,(d)}=\frac1{\varphi(d)}\sum_{\chi \bmod d}\overline{\chi(a)}\chi(q)$.
   *Sketch:* orthogonality of characters on $(\mathbb Z/d\mathbb Z)^\times$.
   *(Formalises the exact step converting HD$'$ into $\nu(p)$.)*

## 7. Honest bottom line

- The frontier is a correlation of discrete logarithms in two fields:
  $4^{a_p}\equiv k\,(p)$, $4^p\equiv k\,(q)$, $q\equiv a_p\,(d_p)$, $d_p\mid (p-1)/2$.
- (i) primality hypotheses are provably insufficient; (iii) GRH + Artin does not help; (iv) is
  circular; only (ii)/HD$'$ is a genuine route, and it is **[OPEN]**.
- The weakest sufficient hypothesis found is **HD$'$**: averaged Hooley divisor equidistribution
  plus $\sum_{p\in P_k}1/\varphi(d_p)=\infty$. It is strictly weaker than assuming a witness, but
  no part of it is proved for any $k\in K_{\rm remaining}$.
- Nothing here solves Erdős 479 or closes `ReciprocalFourPrimeSupply k`.
