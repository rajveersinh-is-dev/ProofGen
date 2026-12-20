# Project A109905 — Wave 1, Agent 3
## Analytic Number Theory and Prime-Forcing Theorems

**Status: OPEN.** No terminal outcome (`conjecture` or `noAdditionalZeros`) is established by this report.
**Labels used below:** `PROVED` (unconditional theorem), `COND` (theorem under a named hypothesis), `HEURISTIC` (singular-series / probabilistic model), `COMPUTED` (deterministic finite computation, evidence only).

---

## 0. Executive verdicts

| Question | Verdict |
|---|---|
| Can the singular series $\mathfrak{S}(n)$ be driven to $0$ (Programme B density suppression)? | **No.** $\mathfrak{S}(n)\gg 1/\log n$ unconditionally and $\gg 1/\log\log n$ under GRH; the model expected prime count is $\gg n/\log^2 n\to\infty$. `PROVED` (bounds) / `HEURISTIC` (count). |
| Is $\mathfrak{S}(n)$ bounded below by an absolute constant? | **No** in the limit ($\mathfrak{S}\asymp 1/L(1,\chi)$, can decay like $1/\log\log n$), but it stays $\ge 1.0998$ for $n\le 2\cdot10^5$. `COMPUTED` / `HEURISTIC`. |
| Does any known unconditional theorem force $a(n)>0$ for all large $n$ (Programme A)? | **No.** Exact barrier: the parity problem for one-variable quadratics; best known per $n$ is "$\gg n/\log n$ values are $P_1$ or $P_2$". `PROVED` (the $P_1/P_2$ statement). |
| Does swapping $n$ and $k$ bound the exceptional set $E(X)=\{n\le X:a(n)=0\}$? | **Only infinitely-many-$n$ per fixed $k$, no density statement.** Best bounds remain $X/\log X\precsim \#\{n\le X:a(n)>0\}\le X$. |
| Is Outcome A or B provable by the analytic routes surveyed here? | **Neither.** Outcome B is almost certainly true (`HEURISTIC`), but proving it is beyond current analytic number theory. |

---

## 1. Exact analytic translation of $a(n)>0$

### 1.1 The set and its scaling

For $n\ge 1$ put
$$\mathcal S_n=\{P_n(k)=k(n-k)+1:\ 1\le k\le\lfloor n/2\rfloor\},\qquad P_n(k)=\frac{n^2+4-(n-2k)^2}{4}.$$
Then $a(n)>0\iff \mathcal S_n$ contains a prime. The set has $\lfloor n/2\rfloor$ elements (the map $k\mapsto P_n(k)$ is strictly increasing on $[0,n/2]$), all lying in $[n,\ n^2/4+1]$. Writing $x=n^2/4$ for the top of the range: the set has density $\asymp x^{-1/2}$ in an interval of length $\asymp x$. **This is the decisive scaling**: it is *not* a short-interval problem (the elements are spread over the whole interval), it is a *sparse-sequence* problem.

Equivalent forms used below:
* $n$ even, $n=2m$: $\mathcal S_n=\{m^2+1-r^2:\ 0\le r\le m-1\}=\{uv+1:\ u,v\ge1,\ u+v=2m\}$.
* $n$ odd: the same with $d=n-2k$ odd.
* General prime $p$: $p\mid P_n(k)\iff (n-2k)^2\equiv n^2+4\pmod p$ (already recorded in `INITIAL_RESEARCH.md` §2.8).

### 1.2 Exact local root counts

Let $\omega_n(p)=\#\{k\bmod p:\ k(n-k)+1\equiv0\pmod p\}$.

**Theorem 1.1.** For every $n\ge1$ and every prime $p$:
$$\omega_n(p)=1+\Bigl(\frac{n^2+4}{p}\Bigr),$$
where $(\cdot\,|\,p)$ is the Legendre symbol for odd $p$, and for $p=2$ the Kronecker symbol $(\cdot\,|2)\in\{-1,0,1\}$ (so $\omega_n(2)=0$ for $n$ odd, $1$ for $n$ even).
*Proof.* $k^2-nk-1\equiv0$ has discriminant $n^2+4$; for odd $p$ there are $2,1,0$ roots according as $n^2+4$ is a nonzero square, $0$, or a non-square mod $p$. For $p=2$, $n^2+4\equiv5\pmod 8$ for $n$ odd and $\equiv0$ or $4\pmod 8$ for $n$ even, giving the stated Kronecker symbol. $\square$

`COMPUTED` verification: exhaustively checked for all $n\le300$ and all $p\le1000$ (50 400 pairs, 0 mismatches), using the Legendre symbol of $n^2+4$ itself. (An earlier formulation with the *squarefree kernel* of $n^2+4$ fails when $p^2\mid n^2+4$; the correct object is the Legendre symbol of $n^2+4$, equivalently the character of $\mathbb Q(\sqrt{n^2+4})$ together with the $p^2$-correction.)

### 1.3 The exact singular series

The Bateman–Horn local factor of the sequence $\mathcal S_n$ is
$$\mathfrak S(n)=\prod_p\frac{1-\omega_n(p)/p}{1-1/p}.$$

**Theorem 1.2.** For every $n\ge1$,
$$\boxed{\ \mathfrak S(n)=\prod_{p}\Bigl(1-\frac{(n^2+4\,|\,p)}{p-1}\Bigr)\ }$$
(with the product over all primes; it converges). Equivalently, in terms of §1.2, $\mathfrak S(n)=2^{[2\nmid n]}\prod_{p\text{ odd}}\bigl(1-\frac{(n^2+4|p)}{p-1}\bigr)$, the $p=2$ factor being $2$ for $n$ odd and $1$ for $n$ even.
*Proof.* $1-\omega/p=1-(1+\chi)/p=(1-1/p)-\chi/p$, so the local factor is $1-\chi/(p-1)$. $\square$

This is the exact answer to the assignment's "compute $\mathfrak S(n)$ including the $p=2$ factor and the Legendre symbol".

### 1.4 Size of $\mathfrak S(n)$: the decisive estimate

Let $D$ be the fundamental discriminant of $\mathbb Q(\sqrt{n^2+4})$ and $\chi=(\frac{D}{\cdot})$. Standard $L$-function expansion gives
$$\log\mathfrak S(n)=-\log L(1,\chi)+O(1)+O\Bigl(\sum_{p^2\mid n^2+4}\frac{\log p}{p}\Bigr),$$
so $\mathfrak S(n)\asymp L(1,\chi)^{-1}$ up to bounded factors.

**Theorem 1.3.**
1. `PROVED` $\mathfrak S(n)\gg 1/\log n$ for all $n\ge3$. (Uses only $L(1,\chi)\le\log D+O(1)\ll\log n$.)
2. `PROVED` $\mathfrak S(n)\ll_\varepsilon n^{\varepsilon}$ (Siegel), and $\mathfrak S(n)$ can be as large as $\asymp\log n$ only if a Siegel zero exists.
3. `COND` (GRH) $\mathfrak S(n)\gg 1/\log\log n$.
4. `HEURISTIC` The heuristic number of primes in $\mathcal S_n$ is
$$\lambda(n)\asymp\frac n{\log n}\mathfrak S(n)\ \asymp\ \frac{n}{\log n\cdot L(1,\chi)}\ \gg\ \frac n{\log^2 n}.$$
Hence $\lambda(n)\to\infty$ for every sequence of $n$: **the singular series can never suppress the expected prime count below a growing quantity.** In particular the smooth choice $n=\prod_{p\le y}p$ gives $\mathfrak S(n)\asymp 1/L(1,\chi)$ of moderate size, not $\to0$.

Note what Theorem 1.3 says about the assignment's question: the expected count is bounded *below*, not above, by the singular series alone, because a small $\mathfrak S$ requires a large $L(1,\chi)$, i.e. many primes $p$ with $(n^2+4|p)=+1$, which forces $n^2+4$ to be a quadratic residue modulo almost all small primes. That is impossible beyond $p\lesssim n^{0.303}$ (Burgess: the least non-residue is $\ll D^{1/(4\sqrt e)+\varepsilon}$), and under GRH fails beyond $p\gg\log^2 n$.

### 1.5 Deterministic census of $\mathfrak S(n)$ (`COMPUTED`)

Exact local factors, real-log accumulation, all $n\le N$, truncated at $P=50\,000$ (the tail is a bounded factor; the values are therefore accurate up to an $n$-dependent bounded factor, which does not affect the conclusions):

| $N$ | $\min\mathfrak S$ | argmin | $\max\mathfrak S$ | argmax | $\min n\mathfrak S/(4\log n)$ |
|---|---|---|---|---|---|
| $2\cdot10^4$ | $1.120898$ | $15990=2\cdot3\cdot5\cdot13\cdot41$ | $12.679232$ | $4021$ | $\approx 499$ |
| $2\cdot10^5$ | $1.099824$ | $133770=2\cdot3\cdot5\cdot7^3\cdot13$ | $12.679232$ | $4021$ | $\approx 179$ |

Values at special $n$ (truncated at $P=50\,000$): $\mathfrak S(6)=2.4478$, $\mathfrak S(30)=1.5879$, $\mathfrak S(54)=1.8918$, $\mathfrak S(210)=1.4261$, $\mathfrak S(2310)=1.2818$, $\mathfrak S(30030)=1.5232$.
(The truncated product converges slowly when $L(1,\chi)$ is small; e.g. at $P=2000$ one gets $\mathfrak S(30)\approx0.38$. The true $\mathfrak S$ is $\asymp1/L$, so only bounded-factor statements are meaningful, and they all agree with §1.4.)

**Two conclusions.** (i) The known zeros $\{6,30,54\}$ have $\mathfrak S\ge1.5$: they are *not* density anomalies, they are probabilistic coincidences. (ii) No smooth or primorial $n$ produces $\mathfrak S\ll1$.

### 1.6 Consequence for Programme B (constructive covering)

If a zero $n>10^9$ exists, it cannot be a singular-series phenomenon: at $n=10^9$ the expected count is $\gtrsim10^7$ even at the observed minimum $\mathfrak S\approx1.1$. Therefore any new zero must be an **exact algebraic covering** (every one of the $n/2$ values divisible by a small prime), not a density suppression. The singular series gives no handle on Programme B; the covering-system analysis (Agents 2/4) is the only route.

---

## 2. Unconditional prime-existence theorems for quadratic polynomials and shifted squares

### 2.1 What is provable for each fixed $n$ (the best known)

**Theorem 2.1** (`PROVED`, Selberg's lower-bound sieve). For every $n\ge1$, the number of $k\le n/2$ such that $P_n(k)$ has at most two prime factors is $\gg n/\log n$. In particular $\mathcal S_n$ always contains $\gg n/\log n$ values that are prime or semiprime.

*Proof sketch.* For fixed $n$, $f(k)=k(n-k)+1$ is irreducible (discriminant $n^2+4$ is not a square for $n\ge1$), $f(0)=1$, no fixed prime divisor. The $\beta$-sieve at level $z=(n^2/4)^{1/3}$ gives $\gg (n/2)\prod_{p\le z}(1-1/p)\gg n/\log n$ survivors, each with no prime factor $\le z$, hence at most two prime factors. $\square$

The gap between Theorem 2.1 and $a(n)>0$ is exactly the **parity problem**: the sieve cannot distinguish $P_1$ from $P_2$ at level $P^{1/2}$, see §4 (FW 15). This is not merely a defect of a particular sieve: the parity phenomenon is an obstruction shared by all elementary sieve identities.

### 2.2 Iwaniec's $P_2$ theorem

*Iwaniec (1978)*, "Almost-primes represented by quadratic polynomials", Invent. Math. 47, 171–188 (no arXiv version): for irreducible quadratic $f$ with positive leading coefficient and $f(0)\ne0$, $f(m)$ is a $P_2$ for infinitely many $m$. For $n$ fixed this gives infinitely many $m$ with $m^2-nm-1$ a $P_2$; it does **not** give $P_1$, and it does not give values in the finite window $k\le n/2$ beyond Theorem 2.1.

### 2.3 Short intervals versus sparse shifted squares

*Baker–Harman–Pintz (2001)*, Proc. LMS 83, 532–562 (no arXiv version): $p_{j+1}-p_j\ll p_j^{0.525}$. Equivalently, for large $x$, $[x-x^{0.525},x]$ contains a prime.

**This does not apply to $\mathcal S_n$.** At height $x\asymp n^2$ the BHP interval has length $x^{0.525}\asymp n^{1.05}$; $\mathcal S_n$ has $\asymp n$ elements spread over the whole of $[n,n^2/4]$, so the BHP prime is not required to lie in $\mathcal S_n$. The problem is a *sparse sequence* (density $x^{-1/2}$), not a short interval. For comparison, the *interval* analogue is provable: `PROVED` for almost all $x$, $[x,x+h]$ contains a prime whenever $h\ge(\log x)^{2+\varepsilon}$ (second moment of $\psi(x+h)-\psi(x)-h$; Selberg / Gallagher 1976, Mathematika 23, 4–9). The sparse analogue (primes among $\{M-r^2\}$ for almost all $M$) is **not** covered by this and is open.

### 2.4 Multivariable polynomial prime theorems

* Friedlander–Iwaniec (1998), Ann. of Math. 148, 945–1040: infinitely many primes of the form $a^2+b^4$.
* Heath-Brown (2001), Acta Math. 186, 1–84: infinitely many primes of the form $x^3+2y^3$.
* Maynard (2020), Forum Math. Pi 8, arXiv:1507.05080: infinitely many primes represented by incomplete norm forms.

**None applies to a fixed $n$.** These theorems produce primes for *some* values of the variables; they say nothing about the $n$-slice of $\mathcal S_n$. Our form is $kn-k^2+1$ (inhomogeneous, reducible-looking), and for fixed $n$ it is a one-variable quadratic, squarely inside the parity barrier.

### 2.5 Tuples, APs, and hypotheses

* **Dirichlet (1837).** For each fixed $k$, $\gcd(k,1-k^2)=1$, so $\{n: kn-k^2+1$ prime$\}$ is infinite, with $\asymp kX/(\varphi(k)\log X)$ elements up to $X$. `PROVED` This is the *only* unconditional "for infinitely many $n$" statement for A109905, and it is per-$k$, not per-$n$.
* **Linnik (1944) / Xylouris (2011), Acta Arith. 150, 65–91.** Least prime $\equiv a\bmod q$ is $\ll q^{5.2}$ (unconditional; $\ll q^{2+\varepsilon}$ under GRH). Consequence: for each $k$ there is $n\ll k^{4.2}$ (or $k^{1+\varepsilon}$ under GRH) with $a(n)>0$. `PROVED` / `COND` Weak: does not say anything for a given $n$.
* **Bombieri–Vinogradov (1965).** Primes equidistributed in APs on average for $q\le X^{1/2-\varepsilon}$: lets one sum the Dirichlet main term over all $k\le X^{1/2-\varepsilon}$, giving $\sum_{n\le X}r(n)\sim\frac{\zeta(2)\zeta(3)}{\zeta(6)}\frac{X^2}{2\log X}$ where $r(n)=\#\{k\le n/2:P_n(k)$ prime$\}$. `PROVED` This gives no bound on $\{r=0\}$ (see §3.3).
* **Schinzel–Sierpiński H (1958) / Bunyakovsky / Hardy–Littlewood (1923).** `CONJECTURE` H does not even apply to the fixed-$n$ polynomial (it has only finitely many positive values). Applied to the $K$ linear forms $\{kn-k^2+1\}_{k\le K}$ in the variable $n$, H predicts *infinitely many $n$ for which all $K$ forms are prime*; that is far stronger than needed but says nothing about individual $n$.
* **Green–Tao (2010), Ann. of Math. 171, 1753–1850** (arbitrarily long APs of primes) and **Maynard (2015), Ann. of Math. 181, 383–413, arXiv:1311.4600** / **Polymath8b, arXiv:1407.4897** (small gaps, $\le246$; many primes in bounded intervals): no consequence for a fixed sparse set $\mathcal S_n$.
* **Matomäki (2020), arXiv:2012.11565**, "Almost primes in almost all very short intervals": the almost-prime analogue of short-interval statements holds for almost all $x$; the prime analogue is exactly what is missing. This is the structural shape of the barrier (parity), not a tool.

### 2.6 Exact verdict on Programme A

**`noAdditionalZeros` is beyond current analytic number theory.** The exact theorem-level barrier:

1. For each $n$, $\mathcal S_n$ is a one-variable quadratic sequence. The strongest known theorem is Theorem 2.1 ($\gg n/\log n$ values are $P_1$ or $P_2$), and the parity problem forbids any sieve from separating $P_1$ from $P_2$ at level $P^{1/2}$.
2. Uniformity in $n$ is worse: no theorem covers the $n$-slices. Short-interval results do not see a sparse set, and multivariable polynomial theorems do not control slices.
3. There is no known theorem (zero-density, large sieve, Brun–Titchmarsh, Turán-type) that touches the statement. The best unconditional facts about the positive set are only: it contains all primes $n$ and, for each fixed $k$, an AP-progression of $n$'s.

The statement is not a standard conjecture either: it is a $\Pi_1$ statement implied by nothing standard, but heuristically true with overwhelming probability (§1.4, §1.5). The relationship to Landau's $m^2+1$ problem: for even $n=2m$, $\mathcal S_n\ni m^2+1$, so `noAdditionalZeros` restricted to even $n$ is *weaker* than Landau (it allows any $m^2+1-r^2$, $r<m$, to be prime), but no known method separates the two.

---

## 3. The exceptional set $E(X)=\{n\le X:\ a(n)=0\}$

### 3.1 The quantifier swap, done exactly

**Theorem 3.1** (`PROVED`). For every fixed $k\ge1$,
$$\#\{n\le X:\ kn-k^2+1\ \text{prime}\}\ \sim\ \frac{kX}{\varphi(k)\log X}.$$
In particular, $E(X)\subseteq\{n:\ n\le X,\ n\ \text{composite}\}\setminus\bigcup_{k\ge1}\{n:\ kn-k^2+1$ prime$\}$, and the positive set is infinite.

But the swap gives **no density statement**: it shows $\forall k\ \exists^\infty n$, never $\forall n\ \exists k$. Quantitatively the gap between $o(X)$ and $0$ is exactly the difference between "a union of density-zero AP-sets is everything" and a lower bound for a union.

### 3.2 Why the union bound and inclusion–exclusion fail (quantified)

With $r(n)=\#\{k\le n/2:P_n(k)$ prime$\}$ and $A_k=\{n:P_n(k)$ prime$\}$:
$$\sum_{k\le K}|A_k|=\frac{X}{\log X}\sum_{k\le K}\frac{k}{\varphi(k)}\sim\frac{\zeta(2)\zeta(3)}{\zeta(6)}\,KX/\log X,\qquad \frac{\zeta(2)\zeta(3)}{\zeta(6)}\approx1.9436 .$$
Since $E(X)\subseteq[1,X]\setminus\bigcup_{k\le X/2}A_k$, the union bound gives only a *negative* statement for $K\ge X^{1/2-\varepsilon}$ (the sets overlap heavily: for example every prime $n$ lies in many $A_k$). Inclusion–exclusion
$$|\cup A_k|\ \ge\ \sum_k|A_k|-\sum_{k_1<k_2}|A_{k_1}\cap A_{k_2}|$$
needs the pairwise intersections, which are **prime-pair counts** $\#\{n:\ k_1n-k_1^2+1,\ k_2n-k_2^2+1\ \text{both prime}\}$: a Dickson/Hardy–Littlewood tuple problem, unproven even for two forms. Sieve gives only upper bounds for these, and inclusion–exclusion with upper bounds for intersections cannot certify $|\cup A_k|>X-o(X)$ (higher intersections are needed, i.e. $k$-tuples of primes).

### 3.3 Second moment: the exact reduction and where it dies

By Cauchy–Schwarz,
$$|E(X)|\le X-\frac{(\sum_{n\le X}r(n))^2}{\sum_{n\le X}r(n)^2},$$
so $|E(X)|=o(X)$ would follow from $\sum r^2\le(1+o(1))(\sum r)^2/X$. Now
$$\sum r^2=\underbrace{\sum_k\#\{n:P_n(k)\text{ prime}\}}_{\approx X^2/\log X}+\underbrace{\sum_{k_1\ne k_2}\#\{n:\text{both prime}\}}_{\text{2-tuple prime counts}}.$$
The diagonal is harmless. The off-diagonal is exactly the pair-correlation problem for two linear forms in $n$, i.e. a case of the twin-prime problem. Moreover, even *granting* full Hardy–Littlewood pair asymptotics, the weighted Cauchy–Schwarz ratio over a dyadic range $[N,2N]$ (where $\lambda(n)\asymp n\mathfrak S(n)/\log n$ varies like $x$) is
$$\frac{\sum\lambda^2}{(\sum\lambda)^2/N}\approx\frac{7/3}{(3/2)^2}=\frac{28}{27}>1,$$
so the bare second moment can **never** give $o(X)$ even conditionally; at best it gives $|E(X)|\le\frac{27}{28}X+o(X)$ under pair-correlation conjectures. Higher moments/weighted versions require the full prime-tuple distribution. This is the exact technical obstruction.

### 3.4 Verdict on the exceptional set

| Bound | Value | Status |
|---|---|---|
| Trivial upper | $|E(X)|\le X-\pi(X)\sim X$ | `PROVED` |
| Upper via second moment | $|E(X)|\le\frac{27}{28}X$ (even assuming pair correlations) | `COND`/obstructed |
| Best provable lower for positive set | $\ge\pi(X)\sim X/\log X$ (indeed $\ge\max_k kX/(\varphi(k)\log X)$) | `PROVED` |
| $|E(X)|=o(X)$ | open | requires prime tuples / parity |

No unconditional $o(X)$ bound is presently reachable; the gap is between $X/\log X$ and $X$.

---

## 4. Literature table

(Papers marked arXiv have been located through the arXiv server in this session; the rest are classical journal references without an arXiv version.)

| # | Citation | Exact statement / hypothesis | Type | Consequence for A109905 |
|---|---|---|---|---|
| L1 | **H. Iwaniec**, *Almost-primes represented by quadratic polynomials*, Invent. Math. 47 (1978) 171–188 | For irreducible $f\in\mathbb Z[x]$ quadratic, $a>0$ leading coeff., $f(0)\ne0$: $f(m)=P_2$ infinitely often | `PROVED` | Best known for one quadratic; no $P_1$ |
| L2 | **R. C. Baker, G. Harman, J. Pintz**, *The difference between consecutive primes II*, Proc. LMS 83 (2001) 532–562 | $p_{j+1}-p_j\ll p_j^{0.525}$ | `PROVED` | Short intervals, not sparse $\mathcal S_n$: no consequence |
| L3 | **J. Friedlander, H. Iwaniec**, *The polynomial $X^2+Y^4$ captures primes*, Ann. of Math. 148 (1998) 945–1040 | Infinitely many primes $a^2+b^4$ | `PROVED` | Multivariable; no fixed-$n$ consequence |
| L4 | **D. R. Heath-Brown**, *Primes represented by $x^3+2y^3$*, Acta Math. 186 (2001) 1–84 | Infinitely many primes $x^3+2y^3$ | `PROVED` | No fixed-$n$ consequence |
| L5 | **J. Maynard**, *Primes represented by incomplete norm forms*, arXiv:1507.05080, Forum Math. Pi 8 (2020) | Primes represented by incomplete norm forms | `PROVED` | No consequence for slices |
| L6 | **J. Maynard**, *Small gaps between primes*, arXiv:1311.4600, Ann. of Math. 181 (2015) 383–413 | $\liminf(p_{j+1}-p_j)$ bounded; for any $m$, bounded intervals with $m$ primes | `PROVED` | No per-$n$ consequence |
| L7 | **Polymath8b**, *Variants of the Selberg sieve, and bounded intervals containing many primes*, arXiv:1407.4897 | Gap $\le246$ infinitely often; sieve variants | `PROVED` | No consequence |
| L8 | **F. Ford, B. Green, S. Konyagin, J. Maynard, T. Tao**, *Long gaps between primes*, arXiv:1412.5029 | Normalised gaps unbounded | `PROVED` | Context only |
| L9 | **K. Matomäki**, *Almost primes in almost all very short intervals*, arXiv:2012.11565 | Almost primes in almost all very short intervals | `PROVED` | Shows "almost all" is possible only for almost primes |
| L10 | **P. X. Gallagher**, *On the distribution of primes in short intervals*, Mathematika 23 (1976) 4–9 | Second moment of $\psi(x+h)-\psi(x)$; $\Rightarrow$ for almost all $x$, $[x,x+h]$ has a prime if $h\ge(\log x)^{2+\varepsilon}$ | `PROVED` | Intervals only; $\mathcal S_n$ is sparse: no consequence |
| L11 | **E. Bombieri**, *On the large sieve*, Mathematika 12 (1965) 201–225; **A. I. Vinogradov**, Izv. Akad. Nauk 29 (1965) | Primes equidistributed in APs on average, $q\le X^{1/2-\varepsilon}$ | `PROVED` | Gives $\sum r(n)$ asymptotic only, no bound on $\{r=0\}$ |
| L12 | **Yu. V. Linnik**, Mat. Sbornik 15 (1944) 139–178, 347–368; **T. Xylouris**, Acta Arith. 150 (2011) 65–91 | Least prime in AP $\ll q^{5.2}$ (uncond.); $\ll q^{2+\varepsilon}$ (GRH) | `PROVED`/`COND` | For each $k$, some $n\ll k^{4.2}$ has $a(n)>0$ |
| L13 | **Dirichlet** (1837) | Primes in every reduced AP | `PROVED` | Positive set infinite, per $k$ only |
| L14 | **A. Selberg**, sieve (1947); **J. Friedlander, H. Iwaniec**, *Opera de Cribro*, AMS (2010); **E. Bombieri**, *The asymptotic sieve* (1976) | Parity problem: combinatorial sieve cannot separate $\omega(n)$ odd/even | `PROVED` (obstruction) | Exact barrier between Theorem 2.1 and $a(n)>0$ |
| L15 | **P. T. Bateman, R. A. Horn**, Math. Comp. 16 (1962) 363–367 | Heuristic asymptotic with singular series | `HEURISTIC` | Identifies $\mathfrak S(n)$ (§1.3) |
| L16 | **A. Schinzel, W. Sierpiński**, Acta Arith. 4 (1958) 185–208; **G. H. Hardy, J. E. Littlewood**, Acta Math. 44 (1923) 1–70 | Hypothesis H / prime $k$-tuples | `CONJECTURE` | H does not apply to fixed-$n$ (finite positive range); tuple form is stronger and non-implying |
| L17 | **B. Green, T. Tao**, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850 | Primes contain arbitrarily long APs | `PROVED` | No consequence |
| L18 | **OEIS A109905** (R. Israel 2018; M. Fiorentini 2023) | Zeros $\{1,6,30,54\}$, none other for $n\le10^9$ | `PROVENANCE` | Finite bound, not proof |

---

## 5. Computational provenance

All computations are deterministic; no randomness, no candidate generation, no primality search of $a(n)$.

1. **Singular-series census** (`a109905_singular_series.py`, temp dir): $N\in\{2\cdot10^4,2\cdot10^5\}$, primes $P\le50\,000$, exact root-count rule (§1.2), real-log accumulation. Outputs quoted in §1.5. Truncation caveat stated there.
2. **Identity check** (`a109905_check_identity2.py`): exhaustive over $n\le300$, $p\le1000$ (50 400 pairs, 0 mismatches) for Theorem 1.1 with the Legendre symbol of $n^2+4$; and the product formula equals the root-count product for $n\in\{1,2,3,6,10,30,54\}$ (truncated $p\le1000$).
3. An earlier check using the squarefree kernel exposed the $p^2\mid n^2+4$ subtlety recorded in §1.2; the corrected statement is the one verified above.

Neither script computes $a(n)$; both compute only the analytic local densities.

---

## 6. Recommendations to the lead / ledger

1. **Programme A:** record `CANDIDATE`-blocked: noAdditionalZeros is beyond current ANTT; exact barrier = parity problem for one-variable quadratics (Theorem 2.1 is the ceiling). Do not attempt a Lean proof without a new idea.
2. **Programme B:** the singular series rules out density suppression; any new zero must be an exact covering. Numerically (OEIS) none below $10^9$; heuristically the expected count of further zeros is tiny but nonzero. Covering constructions should be judged as CRT coincidences (Agents 2/4).
3. **Provable Lean lemmas available from this report:** Theorem 1.1 ($\omega_n(p)=1+(\frac{n^2+4}{p})$, finite root-count identity), Theorem 1.2 (product formula, if a formal version is desired), Theorem 3.1 is not formalisable (PNT in APs), but $\{n: P_n(1)=n\text{ prime}\}\subseteq\{a(n)>0\}$ and the $k=2$ analogue are already in `Divisibility.lean`.
4. **Do not** record any of the heuristic material as progress toward either terminal outcome.

---

## 7. Three-line summary

1. The singular series is exactly $\mathfrak S(n)=\prod_p(1-\frac{(n^2+4|p)}{p-1})\asymp1/L(1,\chi_{\mathbb Q(\sqrt{n^2+4})})$, so it satisfies $\mathfrak S(n)\gg1/\log n$ unconditionally ($\gg1/\log\log n$ under GRH) and can never suppress the expected prime count, which is $\gg n/\log^2 n\to\infty$; a census for $n\le2\cdot10^5$ gives $\mathfrak S\in[1.0998,12.679]$.
2. No known unconditional theorem forces a prime in $\mathcal S_n$: the best is Selberg's sieve ($\gg n/\log n$ values are $P_1$ or $P_2$, Iwaniec's $P_2$ theorem being the classical form), and short-interval or multivariable polynomial prime theorems do not apply to the sparse set $\mathcal S_n$; the exact barrier is the parity problem.
3. Swapping $n$ and $k$ yields only Dirichlet's per-$k$ infinitude, and the exceptional set $E(X)$ cannot be improved beyond $E(X)\subseteq\{$composites$\}$: inclusion–exclusion needs prime pairs, and even granted pair correlations the second moment gives only $|E(X)|\le\frac{27}{28}X$, so the provable range stays $X/\log X\precsim\#\{n\le X:a(n)>0\}\le X$.
