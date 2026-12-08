# Phase 31 (S1) — Dyadic Uniformity Audit

**Date:** 2026-12-09
**Scope:** base-4 track (base-2 analogues identical with $\Phi_d(2)$,
$\operatorname{ord}_p(2)$ in place of $\Phi_d(4)$,
$\operatorname{ord}_p(4)$). **Deliverable only:** this file. No Lean files
were edited by S1 and no `lake build` was run (mandate: no Lean edits;
computation in `research/phase31/computational/`). Python run:
`python research/phase31/computational/phase31_s1_dyadic.py --xmax 10000000`
exit $0$, $11.1$s, output `phase31_s1_dyadic.json` (S1-prefixed to avoid
clobbering the parallel S2 script of the same generic name).

## Verdict up front

| Question | Verdict |
|---|---|
| Per-fixed-$d$ finiteness, quantified (§2) | $\#\{p:\operatorname{ord}_p(4)=d\}\le\omega(\Phi_d(4))\le\min(2d,\lfloor\varphi(d)\log5/\log2\rfloor)$; $C(d):=\sum_{\operatorname{ord}=d}|D_p|\lesssim\sum_{p\mid\Phi_d(4)}2p/\log p$, crudely $\lesssim 2(1+1/\varphi(d))4^d$. **Exponential in $d$.** |
| Dyadic absolute bound $\sum_{2^j\le d<2^{j+1}}C(d)$ vs $\mathrm{Main}$ at $X=4^{2^{j+1}}$ (§2.5) | $\log_{10}$ of the bound is $\approx 2^{j+1}\log_{10}4$ ($1233$ at $j=10$) while $\log_{10}\mathrm{Main}\approx3.5$. **Absolute bounds are useless by a double-exponential margin; within-block signed cancellation is essential.** |
| Block mass $\mathrm{Main}_j(X)$ (§3) | **Equidistributed:** $\mathrm{Main}_j\approx M_k^*>0$ per dyadic block for all large $j$ (census at $10^7$: $\approx0.55$ for $k=18$, $\approx1.11$ for $k=36$), **not** concentrated in the top block. Hence $\mathrm{Main}\approx M_k^*\log_2X\asymp\log X$ (Phase 27 S2 scale). |
| `UniDyadicHyp`: $\forall\varepsilon>0$ eventually $\forall j$, $\|\mathrm{block}_j\|\,(\log_2X+2)\le\varepsilon\mathrm{Main}$ (§4) | **Heuristically FALSE in every nonempty regime** — fixed blocks (deterministic nonzero constants, e.g. $k=18,j=1$: $-1/2$), intermediate and top blocks (Poisson fluctuation $\Theta(1)$ against threshold $\varepsilon\Theta(1)$), and the maximum over blocks ($\sim\sqrt{\log\log X}$). Falsity is conditional on $\mathrm{Main}\asymp\log X$ (for the fixed-block argument); the random-walk argument needs only $\mathrm{Main}=O(\log X)$. |
| Recommended formal content (§5) | Per-fixed-$d$ free theorem + fixed-$j$ corollary + dyadic partition identity (all true/free, already in the lead's `Phase31Dyadic.lean`, S3-compiled). Keep `UniDyadicHypFour` only as a documented **[OPEN, likely false as uniform rate; per-block $o(\mathrm{Main})$ plausible]** hypothesis with the conditional implication; do not present it as the route to HT-AD. HT-AD needs signed cancellation **across** blocks, which no per-block triangle bound at rate $\varepsilon\mathrm{Main}/\log X$ can supply (that rate is false). |

## 1. Notation

Base 4, fixed $k$ (computations: $k=18,36$, the Phase 17/26/27 tracks).
Definitions are `Phase15HDBridge.lean:44–95`: $\mathtt{admLeFour}\ k\ X$
$=P_k\cap[0,X]$ where $P_k=\{p>2\text{ prime}:p\nmid k,\
\operatorname{ord}_p(k)=\operatorname{ord}_p(4)\}$;
$d_p=\operatorname{ordFour}\ p=\operatorname{ord}_p(4)$;
$\omega_p=\omega_4(k,p)=\#\{q\mid4^p-k:q>p,\ q\nmid d_p\}$;
$\nu_p=\#\{q\in\mathcal B_p:q\equiv a_p\pmod{d_p}\}$ ($a_p$ the discrete log,
$4^{a_p}\equiv k\pmod p$); $\varphi_p:=\varphi(d_p)$ (totient of the
**order**, not of $p$ — S1 keeps the task's $\varphi_p$ here);
$\mathrm{main}_p=\omega_p/\varphi_p$; $D_p=\nu_p-\mathrm{main}_p$;
$\mathrm{Main}(X)=\sum_{p\le X}\mathrm{main}_p$ (`mainFour`);
$S(X)=\sum_{p\le X}1/\varphi_p$. HT-AD is
$\sum_{p\le X}D_p=\mathtt{nuSumFour}-\mathrm{Main}=o(\mathrm{Main})$
(`Phase23HTAD.lean:306`).

Dyadic block $j\ge0$: $d_p\in[2^j,2^{j+1})$ (Lean: `Nat.log 2 (ordFour p) = j`
for $d_p\ge1$; lead's `dyadicSumFour`, `Phase31Dyadic.lean:36`).

$$
\mathrm{block}_j(X)=\sum_{\substack{p\in P_k,\,p\le X\\2^j\le d_p<2^{j+1}}}D_p,
\qquad
\mathrm{Main}_j(X)=\sum_{\text{same }p}\mathrm{main}_p .
$$

Since $d_p\mid(p-1)/2$ for odd prime $p$ (`orderOf_four_dvd_half`,
`Phase12SupplyEquivalence.lean:42`), only $j\lesssim\log_2X$ blocks are
nonempty at cutoff $X$; there are $J(X)\approx\log_2X$ of them and
$\sum_j\mathrm{Main}_j=\mathrm{Main}$. Write
$t_p:=\frac{(p-1)/2}{d_p}\in\mathbb Z_{\ge1}$ (the "index"), so
$d_p=(p-1)/(2t_p)$.

**Scales (Phase 27 S2 correction, adopted as premise).**
$S(X)\asymp\log\log X$ but with $\omega_p\approx\log p$ the true main term
is $\mathrm{Main}_\mu(X)=\sum\mu_p/\varphi_p$,
$\mu_p=\log(p\log4)-\log(\log p)$, and
$\mathrm{Main}_\mu\asymp\log X$ (`PHASE27_BM_DESIGN.md` §2.1 (A2) scale
note; Phase 26 App. B data). §3 verifies the implied per-block plateau
empirically. All "false" verdicts below are conditional on
$\mathrm{Main}\asymp\log X$ in the precise senses stated; sensitivity to
the scale is tabulated in §4.3. No unconditional upper bound
$\mathrm{Main}=O(\log X)$ is claimed — §2 shows size bounds alone give
nothing of the kind, which is exactly the HT-AD difficulty.

## 2. Task 1 — Per-$d$ finiteness, quantified; absolute bounds are useless

### 2.1 $\operatorname{ord}_p(4)=d\Rightarrow p\mid\Phi_d(4)$

Let $p$ be prime, $g=4\bmod p$ of exact order $d$. Then $d\mid p-1$
(multiplicative order), so $\gcd(d,p)=1$. In $\mathbb F_p[x]$,
$x^d-1=\prod_{e\mid d}\Phi_e(x)$ is separable ($\gcd(d,p)=1$), hence the
factors $\Phi_e$ are pairwise coprime mod $p$. Now $g$ is a root of
$x^d-1$, so $\prod_{e\mid d}\Phi_e(g)=0$ in $\mathbb F_p$; some factor
vanishes. If $\Phi_e(g)=0$ for $e\mid d$, $e<d$, then $g^e=1$
($\Phi_e(x)\mid x^e-1$ in $\mathbb Z[x]$), contradicting the exact order.
Hence $\Phi_d(4)\equiv0\pmod p$. ∎

Consequently $\{p:\operatorname{ord}_p(4)=d\}\subseteq
\{p:p\mid\Phi_d(4)\}$, **finite** for each fixed $d$, and every such
prime satisfies $d\mid p-1$, i.e. $p\equiv1\pmod d$, $p\ge d+1$, $p\nmid d$.

### 2.2 Counting bound

Let $\omega(N)$ denote distinct prime factors. From §2.1,
$\#\{p:\operatorname{ord}_p(4)=d\}\le\omega(\Phi_d(4))$.
Deterministic size bounds for $\Phi_d(4)$ `[PROVED]` (Phase 27 (D4)
argument): $\Phi_d(4)=\prod_{(j,d)=1}(4-\zeta_d^j)$ with
$|4-\zeta_d^j|\in[3,5]$, so

$$
3^{\varphi(d)}\le\Phi_d(4)\le5^{\varphi(d)}.
$$

Also $4^d-1=\prod_{e\mid d}\Phi_e(4)$ with all factors $\ge3$, so
$\Phi_d(4)\le4^d-1$. Since $2^{\omega(N)}\le\prod_{p\mid N}p\le N$:

$$
\;\#\{\operatorname{ord}_p(4)=d\}\ \le\ \omega(\Phi_d(4))\ \le\
\min\Bigl(2d,\ \Bigl\lfloor\frac{\varphi(d)\log5}{\log2}\Bigr\rfloor\Bigr)\;
$$

(the task's $\sim d\log4/\log2$ is the $2d$ bound; sharper:
$\log\Phi_d(4)=\varphi(d)\log4+O(\log d)$ by expanding
$\log|4-\zeta^j|=\log4+\Re\log(1-\zeta^j/4)$ and bounding Ramanujan sums
$c_d(m)$, so $\omega\le(2+o(1))\varphi(d)$ — the $\log5$ version above
suffices below). Refined count using $p\ge d+1$: $(d+1)^t\le\Phi_d(4)$
for $t$ such primes, so $t\le\varphi(d)\log5/\log(d+1)$.

**Computed** (S1 script, exact $\Phi_d(4)$ for $d\le64$, factorisation
completed for $d\le36$; all checks $3^{\varphi}\le\Phi\le5^{\varphi}$,
$\Phi\le4^d-1$ pass):

| $d$ | $\varphi(d)$ | $\log_2\Phi_d(4)$ | bound $\min(2d,\lfloor\varphi\log_5\!/\!\log_2\rfloor)$ | $\omega(\Phi_d(4))$ actual | largest prime factor |
|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 4.39 | 4 | 2 | 7 |
| 5 | 4 | 8.41 | 9 | 2 | 31 |
| 7 | 6 | 12.41 | 13 | 2 | 127 |
| 11 | 10 | 20.42 | 22 | 3 | 683 |
| 13 | 12 | 24.42 | 26 | 2 | 8191 |
| 16 | 8 | 16.00 | 18 | 1 | 65537 |
| 19 | 18 | 36.42 | 38 | 2 | 524287 |
| 23 | 22 | 44.42 | 46 | 3 | 2796203 |
| 28 | 8 | 23.91 | 18 | 1 | 15790321 |
| 31 | 30 | 60.42 | 62 | 2 | 2147483647 |
| 36 | 12 | 24.00 | 27 | 2 | 38737 |

Actual $\omega(\Phi_d(4))\le5$ for all $d\le36$ — far below the bound.
The bound is nevertheless what absolute arguments must use, and the
largest prime factor can be $\asymp\Phi_d(4)$ itself ($d=31$:
$\Phi_{31}(4)=2\,147\,483\,647\times715\,827\,883$), which drives §2.4.

### 2.3 $|D_p|$ and $\omega_p$ size bounds

$0\le\nu_p\le\omega_p$, so with $\varphi_p=\varphi(d)$ on the $d$-fibre,

$$
|D_p|\le\nu_p+\mathrm{main}_p\le\omega_p\Bigl(1+\frac1{\varphi(d)}\Bigr)\le2\omega_p .
$$

(Special case: $d=1,2$ have $\varphi(d)=1$ and $D_p\equiv0$ exactly —
$d=1$: every $q$ hits mod $1$; $d=2$: $a_p=1$ and every retained $q>p$ is
odd, hence $\equiv1\pmod2$. So $C(1)=C(2)=0$; the bound $2\omega_p$ is
wasteful there but valid. Note dyadic block $j=1$ also contains $d=3$,
where $D_p$ need not vanish — see §4.1.)

For $\omega_p$: the retained primes $q\in\mathcal B_p$ are distinct
primes $>p$ dividing $4^p-k$, so $p^{\omega_p}<\prod q\le|4^p-k|$ and

$$
\omega_p\le\frac{\log(4^p+|k|)}{\log p}
=\frac{p\log4+O_k(1)}{\log p}\qquad(p\to\infty,\ k\text{ fixed}).
$$

This is sharp as a pure size bound (a number $\le4^p$ can have
$\asymp p/\log p$ distinct prime factors $>p$) and exponentially weak
against the heuristic $\omega_p\approx\log p$.

### 2.4 The per-$d$ absolute bound $C(d)$

Define $C(d):=\sum_{p\in P_k,\,\operatorname{ord}_p(4)=d}|D_p|$ (sum over
**all** such $p$; finite by §2.1). Combining §2.2–2.3 (superset sum over
$p\mid\Phi_d(4)$, task's form with constants made explicit):

$$
C(d)\ \le\ \Bigl(1+\frac1{\varphi(d)}\Bigr)
\sum_{p\mid\Phi_d(4)}\frac{\log(4^p+|k|)}{\log p}
\ \lesssim\ \sum_{p\mid\Phi_d(4)}\frac{2p}{\log p}
\quad\text{(absorbing }\log4\text{, }1+1/\varphi\le2\text{)}.
$$

Two ways to bound the sum:

* **Max × count.** $p\mid4^d-1\Rightarrow p\le4^d$; $x/\log x$ is
  increasing for $x\ge3$, so each term $\lesssim4^d/d$ (leading order
  $(4^d\log4)/(d\log4)$), and there are $\le2d$ terms:
  $C(d)\lesssim2\bigl(1+\frac1{\varphi(d)}\bigr)4^d$.
* **Product-optimised.** $\sum_{p\mid N}p\le\prod_{p\mid N}p\le N$ for
  distinct primes (easy induction: $ab\ge a+b$ for distinct $a,b\ge2$,
  then products grow faster), and $p/\log p\le p/\log(d+1)$, so
  $C(d)\lesssim\bigl(1+\frac1{\varphi(d)}\bigr)\frac{\log4}{\log(d+1)}
  \Phi_d(4)\le\bigl(1+\frac1{\varphi(d)}\bigr)\frac{\log4}{\log(d+1)}5^{\varphi(d)}$.

The second form looks better for composite $d$ ($\varphi(d)\ll d$) but
for prime $d$ both are $\exp(\Theta(d))$ ($\Phi_d(4)\approx4^d/3$), and
$\exp(\Theta(\varphi(d)))$ is best possible from size alone: $\Phi_d(4)$
may be prime (nearly is for $d=31$), forcing a term
$p/\log p\approx4^{\varphi(d)}/\varphi(d)$ in the sum over
$p\mid\Phi_d(4)$. Any absolute bound must allow $\omega_p\asymp p/\log p$
for that single $p\approx4^{\varphi(d)}$; ruling it out is a nontrivial
bound on prime divisors of $4^p-k$ (large-sieve/abc territory), not
bookkeeping.

Numerically (max×count form, $|k|\le36$ slack included in the script):
$C(10)\le1.25\cdot9\cdot(4^{10}/10)\approx1.2\times10^6$ (actual:
no admissible $p$ with $\operatorname{ord}_p(4)=10$ for $k=18,36$ in
range, §4.1 table; bound vacuous); $C(31)\lesssim10^{19}$ (actual
candidates: the single prime $2147483647$; heuristic $|D_p|\approx22$ if
admissible). The gap between bound and reality is the whole problem.

### 2.5 Dyadic absolute bound vs $\mathrm{Main}$: useless

Let $B_j^{\mathrm{abs}}:=\sum_{2^j\le d<2^{j+1}}C(d)$, dominated by the
largest $d$ in the block: $\log B_j^{\mathrm{abs}}\approx2^{j+1}\log4$.
Computed (script `absolute_bound`, max×count $C(d)$):

| $j$ | $d$-range | $\log_{10}B_j^{\mathrm{abs}}$ | $\log_{10}\bigl(B_j^{\mathrm{abs}}/\mathrm{Main}_\mu(X_j)\bigr)$, $k=18$ | $k=36$ |
|---:|---|---:|---:|---:|
| 2 | 4–7 | 4.63 | 3.79 | 3.49 |
| 4 | 16–31 | 19.04 | 17.61 | 17.30 |
| 6 | 64–127 | 76.83 | 74.79 | 74.48 |
| 8 | 256–511 | 308.01 | 305.37 | 305.06 |
| 10 | 1024–2047 | 1232.78 | 1229.54 | 1229.23 |
| 12 | 4096–8191 | 4931.83 | 4927.99 | 4927.68 |

Here $X_j=4^{2^{j+1}}$ (so $\log X_j=2^{j+1}\log4$,
$\mathrm{Main}_\mu(X_j)\approx c_k\log X_j$ with $c_k$ fitted at
$X=10^7$: $0.61$/$1.25$). On the $S$-scale $\mathrm{Main}\sim\log\log X$
the denominator is even smaller ($\approx j\log2$). Either way
$B_j^{\mathrm{abs}}/\mathrm{Main}(X_j)\to\infty$ doubly exponentially in
$j$. The same conclusion holds at *any* scale: $B_j^{\mathrm{abs}}
=o(\mathrm{Main}(X))$ with $\mathrm{Main}\asymp\log X$ would require
$\log X\gg4^{2^{j+1}}$, i.e. $X\gg\exp(\exp(\Theta(2^j)))$, whereas the
block's primes first appear at $p\mid\Phi_d(4)\le5^{\varphi(d)}$, i.e.
$X$ of size $\exp(\Theta(2^j))$ already exhausts the block.

**Conclusion of Task 1.** Per fixed $d$ the signed sum
$S_d(X)=\sum_{\operatorname{ord}=d}D_p$ is eventually constant
($=S_d(\infty)$, a finite sum), hence $=o(\mathrm{Main})$ given
$\mathrm{Main}\to\infty$ — free, and already in Lean for
$\operatorname{ord}\le Y$ (Phase 30 `smallOrdHypFour_of_tendsto_mainFour`,
`Phase30Split.lean:60`; per-$d$ form in the lead's
`Phase31Dyadic.lean:116–129`, S3-compiled with three token changes).
But $|S_d(\infty)|\le C(d)$ with $C(d)$ exponential in $d$ gives
**no uniformity in $d$**: the free theorem's constant and threshold
($X\gtrsim4^d$) blow up exactly as $d$ grows with $X$. Dyadic blocks
therefore cannot be handled by absolute bounds, nor by summing per-$d$
constants. Within-block (and across-block) **signed cancellation is
essential** — which is precisely HT-AD's content.

## 3. Block mass heuristic: $\mathrm{Main}_j\approx\mathrm{const}>0$ for every large $j$

### 3.1 Empirical census `[COMPUTED]` ($X=10^7$, $k=18,36$)

Script `phase31_s1_dyadic.py` enumerates all odd primes $\le10^7$,
computes $d_p=\operatorname{ord}_p(4)$ by $p-1$ factorisation, selects
admissible $p$ by the exact criterion
$\operatorname{ord}_p(k)=d_p\iff k^{d_p}\equiv1$ and
$k^{d_p/q}\not\equiv1$ for all prime $q\mid d_p$, and accumulates
$N_j,S_j,\mathrm{Main}_{\mu,j}$ with $\mu_p$ as in §1 (model denominator,
no $q$-truncation — contrast S2's truncated $\mathrm{Main}_Q$, §5.4).
Cross-checks: $S(10^6)=1.6619$ ($k=18$), $3.2582$ ($k=36$) match Phase 17
extension tables to printed precision at every checkpoint
$10^3$–$10^6$; $\mathrm{Main}_\mu(10^6)=7.94/16.24$ vs Phase 26 table
$7.63/15.55$ (same order, $\approx4\%$ small-$p$ $\mu$-convention
difference, immaterial here).

**Index distribution.** $t_p=((p-1)/2)/d_p$: median $d_p/p$ is
$(p-1)/(2p)$ to six figures, i.e. $t_p=1$ ($d_p=(p-1)/2$) for the typical
admissible prime:

| $k$ | $\Pr[t=1]$ | $\Pr[t\le3]$ | $\Pr[t\le12]$ | $\mathbb E[t]$ | $\mathrm{Main}_\mu$ share $t=1$ | share $t\le3$ |
|---:|---:|---:|---:|---:|---:|---:|
| 18 | 0.754 | 0.933 | 0.995 | 1.65 | 0.479 | 0.765 |
| 36 | 0.854 | 0.951 | 0.996 | 1.49 | 0.633 | 0.833 |

Admissibility strongly selects large order: $k$ can lie in
$\langle4\rangle\bmod p$ with generating property only with
non-negligible probability when $\langle4\rangle$ is a large subgroup,
i.e. when $t_p$ is small. (Among *all* primes $\operatorname{ord}_p(4)$
is also typically large — $p\mid\Phi_d(4)$ finiteness already forces
$\operatorname{ord}_p(4)\to\infty$ along any infinite prime sequence —
but the $t_p\in\{1,2,3\}$ concentration is the admissible conditioning.)

**Per-block mass.** At $X=10^7$ ($\log_2X\approx23.3$):

| $k=18$: $j$ | $N_j$ | $S_j$ | $\mathrm{Main}_{\mu,j}$ | share | $T_j/\mathrm{thr}_{1}$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0.500 | 0.803 | 0.081 | 1.84 |
| 5 | 4 | 0.159 | 0.576 | 0.058 | 1.66 |
| 8 | 17 | 0.064 | 0.354 | 0.036 | 1.27 |
| 10 | 68 | 0.069 | 0.484 | 0.049 | 1.53 |
| 12 | 255 | 0.065 | 0.528 | 0.053 | 1.59 |
| 15 | 1690 | 0.054 | 0.544 | 0.055 | 1.62 |
| 18 | 10840 | 0.044 | 0.522 | 0.053 | 1.59 |
| 20 | 30443 | 0.031 | 0.393 | 0.040 | 1.36 |
| 21 | 42092 | 0.019 | 0.252 | 0.026 | 1.00 |
| 22* | 14872 | 0.004 | 0.056 | 0.006 | 0.27 |

| $k=36$: $j$ | $N_j$ | $S_j$ | $\mathrm{Main}_{\mu,j}$ | share | $T_j/\mathrm{thr}_{1}$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 0.750 | 1.437 | 0.072 | 1.24 |
| 5 | 9 | 0.326 | 1.164 | 0.058 | 1.07 |
| 8 | 41 | 0.196 | 1.048 | 0.052 | 0.97 |
| 10 | 150 | 0.175 | 1.185 | 0.059 | 1.08 |
| 13 | 901 | 0.127 | 1.107 | 0.055 | 1.02 |
| 16 | 6005 | 0.107 | 1.131 | 0.056 | 1.04 |
| 19 | 36102 | 0.080 | 0.983 | 0.049 | 0.93 |
| 21 | 92737 | 0.048 | 0.638 | 0.032 | 0.85 |
| 22* | 34130 | 0.012 | 0.156 | 0.008 | 0.34 |

($\mathrm{thr}_1=\mathrm{Main}_\mu/(\log_2X+2)=0.391/0.795$ at $\varepsilon=1$;
$T_j=\mathbb E|\mathrm{Pois}(\lambda_j)-\lambda_j|$, $\lambda_j=
\mathrm{Main}_{\mu,j}$, §4.2. $*$ top block truncated by $d_p\le(p-1)/2\le X/2$.)

Reading: $\mathrm{Main}_{\mu,j}\approx M_k^*>0$ **constant in $j$**
($\approx0.55$ / $\approx1.11$ plateau for $5\le j\le19$), hence shares
$\approx1/\log_2X$ each. Fixed blocks saturate early (e.g. $j=10$:
$N_j=67$ at $X=10^5$, $68$ at $X=10^6$ and unchanged to $10^7$ — the dominant
$t_p\le3$ primes have $p\approx2t_pd_p\lesssim12\cdot2^{j+1}$). Top
blocks ($j=20,21,22$ at $X=10^7$) are progressively truncated: $t_p=1$
primes $p=2d_p+1\le X$ always fit, $t_p\ge2$ components are cut off, so
$\mathrm{Main}_j(X)/M_k^*$ oscillates in $[0,1]$ with the position of $X$
inside the dyadic interval, with $\limsup_X\mathrm{Main}_{j_{\max}(X)}
(X)=M_k^*$ (take $X=2^{j+2}-1$).

### 3.2 Heuristic derivation `[HEURISTIC]`

Model (Phase 27 (A1)–(A5) specialised): (i) for each fixed $t$, admissible
primes with $t_p=t$ have positive density $c_{k,t}$ among primes
(Artin/index-type heuristic; some $t$ may have $c_{k,t}=0$ from algebraic
relations, e.g. $t=6$ absent for $k=18$ up to $10^7$), with
$\sum_t t\,c_{k,t}<\infty$ (census: $\mathbb E[t\mid\mathrm{adm}]
\approx1.5$–$1.7$, tail $t>16$ carries $0.3\%$ of count, $3$–$4\%$ of
$\mathrm{Main}_\mu$); (ii) $1/\varphi(d_p)$ equidistributes over
$d\in[2^j,2^{j+1})$ along $p\approx2td_p$ ($\sum_{d<Y}1/\varphi(d)\sim
\kappa\log Y$, $\kappa=\zeta(2)\zeta(3)/\zeta(6)\approx1.943$, so each
dyadic block contributes $\approx\kappa\log2$); (iii)
$\omega_p\approx\mu_p\approx\log p$.

Fix $t$ and $Y=2^j\to\infty$ with $Y\ll X$. Primes counted have
$p\approx2td_p\in[2tY,4tY)$: count $\approx2tY\,c_{k,t}/\log Y$; each
contributes $\mathrm{main}_p\approx(\log Y)\cdot(\kappa\log2)/Y$ on
average. Product: $\approx2t\,c_{k,t}\kappa\log2=O(1)$ per $(j,t)$.
Summing over $t$:

$$
\mathrm{Main}_j(X)\ \approx\ 2\kappa\log2\sum_t t\,c_{k,t}\ =:\ M_k^*\ >\ 0,
\qquad 1\ll2^j\ll X,
$$

independent of $j$ (local factors at primes dividing $2t$ may perturb
the constant; the census plateau is the evidence for the order).
Summing over $j\le\log_2X$: $\mathrm{Main}\approx M_k^*\log_2X
=(M_k^*/\log2)\log X$ — the Phase 27 scale, with
$c_{18}\approx0.79$, $c_{36}\approx1.60$ predicted vs fitted
$0.61/1.25$ at $10^7$ (slow approach from below: low and top partial
blocks dilute the average). Sanity: $\mathrm{Main}_j$ is **not**
concentrated at the top — the prompt's "most mass in top blocks" holds
only cumulatively (upper half of blocks carries $\approx$half the mass,
since each block carries $\approx$equal mass). Per single block, top,
middle and low-growing $j$ are all $\asymp1$.

Count: $N_j(X)\approx(2Y/\log Y)\sum_t t\,c_{k,t}\asymp Y/\log Y$
(empirically $N_j$ roughly doubles per $j$ ✓), but per-prime
$\mathrm{main}_p\approx(\log Y)/Y$, keeping $\mathrm{Main}_j=O(1)$.

## 4. Task 2 — `UniDyadicHyp`: formulation and truth assessment

### 4.1 The statement

Lead's form (`Phase31Dyadic.lean:216–219`, $\forall j$ version; range
form §5.1):

$$
\forall\varepsilon>0,\ \text{eventually in }X,\ \forall j:\quad
\|\mathrm{block}_j(X)\|\cdot(\log_2X+2)\ \le\ \varepsilon\,\mathrm{Main}(X),
\qquad\text{i.e.}\quad
|\mathrm{block}_j|\le\frac{\varepsilon\,\mathrm{Main}(X)}{\log_2X+2}.
$$

Motivation: summing over $\approx\log_2X$ blocks by triangle inequality
gives HT-AD. It is a **uniform** rate: threshold $X_0(\varepsilon)$
independent of $j$, all $j$ simultaneously. S3 compiled
$\text{UniDyadicHyp}\Rightarrow\text{HT-AD}$ (generic + concrete) and the
$\forall j\leftrightarrow\forall j\in\mathrm{range}$ equivalence
(`PHASE31_DYADIC_REDTEAM.md` §2). That implication is sound; the
hypothesis is the problem.

**Fixed-block constants `[COMPUTED exact]`.** For fixed $j$,
$\mathrm{block}_j(X)\to C_j(k):=\sum_{d\in[2^j,2^{j+1})}
\sum_{\operatorname{ord}_p(4)=d}D_p$ (finite sum; exhaustive since
$p\mid\Phi_d(4)\le5^{\varphi(d)}$ is small for $d\le15$; factorisations
of $4^p-k$ here have $<2^{64}$ size, so Miller–Rabin used is
deterministic; script flags `complete=True`):

| $k$ | $j=0$ ($d=1$) | $j=1$ ($d=2,3$) | $j=2$ ($d=4$–$7$) | $j=3$ ($d=8$–$15$) |
|---:|---:|---:|---:|---:|
| 18 | $0$ (no adm. $p$) | $-1/2$ ($p=7$: $\omega=1,\nu=0,\varphi=2$) | $0$ (no adm. $p$) | $-1/5$ ($p=23$: $\omega=2,\nu=0,\varphi=10$) |
| 36 | $0$ (no adm. $p$) | $0$ (no adm. $p$) | $-3/4$ ($p=11$: $D=+1/4$; $p=13$: $D=-1$) | $-8/15$ ($p=19$: $-1/3$; $p=23$: $-1/5$) |

($k=18,j=1$ by hand: $\operatorname{ord}=2\Rightarrow p=5$ (not adm.
for $18$), $\operatorname{ord}=3\Rightarrow p=7$ (adm.);
$4^7-18=16366=2\cdot8183$, $8183$ prime $>7$, $8183\nmid3$ so
$\omega_7=1$; $a_7=1$, $8183\equiv2\pmod3$ so $\nu_7=0$;
$D_7=-1/2$.)

### 4.2 Random-walk scale per block `[HEURISTIC]`

Model (M1): $\nu_p\approx\mathrm{Poisson}(\mathrm{main}_p)$ independent
across $p$ (Phase 27 (A1); hit equidistribution of $q\bmod d_p$ is
assumed, not proved — it is HT-AD's core difficulty, so everything in
this subsection is heuristic). Then
$\mathrm{Var}(D_p)\approx\mathrm{main}_p$ and

$$
\mathrm{block}_j(X)\ \approx\ \mathrm{Poisson}(\mathrm{Main}_j)-\mathrm{Main}_j,
\qquad
T(\lambda):=\mathbb E|\mathrm{Poisson}(\lambda)-\lambda|
\asymp\begin{cases}2\lambda,&\lambda\ll1\ (\text{rare-hit regime}),\\
\sqrt{2\lambda/\pi},&\lambda\gg1\ (\text{Gaussian regime}),\end{cases}
$$

with anti-concentration: for $\lambda\ge\lambda_0>0$ and any fixed
$\delta>0$, $\inf_{\lambda\ge\lambda_0}\Pr(|\mathrm{Poisson}(\lambda)
-\lambda|>\delta)>0$ (for large $\lambda$ the probability $\to1$; on
compact $\lambda$-intervals it is positive by positivity of the Poisson
mass function).

`UniDyadicHyp` therefore requires, heuristically,
$T(\mathrm{Main}_j)\lesssim\varepsilon\mathrm{Main}/\log_2X$ for **all**
$j$. Write $\Lambda(X):=\mathrm{Main}(X)/\log_2X$ (the average block
mass up to constants; census: $\Lambda\to M_k^*$). With
$\mathrm{Main}_j\asymp\Lambda$ (equidistributed, §3):

$$
\frac{T(\mathrm{Main}_j)}{\varepsilon\mathrm{Main}/\log_2X}
\ \approx\ \frac1\varepsilon\cdot
\begin{cases}2,&\Lambda\to0\ (\mathrm{Main}=o(\log X)),\\
T(M_k^*)/M_k^*=\Theta(1),&\Lambda\to M_k^*\ (\mathrm{Main}\asymp\log X),\\
1/\sqrt{\Lambda}\to0,&\Lambda\to\infty\ (\mathrm{Main}\gg\log X).\end{cases}
$$

So the uniform rate needs $\sqrt{\log X/\mathrm{Main}}\to0$ (Gaussian
regime) — the prompt's borderline computation — and **fails by a
constant factor $1/\varepsilon$ whenever $\mathrm{Main}=O(\log X)$**,
independently of the detailed block-mass distribution (some block
always has $\mathrm{Main}_j\ge$ average $\asymp\Lambda$).

### 4.3 Verdict per regime

Assume $\mathrm{Main}\sim c\log X$, $c>0$ (Phase 27 S2 / §3 plateau),
so $\varepsilon\mathrm{Main}/(\log_2X+2)\to\varepsilon c\log2
=\varepsilon M_k^*$.

* **Fixed $j$ (incl. low-growing $2^j\le(\log X)^A$). FALSE
  (deterministic obstruction, conditional on the scale).**
  $\mathrm{block}_j(X)\to C_j$; `UniDyadicHyp` forces
  $|C_j|\le\varepsilon M_k^*$ for every $\varepsilon>0$, i.e. $C_j=0$
  for all $j$. Counterexamples above ($k=18,j=1,C=-1/2$;
  $k=36,j=2,C=-3/4$) refute it for those $k$ whenever
  $\mathrm{Main}=O(\log X)$ (if $\mathrm{Main}\sim\log\log X$ the
  threshold $\to0$ and the obstruction is stronger). *Caveat:* an
  unconditional refutation needs an upper bound
  $\mathrm{Main}=O(\log X)$, which size bounds do not give (§2.3) —
  hence "heuristic" overall, but the obstruction is exact arithmetic
  given the scale premise. (Blocks $d=1,2$ alone vanish identically;
  block $j=1$ already fails via $d=3$.)
* **Intermediate $1\ll2^j\ll X$ (e.g. $2^j=X^\alpha$, $0<\alpha<1$).
  FALSE `[HEURISTIC]`.** $\mathrm{Main}_j(X)\to M_k^*>0$ (saturated:
  dominant $t_p$ bounded $\Rightarrow p\approx2t_p2^j\ll X$), and
  $\mathrm{block}_j(X)$ is a sum of $\asymp2^j/\log2^j$ independent-ish
  $D_p$ with variance $\to M_k^*$: typical size $T(M_k^*)=\Theta(1)$,
  anti-concentrated above $\varepsilon M_k^*$ for small $\varepsilon$
  with probability $\ge\rho(\varepsilon)>0$ at each scale. Across
  geometric scales the contributing prime sets are disjoint, so
  violations occur infinitely often (a.s. in the model). The maximum
  over the $\approx\log_2X$ blocks is worse:
  $\max_j|\mathrm{block}_j|\sim\sqrt{2M_k^*\log\log X}\to\infty$
  (max of $\sim\log X$ independent Gaussians of variance $M_k^*$),
  against threshold $\to\varepsilon M_k^*$.
* **Top $2^j\asymp X$ ($j=\log_2X-s$, $s$ fixed or $s=o(\log X)$).
  FALSE `[HEURISTIC]`.** Same random-walk scale
  $T(\mathrm{Main}_j)$ with $\mathrm{Main}_j(X)$ oscillating in
  $[0,M_k^*]$ by truncation (§3.1), $\limsup=M_k^*$ along
  $X=2^{j+2}-1$; threshold $\to\varepsilon M_k^*$. For small
  $\varepsilon$ the top block (and a fortiori the max over top blocks)
  exceeds it with nonvanishing probability per dyadic scale,
  infinitely often along geometric $X$ in the model. Top blocks are
  **not** special because they carry more mass (they carry
  $\approx$equal mass, §3) — they fail for the same $\Theta(1)$ vs
  $\varepsilon\Theta(1)$ reason as every block. The lead's header
  remark in `Phase31Dyadic.lean:25–26` ("top dyadic blocks carrying
  most Main mass") should be corrected accordingly.
* **Empty $j>\log_2((X-1)/2)$.** Block $=0$ trivially; irrelevant.

**Scale sensitivity.** If $\mathrm{Main}\gg\log X$ (e.g.
$(\log X)^2$, the naive random-element model), then $\Lambda\to\infty$,
fixed blocks pass (threshold $\to\infty$) and
$T(\mathrm{Main}_j)/(\mathrm{Main}/\log X)\sim1/\sqrt\Lambda\to0$, so
the random-walk objection evaporates. That scale is however
inconsistent with the census plateau ($\mathrm{Main}_j\approx$const
$\Rightarrow\mathrm{Main}\asymp\log X$) and with Phase 26/27
$\mathrm{Main}_\mu$ data; S1 adopts $\mathrm{Main}\asymp\log X$ as
premise and flags the dependence explicitly. Under the premise,
`UniDyadicHyp` is not "borderline": it fails by the constant factor
$1/\varepsilon$ in every regime, plus the deterministic fixed-block
obstruction. This parallels Phase 27's BMHyp uniform-sup failure by a
constant factor ($\approx2$), but here for the signed $\beta\equiv1$
sum: the obstruction is fluctuation size, not adversarial alignment.

**What remains plausible.** Per-block $o(\mathrm{Main})$: fixed $j$ is
free (§2, end; §5.2(2)–(3)); moving $j$ has
$\mathrm{block}_j=O_p(\sqrt{\log\log X})$ (max over blocks) $=o(\mathrm{Main})$
heuristically. Globally $\sum_j\mathrm{block}_j$ has variance
$\sum_j\mathrm{Main}_j=\mathrm{Main}$, typical size $\sqrt{\mathrm{Main}}
=o(\mathrm{Main})$ — HT-AD itself is perfectly consistent with the
model. The dyadic split does not create the cancellation; it merely
repartitions it. Any proof via $\sum_j|\mathrm{block}_j|$ loses the
$\log X$ factor and needs the false rate; a proof must work with the
signed sum over all blocks together.

## 5. Task 3 — Recommended Lean statements and labels

### 5.1 `UniDyadicHyp` exact statement (as to be kept, with corrected label)

Keep the lead's definition shape (`Phase31Dyadic.lean:216–219`
$\forall j$ form, cast $((\mathtt{Nat.log}\ 2\ X+2:\mathbb N):\mathbb R)$),
preferably in S3's compiled range form (equivalent by S3's vanishing
lemma; range form feeds `HTADFour_of_UniDyadicHyp` directly):

```lean
/-- Dyadic defect sum (base 4), block `Nat.log 2 (ordFour p) = j`
    (i.e. `ordFour p ∈ [2^j, 2^{j+1})` for `ordFour p ≥ 1`). -/
noncomputable def dyadicSumFour (k : ℤ) (j X : ℕ) : ℝ :=
  ∑ p ∈ (admLeFour k X).filter (fun p => Nat.log 2 (ordFour p) = j),
    ((nuFour k p : ℝ) - mainTermFour k p)

/-- **Uniform dyadic hypothesis (base 4).**
    [OPEN, likely false as uniform rate; per-block `o(Main)` plausible]
    (Phase 31 S1 audit: fixed blocks have nonzero eventually-constant
    defects, e.g. `k=18`, `j=1` block `= -1/2`, while
    `(log₂X+2)·block_j / Main → const ≠ 0` under `Main ≍ log X`;
    moving blocks fluctuate at order `√Main_j ≍ 1` against threshold
    `ε·Main/log₂X ≍ ε`. Retained only for the conditional implication
    `HTADFour_of_UniDyadicHyp`; not a plausible route to HT-AD.) -/
def UniDyadicHypFour (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
    ∀ j ∈ Finset.range (Nat.log 2 X + 2),
      ‖dyadicSumFour k j X‖ * ((Nat.log 2 X + 2 : ℕ) : ℝ) ≤
        ε * mainFour k X
```

(Base-2 analogue with `dyadicSumTwo`, `mainTwo`.) The docstring label
should replace "smallest unresolved analytic sub-statement"
(`Phase31Dyadic.lean:20–21`): under the Phase 27 scale premise the
statement is heuristically **false**, with the fixed-block
counterexamples of §4.1 as the cleanest obstruction; "open" survives
only because $\mathrm{Main}\asymp\log X$ itself is heuristic. The
implication `HTADFour_of_UniDyadicHyp` (S3-compiled, sound) may be
kept, labelled as a conditional derivation from a likely-false
hypothesis.

### 5.2 Formal content that should carry Phase 31 (all true)

1. **Dyadic partition identity** (exact, no hypothesis):
   `nuSumFour k X - mainFour k X = ∑ j ∈ Finset.range (Nat.log 2 X + 2), dyadicSumFour k j X`
   — lead's `nuSumFour_sub_mainFour_eq_sum_dyadic`, S3-compiled via
   `Finset.sum_fiberwise_of_maps_to`.
2. **Per-fixed-$d$ free theorem**:
   `exactOrdSumFour k d` (filter `ordFour p = d`) is `o(mainFour k)`
   given `Tendsto (mainFour k) atTop atTop` — lead's
   `exactOrdHypFour_of_tendsto_mainFour`, S3-compiled (Phase 30 proof,
   `=` for `≤`; bound $p\le4^d$). Quantitatively $C(d)$ of §2.4 is the
   (useless-uniformly) constant behind it; the Lean statement needs
   only fixed-$d$ boundedness, which is fine.
3. **Fixed-$j$ dyadic corollary** (recommend adding):
   `IsLittleO atTop (dyadicSumFour k j) (mainFour k)` given
   `Main→∞`, for each fixed $j$ — same proof with
   $\operatorname{ord}<2^{j+1}\Rightarrow p\le4^{2^{j+1}}$, or as a
   finite sum of per-$d$ statements over $d\in[2^j,2^{j+1})$.
   This is the honest "per-block $o(\mathrm{Main})$" content: true,
   free, and (per §4) strictly weaker than any uniform rate.
4. **Conditional implication** `HTADFour_of_UniDyadicHyp` — keep, with
   the §5.1 label. It correctly identifies what uniformity *would*
   suffice, which is the audit's negative point.

### 5.3 Repaired variants — none recommended as a hypothesis

* Exclude fixed blocks ($j\ge J_0(\varepsilon)$): still false
  (moving-block fluctuation + max-over-blocks, §4.3).
* Weaken rate to $\sup_j|\mathrm{block}_j|=o(\mathrm{Main})$
  (no $/\log X$): heuristically true
  ($\sup\sim\sqrt{\log\log X}$) but insufficient for HT-AD by triangle
  inequality (loses $\log X$); stating it as a hypothesis adds nothing
  over Phase 30's `LargeOrdHypFour`, which is already
  HT-AD-equivalent given $\mathrm{Main}\to\infty$ (fixed $Y$; dyadic
  $Y=2^J-1$ is the same statement).
* Absolute $\sum_j|\mathrm{block}_j|=o(\mathrm{Main})$: heuristically
  false ($\sum_j|\mathrm{block}_j|\asymp\sqrt{M_k^*}\log_2X\asymp
  \mathrm{Main}/\sqrt{M_k^*}=\Theta(\mathrm{Main})$).

**Recommendation:** formalise only §5.2 (1)–(4). Do not introduce a new
dyadic hypothesis as a route to HT-AD; the analytic content remains
exactly where Phase 30 left it (tail signed cancellation), and the
dyadic partition is bookkeeping that must not be mistaken for progress
toward uniformity.

### 5.4 Relation to S2's truncated computation

S2 (`PHASE31_DYADIC_BLOCKS.md`) reads `UniDyadicHyp` in the weaker form
$\max_j|B_j^{\mathrm{true}}|=o(\mathrm{Main}^{\mathrm{true}})$ (no
$/\log X$ rate) and finds truncated verdict WEAK
($\max_j|B_j^Q|/\mathrm{Main}_Q=0.145/0.468/0.154$ at
$(X,Q)=(10^6,10^7)$ for $k=36/18/10$). Two cautions from S1's side:
(i) truncation at $Q$ freezes $\nu$ at $1$–$2$ hits total, so
$B_j^Q\approx-\mathrm{Main}_j^Q$ and the truncated shares are dominated
by low blocks (missing $q>Q$ mass is $\approx$true $\mathrm{Main}$ in
expectation; S2's own bias caveats apply) — the truncated numbers do
not test the $/\log X$ rate at all (at $X=10^6$ the rate threshold is
$\varepsilon\mathrm{Main}/\log_2X\approx0.24\varepsilon$ for $k=36$ on
the $\mathrm{Main}_\mu$ scale, far below any $B_j$); (ii) S1's
$\mu$-model block shares ($\approx5\%$ each, §3.1) vs S2's truncated
shares (top truncated block $33\%$) differ by the truncation bias, not
by substance. S2's data is consistent with per-block $o(\mathrm{Main})$
plausibility and with S1's negative verdict on the uniform rate.

## 6. Caveats and reproducibility

* **Scale premise.** §4's fixed-block refutation assumes
  $\mathrm{Main}(X)=O(\log X)$ (Phase 27 S2, supported by the §3
  plateau but unproved; §2.3 shows size bounds give
  $\mathrm{Main}\le\sum_p(p\log4/\log p)/\varphi_p$, useless). If
  $\mathrm{Main}\gg\log X$ were true, both obstructions weaken
  (§4.3 table). The audit's positive content (§2 bounds, §3 census,
  §5.2 statements) is unconditional.
* **Model risk.** (M1) hit independence / equidistribution of
  $q\bmod d_p$ and the fixed-$t$ Artin densities $c_{k,t}$ are
  heuristics of the same standing as Phases 22–27's; the plateau
  $\mathrm{Main}_j\approx$const is $[COMPUTED]$ at $X\le10^7$ for
  $k=18,36$ only.
* **Computation.** `research/phase31/computational/phase31_s1_dyadic.py`
  (stdlib only; Miller–Rabin deterministic $<2^{64}$ for low-block
  exact constants, strong-probable-prime $+$ Pollard-$\rho$ with caps
  for $\Phi_d(4)$, $d\le36$ — $\omega(\Phi_d)$ values there are
  $[COMPUTED]$, not used in any bound). Output
  `phase31_s1_dyadic.json`. Cross-checks: $S(X)$ vs Phase 17 tables
  (exact to printed precision, $X\le10^6$); $\Phi_d$ bounds verified
  $d\le64$; low-block factorisations complete (script flags).
  Signed mid/top block sums are **not** computed (exact $\nu_p$ needs
  factoring $4^p-k$ at $p$ up to $10^7$); §4.2–4.3 fluctuations are
  model predictions, labelled `[HEURISTIC]` throughout.
* **No Lean edits by S1** (per mandate); §5 statements reference the
  lead's `Phase31Dyadic.lean` and S3's compiled scratch shapes
  (`PHASE31_DYADIC_REDTEAM.md` §§1–3) without modifying them.
