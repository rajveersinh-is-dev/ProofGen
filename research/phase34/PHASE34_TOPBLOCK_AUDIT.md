# Phase 34 (S1) — Top-Block Character-Sum Audit: GRH-Effective Chebotarev Error Budget

**Scope.** Base-4 track, $k\in\{36,18,10\}$. Top block at cutoff $X$:
$\mathrm{Top}(X)=\{p\in P_k:p\le X,\ \mathrm{ord}_p(4)>X/4\}$, where
$P_k=\{p\text{ odd prime},p\nmid k,\mathrm{ord}_p(k)=\mathrm{ord}_p(4)\}$ is the
admissible set. Deliverable only: this file plus computation under
`research/phase34/computational/`. No Lean files were edited.

**Labels.** [PROVED] elementary/finite algebra or cited proved identity.
[COMPUTED truncated] $Q$-truncated data from Phase 32 S2
(`research/phase32/computational/phase32_topblock.json`), re-extracted by the
script below. [COMPUTED] exact census/arithmetic in the delivered run.
[HEURISTIC] random-model ($\mu_p$) size reasoning, Phase 27/29/31/32 premises.
[BLOCKED] the attempted route (uniform GRH-effective Chebotarev / large sieve
with standard error shapes) cannot close the step; **no impossibility claim
for TopBlockHyp itself** — the signed statement is heuristically true (§6).

**Computation.** `research/phase34/computational/phase34_topblock_audit.py`
(stdlib only), output `phase34_topblock_audit.json`. Run:
`python research/phase34/computational/phase34_topblock_audit.py` — exit $0$,
`failures: []` (all checks in §6 verified in-run: $\nu_{\rm top}^Q\equiv0$ over
all $49\times3$ grid rows, $\mathrm{AbsD}_{\rm top}^Q=|\mathrm{TopSum}_Q|
=\mathrm{Main}_{\rm top}^Q$ to $<10^{-12}$, diagonal strict decrease).

## 0. Verdict up front

| Question | Verdict |
|---|---|
| Character form of $\sum_{\rm top}D_p$ | **[PROVED]** $\sum_{\rm top}D_p=\sum_{\rm top}\varphi_p^{-1}\sum_{\chi\ne1}\chi(a_p^{-1})T_p(\chi)$ (complex cast), $d_p=(p-1)/2$ injective in $p$ (§1). |
| GRH-effective Chebotarev via $L_\ell=\mathbb Q(\zeta_{2\ell},4^{1/\ell})$, all $\ell\mid(p-1)/2$ | **[BLOCKED — uniform Chebotarev insufficient at every $\theta$, exact error budget §2]**. Fixed $\ell$: fine ($\sqrt X\log X\ll X/\log X$). $\ell=X^\theta$: optimistic-grant error/main $\asymp X^{2\theta-1/2}(\log X)^2$ ($\theta>1/4$ dead per-sector; realistic degree $\theta>1/6$). Top needs $\ell$ up to $X/2$ ($\theta\to1$): ratio $\asymp X^{3/2}(\log X)^2$. Summed over $\ell\le X/2$ absolute error $\asymp X^{5/2}\gg$ main $\asymp X/\log X$. Tail tradeoff kills every truncation $Y=X^\theta$: Chebotarev needs $\theta<1/4$, trivial large-$\ell$ tail needs $\theta>1/2$. |
| $q$-side ($\nu_p$, $T_p(\chi)$ over $q\mid4^p-k$) | **[BLOCKED — double Chebotarev]** $e_q>X$ fibres are singletons (Phase 29/32 [PROVED conditional]); no $q$-averaging, no $p$-averaging. $q$-aspect field degree $\gtrsim\varphi(d_p)\asymp X$ against $\omega_p\asymp\log X$ divisors (§3). |
| Large sieve over $p\in\mathrm{Top}$ with $d_p$ distinct | **[BLOCKED]** coefficients depend on the same $p$ selecting the modulus; no fixed sequence; moduli singleton; length $4^X$; CS/$L^2$ route overshoots by $\asymp X/(\log X)^{3/2}$ (§4). |
| Minimal sufficient hypothesis | **[PROVED equivalence]** UTCHyp (§5) is *exactly* TopBlockHyp via orthogonality — no weakening, no strengthening. Stronger absolute/$L^2$ variants are strictly stronger and heuristically false or size-insufficient; do not substitute. |
| Numerics | **[COMPUTED truncated] PLAUSIBLE, inconclusive alone.** Diagonal $|\mathrm{TopSum}_Q|/\mathrm{Main}_Q$: $0.0396\to0.00372$ ($k{=}36$), $0.00968\to0.00221$ ($18$), $0.0202\to0.00269$ ($10$); $\sum_{\rm top}|D_p^Q|/\mathrm{Main}_Q$ identical (present in JSON as `AbsD_top_Q`). Caveat: $\nu_{\rm top}^Q\equiv0$ in-window, so truncated ratio $=$ truncated top main share, and missing-$q$ bias scale exceeds it $77$–$328\times$ (§6). |

**Bottom line:** the character expansion is exact and free; every analytic
route attempted here (per-$\ell$ GRH Chebotarev, $q$-side Chebotarev, large
sieve over distinct top moduli) fails on error-vs-main size before any
summation subtlety. The statement that would close the top block is UTCHyp,
which is TopBlockHyp itself in character form.

---

## 1. Character-sum form on the top block [PROVED]

### 1.1 Notation (restated; Phase 24/32)

For $p\in P_k$: $d_p=\mathrm{ord}_p(4)$, $\varphi_p=\varphi(d_p)$,
$a_p\in[0,d_p)$ with $4^{a_p}\equiv k\pmod p$ (a unit mod $d_p$),
$\mathcal B_p=\{q\text{ prime}:q\mid4^p-k,\ q>p,\ q\nmid d_p\}$,
$\omega_p=|\mathcal B_p|$,
$\nu_p=\#\{q\in\mathcal B_p:q\equiv a_p\pmod{d_p}\}$,
$\mathrm{main}_p=\omega_p/\varphi_p$, $D_p=\nu_p-\mathrm{main}_p$,
$\mathrm{Main}(X)=\sum_{p\in P_k,p\le X}\mathrm{main}_p$.
For a Dirichlet character $\chi\bmod d_p$,
$T_p(\chi)=\sum_{q\in\mathcal B_p}\chi(q\bmod d_p)$, so $T_p(\mathbf 1)=\omega_p$.

**Lemma (top forcing; Phase 32 S1 Lemma 1 [PROVED]).**
$4^{(p-1)/2}=2^{p-1}\equiv1\pmod p$, so $d_p\mid h_p:=(p-1)/2$; write
$t_p=h_p/d_p\in\mathbb Z_{\ge1}$. Then for $p\le X$,
$$
d_p>X/4\iff t_p=1\ \text{and}\ p>X/2+1,
\qquad\text{hence}\qquad
\mathrm{Top}(X)=\{p\in P_k:X/2<p\le X,\ d_p=(p-1)/2\}.
$$
*Proof.* $d_p>X/4$ gives $h_p>X/4$ and
$t_p=h_p/d_p<h_p/(X/4)\le\frac{(X-1)/2}{X/4}<2$, so $t_p=1$; converse immediate. ∎

**Corollary [PROVED].** On $\mathrm{Top}(X)$, $d_p=(p-1)/2$ is *injective*
in $p$: distinct top primes have distinct moduli, each occurring exactly
once (given $d$, $p=2d+1$ is forced). There is no multiplicity to average over
in the modulus variable. Census [COMPUTED, Phase 32 S1]: top count is
$35$–$41\%$ of $\mathrm{admLe}$ at $10^6$–$10^7$; $\mu$-model top mass
$\mathrm{MainMu}_{\rm top}=\Theta(1)$ ($0.21$–$0.62$), share $2.2$–$3.7\%$ of
$\mathrm{MainMu}\asymp\log X$ — one dyadic unit, not $\asymp\mathrm{Main}$.

### 1.2 Orthogonality identity, summed over the top block

Per prime [PROVED, Phase 24 §1.1 (★4), Phase 15/23 `hdiffC`]:
$$
((\nu_p-\mathrm{main}_p:\mathbb R):\mathbb C)
=\varphi_p^{-1}\sum_{\chi\ne\mathbf1\ (\mathrm{mod}\ d_p)}
\chi(a_p^{-1})\,T_p(\chi).
$$
Proof: $\sum_\chi\chi(a_p^{-1})\chi(q)=\varphi_p\mathbf1\{a_p=q\}$ for unit
$a_p$ (Dirichlet orthogonality), summed over $q\in\mathcal B_p$, $\chi=\mathbf1$
term $=\omega_p$ split off, divided by $\varphi_p\ne0$.
Note $\chi(a_p^{-1})=\overline{\chi(a_p)}$ on units; the *wrong* direction
$\chi(a_p)T_p(\chi)$ counts $q\equiv a_p^{-1}$ instead (Phase 24 §1.3 trap) —
keep the literal $a_p^{-1}$.

Summing over the *same* finset $\mathrm{Top}(X)$ (finite rearrangement only):
$$
\boxed{\;
\sum_{p\in\mathrm{Top}(X)}D_p
=\sum_{p\in\mathrm{Top}(X)}\varphi_p^{-1}
\sum_{\substack{\chi\ (\mathrm{mod}\ d_p)\\\chi\ne\mathbf1}}
\chi(a_p^{-1})\,T_p(\chi)\;}
\tag{1.1}
$$
as an equality in $\mathbb C$ (left side real). This is the character form the
rest of the audit tries to estimate. No absolute values have been taken; §5
shows (1.1) *is* TopBlockHyp, so estimating (1.1) and estimating
$\sum_{\rm top}D_p$ are the same task.

Heuristic sizes [HEURISTIC, Phase 29/31 model]: $\omega_p\approx\mu_p
=\log(p\log4)-\log\log p\asymp\log X$; $\varphi_p\asymp X$ up to
$\prod(1-1/\ell)$ factors ($[0.19,0.86]$ in census); $\mathrm{main}_p
\approx(\log X)/X$; $\mathrm{Main}_{\rm top}=\Theta(1)$; Poisson fluctuation
$\mathrm{sd}(\sum_{\rm top}D_p)\approx\sqrt{\mathrm{Main}_{\rm top}}=\Theta(1)
=o(\mathrm{Main})$ *conditional on* $\mathrm{Main}\to\infty$
(Phase 32 S1 §5.2). The signed statement is heuristically true; the issue is
only whether any standard theorem proves it.

---

## 2. Attempt: GRH-effective Chebotarev for maximality $\mathrm{ord}_p(4)=(p-1)/2$

### 2.1 Frobenius encoding per prime $\ell$ [PROVED sketch]

Fix an odd prime $\ell$ and $h=(p-1)/2$. Maximality at $\ell$ is
$4^{h/\ell}\not\equiv1\pmod p$ (required only when $\ell\mid h$).
Let $L_\ell=\mathbb Q(\zeta_{2\ell},4^{1/\ell})$.

*Degree [PROVED].* $[\mathbb Q(\zeta_{2\ell}):\mathbb Q]=\varphi(2\ell)=\ell-1$.
Over $\mathbb Q(\zeta_{2\ell})$ (which contains $\zeta_\ell$), Kummer theory
gives $[L_\ell:\mathbb Q(\zeta_{2\ell})]\in\{1,\ell\}$; it is $1$ iff $4$ is an
$\ell$-th power there. That is impossible: $\alpha^\ell=4$ would give
$N(\alpha)^\ell=4^{\ell-1}=2^{2\ell-2}$, so $N(\alpha)=2^{2(\ell-1)/\ell}
\notin\mathbb Q$ (as $\gcd(\ell,\ell-1)=1$), contradiction. Hence
$$
n_{L_\ell}=[L_\ell:\mathbb Q]=\ell(\ell-1)\asymp\ell^2\qquad(\ell\ \text{odd prime}).
\tag{2.1}
$$
(This corrects the brief's optimistic $n_L\lesssim\ell$, which counts only the
relative Kummer degree. We grant the optimistic bound in §2.3 anyway; the
verdict only strengthens with (2.1).)

*Encoding [PROVED, elementary + Kummer].* For $p\nmid2\ell$ unramified:
$p$ splits completely in $\mathbb Q(\zeta_{2\ell})$ iff $p\equiv1\pmod{2\ell}$,
i.e. $\ell\mid h$. Given that, the residue field is $\mathbb F_p\ni\zeta_\ell$,
and $4^{1/\ell}$ splits above $p$ iff $4$ is an $\ell$-th power in
$\mathbb F_p^\times$, iff $4^{(p-1)/\ell}=1$. Since $4^{(p-1)/\ell}
=(4^{h/\ell})^2$ and $4^{h/\ell}$ has order dividing the odd prime $\ell$,
squaring is injective on it, so this is iff $4^{h/\ell}=1$. Therefore, for
odd $\ell\mid h$:
$$
4^{h/\ell}\not\equiv1\pmod p
\iff \mathrm{Frob}_p\ \text{nontrivial on }4^{1/\ell}\ \text{in }L_\ell .
\tag{2.2}
$$

*$\ell=2$ caveat [PROVED].* The literal field degenerates: $4^{1/2}=2\in
\mathbb Q$, so $L_2=\mathbb Q(i)$ sees nothing about $\sqrt2$. The correct
$\ell=2$ condition (only when $2\mid h$, i.e. $p\equiv1\pmod4$) is
$4^{h/2}=2^h=(2/p)\ne1$, i.e. $p\equiv5\pmod8$ — a Frobenius condition in
$\mathbb Q(\zeta_8)=\mathbb Q(i,\sqrt2)$, degree $4$. Use $L_2^*=\mathbb Q(\zeta_8)$
in place of $L_2$. This is a bookkeeping fix; it does not affect the budget
(§2.3–2.5), where the obstruction is at large $\ell$.

Full maximality is the *intersection* over all $\ell\mid h$ of (2.2):
$$
\mathrm{ord}_p(4)=h
\iff \forall\ \text{prime }\ell\mid h:\ 4^{h/\ell}\not\equiv1\pmod p .
\tag{2.3}
$$
Two further exact-order layers sit on top of (2.3) and are *not* in $L_\ell$:
admissibility $\mathrm{ord}_p(k)=h$ (same shape with $k$ in place of $4$,
fields $\mathbb Q(\zeta_{2\ell},k^{1/\ell})$) and the value $a_p$ itself
($4^{a_p}\equiv k$). Chebotarev in $L_\ell$ at best counts the superset
$\{p\le X:t_p=1\}$, before admissibility. We nevertheless grant the route its
best case below (counting only $t_p=1$) and show it still fails.

### 2.2 Reference error form

GRH-effective Chebotarev (Lagarias–Odlyzko shape; task form), for Galois
$L/\mathbb Q$ of degree $n_L$, discriminant $\Delta_L$, class $C$:
$$
\pi_C(X;L/\mathbb Q)=\frac{|C|}{|G|}\,\mathrm{li}\,X
+O\!\Bigl(\sqrt X\,\bigl(\log|\Delta_L|+n_L\log X\bigr)\Bigr).
\tag{2.4}
$$
Routine variations (extra $\log$ factors) only worsen what follows.

*Sector main [PROVED for fixed $\ell$ by Chebotarev; density heuristic for
growing $\ell$].* The class in (2.2) has density $1/\ell$ among primes
($p\equiv1\bmod2\ell$ with probability $1/(\ell-1)$; nontrivial Kummer
Frobenius with probability $(\ell-1)/\ell$; product $1/\ell$). Hence
$$
\mathrm{Main}_\ell(X)\asymp \frac1\ell\,\frac{X}{\log X}\qquad(\ell\ \text{fixed}),
\tag{2.5}
$$
and the same order heuristically for growing $\ell$ (intersecting with
$p\in(X/2,X]$ and admissibility multiplies by positive factors of order
$1$ — census top-admin counts are a positive fraction of annulus primes).

### 2.3 Error budget: fixed $\ell$ fine, growing $\ell$ dead

Grant first the brief's optimistic parameters $n_L\lesssim\ell$,
$\log|\Delta_L|\ll\ell\log\ell$ (ramification only at primes $\le2\ell$).
Then (2.4) gives per-$\ell$ error
$$
\mathrm{Err}^{\rm opt}_\ell\ll\sqrt X\,\ell\log X .
\tag{2.6}
$$
With the realistic degree (2.1), $n_L\asymp\ell^2$ and
$\log|\Delta_L|=O(n_L\log\ell)$ optimistically, giving
$$
\mathrm{Err}^{\rm real}_\ell\ll\sqrt X\,\ell^2\log X .
\tag{2.7}
$$
Ratios against (2.5) (constants suppressed; script §7):

| regime $\ell=X^\theta$ | $\mathrm{Err}^{\rm opt}/\mathrm{Main}_\ell$ | $\mathrm{Err}^{\rm real}/\mathrm{Main}_\ell$ | $\mathrm{Err}^{\rm opt}/(X/\log X)$ (density suppressed) |
|---|---|---|---|
| $\theta=0$ (fixed $\ell$) | $\asymp\ell^2(\log X)^2/\sqrt X\to0$ ✓ | $\asymp\ell^3(\log X)^2/\sqrt X\to0$ ✓ | $\to0$ ✓ |
| $\theta=1/4$ | $\asymp(\log X)^2\to\infty$ | $\asymp X^{1/4}(\log X)^2$ | $\asymp X^{-1/4}(\log X)^2\to0$ |
| $\theta=1/2$ | $\asymp X^{1/2}(\log X)^2$ | $\asymp X(\log X)^2$ | $\asymp(\log X)^2$ |
| $\theta\to1$ ($\ell\sim X/2$, top) | $\asymp X^{3/2}(\log X)^2$ | $\asymp X^2(\log X)^2$ | $\asymp X^{1/2}(\log X)^2$ |

Formulas: $\mathrm{Err}^{\rm opt}/\mathrm{Main}_\ell
\asymp X^{2\theta-1/2}(\log X)^2$; suppressing the $1/\ell$ density decay
gives $X^{\theta-1/2}(\log X)^2$ — still $\to\infty$ at $\theta\to1$.
Numerics at $X=10^6$ (constants $=1$, delivered script): $\ell=X/2$ gives
$\mathrm{Err}^{\rm opt}/\mathrm{Main}_\ell\approx4.8\times10^{10}$ (density
form) and $\approx9.5\times10^{4}$ even density-suppressed, against a top
count of $\approx1.25\times10^4$ ($k{=}36$). At the exact-$p$ granularity the
situation is worse: the sector $\{p:(p-1)/2=h\}$ has count $\le1\ll1$
("sector counts $\ll1$"), while any per-field error (2.6) is $\gg\sqrt X$.

**Reading.** For each *fixed* $\ell$, (2.4) beats (2.5) comfortably — this is
the only regime where the route works, and it is vacuous for the top block:
maximality (2.3) needs *all* $\ell\mid h$, with $\ell$ ranging over primes up
to $h\asymp X/2$ (e.g. $h$ itself prime, or $h=2q$ with $q\asymp X/4$). There
is no fixed $\ell$.

### 2.4 Summation over $\ell$ diverges; no truncation point works

Absolute summation of (2.6) over all primes $\ell\le X/2$ (inclusion–exclusion
over $\ell\mid h$ for all $h\le X/2$ requires this uniformity):
$$
\sum_{\ell\le X/2}\mathrm{Err}^{\rm opt}_\ell
\ll\sqrt X\log X\sum_{\ell\le X/2}\ell
\asymp\sqrt X\log X\cdot\frac{X^2}{\log X}\asymp X^{5/2},
\tag{2.8}
$$
against $\mathrm{Main}_{\rm top}\asymp X/\log X$: overshoot
$\asymp X^{3/2}\log X$. At $X=10^6$ (exact prime sum $\sum_{\ell\le5\cdot10^5}
\ell=9.91\times10^9$): $\sum\mathrm{Err}^{\rm opt}\approx1.37\times10^{14}$,
ratio $\approx1.9\times10^{9}$ to $X/\log X$ (script).

Truncating at $Y=X^\theta$ does not rescue it — the two horns:

*($\alpha$) Cumulative error.* $\sum_{\ell\le Y}\mathrm{Err}^{\rm opt}_\ell
\asymp\sqrt X\,Y^2$ (logs cancel: $\sum_{\ell\le Y}\ell\sim Y^2/(2\log Y)$),
ratio to main $\asymp X^{1/2+2\theta}/(X/\log X)=X^{2\theta-1/2}\log X$.
At the optimistic break-even $\theta=1/4$ this is $\asymp\log X\to\infty$
(script at $X=10^6$: ratio $\approx30.5$). For $\theta<1/4$ the cumulative
error is $<\!<$ main — but horn ($\beta$) applies.

*($\beta$) Untreated tail.* Using only conditions $\ell\le Y$ counts a
superset of $\{t_p=1\}$. The excess (primes in $(X/2,X]$ failing maximality
only via some $\ell>Y$) has $\mathrm{ord}_p(4)=d\mid h/\ell$, hence
$d<X/(2Y)=:D$, and $p\mid\Phi_d(4)$. By the Phase 31 bound
$\#\{p:\mathrm{ord}_p(4)=d\}\le\omega(\Phi_d(4))\le\varphi(d)\log5/\log2$
[PROVED], the tail is
$$
\le\sum_{d\le D}\varphi(d)\frac{\log5}{\log2}
\asymp D^2=\frac{X^2}{4Y^2},
\qquad
\frac{\text{tail}}{\mathrm{Main}_{\rm top}}\asymp X^{1-2\theta}\log X .
\tag{2.9}
$$
Tail $<\!$ main needs $\theta>1/2$ (at $\theta=1/2$ the ratio is still
$\asymp\log X$; script at $X=10^6$: ratios $2438$ at $\theta=1/4$, $2.44$ at
$\theta=1/2$, $0.0024$ at $\theta=3/4$). But per-$\ell$ Chebotarev (§2.3)
needs $\theta<1/4$ optimistic ($<1/6$ realistic, $<1/2$ even
density-suppressed with non-strict inequality at the endpoint).

**No $\theta$ works:** $\theta\le1/4$ ⇒ tail (2.9) uncontrolled
($\gg$ main); $\theta>1/4$ ⇒ per-sector error (§2.3) exceeds sector main.
Composite moduli $d$ (subsets of $\{\ell\mid h\}$ in inclusion–exclusion)
have fields $\mathbb Q(\zeta_{2d},4^{1/d})$ of degree $\asymp\varphi(2d)\cdot d$
and errors $\gg\sqrt X\,d\log X$ — strictly worse. Joint uniformity over
$\ell\le X/2$ *and* signed cancellation across fields is precisely the
missing mean-value input (§5), not a corollary of (2.4).

### 2.5 Verdict (p-side)

> **[BLOCKED — uniform Chebotarev insufficient at every $\theta$, exact error
> budget §2.3–2.4.]** Fixed-$\ell$ GRH Chebotarev is $\sqrt X\log X\ll
> c_\ell X/\log X$ ✓ and irrelevant: the top block is $\theta\to1$,
> $\ell\mid h$ up to $X/2$, where optimistic error/main $\asymp
> X^{3/2}(\log X)^2$ per sector and $\asymp X^{5/2}$ summed. Admissibility
> ($\mathrm{ord}_p(k)=h$) and $a_p$ are additional tower conditions of the
> same shape, unaddressed by $L_\ell$ even if maximality were granted.

---

## 3. The $q$-side: double Chebotarev, singleton fibres [BLOCKED]

$\nu_p$ and $T_p(\chi)$ are sums over prime divisors $q\mid4^p-k$. Any
Chebotarev attempt must control *both* sides simultaneously:

$$
q\mid4^p-k\iff p\equiv\alpha_q\pmod{e_q},
\qquad e_q=\mathrm{ord}_q(4),\ 4^{\alpha_q}\equiv k\pmod q,
\tag{3.1}
$$
plus the hit condition $q\equiv a_p\pmod{d_p}$ with $d_p\asymp X/2$ on top.

**(a) $q$-aspect.** Fix top $p$; count prime divisors $q\le4^p$ of the single
integer $4^p-k$ in class $a_p\bmod d_p$. " $q\mid4^p-k$" as $q$ varies is
Frobenius in a Kummer field of exponent $p$/
$d_p$ (e.g. $\mathbb Q(\zeta_{d_p},4^{1/d_p},k^{1/d_p})$, degree
$\gtrsim\varphi(d_p)\asymp X$, realistically $\asymp d_p^2$), projected onto
$q\bmod d_p$ with loss $\varphi(d_p)/\varphi(g)$, $g=\gcd(d_p,e_q)$
(Phase 29 §5.3 [PROVED projection loss]). Apply (2.4) with $x\asymp4^p$:
$\sqrt x\asymp2^p$, error $\gg2^X\cdot\mathrm{poly}(X)$ against
$\omega_p\asymp\log X$ divisors — ratio exponential in $X$. Truncating
$q\le Q=X^{O(1)}$ makes the class main term $\asymp(\log\log Q)/\varphi(d_p)
\ll1$ against error $\gg\sqrt Q$. No regime works.

**(b) $p$-aspect.** Fix $q$; count $p\le X$ with $p\equiv\alpha_q\ (e_q)$,
$\mathrm{ord}_p(4)=(p-1)/2$, $a_p\equiv q\ (d_p)$.

**Singleton lemma [PROVED, Phase 29/32].** If $e_q>X$ then
$A_q(X)=\{p\in P_k:p\le X,p<q,p\equiv\alpha_q\ (e_q)\}$ has $|A_q|\le1$, and
if $A_q=\{p\}$ then $p=\alpha_q$ exactly. The $q$-fibre contributes
$I_q=\tau_{p,q}\in\{-1/\varphi_p,\,1-1/\varphi_p\}$ — nothing to average over.

Heuristically almost all top pairs have $e_q>X$ [HEURISTIC, Phase 29 §4.2
model; Phase 32 S1 §3.3], because $q\in(p,X]$ divisors per top $p$ have
expectation $\lesssim\log2/\log X\to0$ and exotic $q>X$, $e_q\le X$ pairs are
model-$o(N)$. But the universal claim "top $\Rightarrow e_q>X$" is **false**:
six powmod-verified counterexamples at $X=q$ (Phase 32 S1 §3.2, e.g.
$k{=}36$, $p{=}11$, $q{=}13$, $e_q{=}6$). The BLOCKED verdict does not depend
on the proportion: the (b)-subset is singleton-blocked as above, and the
(a)-subset ($e_q\le X$) is Phase 29 Step A2 — hit condition
$a_p\equiv q\ (d_p)$ with $d_p\asymp X$ unbounded, fixed-modulus projections
losing $\varphi(d_p)/\varphi(g)$.

**(c) Joint.** $T_p(\chi)=\sum_{q\in\mathcal B_p}\chi(q)$ for primitive
$\chi\bmod d_p$ is a sum of $\omega_p\asymp\log X$ unit complex numbers
indexed by divisors of one integer, twisted by $\chi(a_p^{-1})$, summed over
$p$ each with its own modulus $\asymp X/2$ ($X/\log X$ distinct moduli).
A "double Chebotarev" would need joint uniformity over the sextuple
$(p,q,d_p,e_q,\alpha_q,a_p)$ — equivalently over the family of fields
$L_{d,e}$ with $d\asymp X$, $e$ up to $\gg X$ — with sector counts $\ll1$
throughout (Phase 33 §1.3/§3.5, same computation). Standard (2.4) per field
assumes a main term $\gg\sqrt X$; here every sector main is $\ll1$ and every
field error is $\gg\sqrt X$.

> **[BLOCKED].** There is no averaging variable on the top block in either
> aspect: $d_p$ injective (modulus side), $e_q>X$ fibres singleton (divisor
> side). Regrouping by $q$ is a bijection onto the original per-$p$ divisor
> sum (Phase 29 §4.3).

---

## 4. Large-sieve attempt over distinct top moduli [BLOCKED]

The brief's alternative: average $T_p(\chi_p)$ over $p\in\mathrm{Top}(X)$
with $\chi_p$ primitive mod $d_p=(p-1)/2$ distinct, via
$\sum_p|\sum_{q\in\mathcal B_p}\chi_p(q)|^2$. A large-sieve inequality has the
shape (fixed coefficients $a_n$, length $N$, moduli $\le Q$)
$$
\sum_{d\le Q}\sum_{\chi\bmod d}\Bigl|\sum_{n\le N}a_n\chi(n)\Bigr|^2
\ll (N+Q^2)\sum_n|a_n|^2 .
\tag{4.1}
$$
Three independent shape failures (Phase 24 §2.4, restricted to top):

1. **No fixed sequence.** Here the coefficient of $\chi(q)$ is
   $\mathbf1\{q\mid4^p-k\}$ with $p$ the *same index* that determines the
   modulus $d_p$, the character $\chi_p$, and the twist $a_p$. There is no
   sequence $(a_n)$ independent of $(d,\chi)$ to feed into (4.1). Reindexing
   by $d=(p-1)/2$ (bijection on top, §1.1) makes the dependence explicit:
   coefficient $a^{(2d+1)}_q=\mathbf1\{q\mid4^{2d+1}-k\}$ depends on $d$.
   Each modulus occurs once, so the $\sum_{d\le Q}$ averaging in (4.1) is
   over singleton groups — vacuous.
2. **Wrong length.** Support $q\mid4^p-k$ has $q$ up to $\asymp4^p$, i.e.
   $N\asymp4^X$; $(N+Q^2)\asymp4^X$ dwarfs $\mathrm{Main}^2\asymp(\log X)^2$
   before any coefficient count.
3. **Wrong moment / CS size.** Even granting a hypothetical $L^2$ bound at
   natural scale, Cauchy–Schwarz over the $\sum_{\rm top}(\varphi_p-1)
   \asymp X^2/\log X$ pairs $(p,\chi)$ loses too much. Parseval
   [PROVED]: $\sum_\chi|T_p(\chi)|^2=\varphi_p\cdot\mathrm{pairs}_p
   \ge\varphi_p\omega_p$, so heuristically
   $\sum_{p,\chi\ne1}|T_p(\chi)|^2\asymp X\sum_{\rm top}\omega_p\asymp X^2$,
   and
   $$
   \Bigl|\sum_{\rm top}\varphi_p^{-1}\sum_{\chi\ne1}\chi(a_p^{-1})T_p(\chi)\Bigr|^2
   \le\Bigl(\sum_{\rm top}\varphi_p^{-1}\Bigr)
     \Bigl(\sum_{p,\chi}|T_p(\chi)|^2\Bigr)
   \asymp\frac1{\log X}\cdot X^2,
   $$
   i.e. CS bound $/\mathrm{Main}\asymp X/(\log X)^{3/2}\to\infty$
   [HEURISTIC sizes]. The $L^2$ quantity is at its natural scale and still
   useless: cancellation must occur in the *phases* $\chi(a_p^{-1})$ across
   $\chi$ (gain $\sim\sqrt{\varphi_p}$ per prime) and across $p$
   (gain $\sim\sqrt{N_{\rm top}}$), with signs intact (Phase 24 §2.3).
   A second-moment bound cannot imply a signed first moment
   (countermodel $\nu_p\equiv0$: $L^2$ at natural scale, signed sum
   $=-\mathrm{Main}_{\rm top}$; Phase 26 CM2-type data).

> **[BLOCKED].** No fixed sequence, singleton moduli, exponential length,
> and $L^2$/CS overshoot $\asymp X/(\log X)^{3/2}$. The large sieve in
> standard form does not apply; a variant that does would have to *be*
> UTCHyp (§5).

*Remark (absolute vs signed on top) [PROVED size].* Since
$\mathrm{main}_p\ll\log\log X/\log X<1$ uniformly on top for large $X$
(Phase 32 S1 §2 size bound: $\omega_p\le p\log4/\log p$,
$\varphi_p\gg d_p/\log\log d_p$), $D_p<0\Rightarrow\nu_p=0$ and
$\sum_{\rm top}|D_p|\le|\sum_{\rm top}D_p|+2\mathrm{Main}_{\rm top}$.
Hence on the top block the absolute and signed statements differ only by
$2\mathrm{Main}_{\rm top}$ ($\Theta(1)$ heuristically, unproved in general).
This does **not** make the absolute version easier: it needs
$\sum_{\rm top}\nu_p=o(\mathrm{Main})$, an upper bound on hits with trivial
bound $\sum\omega_p\asymp X$ — again UTCHyp-strength (§5).

---

## 5. Minimal sufficient hypothesis UTCHyp — exactly TopBlockHyp [PROVED]

> **UTCHypFour$(k)$ (uniform top Chebotarev, character form).**
> With $\mathrm{TopFour}(k,X)=\{p\in P_k:p\le X,\ 4d_p>X\}$,
> $T_p(\chi)=\sum_{q\in\mathcal B_p}\chi(q\bmod d_p)$:
> $$
> \sum_{p\in\mathrm{TopFour}(k,X)}
> \varphi(d_p)^{-1}\!\!\sum_{\chi\ne\mathbf1\ (\mathrm{mod}\ d_p)}
> \chi(a_p^{-1})\,T_p(\chi)
> \;=\;o\bigl(\mathrm{MainFour}(k,X)\bigr)
> \qquad(X\to\infty),
> \tag{UTC}
> $$
> in norm form: $\forall\varepsilon>0$, eventually
> $\bigl\|\sum_{\rm top}\varphi_p^{-1}\sum_{\chi\ne1}\chi(a_p^{-1})T_p(\chi)
> \bigr\|_{\mathbb C}\le\varepsilon\,\mathrm{Main}(X)$.

**Theorem [PROVED].** $\mathrm{UTCHypFour}(k)\iff\mathrm{TopBlockHypFour}(k)$,
where $\mathrm{TopBlockHypFour}(k):\sum_{\rm top}D_p=o(\mathrm{Main}(X))$.

*Proof.* Termwise identity (★) (§1.2) summed over the identical finset
$\mathrm{TopFour}(k,X)$ gives, for *every* $X$ (finite sums, no limit
interchange),
$$
\sum_{p\in\mathrm{Top}}\varphi_p^{-1}\sum_{\chi\ne1}\chi(a_p^{-1})T_p(\chi)
=\bigl((\textstyle\sum_{\rm top}D_p:\mathbb R):\mathbb C\bigr).
$$
`IsLittleO` depends only on norms and $\|(r:\mathbb C)\|=\|r\|$; hence the
two $\forall\varepsilon>0\,\forall^\infty X$ statements are identical under
rewriting. No hypothesis (positivity, $\mathrm{Main}\to\infty$) is used. ∎

**Consequences.**

- UTCHyp is the *minimal* sufficient character-form hypothesis and also
  necessary: any proof of TopBlockHyp proves UTCHyp (by the identity) and
  vice versa. **Zero weakening.** In particular §2–§4 do not "almost"
  prove UTCHyp with a weaker error shape: per-$\ell$ Chebotarev errors,
  $L^2$ bounds, or pointwise $|T_p(\chi)|$ bounds imply UTCHyp only after
  triangle/CS losses that §2–§4 show are fatal at natural scale.
- Strictly stronger variants — $\sum_{\rm top}\varphi_p^{-1}\sum_{\chi\ne1}
  |T_p(\chi)|=o(\mathrm{Main})$ ("err" form), per-prime or per-$\chi$
  cancellation, $\sum_{\rm top}|D_p|=o(\mathrm{Main})$ without the
  $\mathrm{Main}_{\rm top}$ caveat of §4 — are sufficient only via discarded
  phase cancellation and are heuristically false in general
  (Parseval RMS $|T_p(\chi)|\approx\sqrt{\omega_p}$ vs needed gain
  $\sqrt{\varphi_p}$; Phase 24 §2.2–2.3). Do not substitute them for UTCHyp.
- UTCHyp is *not* "uniform GRH-effective Chebotarev" in the standard sense
  (2.4): standard uniformity is an absolute per-field error bound
  $\sqrt X(\log\Delta+n_L\log X)$, which §2.3 shows exceeds every top sector
  main term. UTCHyp asserts *signed* cancellation of the total deviation
  across $(p,\chi,q)$ to $o(\mathrm{Main})$ — HT-AD-strength restricted to
  the top finset. Labelling it "Chebotarev" describes its intended
  provenance, not a known theorem.

---

## 6. Numerics: Phase 32 top-block data [COMPUTED truncated]

Source: `research/phase32/computational/phase32_topblock.json` (Phase 32 S2;
$X\le10^6$, $Q\le10^7$, diagonal $Q_X=\min(10X,10^7)$), re-extracted by the
delivered script (exit $0$, `failures: []`). All $D$-sums below are
**[COMPUTED truncated]** ($q\le Q$ only); $\mu$-model shares are
**[COMPUTED $\mu$-model census]**, not $D$-data.

### 6.1 Diagonal trend $\mathrm{TopSum}_Q/\mathrm{Main}_Q$ and $\sum_{\rm top}|D_p^Q|/\mathrm{Main}_Q$

`AbsD_top_Q` **is present** in the JSON grid rows; the script divides by
$\mathrm{Main}_Q$ and verifies $\mathrm{AbsD}_{\rm top}^Q
=|\mathrm{TopSum}_Q|=\mathrm{Main}_{\rm top}^Q$ in every diag row
(max diff $<10^{-12}$), because $\nu_{\rm top}^Q\equiv0$ (below).

| $k$ | $X=10^3$ | $10^4$ | $10^5$ | $10^6$ (corner, $Q=10^7$) |
|---|---|---|---|---|
| 36 | $-0.03959$ | $-0.01421$ | $-0.00619$ | $\mathbf{-0.00372}$ |
| 18 | $-0.00968$ | $-0.00595$ | $-0.00372$ | $\mathbf{-0.00221}$ |
| 10 | $-0.02021$ | $-0.00874$ | $-0.00437$ | $\mathbf{-0.00269}$ |

Full diagonal ($X=10^3,10^4,5{\cdot}10^4,10^5,2{\cdot}10^5,5{\cdot}10^5,10^6$,
$|\cdot|$, script-verified strictly decreasing for all $k$):
$k{=}36$: $0.03959,0.01421,0.00775,0.00619,0.00516,0.00417,0.00372$;
$k{=}18$: $0.00968,0.00595,0.00482,0.00372,0.00355,0.00265,0.00221$;
$k{=}10$: $0.02021,0.00874,0.00584,0.00437,0.00392,0.00319,0.00269$.
$\sum_{\rm top}|D_p^Q|/\mathrm{Main}_Q$ is the same table with signs dropped:
corner $0.00372/0.00221/0.00269$. $\mu$-model top share
[COMPUTED census] declines likewise: $0.0658\to0.0371$ ($k{=}36$),
$0.0512\to0.0270$ ($18$), $0.0581\to0.0334$ ($10$) from $10^4$ to $10^6$,
with $\mathrm{MainMu}_{\rm top}$ roughly constant ($\Theta(1)$, §1.1).

### 6.2 The $\nu_{\rm top}=0$ caveat (load-bearing)

- $\nu_{\rm top}^Q=0$ in **every** grid row for all $k$ (script:
  $\max\nu_{\rm top}=0$ over $49$ rows/$k$). Hence per truncated prime
  $D_p^Q=-\mathrm{main}_p^Q\le0$ and
  $\mathrm{TopSum}_Q=-\mathrm{Main}_{\rm top}^Q$,
  $\mathrm{AbsD}_{\rm top}^Q=\mathrm{Main}_{\rm top}^Q$ *exactly*:
  the truncated top ratio restates the truncated top main share
  ($0.37\%/0.22\%/0.27\%$ at the corner). It is **not** cancellation
  evidence: no top hit has been seen at $Q\le10^7$ at all (all $\nu$ hits,
  $2/1/1$ total at $QMAX$, sit at $p\le137$, i.e. in Small).
- At fixed $X$, $|\mathrm{TopSum}_Q|$ *grows* with $Q$ (Phase 32 S2 §4:
  e.g. $X=10^3$, $k{=}36$: $0.0995\to0.2057$ as $Q:10^4\to10^7$); the
  diagonal decline is partly $Q_X=10X$ truncation geometry.
- Missing-mass bias scale exceeds the corner ratio by
  $77\times/328\times/211\times$ ($k=36/18/10$, certified-lower-bound
  $\sqrt{\text{missing}}/\mathrm{Main}_Q=0.288/0.725/0.569$ vs corner
  $0.0037/0.0022/0.0027$) [COMPUTED truncated]; $\mu$-proxy scale
  $0.147/0.309/0.301$ likewise. One missing $\nu$ hit would shift a corner
  ratio by $1/\mathrm{Main}_Q=0.19/0.67/0.53$.
- **Reading:** TopBlockHyp is *plausible* jointly from truncated smallness
  + $\mu$-model share decline (Phase 32 S2 verdict, concurred), and the
  signed statement is heuristically true (§1.2). Truncated data alone
  cannot distinguish UTCHyp from its negation; nothing here rescues §2–§4.

---

## 7. Verdict box

> **Route verdict: [BLOCKED — uniform Chebotarev insufficient at every
> $\theta$, exact error budget §2].** GRH-effective Chebotarev per prime
> $\ell$ in $L_\ell=\mathbb Q(\zeta_{2\ell},4^{1/\ell})$
> ($\ell=2$: $\mathbb Q(\zeta_8)$) controls fixed-$\ell$ maximality
> ($\mathrm{Err}\ll_\ell\sqrt X\log X\ll c_\ell X/\log X$) but the top block
> needs uniformity over all $\ell\mid(p-1)/2$, $\ell$ up to $X/2$:
> optimistic error/main $\asymp X^{2\theta-1/2}(\log X)^2$ at $\ell=X^\theta$
> (realistic degree $\ell(\ell-1)$: $X^{3\theta-1/2}(\log X)^2$), summed
> absolute error $\asymp X^{5/2}$, and the truncation tradeoff
> (Chebotarev $\theta<1/4$ vs elementary tail $\theta>1/2$) leaves no viable
> $\theta$. The $q$-side is a second, independent Chebotarev problem with
> singleton fibres ($e_q>X$) / projection loss ($e_q\le X$); the large sieve
> has no fixed coefficient sequence to act on. **Minimal sufficient input:
> UTCHyp (§5), which is exactly TopBlockHyp in character form — assumed,
> not derived, by every route above.** TopBlockHyp itself remains
> heuristically true [HEURISTIC] and open; this audit blocks the named
> analytic routes, not the statement.

## 8. Files / reproducibility

* Script: `research/phase34/computational/phase34_topblock_audit.py`
  (stdlib only; re-extracts Phase 32 S2 JSON, verifies
  $\nu_{\rm top}^Q\equiv0$ / $\mathrm{AbsD}_{\rm top}^Q$ identity / diagonal
  monotonicity, computes §2.3–2.4 budget tables with constants suppressed).
* Data: `research/phase34/computational/phase34_topblock_audit.json`.
* Command: `python research/phase34/computational/phase34_topblock_audit.py`
  — exit $0$, `failures: []`.
* Sources: Phase 32 S1 (`PHASE32_TOPBLOCK_AUDIT.md` §§1–3,5 — $t_p=1$ forcing,
  census, singleton regime, counterexamples) and S2
  (`PHASE32_TOPBLOCK.md` §§2–6 — truncated grid, bias scales); Phase 24
  (`PHASE24_AVGCHAR_AUDIT.md` §1 — identity (★), §2.2–2.4 — err/$L^2$/
  large-sieve shape failures); Phase 29 (`PHASE29_QSIDE_ATTACK.md` §§2,4,5 —
  $q$-side rearrangement, singleton lemma, projection loss); Phase 33
  (`PHASE33_INTERVAL_REDTEAM.md` §§1,3 — per-sector finiteness, reference
  form (3.1), $\theta$ regime table; this audit is the $\theta\to1$ top-block
  specialization with the $\ell$-maximality tradeoff (2.9) made explicit);
  Phase 31 S1 (per-$d$ bound $\omega(\Phi_d(4))$, $\mu$-model plateau);
  Phase 12 §(iii) (GRH+Artin range failure in varying Kummer fields).
* Not proved here: Erdős 479 for any $k$; HT-AD / TopBlockHyp / UTCHyp;
  $\mathrm{Main}\to\infty$ or $\mathrm{Main}=O(\log X)$; any proportion of
  top pairs with $e_q>X$. No Lean file was edited; no `lake build` claim is
  made (mandate: no Lean edits by S1).
