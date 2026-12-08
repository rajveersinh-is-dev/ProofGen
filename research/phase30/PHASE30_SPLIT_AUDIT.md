# Phase 30 (S2) — Small/Large Order Split Audit: $d_p \le Y$ vs $d_p > Y$

Base $4$ throughout (the `Four` track). Deliverable: this file only, plus the
computation under `research/phase30/computational/`. **No Lean files were
edited** and no `lake build` was run (per brief: audit + computation only).

Computation: `research/phase30/computational/phase30_split_audit.py`
(stdlib only, **exit code 0, runtime 2.6 s, inconsistencies: 0**), output
`research/phase30/computational/phase30_split_audit.json`. Admissible counts
and $S(10^6)$ match Phase 20 exactly for $k\in\{36,18,10\}$
($31{,}267/15{,}296/17{,}139$; $|S_{\rm ours}-S_{\rm Ph20}|\le 6\times10^{-14}$),
and every Phase 20 `subsequence_at_1e6` share at $d\le100/1000/10000$ is
reproduced exactly. Phase 26 truncated totals ($Q=10^7$) are reused, not
recomputed, and labelled `[COMPUTED truncated]` wherever they appear.

## Verdict (up front)

> **[BLOCKED at both parts]** — the split $d_p\le Y$ vs $d_p>Y$ with
> $Y=X^\theta$ does not produce a tractable sub-problem on either side.
>
> - **Small part: BLOCKED.** For each *fixed* $d$ the admissible primes of
>   order $d$ are finite in number (indeed $\le\omega(\gcd(\Phi_d(4),\Phi_d(k)))$,
>   empirically $0$ or $1$), but with $Y=X^\theta\to\infty$ the small set
>   *grows* ($\sim c_k Y/\log Y$ empirically), carries an $O(1)$ fraction of
>   the $S$-mass ($38$–$80\%$ at $X=10^6$ for $\theta=\tfrac14,\tfrac12$), and
>   $\sum_{d_p\le Y}D_p=o(\mathrm{Main})$ is HT-AD-strength cancellation
>   *across distinct moduli $d$*, one term per $d$ — there is no within-$d$
>   averaging to exploit. Finiteness per fixed $d$ gives only the trivial
>   fixed-$Y_0$ statement ($\sum_{d_p\le Y_0}D_p$ is eventually constant),
>   which leaves the whole difficulty in the large part.
> - **Large part: BLOCKED.** Every second-moment route (unweighted CS,
>   $w_p=1/\varphi_p$-weighted CS, triangle $\sum\sqrt{\mathrm{pairs}_p}$)
>   loses a factor $\ge 29$–$5000$ already at the truncated $X=10^6$ scale
>   (§4, Table 4), and asymptotically needs
>   $\sum_{\rm large}|D_p|^2=o(\mathrm{Main}^2/N_{\rm large})$ (MV-L2 scale),
>   which is heuristically false (Poisson scale is $\asymp\mathrm{Main}$).
> - The split identity itself is correct bookkeeping and cheap to formalize;
>   so are the two hypothesis definitions and
>   $\mathrm{HTAD}\Leftarrow\mathrm{SmallOrdHyp}\wedge\mathrm{LargeOrdHyp}$.
>   That package is worth formalizing **as organization only** (§5 gives exact
>   statements) — it weakens nothing: the conjunction is HT-AD, and neither
>   conjunct alone implies or is implied by HT-AD.

The brief's headline "$d\le10^4$ carried $84$–$90\%$ of $S$" is numerically
correct as an $S$-share (Phase 20 JSON, all five base-4 tracks:
$84.1$–$90.1\%$ at $X=10^6$) but needs two corrections before it can be used
(§1): $S\ne\mathrm{Main}$, and $10^4=(10^6)^{2/3}$ is $\theta=\tfrac23$, not
$\tfrac14$ or $\tfrac12$.

---

## 1. Notation, and $S$ versus $\mathrm{Main}$ (a load-bearing distinction)

Lean objects (base 4): `admLeFour k X` (`Phase15HDBridge.lean:44`),
`ordFour p` ($d_p=\mathrm{ord}_p(4)$, `:48`), `nuFour k p` ($\nu_p$, `:68`),
`mainTermFour k p` ($\mathrm{main}_p=\omega_p/\varphi(d_p)$, `:76`),
`mainFour k X` ($\mathrm{Main}(X)$, `:86`), `sumInvTotientFour k X`
($S(X)=\sum_{p\le X}1/\varphi(d_p)$, `:519`). HT-AD is
`HTADFour k := IsLittleO atTop (fun X => nuSumFour k X - mainFour k X) (mainFour k)`
(`Phase23HTAD.lean:306`). Write $D_p=\nu_p-\mathrm{main}_p\in\mathbb R$ (the
repo's `AvgCharSumFour` is the $\mathbb C$-cast of $\sum D_p$,
`Phase24AvgChar.lean:283–314`).

**Correction to the brief.** The brief writes
"$\sum_{d_p\le Y}\mathrm{main}_p = S_{\le Y}(X)$" and cites Phase 20 shares.
Those shares are shares of
$S(X)=\sum_p 1/\varphi(d_p)$, **not** of
$\mathrm{Main}(X)=\sum_p\omega_p/\varphi(d_p)$ with
$\omega_p=\#\{q>p:q\mid4^p-k,\ q\nmid d_p\}$ (true, unfactored at scale).
No existing JSON stores a per-$p$ $\omega_p$ split by $d_p$, so a true
$\mathrm{Main}$-mass split by $d_p$ **cannot** be read off the existing data;
what can be reported exactly is the $S$-split, plus truncated
$\mathrm{Main}_Q$ totals. The two are the same order at $X=10^6$ but not
equal: with Phase 26 $Q=10^7$ values (`[COMPUTED truncated]`),

| $k$ | $S$ | $\mathrm{Main}_Q$ | $\mathrm{Main}_Q/S$ | $\mathrm{Main}^{lb}$ | $\mathrm{Main}^{lb}/S$ |
|---:|---:|---:|---:|---:|---:|
| 36 | 3.258 | 5.206 | 1.60 | 7.448 | 2.29 |
| 18 | 1.662 | 1.486 | 0.89 | 2.648 | 1.59 |
| 10 | 2.658 | 1.891 | 0.71 | 3.049 | 1.15 |

($\mathrm{Main}^{lb}$ is a rigorous lower bound for the true $\mathrm{Main}$ —
Phase 17/26 remainder certificate, $Q=10^7$ `[COMPUTED truncated]` hits plus
$\mathbf 1_{\mathrm{rem}>1}$.) So $S$-shares are a reasonable *proxy* for
$\mathrm{Main}$-shares at factor-$\lesssim2.3$ accuracy in total, but every
$S$-share below is labelled as an $S$-share, and no conclusion below needs
$S=\mathrm{Main}$: both sides of the split carry $O(1)$ fractions of $S$,
and $S$ and $\mathrm{Main}$ are comparable at every computed scale.

Labels: `[EXACT]` = finite computation to $X=10^6$, no truncation;
`[COMPUTED truncated]` = Phase 26/29 $Q\le10^7$ truncated sums;
`[PAPER]` = elementary derivation here; `[HEURISTIC]` = model extrapolation.

## 2. The small part: finite per fixed $d$, but not negligible and not uniform

### 2.1 Fixed $d$: finite, and empirically a singleton

For odd prime $p$ and $d=\mathrm{ord}_p(4)$: $d\mid p-1$ (so $p\nmid d$ and
$p\equiv1\pmod d$), and $4$ is a primitive $d$-th root mod $p$, i.e.
$\Phi_d(4)\equiv0\pmod p$ in $\mathbb Z$. Hence
$\{p:\mathrm{ord}_p(4)=d\}\subseteq\{p:p\mid\Phi_d(4)\}$, finite, with the
crude count $\#\{p:\mathrm{ord}_p(4)=d\}\le\omega(4^d-1)\le2d$
($2^{\#}\le\prod p\le4^d-1$). Sharper repo bound:
$p\le2^{d_p}+1$ (`prime_le_two_pow_orderOf_four_add_one`,
`Phase9ReciprocalOrders.lean:449`, `[PROVED-LEAN]`), so
$\{p:\mathrm{ord}_p(4)\le D\}\subseteq\{p\le2^D+1\}$ is finite
(Phase 20 §3).

Admissibility is much stronger: if $p$ is admissible with
$\mathrm{ord}_p(4)=\mathrm{ord}_p(k)=d$, then $p\mid\Phi_d(4)$ **and**
$p\mid\Phi_d(k)$, so the per-$d$ admissible count is
$\le\omega(\gcd(\Phi_d(4),\Phi_d(k)))$ — usually $0$, empirically $0$ or $1$
(Phase 20 Table 4: for $d\le60$, a verified admissible prime of order $d$
exists for only $5$–$16$ of the $60$ values per track). Confirmed at scale
`[EXACT]`, $X=10^6$ (script Table T4): among admissible $p\le10^6$ with
$d_p\le1000$, the counts are $163$ primes over $157$ distinct $d$ ($k=36$),
$90$ over $86$ ($k=18$), $97$ over $94$ ($k=10$); max multiplicity per $d$ is
$2$ in all cases ($3$ only at $Y=10^4$, $k=10$, in $23$ of $654$ values).
**There is essentially one term per $d$ — no within-$d$ averaging exists.**

On the brief's heuristic count $\sum_{d\le Y}\omega(\Phi_d(4))$: under a
random-integer model $\omega(\Phi_d(4))\approx\log\varphi(d)$, so the sum is
$\approx Y\log Y$ `[HEURISTIC]`. But $\#\{p\le X:\mathrm{ord}_p(4)\le Y\}$
counts only prime divisors $p\le X$ (for $d\gg\log X$ most prime divisors of
$\Phi_d(4)\approx4^{\varphi(d)}$ exceed $X$), and admissibility cuts further
to $\le1$ per $d$ typically. The $p\le X$ admissible counts are therefore far
smaller than $Y\log Y$ (Table 1) and are bounded by $\#\{d\le Y\}=Y$ in any
case.

### 2.2 Fixed $Y_0$: saturation is real — and useless

`[EXACT]` $S_{\le Y_0}(X)=\sum_{p\le X,\,d_p\le Y_0}1/\varphi(d_p)$ at
checkpoints $X=10^3,10^4,10^5,10^6$ (script Table T3): for $Y_0=100$ the
value is **frozen from $X=10^3$ on** in all three tracks (increments
$0,0,0$) — every admissible prime with $d_p\le100$ is $\le1000$. For
$Y_0=1000$ the last-decade increments are $0.0037/0/0.0125$ (against total
$S$ increments $0.10/0.05/0.05$); for $Y_0=10^4$ they are
$0.029/0.015/0.028$ (against $0.36/0.17/0.19$). This is §2.1 made visible:
for fixed $Y_0$, $S_{\le Y_0}(X)$ and likewise $\sum_{d_p\le Y_0}D_p$ are
eventually **constant** (a finite set of fixed integers $D_p$), hence
$O_{Y_0,k}(1)=o(\mathrm{Main})$ *conditional on* $\mathrm{Main}\to\infty$.
That statement is formalizable now (§5.3) and proves nothing toward HT-AD:
removing a fixed-$Y_0$ prefix from HT-AD leaves the large part carrying all
of the difficulty.

### 2.3 Growing $Y=X^\theta$: the small part carries $O(1)$ of the mass

`[EXACT]` at $X=10^6$ (script Table T1; $Y=32\approx(10^6)^{1/4}$,
$Y=1000=(10^6)^{1/2}$, $Y=10^4=(10^6)^{2/3}$):

| $k$ | $Y$ | $N_{\rm small}$ | $S_{\rm small}$ | share of $S$ | $N$ |
|---:|---:|---:|---:|---:|---:|
| 36 | 32 | 7 | 1.223 | 37.5% | 31,267 |
| 36 | 100 | 22 | 1.636 | 50.2% | |
| 36 | 1,000 | 163 | 2.249 | 69.0% | |
| 36 | 10,000 | 1,238 | 2.739 | 84.1% | |
| 18 | 32 | 3 | 0.646 | 38.8% | 15,296 |
| 18 | 100 | 11 | 0.870 | 52.3% | |
| 18 | 1,000 | 90 | 1.192 | 71.7% | |
| 18 | 10,000 | 663 | 1.422 | 85.5% | |
| 10 | 31 ($\theta=\tfrac14$) | 2 | 1.500 | 56.4% | 17,139 |
| 10 | 100 | 11 | 1.771 | 66.6% | |
| 10 | 1,000 | 97 | 2.136 | 80.4% | |
| 10 | 10,000 | 678 | 2.395 | 90.1% | |

Trend with $Y=\lfloor X^\theta\rfloor$ `[EXACT]` (script Table T2): the
$\theta=\tfrac12$ share is stable-to-rising over $X=10^3\to10^6$
($k=36$: $62.9\%\to66.3\%\to66.5\%\to69.0\%$;
$k=18$: $62.9\%\to71.7\%$; $k=10$: $76.6\%\to80.4\%$; $N_{\rm small}$ grows
$\approx\times2$–$3$ per decade: $22\to57\to163$ for $k=36$), and the
$\theta=\tfrac14$ share is $35$–$61\%$ at every checkpoint with
$N_{\rm small}=1$–$7$. Empirically $N_{\rm small}(X^\theta)\approx
c_k\,Y/\log Y$ over these three decades ($k=36$: $163$ vs $1000/\log1000\approx145$;
$57$ vs $55$; $22$ vs $22$) `[HEURISTIC fit]` — i.e. polynomial growth
$X^\theta/\log X$, while $\mathrm{Main}$ grows at most polyloglog-heuristically.
**Neither part is negligible mass**: at $\theta=\tfrac12$ the split is
roughly $70/30$ of $S$; at $\theta=\tfrac14$ roughly $40$–$55/45$–$60$.

Consequence: $\sum_{d_p\le Y}D_p=o(\mathrm{Main})$ for $Y=X^\theta$ cannot
follow from finiteness. The $o(\cdot)$ must come from cancellation of
$\approx N_{\rm small}$ signed terms $D_p$, one per distinct $d$, each term
individually $O(1)$-sized in the worst case ($\mathrm{main}_p=\omega_p/\varphi(d_p)$
with $\varphi(d_p)$ as small as $1,2,4,\dots$ for the tiny primes that carry
much of $S_{\rm small}$; e.g. $k=10$, $p=3$, $d_p=1$ contributes $1$ to $S$).
Under a Poisson model the sum would be $\approx\sqrt{\mathrm{Main}_{\rm small}}
=o(\mathrm{Main})$ `[HEURISTIC]` — but proving that cancellation *is*
HT-AD restricted to the small-$d_p$ primes, which (Table 1) carry the
majority of the $S$-mass. No saving has been made.

### 2.4 Why no per-$d$ Chebotarev argument repairs this

The brief's suggested reframe — per fixed $d$, Chebotarev errors in
$\mathbb Q(\zeta_d,4^{1/d},k^{1/d})$ — fails on the variable, not just on
uniformity:

1. **Wrong variable.** For fixed $d$ the set $\{p:\mathrm{ord}_p(4)=d\}$ is
   finite (§2.1); $p$ does not range over primes $\le X$ in any Chebotarev
   sense. For fixed $p$, $\nu_p$ counts prime *divisors* $q\mid4^p-k$ in a
   class mod $d_p$ — a finite divisor set of one integer, with no
   $q\to\infty$ counting limit. Chebotarev over $q$ in
   $\mathbb Q(\zeta_d,k^{1/d},4^{1/d})$ would count primes $q\le Z$ with
   prescribed Frobenius — a different set (Phase 22 §3 already showed
   uniform Chebotarev counts the wrong set for HT-AD).
2. **Swapping $(p,q)$ returns HT-AD.** $\sum_{\rm small}\nu_p$ counts pairs
   $(p,q)$ with $q\mid4^p-k$ and $q\equiv a_p\pmod{d_p}$. Fixing $q$ turns
   $q\mid4^p-k$ into $p\equiv a_q(k)\pmod{\mathrm{ord}_q(4)}$, but the hit
   condition $q\equiv a_p\ (d_p)$ still depends on $p$ through $d_p,a_p$ —
   no fixed-modulus Frobenius condition over $q$ results. The pair count is
   the Phase 25 double-sum/MVH reformulation restricted to $d_p\le Y$; its
   equidistribution is HT-AD-strength input, not a lemma.
3. **Uniformity in $d$ is the whole content.** Even granting a per-$d$ error
   bound, summing $\approx Y$ terms (one per $d$, §2.1) with $d\to\infty$
   requires the error to be uniform as the field degree
   ($\le\varphi(d)d^2$, polynomial in $d$) grows — effective Chebotarev errors are
   $o(\text{main})$ only when the counting range dominates the conductor,
   which here would need ranges $\gg Y^2$ in a variable that does not exist
   (item 1). The constant $C(Y,k)=\sum_{d_p\le Y}D_p$ of §2.2 is a finite sum
   that grows (in absolute terms, typically) with $Y$; bounding
   $C(X^\theta,k)=o(\mathrm{Main}(X))$ *is* SmallOrdHyp.

### 2.5 Cauchy–Schwarz over the small set also fails its criterion

For completeness, CS on the small set alone:
$|\sum_{\rm small}D_p|\le\sqrt{N_{\rm small}\sum_{\rm small}|D_p|^2}$, and at
Poisson scale $\sum_{\rm small}|D_p|^2\approx\mathrm{Main}_{\rm small}$ this
is $o(\mathrm{Main})$ only if $N_{\rm small}=o(\mathrm{Main})$.
`[COMPUTED truncated]` diagnostic $\sqrt{N_{\rm small}/\mathrm{Main}^{lb}}$
(Phase 26 $\mathrm{Main}^{lb}$, $Q=10^7$): at $X=10^6$, $\theta=\tfrac12$:
$4.68/5.83/5.64$ for $k=36/18/10$ — the bound overshoots $\mathrm{Main}$ by
$\approx5\times$; and it is *rising* with $X$
($k=36$, $\theta=\tfrac12$: $1.19\to1.90\to2.87\to4.68$ over
$10^3\to10^6$; $\theta=\tfrac14$: $0.45\to0.97$, $k=18$: $0.77\to1.06$).
With $N_{\rm small}\approx c_kX^\theta/\log X$ `[HEURISTIC]` and
$\mathrm{Main}$ polyloglog-scale, the criterion fails asymptotically for
every $\theta>0$. **Small part verdict: BLOCKED** (finiteness only helps at
fixed $Y_0$, where it is vacuous).

## 3. The large part: Cauchy–Schwarz in all its forms loses $\gg\mathrm{Main}$

Notation: $\mathrm{pairs}_p=\#\{(q,q')\in\mathcal B_p^2:q\equiv q'\ (d_p)\}
=\sum_bN_{p,b}^2\ge\omega_p$ (diagonal). The proved bound is the
*unnormalized* one (Lean `defectSqFour_le`, `Phase26LSQ.lean:550`):
$|D_p|^2\le\mathrm{pairs}_p$, hence
$\sum_{d_p>Y}|D_p|^2\le\sum_{d_p>Y}\mathrm{pairs}_p$ `[PROVED-LEAN]`.
**Warning (Phase 26 §1.6, `[FALSE]` if misquoted):**
$\sum|D_p|^2\lesssim\mathrm{Main}+\mathrm{OffDiag}$ is *false* for the
specific-class $W=\sum(\nu_p-m_p)^2$ (counterconfig $\varphi=3$, $N=(3,0,0)$,
hit class $0$: $|D|^2=4$ vs $\mathrm{Main}+\mathrm{Off}=3$); it holds only
for the class-averaged $\bar W$. The audit below therefore grants the
stronger false bound in one row (labelled "granting") to show CS fails
*even then*, and uses the proved $\mathrm{pairs}$ bound otherwise.

### 3.1 Quantitative CS diagnostics at $X=10^6$

`[COMPUTED truncated]` scales from Phase 26 ($Q=10^7$): $\sum\mathrm{pairs}_Q
=14{,}924/3{,}664/4{,}088$, $\sum\omega_Q=14{,}922/3{,}664/4{,}088$,
$\sum\omega^{lb}=\sum\omega_Q+\sum m_{lb}=46{,}185/18{,}959/21{,}225$
($\le\sum\omega_p$ rigorously), $\mathrm{OffDiag}_Q=1/0/0$.
Ratios are bound${}/\mathrm{Main}$ at truncated scale (script Table T5);
$N_{\rm large}\approx N$ since $N_{\rm small}\le163$:

| route | $k=36$ | $k=18$ | $k=10$ | vs target |
|---|---:|---:|---:|---|
| CS granting $W\le\mathrm{Main}$: $\sqrt{N_{\rm large}\cdot\mathrm{Main}_Q}/\mathrm{Main}_Q$ | $77\times$ | $101\times$ | $95\times$ | need $o(1)$ |
| CS with proved bound: $\sqrt{N_{\rm large}\sum\mathrm{pairs}_Q}/\mathrm{Main}_Q$ | $4{,}149\times$ | $5{,}036\times$ | $4{,}425\times$ | need $o(1)$ |
| weighted CS $w_p=1/\varphi_p$, Poisson scale $\sum\omega^{lb}$: $\sqrt{S_{\rm large}\sum\omega^{lb}}/\mathrm{Main}^{lb}$ ($\theta=\tfrac12$) | $29\times$ | $36\times$ | $35\times$ | need $o(1)$ |
| triangle route RHS lower scale: $\#\{\omega_Q\ge1\}/\mathrm{Main}^{lb}$ | $1{,}563\times$ | $1{,}213\times$ | $1{,}178\times$ | RHS must be $o(\mathrm{Main})$ |

($\theta=\tfrac14$ rows are within $2\%$ of the same numbers for the
unweighted rows and $\le52\times$ for the weighted row, since
$N_{\rm large}$ and $S_{\rm large}$ change little.) Reading:

- **Unweighted CS** needs $\sum_{\rm large}|D_p|^2=o(\mathrm{Main}^2/N_{\rm large})$,
  threshold $\mathrm{Main}^{lb\,2}/N_{\rm large}\approx0.0018/0.00046/0.00055$
  at $X=10^6$, while the natural (Poisson) scale of
  $\sum|D_p|^2$ is $\approx\mathrm{Main}$ — a factor
  $N_{\rm large}/\mathrm{Main}^{lb}\approx4{,}200$–$5{,}800$ above threshold.
  This MV-L2 scale is heuristically false, and deterministically false
  under the side condition $\mathrm{main}_p\le\tfrac12$ eventually
  ($W\ge\sum m_p^2\ge\mathrm{Main}^2/N$ by QM–AM; Phase 26 §3.1 `[SCOPE]`).
- **Weighted CS with $w_p=1/\varphi_p$** gives
  $|\sum D_p|^2\le(\sum w_p)(\sum|D_p|^2/w_p)$ with $\sum_{\rm large}w_p
  =S_{\rm large}$ and Poisson scale $\sum|D_p|^2/w_p\approx\sum m_p/w_p
  =\sum\omega_p$. Even using the rigorous *lower* bound
  $\sum\omega^{lb}\le\sum\omega_p$ the bound is $29$–$52\times\mathrm{Main}^{lb}$;
  the true $\sum\omega_p$ only makes it larger. No choice of weights repairs
  this at natural scale: $(\sum w)(\sum m/w)\ge(\sum\sqrt m_p)^2$ (CS,
  equality at $w\propto\sqrt{m_p}$), and already
  $\sum\sqrt{\mathrm{main}_p}/\mathrm{Main}\approx11$–$14$ and growing at
  truncation (Phase 21 audit, via Phase 26 §3.6), so even *optimal* weights
  overshoot by $\gtrsim100\times$ at Poisson scale `[HEURISTIC]`.
- **Triangle route** $|\sum D_p|\le\sum|D_p|\le\sum\sqrt{\mathrm{pairs}_p}$:
  since $\mathrm{pairs}_p\ge\omega_p$ and $\omega_p\ge\omega_Q$,
  $\sum\sqrt{\mathrm{pairs}_p}\ge\#\{\omega_Q\ge1\}=11{,}640/3{,}212/3{,}591$,
  i.e. the route's right-hand side is $\ge1{,}178$–$1{,}563\times
  \mathrm{Main}^{lb}$ `[COMPUTED truncated]` (and $\omega_p\ge1$ eventually
  would push it to $\approx N_{\rm large}$). The route is useless; this says
  nothing against HT-AD itself, whose truth relies on the rare hits
  ($\nu_p\approx1$) cancelling the many tiny misses ($D_p\approx-m_p$) —
  exactly the signed information second moments discard.

### 3.2 Countermodels restrict to the large part unchanged

Phase 26 §2.4 `[PAPER]`: per-prime data with $\omega_p=1$, $\varphi_p=F$
($F$ a totient value, take $F>Y$ so every prime is in the large part),
$\mathrm{OffDiag}=0$ exactly, and either $\nu_p\equiv0$
($\sum D_p=-\mathrm{Main}$, $W=\sum m_p^2$) or $\nu_p\in\{0,1\}$ with hit
fraction $2/F$ ($\sum D_p=+\mathrm{Main}$, $W\approx2\mathrm{Main}$).
Both satisfy LSQ with room to spare and violate
$\sum_{\rm large}D_p=o(\mathrm{Main})$ totally. Hence **no** derivation of
LargeOrdHyp from LSQ/second moments + per-prime Parseval constraints exists;
the large part is exactly as hard as HT-AD itself. **Large verdict: BLOCKED.**

## 4. Logic of the conjunction

With $Y:\mathbb N\to\mathbb N$ arbitrary (no $X^\theta$ needed in Lean;
$\theta=\tfrac12$ is `Nat.sqrt`, $\theta=\tfrac14$ is `Nat.sqrt ∘ Nat.sqrt`):

- $(\mathrm{SmallOrdHyp}\wedge\mathrm{LargeOrdHyp})\Rightarrow\mathrm{HT\!-\!AD}$:
  the filter split identity plus `IsLittleO.add` (§5). `[PAPER]`
- $\mathrm{HT\!-\!AD}\Rightarrow$ either part alone (growing $Y$): **false**.
  The parts can cancel each other (abstractly $\sum_{\rm small}=+\mathrm{Main}$,
  $\sum_{\rm large}=-\mathrm{Main}$); no repo theorem prevents this.
  *Scope exception — fixed $Y_0$:* there the small part is $o(\mathrm{Main})$
  given $\mathrm{Main}\to\infty$ (§2.2), so for fixed $Y_0$,
  LargeOrdHyp $\iff$ HT-AD (modulo $\mathrm{Main}\to\infty$) — the fixed-$Y_0$
  "large hypothesis" is HT-AD verbatim, not a weakening.
- Either part alone $\Rightarrow$ HT-AD: **false** (the other part is then
  unconstrained; §3.2 countermodels live entirely in the large part, and
  symmetric ones in the small part).

So each hypothesis is strictly weaker than the conjunction, incomparable
with HT-AD, and jointly equivalent in strength to HT-AD. Splitting has
repackaged HT-AD into two named pieces — the same status as the
MVHyp/BMHyp packages (Phases 25–28) — not reduced it.

## 5. Recommendation to the lead (formalize bookkeeping only, honest labels)

### 5.1 Definitions and the split derivation (worth doing; ~40 lines)

```lean
/-- Real per-prime deviation (base 4). -/
noncomputable def splitDevFour (k : ℤ) (p : ℕ) : ℝ :=
  (nuFour k p : ℝ) - mainTermFour k p

/-- Small-order part of HT-AD for a cutoff function `Y`. -/
def SmallOrdHypFour (k : ℤ) (Y : ℕ → ℕ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun X => ∑ p ∈ (admLeFour k X).filter (fun p => ordFour p ≤ Y X),
      splitDevFour k p)
    (mainFour k)

/-- Large-order part of HT-AD for a cutoff function `Y`. -/
def LargeOrdHypFour (k : ℤ) (Y : ℕ → ℕ) : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun X => ∑ p ∈ (admLeFour k X).filter (fun p => ¬ ordFour p ≤ Y X),
      splitDevFour k p)
    (mainFour k)

theorem HTADFour_of_small_large {k : ℤ} {Y : ℕ → ℕ}
    (hs : SmallOrdHypFour k Y) (hl : LargeOrdHypFour k Y) :
    HTADFour k := by
  -- funext: ∑_{admLeFour} splitDev = small + large
  --   via Finset.sum_filter_add_sum_filter_not (predicate `ordFour p ≤ Y X`)
  -- and ∑ splitDev = nuSumFour - mainFour via Finset.sum_sub_distrib
  --   (defs nuSumFour/mainFour, Phase15HDBridge.lean:86-95);
  -- then `hs.add hl` (IsLittleO.add) after congruence.
  -- (proof to be supplied by lead; this block is a statement sketch only)
```

Formalization notes: (i) use the filter predicate `¬ ordFour p ≤ Y X`
verbatim to match `Finset.sum_filter_add_sum_filter_not`
(`Y X < ordFour p` is `Nat.not_le` away, but the `¬≤` form is definitionally
the complement filter); (ii) the $X$ in `Y X` is the bound variable of the
summed function — keep `Y` an outer parameter, never re-bound inside;
(iii) base-2 twins are mechanical copies (`ordTwo`, `admLeTwo`, …) and
optional. **Do not** state the converse, and do not name anything
`..._of_LSQ...` or `HTADFour_of_...` for a single part.

### 5.2 What not to formalize as progress

- No `HTADFour_of_SmallOrdHypFour`, no fixed-$d$ Chebotarev error package,
  no LSQ⇒LargeOrdHyp derivation: §§2–3 refute the underlying strategies
  (countermodels §3.2 are at per-prime-data level, so they refute
  derivations using only per-prime Parseval/count constraints + CS).
- Document in the module docstring: "SmallOrdHyp/LargeOrdHyp are HT-AD-strength
  repackaging (Phase 30 audit: BLOCKED at both parts); neither is known or
  proved; their conjunction implies HT-AD, HT-AD implies neither."

### 5.0 Concordance with `Phase30Split.lean` as read during this audit `[AUDIT]`

A Lean file `ProofGen/Erdos479/Phase30Split.lean` (untracked at audit time;
read only, not edited or compiled by S2 — lead must `lake build` it)
already implements the **fixed-$Y$** specialization:
`smallOrdSumFour`/`largeOrdSumFour` (`:37–44`, filter predicates
`ordFour p ≤ Y` / `¬ ordFour p ≤ Y` exactly as in §5.1),
`small_add_largeOrdFour` (`:47`), `LargeOrdHypFour k Y` for fixed $Y$
(`:54`), `smallOrdHypFour_of_tendsto_mainFour` (`:60`, proof via
$p\le4^{d_p}$ finiteness — the §5.3 lemma below), and
`HTADFour_of_largeOrdHyp` (`:103`). Its docstring (`:20–22`) already labels
this "a restructuring (all content is in the large part)" — concordant with
this audit's verdict. Recommendations: keep those names/semantics for the
fixed-$Y$ package (do **not** reuse `LargeOrdHypFour` for the growing-$Y$
notion, to avoid a signature clash); if the growing-$Y$ hypotheses of §5.1
are wanted, add them under fresh names (e.g. `SmallOrdHypGrowFour k Y` /
`LargeOrdHypGrowFour k Y` with `Y : ℕ → ℕ`) and note fixed $Y$ is the
constant-function specialization, where SmallOrdHyp is free given
$\mathrm{Main}\to\infty$ and LargeOrdHyp $\iff$ HT-AD.

### 5.3 One cheap true lemma (optional, labelled no-progress)

For **fixed** $Y_0$: $\{p\in\mathrm{admissibleFourPrimes}\ k\mid
\mathrm{ordFour}\ p\le Y_0\}$ is finite (subset of
$\mathrm{Finset.Icc}\ 0\ (2^{Y_0}+1)$ via
`prime_le_two_pow_orderOf_four_add_one`), so
$\sum_{d_p\le Y_0}D_p$ is eventually constant, hence
$=o(\mathrm{mainFour}\ k)$ **under** the hypothesis
`Tendsto (mainFour k) atTop atTop`. Statement name suggestion:
`smallOrdFixed_isLittleO_of_tendsto_mainFour`. This is Phase 20 §3 +
bookkeeping; it must not be advertised as the growing-$Y$ SmallOrdHyp.

## 6. Quantitative summary

$S$-mass split at $X=10^6$ `[EXACT]` (shares of $S$; $\mathrm{Main}$-shares
unavailable from existing JSONs, §1):

| $\theta$ ($Y$ at $10^6$) | small share of $S$ ($k=36/18/10$) | $N_{\rm small}$ | large share |
|---|---|---:|---:|
| $1/4$ ($Y=31$) | 37.5% / 38.8% / 56.4% | 7 / 3 / 2 | 62.5 / 61.2 / 43.6% |
| $1/2$ ($Y=1000$) | 69.0% / 71.7% / 80.4% | 163 / 90 / 97 | 31.0 / 28.3 / 19.6% |
| $2/3$ ($Y=10^4$) | 84.1% / 85.5% / 90.1% | 1,238 / 663 / 678 | 15.9 / 14.5 / 9.9% |

Every CS route on the large part overshoots $\mathrm{Main}$ by
$29\times$–$5{,}036\times$ at truncated scale (Table §3.1); CS on the small
part overshoots by $\approx5\times$ at $\theta=\tfrac12$ and rising (§2.5).
**Final verdict: [BLOCKED at both parts].** The "VIABLE small part via $X$"
option is rejected: growing $Y$ destroys the finiteness that made the small
part look tractable, and the small part carries the majority of the mass.

## 7. What is not proved here; files

Not proved: any true-$\mathrm{Main}$ split by $d_p$ (no per-$p$ $\omega_p$
data in existing JSONs; fixed-$Q$ truncation would bias it toward small
$p$ in any case); asymptotics of $N_{\rm small}$, $S_{\rm small}$-shares, or
$N/\mathrm{Main}$ beyond $X=10^6$ (all `[HEURISTIC]` extrapolations);
SmallOrdHyp/LargeOrdHyp for any $k,Y$ (both open, HT-AD-strength);
HT-AD itself. No Lean statement was checked in this phase (audit only, per
brief); the §5.1 code block is a *suggested* statement with a marked
placeholder proof — the lead must formalize, `lake build`, and
`#print axioms` before claiming anything (§5.1 is a sketch, not a theorem).

Files:

- This report: `research/phase30/PHASE30_SPLIT_AUDIT.md`
- Script: `research/phase30/computational/phase30_split_audit.py` (exit 0)
- Data: `research/phase30/computational/phase30_split_audit.json`
  (Tables T1–T5 per $k$, cross-checks, failure list empty)

Sources reused: Phase 20 reciprocal attack (S-shares, saturation, cyclotomic
gcd Table 4); Phase 22 signed theory §3/§6 (wrong-set obstruction, Poisson
scale); Phase 26 offdiag + LSQ red team (Parseval normalizations, $W\ne\bar W$
counterexample, MV-L2 threshold, $\sum\sqrt m$ barrier); Phase 29 HT-AD
truncated diagnostic ($\mathrm{Main}_Q$ cross-check); Lean definitions in
`Phase15HDBridge.lean`, `Phase23HTAD.lean`, `Phase24AvgChar.lean`,
`Phase26LSQ.lean`, `Phase9ReciprocalOrders.lean` at the lines cited.
